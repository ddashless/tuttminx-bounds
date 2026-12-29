import Tuttminx.Coords
import Tuttminx.Perm
/-! # Edge flips -/
namespace Tuttminx

def goodOK (good : Array Nat) : Bool := below 180 fun q => rd good q + (if q < 120 then 0 else rd good (rd MT q)) == (if q < 120 then 0 else 1)
/-- `vals` holds one reference sticker for each of the 30 edges, those from number `n` on are home. -/
def edgesOK (good : Array Nat) (F : List Nat) (vals ix : Array Nat) (n : Nat) : Bool :=
  decide (n ≤ 30) && (below 30 fun i => decide (rd vals i < 180) && decide (120 ≤ rd vals i) && rd good (rd vals i) == 1 && rd ix (rd vals i) == i && (decide (i < n) || F.contains (rd vals i))) &&
  (below 180 fun q => decide (q < 120) || (decide (rd ix q < 30) && (rd vals (rd ix q) == q || rd vals (rd ix q) == rd MT q) && rd ix (rd MT q) == rd ix q)) &&
  below 88 fun m => sum 30 (fun i => 1 - rd good (rd TM (180 * m + rd vals i))) % 2 == 0

theorem testBit_small {b s i} (hb : b < 2) : (b <<< s).testBit i = (decide (s = i) && b == 1) := by
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl
  · rw [Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_testBit, Bool.and_comm]; rfl
  · rw [testBit_one_shift, Bool.and_comm]; rfl
theorem shift_mod (fl x : Nat) : (fl >>> x) % 2 = if fl.testBit x then 1 else 0 := by
  rw [Nat.testBit_to_div_mod, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_lt (fl / 2 ^ x) (show 2 > 0 by decide)
  split
  · next h => exact of_decide_eq_true h
  · next h => exact (Nat.mod_two_eq_zero_or_one _).resolve_right fun c => h (decide_eq_true c)

/-- Bit of the place that edge `x` goes to. -/
theorem flips_bit {good vals ix f fl} : ∀ {k}, (∀ x y, x < k → y < k → rd ix (f (rd vals x)) = rd ix (f (rd vals y)) → x = y) →
    (∀ x, x < k → (flips good vals ix f k fl).testBit (rd ix (f (rd vals x))) = (((fl >>> x) + rd good (f (rd vals x)) + 1) % 2 == 1)) ∧
    (∀ s, (∀ x, x < k → rd ix (f (rd vals x)) ≠ s) → (flips good vals ix f k fl).testBit s = false)
  | 0, _ => ⟨fun x h => absurd h (Nat.not_lt_zero _), fun s _ => Nat.zero_testBit _⟩
  | k + 1, i => by
    obtain ⟨a, b⟩ := flips_bit (good := good) (f := f) (fl := fl) (k := k) (fun x y hx hy => i x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy))
    constructor
    · intro x hx
      unfold flips
      rw [Nat.testBit_xor, testBit_small (Nat.mod_lt _ (by decide))]
      by_cases c : x = k
      · subst c
        rw [b _ (fun y hy e => by have := i y x (by omega) hx e; omega), decide_eq_true rfl, Bool.true_and]; exact Bool.false_xor _
      · rw [a x (by omega), decide_eq_false (fun e => c (i k x (by omega) hx e).symm), Bool.false_and]; exact Bool.xor_false _
    · intro s hs
      unfold flips
      rw [Nat.testBit_xor, testBit_small (Nat.mod_lt _ (by decide)), b s (fun x hx => hs x (Nat.lt_succ_of_lt hx)),
        decide_eq_false (hs k (Nat.lt_succ_self _))]; rfl

theorem parity_sum (fl) : ∀ k, parity k fl = sum k (fun i => if fl.testBit i then 1 else 0) % 2
  | 0 => rfl
  | k + 1 => by
    have := shift_mod fl k
    show (parity k fl + (fl >>> k)) % 2 = (sum k (fun i => if fl.testBit i then 1 else 0) + (if fl.testBit k then 1 else 0)) % 2
    rw [parity_sum fl k]; omega
theorem sum_mod {f g : Nat → Nat} : ∀ {n}, (∀ x, x < n → f x % 2 = g x % 2) → sum n f % 2 = sum n g % 2
  | 0, _ => rfl
  | n + 1, h => by
    have a := sum_mod (fun x hx => h x (Nat.lt_succ_of_lt hx)); have b := h n (Nat.lt_succ_self _)
    show (sum n f + f n) % 2 = (sum n g + g n) % 2; omega
theorem sum_add (f g : Nat → Nat) : ∀ n, sum n (fun x => f x + g x) = sum n f + sum n g
  | 0 => rfl
  | n + 1 => by simp only [sum]; rw [sum_add f g n]; omega
theorem sum_tail {f : Nat → Nat} {n} : ∀ {r}, (∀ i, n ≤ i → i < n + r → f i = 0) → sum (n + r) f = sum n f
  | 0, _ => rfl
  | r + 1, h => by
    show sum (n + r) f + f (n + r) = _
    rw [h (n + r) (by omega) (by omega), sum_tail fun i a b => h i a (by omega)]; rfl

section
variable {good : Array Nat} (hg : goodOK good = true)
theorem good_low {q} (h : q < 120) : rd good q = 0 := by
  have := (beq_iff_eq _ _).1 (below_iff.1 hg q (by omega)); rw [if_pos h, if_pos h] at this; omega
theorem good_mate {q} (h : q < 180) (k : 120 ≤ q) : rd good q + rd good (rd MT q) = 1 := by
  have := (beq_iff_eq _ _).1 (below_iff.1 hg q h); rw [if_neg (by omega), if_neg (by omega)] at this; exact this
theorem hexes {w q} (hw : Legal w) (h : q < 180) (k : 120 ≤ q) : 120 ≤ follow w q := by have := follow_type hw h; omega

variable {F : List Nat} {vals ix : Array Nat} {n : Nat} (hv : edgesOK good F vals ix n = true)
theorem edges_spec : n ≤ 30 ∧ (∀ i, i < 30 → rd vals i < 180 ∧ 120 ≤ rd vals i ∧ rd good (rd vals i) = 1 ∧ rd ix (rd vals i) = i ∧ (n ≤ i → rd vals i ∈ F)) ∧
    (∀ q, q < 180 → 120 ≤ q → rd ix q < 30 ∧ (rd vals (rd ix q) = q ∨ rd vals (rd ix q) = rd MT q) ∧ rd ix (rd MT q) = rd ix q) ∧
    ∀ m, m < 88 → sum 30 (fun i => 1 - rd good (rd TM (180 * m + rd vals i))) % 2 = 0 := by
  unfold edgesOK at hv
  simp only [Bool.and_eq_true, below_iff, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, contains_iff] at hv
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hv
  refine ⟨a, fun i hi => ?_, fun q h1 h2 => ?_, d⟩
  · obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := b i hi
    exact ⟨b1, b2, b3, b4, fun h => b5.resolve_left (by omega)⟩
  · obtain ⟨⟨c1, c2⟩, c3⟩ := (c q h1).resolve_left (by omega)
    exact ⟨c1, c2, c3⟩

theorem edge_perm {g} (h : Legal g) : IsPerm 30 fun i => rd ix (follow g (rd vals i)) := by
  obtain ⟨_, a, b, _⟩ := edges_spec hv
  refine ⟨fun x hx => (b _ (follow_lt h (a x hx).1) (hexes h (a x hx).1 (a x hx).2.1)).1, fun x y hx hy e => ?_⟩
  have ax := a x hx; have ay := a y hy
  have fx := follow_lt h ax.1; have fy := follow_lt h ay.1
  have bx := (b _ fx (hexes h ax.1 ax.2.1)).2.1; have by' := (b _ fy (hexes h ay.1 ay.2.1)).2.1
  rw [e] at bx
  have key : rd vals x = rd vals y ∨ rd vals x = rd MT (rd vals y) := by
    have mm := (mate_spec fx).2.1; have mt := (mate_spec ay.1).1
    rcases bx with p | p <;> rcases by' with q | q
    · exact .inl (follow_inj h ax.1 ay.1 (p.symm.trans q))
    · right; apply follow_inj h ax.1 mt; rw [follow_mate h ay.1]; exact p.symm.trans q
    · right; apply follow_inj h ax.1 mt; rw [follow_mate h ay.1, ← mm, ← p, q]
    · left; apply follow_inj h ax.1 ay.1
      rw [← mm, ← p, q, (mate_spec fy).2.1]
  rcases key with k | k
  · rw [← ax.2.2.2.1, k, ay.2.2.2.1]
  · rw [← ax.2.2.2.1, k, (b _ ay.1 ay.2.1).2.2, ay.2.2.2.1]

/-- 1 if edge `i` is flipped. -/
def flipped (good vals : Array Nat) (g : List Nat) (i : Nat) : Nat := 1 - rd good (follow g (rd vals i))
theorem good_le {q} (h : q < 180) : rd good q ≤ 1 := by
  by_cases c : q < 120
  · rw [good_low hg c]; omega
  · have := good_mate hg h (by omega); omega

theorem flips_even {g} (h : Legal g) : sum 30 (flipped good vals g) % 2 = 0 := by
  obtain ⟨_, a, b, d⟩ := edges_spec hv
  have key : ∀ (u g : List Nat), Legal g → Legal u → sum 30 (fun i => flipped good vals g i + flipped good vals (g ++ u) i) % 2 = 0 := by
    intro u
    induction u with
    | nil =>
      intro g _ _
      rw [sum_mod (g := fun _ => 0) (fun x _ => by rw [List.append_nil]; show _ = 0; omega)]; decide
    | cons m u ih =>
      intro g h hu
      have hm : Legal [m] := fun x hx => by rw [List.mem_singleton.1 hx]; exact hu.head
      have i1 := ih (g ++ [m]) (h.append hm) hu.tail
      rw [show g ++ [m] ++ u = g ++ m :: u by simp] at i1
      have i2 : sum 30 (fun i => flipped good vals g i + flipped good vals (g ++ [m]) i) % 2 = 0 := by
        rw [← d m hu.head, ← sum_perm (fun i => 1 - rd good (rd TM (180 * m + rd vals i))) (edge_perm hv h)]
        apply sum_mod
        intro i hi
        have ai := a i hi
        have f1 := follow_lt h ai.1; have f2 := hexes h ai.1 ai.2.1
        have t := turn_spec hu.head f1
        have one : follow (g ++ [m]) (rd vals i) = rd TM (180 * m + follow g (rd vals i)) := by rw [follow_append, follow_cons, follow_nil]
        unfold flipped
        rw [one]
        have g1 := good_mate hg f1 f2; have g2 := good_mate hg t.1 (by omega)
        have mg := (a _ (b _ f1 f2).1).2.2.1
        rcases (b _ f1 f2).2.1 with e | e
        · rw [e] at mg ⊢; omega
        · rw [e] at mg ⊢; rw [t.2.2.1]; omega
      rw [sum_add] at i1 i2 ⊢
      omega
  have := key g [] Legal.nil h
  rw [sum_add, List.nil_append, show sum 30 (flipped good vals []) = 0 from ?_] at this
  · omega
  · rw [sum_congr (g := fun _ => 0) (fun i hi => by unfold flipped; rw [follow_nil, (a i hi).2.2.1])]; decide

/-- All flips as bits. -/
def flipBits (good vals ix : Array Nat) (n : Nat) (g : List Nat) : Nat := flips good vals ix (follow g) n 0

variable {u : Bool} {k : Nat}
theorem slot_perm {g} (h : State good F u g) : IsPerm n fun i => rd ix (follow g (rd vals i)) := by
  obtain ⟨c, a, b, _⟩ := edges_spec hv
  have P := edge_perm hv h.legal
  refine ⟨fun x hx => ?_, fun x y hx hy => P.inj x y (by omega) (by omega)⟩
  have l := P.lt x (by omega)
  apply Nat.lt_of_not_le
  intro q
  have ay := a _ l
  have := P.inj x _ (by omega) l (by rw [h.fix _ (ay.2.2.2.2 q), ay.2.2.2.1])
  omega
theorem flipBits_bit {g} (h : State good F u g) {i} (hi : i < n) : (flipBits good vals ix n g).testBit (rd ix (follow g (rd vals i))) = (flipped good vals g i == 1) := by
  obtain ⟨c, a, _, _⟩ := edges_spec hv
  have := (flips_bit (good := good) (fl := 0) (slot_perm hv h).inj).1 i hi
  unfold flipBits; rw [this]
  have := good_le hg (follow_lt h.legal (a i (by omega)).1)
  unfold flipped
  rw [Nat.zero_shiftRight, Nat.zero_add]
  rcases (show rd good (follow g (rd vals i)) = 0 ∨ rd good (follow g (rd vals i)) = 1 by omega) with e | e <;> rw [e] <;> rfl
theorem flipBits_high {g} (h : State good F u g) {s} (hs : n ≤ s) : (flipBits good vals ix n g).testBit s = false :=
  (flips_bit (good := good) (fl := 0) (slot_perm hv h).inj).2 s fun x hx e => by have := (slot_perm hv h).lt x hx; omega
theorem flipBits_parity {g} (h : State good F u g) : parity n (flipBits good vals ix n g) = 0 := by
  obtain ⟨c, a, _, _⟩ := edges_spec hv
  have ev := flips_even hg hv h.legal
  rw [parity_sum, ← sum_perm _ (slot_perm hv h)]
  have t := sum_tail (f := flipped good vals g) (n := n) (r := 30 - n) (fun i h1 h2 => by
    unfold flipped; rw [h.fix _ ((a i (by omega)).2.2.2.2 h1), (a i (by omega)).2.2.1])
  rw [show n + (30 - n) = 30 by omega] at t
  refine Eq.trans ?_ ev
  rw [t]
  congr 1
  apply sum_congr
  intro i hi
  dsimp only
  rw [flipBits_bit hg hv h hi]
  have := good_le hg (follow_lt h.legal (a i (by omega)).1)
  have : flipped good vals g i = 0 ∨ flipped good vals g i = 1 := by unfold flipped; omega
  rcases this with e | e <;> simp [e]

theorem parity_mod (fl k) : parity k (fl % 2 ^ k) = parity k fl := by
  rw [parity_sum, parity_sum]
  congr 1
  apply sum_congr
  intro i hi
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
theorem flipBits_split {g} (h : State good F u g) (hn : n = k + 1) :
    flipBits good vals ix n g % 2 ^ k + 2 ^ k * parity k (flipBits good vals ix n g % 2 ^ k) = flipBits good vals ix n g := by
  have p := flipBits_parity hg hv h
  have hi := fun s => flipBits_high hv h (s := s)
  generalize flipBits good vals ix n g = X at *
  subst hn
  have lt : X < 2 ^ (k + 1) := Nat.lt_pow_two_of_testBit _ fun s h => hi s h
  rw [parity_mod]
  have p : (parity k X + X >>> k) % 2 = 0 := p
  have b : parity k X < 2 := by rw [parity_sum]; exact Nat.mod_lt _ (by decide)
  rw [Nat.shiftRight_eq_div_pow] at p
  have c : X / 2 ^ k < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.pos_pow_of_pos _ (by decide)), Nat.mul_comm, ← Nat.pow_succ]; exact lt
  have : parity k X = X / 2 ^ k := by
    generalize X / 2 ^ k = Y at *; omega
  rw [this, Nat.add_comm]
  exact Nat.div_add_mod _ _

theorem flips_act {f g h} (hS : State good F u g) (hT : State good F u h) (e : ∀ q, q < 180 → f (follow g q) = follow h q) :
    flips good vals ix f n (flipBits good vals ix n g) = flipBits good vals ix n h := by
  obtain ⟨c, a, b, _⟩ := edges_spec hv
  have P := slot_perm hv hS; have R := slot_perm hv hT
  -- the edge at place `i` came from place `j`
  have from' : ∀ i, i < n → ∃ j, j < n ∧ rd ix (follow g (rd vals j)) = i ∧ rd ix (f (rd vals i)) = rd ix (follow h (rd vals j)) ∧
      ((flipBits good vals ix n g >>> i) + rd good (f (rd vals i)) + 1) % 2 = 1 - rd good (follow h (rd vals j)) := fun i hi => by
    obtain ⟨j, j1, j2⟩ := P.surj hi
    have aj := a j (by omega)
    have f1 := follow_lt hS.legal aj.1; have f2 := hexes hS.legal aj.1 aj.2.1
    have g1 := follow_lt hT.legal aj.1; have g2 := hexes hT.legal aj.1 aj.2.1
    have m1 := good_mate hg f1 f2; have m2 := good_mate hg g1 g2
    have bit := flipBits_bit hg hv hS j1
    rw [j2] at bit
    have sh := shift_mod (flipBits good vals ix n g) i
    rw [bit] at sh
    have gi := (a i (by omega)).2.2.1
    have v := (b _ f1 f2).2.1
    rw [j2] at v
    refine ⟨j, j1, j2, ?_⟩
    unfold flipped at sh
    rcases v with v | v
    · rw [v] at gi ⊢
      rw [e _ aj.1]
      refine ⟨rfl, ?_⟩
      rw [gi] at sh
      have sh : (flipBits good vals ix n g >>> i) % 2 = 0 := sh
      omega
    · rw [v] at gi ⊢
      rw [← follow_mate hS.legal aj.1, e _ (mate_spec aj.1).1, follow_mate hT.legal aj.1]
      refine ⟨(b _ g1 g2).2.2, ?_⟩
      rw [show rd good (follow g (rd vals j)) = 0 by omega] at sh
      have sh : (flipBits good vals ix n g >>> i) % 2 = 1 := sh
      omega
  have inj : ∀ x y, x < n → y < n → rd ix (f (rd vals x)) = rd ix (f (rd vals y)) → x = y := fun x y hx hy q => by
    obtain ⟨i, i1, i2, i3, _⟩ := from' x hx; obtain ⟨j, j1, j2, j3, _⟩ := from' y hy
    rw [i3, j3] at q
    have := R.inj i j i1 j1 q
    subst this; exact i2.symm.trans j2
  have B := flips_bit (good := good) (fl := flipBits good vals ix n g) inj
  apply Nat.eq_of_testBit_eq
  intro s
  by_cases hs : ∃ x, x < n ∧ rd ix (f (rd vals x)) = s
  · obtain ⟨x, x1, rfl⟩ := hs
    rw [B.1 x x1]
    obtain ⟨j, j1, _, j3, j4⟩ := from' x x1
    rw [j4, j3, flipBits_bit hg hv hT j1]; rfl
  · rw [B.2 s fun x hx q => hs ⟨x, hx, q⟩]
    refine Eq.symm ((flips_bit (good := good) (fl := 0) R.inj).2 s ?_)
    intro j hj q
    obtain ⟨i, i1, i2⟩ := P.surj (P.lt j hj)
    obtain ⟨j', _, k2, k3, _⟩ := from' _ (P.lt j hj)
    have := P.inj j' j (by omega) hj k2
    subst this
    exact hs ⟨_, P.lt j' hj, k3.trans q⟩

theorem flipsBy_eq {f : Nat → Nat} {t s : Array Nat} : ∀ {k v}, (∀ j, j < k → rd t j = rd ix (f (rd vals j))) → (∀ j, j < k → rd s j = rd good (f (rd vals j))) →
    flipsBy t s k v = flips good vals ix f k v
  | 0, _, _, _ => rfl
  | k + 1, v, h1, h2 => by
    unfold flipsBy flips
    rw [flipsBy_eq (k := k) (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega)), h1 k (by omega), h2 k (by omega), pow2_eq, pow2_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
theorem parityBy_eq : ∀ k v, parityBy k v = parity k v
  | 0, _ => rfl
  | k + 1, v => by unfold parityBy parity; rw [parityBy_eq k v, pow2_eq, Nat.shiftRight_eq_div_pow]
theorem flip_law (hn : n = k + 1) : ∃ x, Law (State good F u) (flipCrd good vals ix k) [] x (fun g => ∀ q, q < 180 → rd good (follow g q) = rd good q) ∧ x [] = (flipCrd good vals ix k).home := by
  obtain ⟨c, a, b, _⟩ := edges_spec hv
  have zero : ∀ g, State good F u g → flipBits good vals ix n g % 2 ^ k = 0 → flipBits good vals ix n g = 0 := fun g hS e => by
    rw [← flipBits_split hg hv hS hn, e, parity_sum, sum_congr (g := fun _ => 0) (fun i _ => by rw [Nat.zero_testBit]; rfl)]
    rw [show ∀ k, sum k (fun _ => 0) = 0 from fun k => by induction k with | zero => rfl | succ k ih => exact ih]; simp
  refine ⟨fun g => flipBits good vals ix n g % 2 ^ k, ⟨fun g _ => Nat.mod_lt _ (Nat.pos_pow_of_pos _ (by decide)), fun f g h hS hT e => ?_, fun g _ => rfl, fun g hS e q hq => ?_⟩, ?_⟩
  · show flipsBy (Array.ofFn (n := k + 1) fun j => rd ix (f (rd vals j.val))) (Array.ofFn (n := k + 1) fun j => rd good (f (rd vals j.val))) (k + 1) _ % pow2 k = _
    rw [flipsBy_eq (f := f) (fun j hj => rd_ofFn hj) (fun j hj => rd_ofFn hj), parityBy_eq, pow2_eq, flipBits_split hg hv hS hn, ← hn, flips_act hg hv hS hT e]
  · have z := zero g hS e
    by_cases lo : q < 120
    · rw [good_low hg lo, good_low hg (by have := follow_type hS.legal hq; omega)]
    · -- the reference sticker of the edge stays one
      have keep : ∀ i, i < 30 → rd good (follow g (rd vals i)) = 1 := fun i hi => by
        by_cases hin : i < n
        · have := flipBits_bit hg hv hS hin
          rw [z, Nat.zero_testBit] at this
          have := (beq_eq_false_iff_ne _ _).1 this.symm
          have := good_le hg (follow_lt hS.legal (a i hi).1)
          unfold flipped at *; omega
        · rw [hS.fix _ ((a i hi).2.2.2.2 (by omega))]; exact (a i hi).2.2.1
      have bq := b q hq (by omega)
      have kq := keep _ bq.1; have gq := (a _ bq.1).2.2.1
      have m1 := good_mate hg hq (by omega); have m2 := good_mate hg (follow_lt hS.legal hq) (hexes hS.legal hq (by omega))
      rcases bq.2.1 with v | v
      · rw [v] at kq gq; omega
      · rw [v] at kq gq; rw [follow_mate hS.legal hq] at kq; omega
  · show flipBits good vals ix n [] % 2 ^ k = 0
    have : flipBits good vals ix n [] = 0 := by
      apply Nat.eq_of_testBit_eq
      intro s
      rw [Nat.zero_testBit]
      by_cases hs : s < n
      · have := flipBits_bit (u := false) hg hv State.nil hs
        rw [follow_nil, (a s (by omega)).2.2.2.1] at this
        rw [this]; unfold flipped; rw [follow_nil, (a s (by omega)).2.2.1]; rfl
      · exact flipBits_high (u := false) hv State.nil (by omega)
    rw [this, Nat.zero_mod]
end
end Tuttminx
