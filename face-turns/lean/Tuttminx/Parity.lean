import Tuttminx.Join
/-! # Turns make even rearrangements -/
namespace Tuttminx

/-- Number of pairs in the wrong order. -/
def inv (n : Nat) (p : Nat → Nat) : Nat := sum n fun i => sum i fun j => if p i < p j then 1 else 0
/-- Exchange the values `s` and `s + 1`. -/
def sw (s v : Nat) : Nat := if v = s then s + 1 else if v = s + 1 then s else v

theorem inv_congr {n p q} (h : ∀ x, x < n → p x = q x) : inv n p = inv n q :=
  sum_congr fun i hi => sum_congr fun j hj => by rw [h i hi, h j (Nat.lt_trans hj hi)]

theorem sw_lt {s n v} (hs : s + 1 < n) (h : v < n) : sw s v < n := by unfold sw; split <;> (try split) <;> omega
theorem sw_inj {s v w} (h : sw s v = sw s w) : v = w := by unfold sw at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
theorem IsPerm.sw {n p s} (h : IsPerm n p) (hs : s + 1 < n) : IsPerm n fun x => sw s (p x) :=
  ⟨fun x hx => sw_lt hs (h.lt x hx), fun x y hx hy e => h.inj x y hx hy (sw_inj e)⟩

theorem inv_sw {n p s} (h : IsPerm n p) (hs : s + 1 < n) : (inv n (fun x => sw s (p x)) + inv n p) % 2 = 1 := by
  obtain ⟨a, a1, a2⟩ := h.surj (show s < n by omega)
  obtain ⟨b, b1, b2⟩ := h.surj hs
  have ab : a ≠ b := fun e => by subst e; omega
  -- the two places, in order
  obtain ⟨lo, hi, l1, l2, l3⟩ : ∃ lo hi, lo < hi ∧ hi < n ∧ ((p lo = s ∧ p hi = s + 1) ∨ (p lo = s + 1 ∧ p hi = s)) := by
    by_cases c : a < b
    · exact ⟨a, b, c, b1, .inl ⟨a2, b2⟩⟩
    · exact ⟨b, a, by omega, a1, .inr ⟨b2, a2⟩⟩
  have term : ∀ i j, i < n → j < i → ¬ (i = hi ∧ j = lo) → (if sw s (p i) < sw s (p j) then 1 else 0) = (if p i < p j then 1 else 0) := by
    intro i j hi' hj c
    have ne : p i ≠ p j := fun e => by have := h.inj i j hi' (by omega) e; omega
    have q1 : p i = p hi → i = hi := h.inj i hi hi' l2
    have q2 : p i = p lo → i = lo := h.inj i lo hi' (by omega)
    have q3 : p j = p hi → j = hi := h.inj j hi (by omega) l2
    have q4 : p j = p lo → j = lo := h.inj j lo (by omega) (by omega)
    have nn : ¬ (p i = s ∧ p j = s + 1) ∧ ¬ (p i = s + 1 ∧ p j = s) := by
      constructor
      all_goals
        rintro ⟨x, y⟩
        rcases l3 with ⟨u, v⟩ | ⟨u, v⟩
        · first
          | (have := q1 (by omega); have := q4 (by omega); omega)
          | (have := q2 (by omega); have := q3 (by omega); omega)
        · first
          | (have := q1 (by omega); have := q4 (by omega); omega)
          | (have := q2 (by omega); have := q3 (by omega); omega)
    congr 1
    unfold sw
    apply propext
    split <;> split <;> (try split) <;> (try split) <;> omega
  have row := sum_change (f := fun j => if sw s (p hi) < sw s (p j) then 1 else 0) (g := fun j => if p hi < p j then 1 else 0) (x0 := lo) (n := hi) l1
    (fun j hj c => term hi j l2 hj (by omega))
  have all := sum_change (f := fun i => sum i fun j => if sw s (p i) < sw s (p j) then 1 else 0) (g := fun i => sum i fun j => if p i < p j then 1 else 0)
    (x0 := hi) (n := n) l2 (fun i hi' c => sum_congr fun j hj => term i j hi' hj (by omega))
  have one : (if sw s (p hi) < sw s (p lo) then 1 else 0) + (if p hi < p lo then 1 else 0) = 1 := by
    have e1 : sw s s = s + 1 := if_pos rfl
    have e2 : sw s (s + 1) = s := by unfold sw; rw [if_neg (by omega), if_pos rfl]
    rcases l3 with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v, e1, e2]
    · rw [if_pos (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
  dsimp only at row all
  have i1 : inv n (fun x => sw s (p x)) = sum n fun i => sum i fun j => if sw s (p i) < sw s (p j) then 1 else 0 := rfl
  have i2 : inv n p = sum n fun i => sum i fun j => if p i < p j then 1 else 0 := rfl
  rw [i1, i2]
  omega

def sws (L : List Nat) (v : Nat) : Nat := L.foldl (fun v s => sw s v) v
theorem inv_sws {n} : ∀ {L : List Nat} {p}, (∀ s ∈ L, s + 1 < n) → IsPerm n p → (inv n (fun x => sws L (p x)) + inv n p + L.length) % 2 = 0
  | [], p, _, _ => by show (inv n p + inv n p + 0) % 2 = 0; omega
  | s :: L, p, h, hp => by
    have hs := h s (List.mem_cons_self _ _)
    have a := inv_sws (L := L) (fun t ht => h t (List.mem_cons_of_mem _ ht)) (hp.sw hs)
    have b := inv_sw hp hs
    show (inv n (fun x => sws L (sw s (p x))) + inv n p + (L.length + 1)) % 2 = 0
    omega

/-- Exchanges of neighbouring values that add up to `h`. -/
def swapsOf (n : Nat) (h : Nat → Nat) : List Nat :=
  let q := loop (fun v (A : Array Nat) => A.setD (h v) v) n (mkArray n 0)
  (loop (fun _ X => loop (fun s (X : Array Nat × List Nat) =>
    let a := rd X.1 s; let b := rd X.1 (s + 1)
    if a > b then ((X.1.setD s b).setD (s + 1) a, s :: X.2) else X) (n - 1) X) n (q, [])).2

/-- `R` names a point for each of `n` pieces, and `I` finds the place of a point. -/
def evenOK (n t : Nat) (R I : Nat → Nat) : Bool :=
  below 88 fun m =>
    let L := swapsOf n fun v => I (rd TM (180 * m + R v))
    L.all (fun s => decide (s + 1 < n)) && L.length % 2 == 0 && below 180 fun q => q / 60 != t || I (rd TM (180 * m + q)) == sws L (I q)
theorem inv_self (n) : inv n (fun x => x) = 0 := by
  have a : ∀ k t, t ≤ k → sum t (fun j => if k < j then 1 else 0) = 0 := by
    intro k t
    induction t with
    | zero => intro _; rfl
    | succ t ih => intro h; show _ + (if k < t then 1 else 0) = 0; rw [ih (by omega), if_neg (by omega)]
  show sum n (fun i => sum i fun j => if i < j then 1 else 0) = 0
  induction n with
  | zero => rfl
  | succ n ih => show _ + sum n _ = 0; rw [ih, a n n (Nat.le_refl _)]
theorem even_word {n t R I} (ok : evenOK n t R I = true) (hR : ∀ x, x < n → R x < 180 ∧ R x / 60 = t ∧ I (R x) = x)
    (P : ∀ g, Legal g → IsPerm n fun x => I (follow g (R x))) {g} (hg : Legal g) : inv n (fun x => I (follow g (R x))) % 2 = 0 := by
  have key : ∀ (u g : List Nat), Legal g → Legal u → (inv n (fun x => I (follow (g ++ u) (R x))) + inv n (fun x => I (follow g (R x)))) % 2 = 0 := by
    intro u
    induction u with
    | nil => intro g _ _; rw [List.append_nil]; omega
    | cons m u ih =>
      intro g hg hu
      have a := ih (g ++ [m]) (hg.append fun x hx => by rw [List.mem_singleton.1 hx]; exact hu.head) hu.tail
      rw [show g ++ [m] ++ u = g ++ m :: u by simp] at a
      have t := below_iff.1 ok m hu.head
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, below_iff, Bool.or_eq_true, bne_iff_ne] at t
      have b := inv_sws t.1.1 (P g hg)
      have c : inv n (fun x => I (follow (g ++ [m]) (R x))) = inv n (fun x => sws (swapsOf n fun v => I (rd TM (180 * m + R v))) (I (follow g (R x)))) :=
        inv_congr fun x hx => by
          rw [follow_append, follow_cons, follow_nil]
          have r := hR x hx
          exact (t.2 _ (follow_lt hg r.1)).resolve_left (fun q => q ((follow_type hg r.1).trans r.2.1))
      omega
  have := key g [] Legal.nil hg
  have z : inv n (fun x => I (follow [] (R x))) = 0 := by
    rw [inv_congr (q := fun x => x) (fun x hx => by rw [follow_nil]; exact (hR x hx).2.2), inv_self]
  rw [z, List.nil_append] at this
  omega

def swap (a b x : Nat) : Nat := if x = a then b else if x = b then a else x
def swapOdd (n : Nat) : Bool := below n fun a => below a fun b => inv n (swap a b) % 2 == 1
theorem odd60 : swapOdd 60 = true := by native_decide
theorem odd30 : swapOdd 30 = true := by native_decide
/-- An even rearrangement that moves at most two pieces moves none. -/
theorem none_moves {n p a b} (P : IsPerm n p) (e : inv n p % 2 = 0) (o : swapOdd n = true) (ab : b < a) (ha : a < n)
    (h : ∀ x, x < n → x ≠ a → x ≠ b → p x = x) : ∀ x, x < n → p x = x := by
  have hb : b < n := by omega
  have two : ∀ x, x < n → (x = a ∨ x = b) → p x = a ∨ p x = b := fun x hx c => by
    apply Classical.byContradiction
    intro no
    have := P.inj _ x (P.lt x hx) hx (h (p x) (P.lt x hx) (fun q => no (.inl q)) (fun q => no (.inr q)))
    omega
  rcases two a ha (.inl rfl) with q | q
  · have r : p b = b := (two b hb (.inr rfl)).resolve_left fun r => by have := P.inj a b ha hb (q.trans r.symm); omega
    intro x hx
    by_cases x1 : x = a
    · rw [x1]; exact q
    · by_cases x2 : x = b
      · rw [x2]; exact r
      · exact h x hx x1 x2
  · have r : p b = a := (two b hb (.inr rfl)).resolve_right fun r => by have := P.inj a b ha hb (q.trans r.symm); omega
    have s := (beq_iff_eq _ _).1 (below_iff.1 (below_iff.1 o a ha) b ab)
    rw [inv_congr (q := swap a b) (fun x hx => by
      unfold swap
      split
      · next c => rw [c]; exact q
      · split
        · next c => rw [c]; exact r
        · next c d => exact h x hx c d)] at e
    omega

/-- With these points home, evenness brings the rest home. `a`, `b` are the two pieces of each type that may be missing. -/
def endOK (good : Array Nat) (vals ix : Array Nat) (F : List Nat) (a0 b0 a1 b1 a2 b2 : Nat) : Bool :=
  decide (b0 < a0 ∧ a0 < 60 ∧ b1 < a1 ∧ a1 < 60 ∧ b2 < a2 ∧ a2 < 30) && goodOK good && edgesOK good [] vals ix 30 &&
  evenOK 60 0 (fun x => x) (fun q => q) && evenOK 60 1 (60 + ·) (· - 60) && evenOK 30 2 (rd vals) (rd ix) &&
  below 60 (fun x => x == a0 || x == b0 || F.contains x) && below 60 (fun x => x == a1 || x == b1 || F.contains (60 + x)) && below 30 (fun x => x == a2 || x == b2 || F.contains (rd vals x))
theorem end_home {good vals ix F a0 b0 a1 b1 a2 b2} (ok : endOK good vals ix F a0 b0 a1 b1 a2 b2 = true) {g} (h : State good F true g) : ∀ q, q < 180 → follow g q = q := by
  unfold endOK at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨l, hg⟩, hv⟩, e0⟩, e1⟩, e2⟩, f0⟩, f1⟩, f2⟩ := ok
  simp only [below_iff, Bool.or_eq_true, beq_iff_eq, contains_iff] at f0 f1 f2
  obtain ⟨_, v1, v2, _⟩ := edges_spec hv
  intro q hq
  by_cases c0 : q < 60
  · have P : ∀ g, Legal g → IsPerm 60 fun x => follow g x := fun g hl => ⟨fun x hx => by have := follow_type hl (q := x) (by omega); omega, fun x y hx hy e => follow_inj hl (by omega) (by omega) e⟩
    have E := even_word (R := fun x => x) (I := fun q => q) e0 (fun x hx => ⟨show x < 180 by omega, show x / 60 = 0 by omega, rfl⟩) P h.legal
    exact none_moves (P g h.legal) E odd60 l.1 l.2.1 (fun x hx n1 n2 => h.fix _ ((f0 x hx).resolve_left (by omega))) q c0
  by_cases c1 : q < 120
  · have P : ∀ g, Legal g → IsPerm 60 fun x => follow g (60 + x) - 60 := fun g hl => ⟨fun x hx => by have := follow_type hl (q := 60 + x) (by omega); omega,
      fun x y hx hy e => by
        have a := follow_type hl (q := 60 + x) (by omega); have b := follow_type hl (q := 60 + y) (by omega)
        have := follow_inj hl (p := 60 + x) (q := 60 + y) (by omega) (by omega) (by omega)
        omega⟩
    have E := even_word (R := (60 + ·)) (I := (· - 60)) e1 (fun x hx => ⟨show 60 + x < 180 by omega, show (60 + x) / 60 = 1 by omega, show 60 + x - 60 = x by omega⟩) P h.legal
    have := none_moves (P g h.legal) E odd60 l.2.2.1 l.2.2.2.1 (fun x hx n1 n2 => by
      rw [h.fix _ ((f1 x hx).resolve_left (by omega))]; omega) (q - 60) (by omega)
    rw [show 60 + (q - 60) = q by omega] at this
    have := follow_type h.legal hq
    omega
  · have P : ∀ g, Legal g → IsPerm 30 fun x => rd ix (follow g (rd vals x)) := fun g hl => edge_perm hv hl
    have E := even_word (R := rd vals) (I := rd ix) e2 (fun x hx => ⟨(v1 x hx).1, by have := v1 x hx; omega, (v1 x hx).2.2.2.1⟩) P h.legal
    have H := none_moves (P g h.legal) E odd30 l.2.2.2.2.1 l.2.2.2.2.2 (fun x hx n1 n2 => by
      rw [h.fix _ ((f2 x hx).resolve_left (by omega))]; exact (v1 x hx).2.2.2.1)
    have b := v2 q hq (by omega)
    have t := H _ b.1
    have fq := follow_lt h.legal hq; have fh := hexes h.legal hq (by omega)
    have w := v2 _ fq fh
    -- the edge is at its place
    have s : rd ix (follow g q) = rd ix q := by
      rcases b.2.1 with k | k
      · rw [k] at t; exact t
      · rw [k, follow_mate h.legal hq, w.2.2] at t; exact t
    have g0 := h.flip rfl q hq
    have g1 := good_mate hg hq (by omega); have g2 := good_mate hg fq fh
    have m1 := mate_spec hq; have m2 := mate_spec fq
    rw [s] at w
    rcases b.2.1 with k | k <;> rcases w.2.1 with j | j
    · exact j.symm.trans k
    · rw [k] at j; rw [← j] at g2; omega
    · rw [k] at j; rw [← j] at g0; omega
    · rw [k] at j; rw [← m2.2.1, ← j, m1.2.1]
end Tuttminx
