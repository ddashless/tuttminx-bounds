import Tuttminx.Flip
/-! # The levels of a stage are right -/
namespace Tuttminx

/-- Everything we need to know about a stage: `x`, `y`, `z` are the three numbers of a position. -/
structure Model (good : Array Nat) (F : List Nat) (u : Bool) (S : Stage) where
  x : List Nat → Nat
  y : List Nat → Nat
  z : List Nat → Nat
  pH : List Nat
  pL : List Nat
  pB : List Nat
  QH : List Nat → Prop
  QL : List Nat → Prop
  QB : List Nat → Prop
  H : Law (State good F u) S.H pH x QH
  L : Law (State good F u) S.L pL y QL
  B : Law (State good F u) S.B pB z QB
  h0 : x [] = S.H.home
  l0 : y [] = S.L.home
  b0 : z [] = S.B.home
  dH : ∀ g, State good F u g → distinct (pH.map fun t => rd CN (follow g t)) = true
  dL : ∀ g, State good F u g → distinct (pL.map fun t => rd CN (follow g t)) = true
  dHL : ∀ g, State good F u g → ∀ s ∈ pH, ∀ t ∈ pL, rd CN (follow g s) ≠ rd CN (follow g t)
  dHB : ∀ g, State good F u g → ∀ s ∈ pH, ∀ t ∈ pB, rd CN (follow g s) ≠ rd CN (follow g t)
  dLB : ∀ g, State good F u g → ∀ s ∈ pL, ∀ t ∈ pB, rd CN (follow g s) ≠ rd CN (follow g t)

/-- Words that keep the finished points home. -/
structure Keeps (good : Array Nat) (F : List Nat) (u : Bool) (w : List Nat) : Prop where
  legal : Legal w
  fix : ∀ q, q ∈ F → follow w q = q
  flip : u = true → ∀ q, q < 180 → rd good (follow w q) = rd good q
def keepsOK (good : Array Nat) (F : List Nat) (u : Bool) (w : List Nat) : Bool :=
  w.all (fun m => decide (m < 88)) && F.all (fun q => follow w q == q) && (!u || below 180 fun q => rd good (follow w q) == rd good q)
def gensOK (good : Array Nat) (F : List Nat) (u : Bool) (g : Array (List Nat)) : Bool := below g.size fun j => keepsOK good F u (g.getD j [])

section
variable {good : Array Nat} {F : List Nat} {u : Bool}
theorem Keeps.nil : Keeps good F u [] := ⟨Legal.nil, fun q _ => follow_nil q, fun _ q _ => by rw [follow_nil]⟩
theorem Keeps.append {v w} (hv : Keeps good F u v) (hw : Keeps good F u w) : Keeps good F u (v ++ w) :=
  ⟨hv.legal.append hw.legal, fun q h => by rw [follow_append, hv.fix q h, hw.fix q h], fun a q h => by
    rw [follow_append, hw.flip a _ (follow_lt hv.legal h), hv.flip a q h]⟩
theorem State.append {g w} (hg : State good F u g) (hw : Keeps good F u w) : State good F u (g ++ w) :=
  ⟨hg.legal.append hw.legal, fun q h => by rw [follow_append, hg.fix q h, hw.fix q h], fun a q h => by
    rw [follow_append, hw.flip a _ (follow_lt hg.legal h), hg.flip a q h]⟩
theorem keeps_of {w} (h : keepsOK good F u w = true) : Keeps good F u w := by
  unfold keepsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', below_iff] at h
  exact ⟨h.1.1, h.1.2, fun a => h.2.resolve_left (by rw [a]; decide)⟩
theorem gens_keep {g} (h : gensOK good F u g = true) (j) : Keeps good F u (g.getD j []) := by
  by_cases c : j < g.size
  · exact keeps_of (below_iff.1 h j c)
  · rw [getD_ge (by omega)]; exact Keeps.nil

theorem rd_empty (i) : rd #[] i = 0 := rd_ge (Nat.zero_le _)
theorem getD_nil {α : Type} (i : Nat) (d : α) : (#[] : Array α).getD i d = d := getD_ge (show 0 ≤ i from Nat.zero_le _)
theorem seg_empty (h) : seg #[] h = #[] := getD_nil h _
theorem seg_tasks {n} {f : Nat → Array Nat} {h} (l : h < n) : seg (tasks n f) h = f h := getD_tasks l
theorem getD_five {α : Type} (a b c d e : α) (i x) : (#[a, b, c, d, e] : Array α).getD (i + 5) x = x := getD_ge (show 5 ≤ i + 5 by omega)

variable {S : Stage} (M : Model good F u S)
def Model.Home (g : List Nat) : Prop := M.x g = S.H.home ∧ M.y g = S.L.home ∧ M.z g = S.B.home
def Model.Bit (B : Level) (g : List Nat) : Prop := (rd (seg B (M.x g)) (M.y g)).testBit (M.z g) = true
/-- `t` turns are enough to bring the pieces of the stage home. -/
def Model.Within (t : Nat) (g : List Nat) : Prop := ∃ v, Keeps good F u v ∧ v.length ≤ t ∧ M.Home (g ++ v)
def Model.LevelOK (t : Nat) (B : Level) : Prop := ∀ g, State good F u g → M.Bit B g → M.Within t g
theorem Model.Within.mono {M : Model good F u S} {t t' g} (h : M.Within t g) (l : t ≤ t') : M.Within t' g :=
  let ⟨v, a, b, c⟩ := h; ⟨v, a, Nat.le_trans b l, c⟩
theorem Model.not_empty {g} : ¬ M.Bit #[] g := by unfold Bit; rw [seg_empty, rd_empty, Nat.zero_testBit]; decide

theorem clash_iff {a b : List Nat} : clash a b = true ↔ ∃ p, p ∈ a ∧ p ∈ b := by
  unfold clash; rw [List.any_eq_true]
  exact ⟨fun ⟨p, h, k⟩ => ⟨p, h, contains_iff.1 k⟩, fun ⟨p, h, k⟩ => ⟨p, h, contains_iff.2 k⟩⟩
theorem taken_bit {c B : Crd} {v b} (hv : v < c.N) (h : (rd (taken c B) v).testBit b = true) : clash (c.places v) (B.places b) = true := by
  unfold taken at h
  rw [rd_ofFn hv] at h
  dsimp only at h
  have := loop_ind (f := fun b w => if clash (c.places v) (B.places b) then w ||| pow2 b else w) (fun _ (w : Nat) => ∀ b, w.testBit b = true → clash (c.places v) (B.places b) = true) (n := B.N) (a := 0)
    (fun b h => by rw [Nat.zero_testBit] at h; exact absurd h (by decide))
    (fun j w _ ih b h => by
      dsimp only at h
      split at h
      · next c =>
        rw [Nat.testBit_or, Bool.or_eq_true, pow2_shl, testBit_one_shift, decide_eq_true_eq] at h
        rcases h with h | h
        · exact ih b h
        · exact h ▸ c
      · exact ih b h)
  exact this b h

theorem Model.valid {g} (h : State good F u g) : M.Bit (valid S) g := by
  unfold Bit Tuttminx.valid seg
  dsimp only
  rw [getD_tasks (M.H.lt g h), rd_ofFn (M.L.lt g h)]
  dsimp only
  rw [getD_ofFn (M.L.lt g h)]
  dsimp only
  have no : clash (S.H.places (M.x g)) (S.L.places (M.y g)) = false := (Bool.not_eq_true _).mp fun c => by
    obtain ⟨p, a, b⟩ := clash_iff.1 c
    obtain ⟨s, s1, s2⟩ := M.H.places g h p a; obtain ⟨t, t1, t2⟩ := M.L.places g h p b
    exact M.dHL g h s s1 t t1 (s2.symm.trans t2)
  have n1 : (rd (taken S.H S.B) (M.x g)).testBit (M.z g) = false := (Bool.not_eq_true _).mp fun c => by
    obtain ⟨p, a, b⟩ := clash_iff.1 (taken_bit (M.H.lt g h) c)
    obtain ⟨s, s1, s2⟩ := M.H.places g h p a; obtain ⟨t, t1, t2⟩ := M.B.places g h p b
    exact M.dHB g h s s1 t t1 (s2.symm.trans t2)
  have n2 : (rd (taken S.L S.B) (M.y g)).testBit (M.z g) = false := (Bool.not_eq_true _).mp fun c => by
    obtain ⟨p, a, b⟩ := clash_iff.1 (taken_bit (M.L.lt g h) c)
    obtain ⟨s, s1, s2⟩ := M.L.places g h p a; obtain ⟨t, t1, t2⟩ := M.B.places g h p b
    exact M.dLB g h s s1 t t1 (s2.symm.trans t2)
  have e1 : distinct (S.H.places (M.x g)) = true := by rw [M.H.list g h]; exact M.dH g h
  have e2 : distinct (S.L.places (M.y g)) = true := by rw [M.L.list g h]; exact M.dL g h
  rw [getD_ofFn (M.L.lt g h)]
  dsimp only
  rw [e1, e2, no, if_neg (by decide), Nat.testBit_xor, Nat.testBit_or, n1, n2, Nat.testBit_two_pow_sub_one, decide_eq_true (M.B.lt g h)]; rfl

theorem Model.start : M.LevelOK 0 (start S) := by
  intro g h b
  refine ⟨[], Keeps.nil, Nat.le_refl _, ?_⟩
  rw [List.append_nil]
  unfold Bit Tuttminx.start seg at b
  rw [getD_ofFn (M.H.lt g h)] at b
  dsimp only at b
  split at b
  · next hx =>
    rw [rd_ofFn (M.L.lt g h)] at b
    dsimp only at b
    split at b
    · next hy => 
      rw [pow2_shl, testBit_one_shift, decide_eq_true_eq] at b
      exact ⟨hx, hy, b.symm⟩
    · rw [Nat.zero_testBit] at b; exact absurd b (by decide)
  · rw [rd_empty, Nat.zero_testBit] at b; exact absurd b (by decide)

/-! ## One more turn -/
def RowOK (P : Nat → Nat → Prop) (out : Array Nat) : Prop := ∀ a b, (rd out a).testBit b = true → P a b
theorem rowMove_ok {P : Nat → Nat → Prop} {B l td : Array Nat} {f : Nat → Nat} {n} (h : ∀ a b, (rd B (rd l a)).testBit (f b) = true → b < n → P a b) :
    ∀ r i out, RowOK P out → RowOK P (rowMove B l (pullTab f n) td r i out)
  | 0, _, _, k => by unfold rowMove; exact k
  | r + 1, i, out, k => by
    unfold rowMove
    dsimp only
    split
    · exact rowMove_ok h r _ _ k
    · apply rowMove_ok h r
      intro a b c
      rw [rd_setD] at c
      split at c
      · next q =>
        rw [q.1] at c
        rcases pull_sound' c with d | d
        · exact k a b d
        · exact h a b d.2 d.1
      · exact k a b c

theorem Model.move {g : Array (List Nat)} (hG : gensOK good F u g = true) {j} (hj : j < g.size) : ∃ m : Move, (moves S g).getD j default = m ∧ m.c = (g.getD j []).length ∧
    m.p = pullTab (rd m.b) S.B.N ∧ ∀ q, State good F u q → rd m.h (M.x q) = M.x (q ++ g.getD j []) ∧ rd m.l (M.y q) = M.y (q ++ g.getD j []) ∧ rd m.b (M.z q) = M.z (q ++ g.getD j []) := by
  refine ⟨_, rfl, ?_⟩
  unfold moves
  rw [getD_tasks hj]
  dsimp only
  have K := gens_keep hG j
  refine ⟨rfl, rfl, fun q hq => ?_⟩
  have hq' := hq.append K
  have e : ∀ p, p < 180 → rd (tabOf (follow (g.getD j []))) (follow q p) = follow (q ++ g.getD j []) p := fun p hp => by
    rw [tabOf_spec (follow_lt hq.legal hp), follow_append]
  exact ⟨by rw [rd_ofFn (M.H.lt q hq)]; exact M.H.act _ q _ hq hq' e, by rw [rd_ofFn (M.L.lt q hq)]; exact M.L.act _ q _ hq hq' e,
    by rw [rd_ofFn (M.B.lt q hq)]; exact M.B.act _ q _ hq hq' e⟩

/-- `Bs[c]` holds positions that need at most `t + 1 - c` turns. -/
def Model.Window (t : Nat) (Bs : Array Level) : Prop := ∀ c g, State good F u g → M.Bit (Bs.getD c #[]) g → ∃ s, s + c ≤ t + 1 ∧ M.Within s g

theorem Model.rowMoves {g : Array (List Nat)} (hG : gensOK good F u g = true) {t Bs} (W : M.Window t Bs) {h td} :
    ∀ r j out, RowOK (fun a b => ∀ q, State good F u q → M.x q = h → M.y q = a → M.z q = b → M.Within (t + 1) q) out →
      RowOK (fun a b => ∀ q, State good F u q → M.x q = h → M.y q = a → M.z q = b → M.Within (t + 1) q) (rowMoves Bs (moves S g) h td r j out)
  | 0, _, _, k => by unfold Tuttminx.rowMoves; exact k
  | r + 1, j, out, k => by
    unfold Tuttminx.rowMoves
    split
    · exact k
    · next c =>
      have hj : j < g.size := by
        have : (moves S g).size = g.size := size_tasks
        omega
      obtain ⟨m, m1, m2, m3, m4⟩ := M.move hG hj
      dsimp only
      rw [m1]
      apply Model.rowMoves hG W
      split
      · exact k
      · rw [m3]
        apply rowMove_ok _ _ _ _ k
        intro a b hb _ q hq hx hy hz
        obtain ⟨e1, e2, e3⟩ := m4 q hq
        rw [← hx, ← hy, ← hz, e1, e2, e3] at hb
        obtain ⟨s, s1, v, v1, v2, v3⟩ := W _ _ (hq.append (gens_keep hG j)) hb
        refine ⟨g.getD j [] ++ v, (gens_keep hG j).append v1, by rw [List.length_append]; omega, ?_⟩
        rw [← List.append_assoc]; exact v3
theorem Model.rowBlocks {g : Array (List Nat)} (hG : gensOK good F u g = true) {t Bs} (W : M.Window t Bs) {h V NL} :
    ∀ r j out, RowOK (fun a b => ∀ q, State good F u q → M.x q = h → M.y q = a → M.z q = b → M.Within (t + 1) q) out →
      RowOK (fun a b => ∀ q, State good F u q → M.x q = h → M.y q = a → M.z q = b → M.Within (t + 1) q) (rowBlocks Bs (moves S g) V h NL r j out)
  | 0, _, _, k => by unfold Tuttminx.rowBlocks; exact k
  | r + 1, j, out, k => by
    unfold Tuttminx.rowBlocks
    dsimp only
    split
    · exact k
    · exact Model.rowBlocks hG W r _ _ (M.rowMoves hG W _ _ _ k)
theorem rd_zeros (n i) : rd (mkArray n 0) i = 0 := by
  by_cases h : i < n
  · unfold rd; simp only [Array.getD]; rw [dif_pos (by rw [Array.size_mkArray]; exact h)]; exact Array.getElem_mkArray _ _ _
  · exact rd_ge (by rw [Array.size_mkArray]; omega)
theorem Model.spread {g : Array (List Nat)} (hG : gensOK good F u g = true) {t Bs V} (W : M.Window t Bs) : M.LevelOK (t + 1) (spread S V (moves S g) Bs) := by
  intro q hq b
  unfold Bit Tuttminx.spread at b
  dsimp only at b
  rw [seg_tasks (M.H.lt q hq)] at b
  have old : RowOK (fun a b => ∀ p, State good F u p → M.x p = M.x q → M.y p = a → M.z p = b → M.Within (t + 1) p) (seg (Bs.getD 1 #[]) (M.x q)) := by
    intro a b h p hp hx hy hz
    rw [← hx, ← hy, ← hz] at h
    obtain ⟨s, s1, s2⟩ := W 1 p hp h
    exact s2.mono (by omega)
  have key : ∀ o0, RowOK (fun a b => ∀ p, State good F u p → M.x p = M.x q → M.y p = a → M.z p = b → M.Within (t + 1) p) o0 → ∀ r,
      RowOK (fun a b => ∀ p, State good F u p → M.x p = M.x q → M.y p = a → M.z p = b → M.Within (t + 1) p) (Tuttminx.rowBlocks Bs (moves S g) (seg V (M.x q)) (M.x q) S.L.N r 0 o0) :=
    fun o0 h r => M.rowBlocks hG W r 0 o0 h
  have first : RowOK (fun a b => ∀ p, State good F u p → M.x p = M.x q → M.y p = a → M.z p = b → M.Within (t + 1) p)
      (if (seg (Bs.getD 1 #[]) (M.x q)).size = 0 then mkArray S.L.N 0 else seg (Bs.getD 1 #[]) (M.x q)) := by
    split
    · intro a b h; rw [rd_zeros, Nat.zero_testBit] at h; exact absurd h (by decide)
    · exact old
  have K := key _ first ((((moves S g)).size + 63) / 64)
  generalize Tuttminx.rowBlocks Bs (moves S g) (seg V (M.x q)) (M.x q) S.L.N ((((moves S g)).size + 63) / 64) 0
    (if (seg (Bs.getD 1 #[]) (M.x q)).size = 0 then mkArray S.L.N 0 else seg (Bs.getD 1 #[]) (M.x q)) = out at b K
  split at b
  · exact K _ _ b q hq rfl rfl rfl
  · rw [rd_empty, Nat.zero_testBit] at b; exact absurd b (by decide)

theorem Model.levels {g : Array (List Nat)} (hG : gensOK good F u g = true) {V lo} : ∀ (n t : Nat) (Bs L : Array Level), M.Window t Bs → L.size = t → (∀ i, M.LevelOK i (L.getD i #[])) →
    ∀ i, M.LevelOK i ((levels S V (moves S g) lo n t Bs L).getD i #[])
  | 0, t, Bs, L, W, hs, h, i => by
    unfold Tuttminx.levels
    rw [getD_push]
    split
    · next c => 
      intro q hq b
      obtain ⟨s, s1, s2⟩ := W 1 q hq b
      exact s2.mono (by omega)
    · exact h i
  | n + 1, t, Bs, L, W, hs, h, i => by
    unfold Tuttminx.levels
    dsimp only
    have N := M.spread hG (V := V) W
    refine Model.levels hG n (t + 1) _ _ ?_ (by rw [Array.size_push, hs]) ?_ i
    · intro c q hq b
      match c with
      | 0 => exact absurd b M.not_empty
      | 1 => exact ⟨t + 1, by omega, N q hq b⟩
      | 2 => obtain ⟨s, s1, s2⟩ := W 1 q hq b; exact ⟨s, by omega, s2⟩
      | 3 => obtain ⟨s, s1, s2⟩ := W 2 q hq b; exact ⟨s, by omega, s2⟩
      | 4 => obtain ⟨s, s1, s2⟩ := W 3 q hq b; exact ⟨s, by omega, s2⟩
      | c + 5 => exact absurd b (by rw [getD_five]; exact M.not_empty)
    · intro j
      rw [getD_push]
      split
      · next c =>
        split
        · exact fun q _ b => absurd b M.not_empty
        · intro q hq b
          obtain ⟨s, s1, s2⟩ := W 1 q hq b
          exact s2.mono (by omega)
      · exact h j
theorem Model.allLevels {g : Array (List Nat)} (hG : gensOK good F u g = true) {V lo n} (i) : M.LevelOK i ((allLevels S V (moves S g) lo n).getD i #[]) := by
  apply M.levels hG n 0
  · intro c q hq b
    match c with
    | 0 => exact absurd b M.not_empty
    | 1 => exact ⟨0, by omega, M.start q hq b⟩
    | 2 => exact absurd b M.not_empty
    | 3 => exact absurd b M.not_empty
    | 4 => exact absurd b M.not_empty
    | c + 5 => exact absurd b (by rw [getD_five]; exact M.not_empty)
  · rfl
  · intro j; rw [getD_nil]; exact fun q _ b => absurd b M.not_empty
end
end Tuttminx
