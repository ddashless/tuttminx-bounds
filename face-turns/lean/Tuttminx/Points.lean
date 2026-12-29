import Tuttminx.Bits
/-! # Points under turns -/
namespace Tuttminx

theorem below_iff {n p} : below n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => exact ⟨fun _ i h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ n ih =>
    rw [below, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h n (Nat.lt_succ_self _), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem upto_ind {α : Type} {f : Nat → α → α} (P : Nat → α → Prop) : ∀ {r i a}, P i a → (∀ j a, i ≤ j → j < i + r → P j a → P (j + 1) (f j a)) → P (i + r) (upto f r i a)
  | 0, _, _, h, _ => h
  | r + 1, i, a, h, s => by
    rw [show i + (r + 1) = i + 1 + r by omega]
    exact upto_ind P (s i a (Nat.le_refl _) (by omega) h) fun j a h1 h2 => s j a (by omega) (by omega)
theorem loop_ind {α : Type} {f : Nat → α → α} (P : Nat → α → Prop) : ∀ {n a}, P 0 a → (∀ j a, j < n → P j a → P (j + 1) (f j a)) → P n (loop f n a)
  | 0, _, h, _ => h
  | n + 1, a, h, s => s n _ (Nat.lt_succ_self _) (loop_ind P h fun j a hj => s j a (Nat.lt_succ_of_lt hj))

/-! ## Arrays -/
theorem rd_ofFn {n : Nat} {f : Fin n → Nat} {i} (h : i < n) : rd (Array.ofFn f) i = f ⟨i, h⟩ := by
  unfold rd; simp only [Array.getD]
  rw [dif_pos (by rw [Array.size_ofFn]; exact h)]
  exact Array.getElem_ofFn f i (by rw [Array.size_ofFn]; exact h)
theorem getD_ofFn {α : Type} {n : Nat} {f : Fin n → α} {i d} (h : i < n) : (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp only [Array.getD]
  rw [dif_pos (by rw [Array.size_ofFn]; exact h)]
  exact Array.getElem_ofFn f i (by rw [Array.size_ofFn]; exact h)
theorem getD_ge {α : Type} {A : Array α} {i d} (h : A.size ≤ i) : A.getD i d = d := by
  simp only [Array.getD]; rw [dif_neg (Nat.not_lt.2 h)]
theorem size_tasks {α : Type} [Inhabited α] {n} {f : Nat → α} : (tasks n f).size = n := by
  unfold tasks; rw [Array.size_map, Array.size_ofFn]
theorem getD_tasks {α : Type} [Inhabited α] {n} {f : Nat → α} {i d} (h : i < n) : (tasks n f).getD i d = f i := by
  have s : i < (tasks n f).size := by rw [size_tasks]; exact h
  simp only [Array.getD]
  rw [dif_pos s]
  show (tasks n f)[i] = f i
  unfold tasks
  rw [Array.getElem_map, Array.getElem_ofFn]; rfl
theorem rd_setD (A : Array Nat) (i x j : Nat) : rd (A.setD i x) j = if i = j ∧ j < A.size then x else rd A j := by
  unfold Array.setD
  split
  · next h =>
    unfold rd
    simp only [Array.getD, Array.size_set]
    by_cases hj : j < A.size
    · rw [dif_pos hj, dif_pos hj]
      show (A.set ⟨i, h⟩ x)[j]'_ = _
      rw [Array.get_set A ⟨i, h⟩ j hj x]
      by_cases e : i = j
      · rw [if_pos e, if_pos ⟨e, hj⟩]
      · rw [if_neg e, if_neg fun c => e c.1]; rfl
    · rw [dif_neg hj, dif_neg hj, if_neg fun c => hj c.2]
  · next h => rw [if_neg]; rintro ⟨rfl, c⟩; exact h c
theorem getD_push {α : Type} (A : Array α) (x : α) (i d) : (A.push x).getD i d = if i = A.size then x else A.getD i d := by
  simp only [Array.getD, Array.size_push]
  by_cases h : i < A.size
  · rw [dif_pos (Nat.lt_succ_of_lt h), dif_pos h, if_neg (Nat.ne_of_lt h)]
    exact Array.get_push_lt A x i h
  · by_cases e : i = A.size
    · subst e
      rw [dif_pos (Nat.lt_succ_self _), if_pos rfl]
      exact Array.get_push_eq A x
    · rw [dif_neg (by omega), dif_neg h, if_neg e]

/-! ## Turns -/
theorem turns_ok : (below 88 fun m => below 180 fun q =>
    let r := rd TM (180 * m + q)
    decide (r < 180) && r / 60 == q / 60 && rd TM (180 * m + rd MT q) == rd MT r && below 180 fun p => decide (rd TM (180 * m + p) ≠ r) || p == q) = true := by native_decide
theorem mate_ok : (below 180 fun q => decide (rd MT q < 180) && rd MT (rd MT q) == q && rd MT q / 60 == q / 60 && (decide (120 ≤ q) || rd MT q == q) && (decide (q < 120) || rd MT q != q) &&
    below 180 fun p => decide (rd CN p ≠ rd CN q) || p == q || p == rd MT q) = true := by native_decide
theorem place_mate : (below 180 fun q => rd CN (rd MT q) == rd CN q) = true := by native_decide

theorem turn_spec {m q} (hm : m < 88) (hq : q < 180) : rd TM (180 * m + q) < 180 ∧ rd TM (180 * m + q) / 60 = q / 60 ∧
    rd TM (180 * m + rd MT q) = rd MT (rd TM (180 * m + q)) ∧ ∀ p, p < 180 → rd TM (180 * m + p) = rd TM (180 * m + q) → p = q := by
  have := below_iff.1 (below_iff.1 turns_ok m hm) q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, below_iff] at this
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := this
  exact ⟨a, b, c, fun p hp e => (d p hp).resolve_left fun n => n e⟩
theorem mate_spec {q} (hq : q < 180) : rd MT q < 180 ∧ rd MT (rd MT q) = q ∧ rd MT q / 60 = q / 60 ∧ (q < 120 → rd MT q = q) ∧ (120 ≤ q → rd MT q ≠ q) ∧
    ∀ p, p < 180 → rd CN p = rd CN q → p = q ∨ p = rd MT q := by
  have := below_iff.1 mate_ok q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, below_iff] at this
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := this
  exact ⟨a, b, c, fun h => d.resolve_left (by omega), fun h => e.resolve_left (by omega), fun p hp h => by
    rcases f p hp with (g | g) | g
    · exact absurd h g
    · exact .inl g
    · exact .inr g⟩
theorem place_of_mate {q} (hq : q < 180) : rd CN (rd MT q) = rd CN q := (beq_iff_eq _ _).1 (below_iff.1 place_mate q hq)

/-- Lists of turn numbers. -/
def Legal (w : List Nat) : Prop := ∀ m, m ∈ w → m < 88
theorem Legal.nil : Legal [] := fun _ h => absurd h (List.not_mem_nil _)
theorem Legal.append {u v} (hu : Legal u) (hv : Legal v) : Legal (u ++ v) := fun m h => (List.mem_append.1 h).elim (hu m) (hv m)
theorem Legal.head {m w} (h : Legal (m :: w)) : m < 88 := h m (List.mem_cons_self _ _)
theorem Legal.tail {m w} (h : Legal (m :: w)) : Legal w := fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem followIn_cons (T : Array Nat) (m w q) : followIn T (m :: w) q = followIn T w (rd T (180 * m + q)) := rfl
theorem follow_cons (m w q) : follow (m :: w) q = follow w (rd TM (180 * m + q)) := followIn_cons TM m w q
theorem follow_nil (q) : follow [] q = q := by unfold follow followIn; rfl
theorem follow_append (u v q) : follow (u ++ v) q = follow v (follow u q) := by
  induction u generalizing q with
  | nil => rw [follow_nil]; rfl
  | cons m u ih => rw [List.cons_append, follow_cons, follow_cons]; exact ih _
theorem follow_lt {w q} (hw : Legal w) (h : q < 180) : follow w q < 180 := by
  induction w generalizing q with
  | nil => rw [follow_nil]; exact h
  | cons m w ih => rw [follow_cons]; exact ih hw.tail (turn_spec hw.head h).1
theorem follow_type {w q} (hw : Legal w) (h : q < 180) : follow w q / 60 = q / 60 := by
  induction w generalizing q with
  | nil => rw [follow_nil]
  | cons m w ih => rw [follow_cons]; have t := turn_spec hw.head h; exact (ih hw.tail t.1).trans t.2.1
theorem follow_mate {w q} (hw : Legal w) (h : q < 180) : follow w (rd MT q) = rd MT (follow w q) := by
  induction w generalizing q with
  | nil => rw [follow_nil, follow_nil]
  | cons m w ih =>
    have t := turn_spec hw.head h
    rw [follow_cons, follow_cons, t.2.2.1]; exact ih hw.tail t.1
theorem follow_inj {w p q} (hw : Legal w) (a : p < 180) (b : q < 180) (h : follow w p = follow w q) : p = q := by
  induction w generalizing p q with
  | nil => rw [follow_nil, follow_nil] at h; exact h
  | cons m w ih => rw [follow_cons, follow_cons] at h; exact (turn_spec hw.head b).2.2.2 p a (ih hw.tail (turn_spec hw.head a).1 (turn_spec hw.head b).1 h)

theorem tabOf_spec {f q} (h : q < 180) : rd (tabOf f) q = f q := by unfold tabOf; rw [rd_ofFn h]
theorem invTab_spec {w} (hw : Legal w) {q} (hq : q < 180) : rd (invTab w) (follow w q) = q := by
  have := loop_ind (f := fun q A => A.setD (follow w q) q) (fun n (A : Array Nat) => A.size = 180 ∧ (n ≤ 180 → ∀ q, q < n → rd A (follow w q) = q)) (n := 180) (a := mkArray 180 0)
    ⟨Array.size_mkArray _ _, fun _ q h => absurd h (Nat.not_lt_zero _)⟩ (fun j A hj ⟨s, h⟩ => ⟨by rw [Array.size_setD]; exact s, fun hn q hq => by
      rw [rd_setD]
      split
      · next c => exact follow_inj hw hj (by omega) c.1
      · next c =>
        apply h (by omega)
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | h
        · exact h
        · subst h; exact absurd ⟨rfl, by rw [s]; exact follow_lt hw hj⟩ c⟩)
  exact this.2 (Nat.le_refl _) q hq

/-! ## Positions -/
/-- The finished points `F` are home, and with `u` no edge is flipped. -/
structure State (good : Array Nat) (F : List Nat) (u : Bool) (g : List Nat) : Prop where
  legal : Legal g
  fix : ∀ q, q ∈ F → follow g q = q
  flip : u = true → ∀ q, q < 180 → rd good (follow g q) = rd good q
end Tuttminx
