/-! # Rearranging sums -/
namespace Tuttminx

theorem no_inj : ∀ (n : Nat) (f : Nat → Nat), (∀ x, x < n + 1 → f x < n) → (∀ x y, x < n + 1 → y < n + 1 → f x = f y → x = y) → False
  | 0, _, h, _ => absurd (h 0 (Nat.lt_succ_self _)) (Nat.not_lt_zero _)
  | n + 1, f, h, i => by
    apply no_inj n (fun x => if f x = n then f (n + 1) else f x)
    · intro x hx
      have a := h x (by omega); have b := h (n + 1) (by omega)
      split
      · next c =>
        have : f (n + 1) ≠ n := fun d => by have := i x (n + 1) (by omega) (by omega) (c.trans d.symm); omega
        omega
      · omega
    · intro x y hx hy e
      split at e <;> split at e
      · next a b => exact i x y (by omega) (by omega) (a.trans b.symm)
      · have := i (n + 1) y (by omega) (by omega) e; omega
      · have := i x (n + 1) (by omega) (by omega) e; omega
      · exact i x y (by omega) (by omega) e

/-- `p` rearranges the numbers below `n`. -/
structure IsPerm (n : Nat) (p : Nat → Nat) : Prop where
  lt : ∀ x, x < n → p x < n
  inj : ∀ x y, x < n → y < n → p x = p y → x = y
theorem IsPerm.surj {n p} (h : IsPerm n p) {s} (hs : s < n) : ∃ x, x < n ∧ p x = s := by
  apply Classical.byContradiction
  intro no
  apply no_inj n (fun x => if x < n then p x else s)
  · intro x _; split
    · next c => exact h.lt x c
    · exact hs
  · intro x y hx hy e
    split at e <;> split at e
    · next a b => exact h.inj x y a b e
    · next a b => exact absurd ⟨x, a, e⟩ no
    · next a b => exact absurd ⟨y, b, e.symm⟩ no
    · omega

def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, h => sum n h + h n
theorem sum_congr {f g} : ∀ {n}, (∀ x, x < n → f x = g x) → sum n f = sum n g
  | 0, _ => rfl
  | n + 1, h => by show sum n f + f n = sum n g + g n; rw [sum_congr (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self _)]
theorem sum_change {f g x0} : ∀ {n}, x0 < n → (∀ x, x < n → x ≠ x0 → f x = g x) → sum n f + g x0 = sum n g + f x0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, e => by
    show sum n f + f n + g x0 = sum n g + g n + f x0
    by_cases c : x0 = n
    · subst c; rw [sum_congr (fun x hx => e x (Nat.lt_succ_of_lt hx) (Nat.ne_of_lt hx))]; omega
    · have := sum_change (f := f) (g := g) (x0 := x0) (n := n) (by omega) (fun x hx => e x (Nat.lt_succ_of_lt hx))
      have := e n (Nat.lt_succ_self _) (fun d => c d.symm)
      omega
theorem sum_perm (h : Nat → Nat) : ∀ {n p}, IsPerm n p → sum n (fun x => h (p x)) = sum n h
  | 0, _, _ => rfl
  | n + 1, p, P => by
    have key := sum_perm h (n := n) (p := fun x => if p x = n then p n else p x) ⟨fun x hx => by
        have a := P.lt x (by omega); have b := P.lt n (by omega)
        split
        · next c =>
          have : p n ≠ n := fun d => by have := P.inj x n (by omega) (by omega) (c.trans d.symm); omega
          omega
        · omega, fun x y hx hy e => by
        split at e <;> split at e
        · next a b => exact P.inj x y (by omega) (by omega) (a.trans b.symm)
        · have := P.inj n y (by omega) (by omega) e; omega
        · have := P.inj x n (by omega) (by omega) e; omega
        · exact P.inj x y (by omega) (by omega) e⟩
    show sum n (fun x => h (p x)) + h (p n) = sum n h + h n
    rw [← key]
    obtain ⟨x0, h0, e0⟩ := P.surj (Nat.lt_succ_self n)
    by_cases c : x0 = n
    · rw [c] at e0
      rw [e0]
      congr 1
      apply sum_congr; intro x hx
      show h (p x) = h (if p x = n then n else p x)
      rw [if_neg]
      intro d; have := P.inj x n (by omega) (by omega) (d.trans e0.symm); omega
    · have := sum_change (f := fun x => h (p x)) (g := fun x => h (if p x = n then p n else p x)) (x0 := x0) (n := n) (by omega) (fun x hx ne => by
        dsimp only; rw [if_neg]; intro d; exact ne (P.inj x x0 (by omega) h0 (d.trans e0.symm)))
      dsimp only at this
      rw [if_pos e0, e0] at this; exact this
end Tuttminx
