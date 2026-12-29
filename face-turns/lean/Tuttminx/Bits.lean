import Tuttminx.Engine
/-! # Words of bits -/
namespace Tuttminx

theorem rd_push (A : Array Nat) (x i : Nat) : rd (A.push x) i = if i = A.size then x else rd A i := by
  unfold rd
  simp only [Array.getD, Array.size_push]
  by_cases h : i < A.size
  · rw [dif_pos (Nat.lt_succ_of_lt h), dif_pos h, if_neg (Nat.ne_of_lt h)]
    exact Array.get_push_lt A x i h
  · by_cases e : i = A.size
    · subst e
      rw [dif_pos (Nat.lt_succ_self _), if_pos rfl]
      exact Array.get_push_eq A x
    · rw [dif_neg (by omega), dif_neg h, if_neg e]

theorem rd_ge {A : Array Nat} {i} (h : A.size ≤ i) : rd A i = 0 := by
  unfold rd; simp only [Array.getD]; rw [dif_neg (Nat.not_lt.2 h)]

theorem testBit_one_shift (i j) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : j ≥ i
  · by_cases e : i = j
    · subst e; simp [Nat.testBit_one_zero]
    · have : j - i = (j - i - 1) + 1 := by omega
      rw [this, Nat.testBit_add_one, decide_eq_false e]; simp
  · rw [decide_eq_false h, decide_eq_false (by omega)]; rfl

theorem log2_le {v} (h : v ≠ 0) : 2 ^ v.log2 ≤ v := (Nat.le_log2 h).1 (Nat.le_refl _)
theorem lt_log2 (v : Nat) : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self

/-- Taking the top bit away. -/
theorem testBit_sub_top {v} (h : v ≠ 0) (i) : v.testBit i = (decide (v.log2 = i) || (v - 1 <<< v.log2).testBit i) := by
  have a := log2_le h; have b := lt_log2 v
  have e : v = 2 ^ v.log2 * 1 + (v - 2 ^ v.log2) := by omega
  have c : v - 2 ^ v.log2 < 2 ^ v.log2 := by rw [Nat.pow_succ] at b; omega
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  conv => lhs; rw [e, Nat.testBit_mul_pow_two_add _ c]
  by_cases l : i < v.log2
  · rw [if_pos l, decide_eq_false (by omega), Bool.false_or]
  · rw [if_neg l, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c (Nat.pow_le_pow_right (by decide) (by omega))), Bool.or_false]
    by_cases q : v.log2 = i
    · rw [decide_eq_true q, ← q, Nat.sub_self]; rfl
    · rw [decide_eq_false q]
      have : i - v.log2 = (i - v.log2 - 1) + 1 := by omega
      rw [this, Nat.testBit_succ]; exact Nat.zero_testBit _

theorem rd_modify (A : Array Nat) (t : Nat) (f : Nat → Nat) (i) : rd (A.modify t f) i = if i = t ∧ i < A.size then f (rd A i) else rd A i := by
  by_cases h : i < A.size
  · have h' : i < (A.modify t f).size := by rw [Array.size_modify]; exact h
    have e1 : rd (A.modify t f) i = (A.modify t f)[i] := by unfold rd; simp only [Array.getD]; rw [dif_pos h']; rfl
    have e2 : rd A i = A[i] := by unfold rd; simp only [Array.getD]; rw [dif_pos h]; rfl
    rw [e1, e2]; show (A.modify t f).get ⟨i, h'⟩ = _; rw [Array.get_modify h]; show (if t = i then f A[i] else A[i]) = _
    by_cases q : t = i
    · rw [if_pos q, if_pos ⟨q.symm, h⟩]
    · rw [if_neg q, if_neg (fun c => q c.1.symm)]
  · rw [if_neg (fun c => h c.2), rd_ge (by rw [Array.size_modify]; omega), rd_ge (by omega)]

/-! ## The table for `pull` -/

/-- `x` only has bits `i < n` with `Q (g i)`. -/
def Only (g : Nat → Nat) (n : Nat) (Q : Nat → Prop) (x : Nat) : Prop := ∀ i, x.testBit i = true → i < n ∧ Q (g i)
theorem Only.zero {g n Q} : Only g n Q 0 := fun i h => by rw [Nat.zero_testBit] at h; exact absurd h (by decide)
theorem Only.or {g n Q x y} (hx : Only g n Q x) (hy : Only g n Q y) : Only g n Q (x ||| y) := fun i h => by
  rw [Nat.testBit_or, Bool.or_eq_true] at h; exact h.elim (hx i) (hy i)
theorem Only.mono {g n} {Q Q' : Nat → Prop} {x} (hx : Only g n Q x) (h : ∀ j, Q j → Q' j) : Only g n Q' x := fun i hi => ⟨(hx i hi).1, h _ (hx i hi).2⟩

theorem pows_ok : ∀ i, i < 62 → rd pows i = 2 ^ i := by decide
theorem pow2_eq (i : Nat) : pow2 i = 2 ^ i := by
  unfold pow2; split
  · next h => exact pows_ok i h
  · rfl
theorem pow2_shl (i : Nat) : pow2 i = 1 <<< i := by rw [pow2_eq, Nat.one_shiftLeft]

def ones (g : Nat → Nat) (n : Nat) : Array Nat :=
  loop (fun i (A : Array Nat) => A.modify (g i) (· ||| pow2 i)) n (mkArray 60 0)

theorem ones_only (g n) (t) : Only g n (· = t) (rd (ones g n) t) := by
  unfold ones
  have key : ∀ (m : Nat), m ≤ n → (∀ t, Only g n (· = t) (rd (mkArray 60 0) t)) →
      ∀ t, Only g n (· = t) (rd (loop (fun i (A : Array Nat) => A.modify (g i) (· ||| pow2 i)) m (mkArray 60 0)) t) := by
    intro m
    induction m with
    | zero => intro _ h; exact h
    | succ a ih =>
      intro hl h t
      have h := ih (by omega) h
      unfold loop
      rw [rd_modify]
      split
      · next e =>
        apply Only.or (h t)
        intro i hi
        rw [pow2_shl, testBit_one_shift] at hi
        have := of_decide_eq_true hi
        exact ⟨this ▸ hl, this ▸ e.1.symm⟩
      · exact h t
  apply key _ (Nat.le_refl _)
  intro t
  have : rd (mkArray 60 0) t = 0 := by
    unfold rd; simp only [Array.getD]
    split
    · next h => exact Array.getElem_mkArray 60 0 h
    · rfl
  rw [this]; exact Only.zero

/-- What entry `v` of block `k` stands for. -/
def InBlock (k v j : Nat) : Prop := ∃ b, v.testBit b = true ∧ j = 6 * k + b
def TabOK (g : Nat → Nat) (n : Nat) (A : Array Nat) : Prop := ∀ k v, v < 64 → Only g n (InBlock k v) (rd A (64 * k + v))

theorem block_ok (g n) (k) : ∀ (r v : Nat) (A : Array Nat), v + r = 64 → A.size = 64 * k + v → TabOK g n A →
    TabOK g n (pullTab.block (ones g n) k r v A) ∧ (pullTab.block (ones g n) k r v A).size = 64 * (k + 1)
  | 0, v, A, h, hs, hA => by
    unfold pullTab.block; exact ⟨hA, by rw [hs]; omega⟩
  | r + 1, v, A, h, hs, hA => by
    unfold pullTab.block
    dsimp only
    rw [pow2_shl]
    apply block_ok g n k r (v + 1) _ (by omega) (by rw [Array.size_push, hs]; omega)
    intro k' v' hv'
    rw [rd_push]
    split
    · next e =>
      rw [hs] at e
      have e1 : k' = k := by omega
      have e2 : v' = v := by omega
      subst e1; subst e2
      split
      · exact Only.zero
      · next z =>
        apply Only.or
        · apply (hA k' (v' - 1 <<< v'.log2) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hv')).mono
          rintro j ⟨b, hb, e⟩
          exact ⟨b, by rw [testBit_sub_top z, hb, Bool.or_true], e⟩
        · apply (ones_only g n _).mono
          rintro j rfl
          exact ⟨_, by rw [testBit_sub_top z, decide_eq_true rfl, Bool.true_or], rfl⟩
    · exact hA k' v' hv'

theorem pullTab_ok (g n) : TabOK g n (pullTab g n) := by
  have key : ∀ (m : Nat), m ≤ 10 → ∃ A, loop (fun k A => pullTab.block (ones g n) k 64 0 A) m (Array.mkEmpty 640) = A ∧ TabOK g n A ∧ A.size = 64 * m := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨_, rfl, fun k v _ => by unfold loop; rw [rd_ge (A := Array.mkEmpty 640) (Nat.zero_le _)]; exact Only.zero, rfl⟩
    | succ m ih =>
      intro h
      obtain ⟨A, e, a, s⟩ := ih (by omega)
      have := block_ok g n m 64 0 A rfl (by rw [s]; rfl) a
      refine ⟨_, rfl, ?_⟩
      unfold loop; rw [e]
      exact this
  obtain ⟨A, e, a, _⟩ := key 10 (Nat.le_refl _)
  have : pullTab g n = A := e
  rw [this]; exact a

theorem pull_only (g n) {T} (hT : TabOK g n T) : ∀ (r k w x : Nat) (Q : Nat → Prop), Only g n Q x → (∀ b, w.testBit b = true → Q (6 * k + b)) →
    Only g n Q (pull T r (64 * k) w x)
  | 0, _, _, _, _, hx, _ => hx
  | r + 1, k, w, x, Q, hx, hw => by
    unfold pull
    split
    · exact hx
    · have e : 64 * k + 64 = 64 * (k + 1) := by omega
      rw [e]
      apply pull_only g n hT r (k + 1)
      · apply hx.or
        have l : w &&& 63 = w % 2 ^ 6 := Nat.and_pow_two_is_mod w 6
        rw [l]
        apply (hT k _ (Nat.mod_lt _ (by decide))).mono
        rintro j ⟨b, hb, rfl⟩
        rw [show 64 = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hb
        exact hw b hb.2
      · intro b hb
        rw [show w / 64 = w >>> 6 from (Nat.shiftRight_eq_div_pow w 6).symm, Nat.testBit_shiftRight] at hb
        have := hw _ hb
        rwa [show 6 * (k + 1) + b = 6 * k + (6 + b) by omega]

/-- Only sound in one direction, which is all we need: a bit of the result is a bit of `w` at its image. -/
theorem pull_sound {g n w i} (h : (pull (pullTab g n) 10 0 w 0).testBit i = true) : i < n ∧ w.testBit (g i) = true :=
  pull_only g n (pullTab_ok g n) 10 0 w 0 (fun j => w.testBit j = true) Only.zero (fun b hb => by simpa using hb) i h
theorem pull_sound' {g n w x i} (h : (pull (pullTab g n) 10 0 w x).testBit i = true) : x.testBit i = true ∨ (i < n ∧ w.testBit (g i) = true) := by
  have key : ∀ (r k w x : Nat), pull (pullTab g n) r k w x = x ||| pull (pullTab g n) r k w 0 := by
    intro r
    induction r with
    | zero => intro k w x; simp [pull]
    | succ r ih =>
      intro k w x
      unfold pull
      split
      · simp
      · rw [ih _ _ (x ||| _), ih _ _ (0 ||| _)]
        apply Nat.eq_of_testBit_eq; intro j; simp [Bool.or_assoc]
  rw [key, Nat.testBit_or, Bool.or_eq_true] at h
  exact h.imp id pull_sound

/-- A bit that `clearBits` drops is set at its image in `u`. -/
theorem clearBits_sound (g : Nat → Nat) (u : Nat) (i : Nat) : ∀ (r rest w : Nat), w.testBit i = true →
    (clearBits g u r rest w).testBit i = true ∨ u.testBit (g i) = true
  | 0, _, _, h => Or.inl h
  | r + 1, rest, w, h => by
    unfold clearBits
    split
    · exact Or.inl h
    · dsimp only
      split
      · next z c =>
        by_cases e : rest.log2 = i
        · right
          rw [e] at c
          rw [pow2_eq] at c
          rw [Nat.testBit_to_div_mod]
          exact decide_eq_true c
        · apply clearBits_sound g u i r
          rw [Nat.testBit_xor, pow2_eq, ← Nat.one_shiftLeft, testBit_one_shift, decide_eq_false e, h]; rfl
      · exact clearBits_sound g u i r _ _ h
end Tuttminx
