import Tuttminx.Sound
/-! # Two stages searched together -/
namespace Tuttminx

/-! ## Lists of open positions -/
structure Open.OK (R : Open) : Prop where
  size : R.ix.size = R.w.size
/-- Bit `b` of word `i` is on the list. -/
def Open.In (R : Open) (i b : Nat) : Prop := ∃ j, j < R.ix.size ∧ rd R.ix j = i ∧ (rd R.w j).testBit b = true
def Open.push (R : Open) (i x : Nat) : Open := if x = 0 then R else ⟨R.ix.push i, R.w.push x⟩
theorem Open.push_ok {R : Open} (h : R.OK) (i x) : (R.push i x).OK := by
  unfold Open.push; split
  · exact h
  · exact ⟨by show (R.ix.push i).size = (R.w.push x).size; rw [Array.size_push, Array.size_push, h.size]⟩
theorem Open.push_old {R : Open} (h : R.OK) (i x) {i' b} (a : R.In i' b) : (R.push i x).In i' b := by
  unfold Open.push; split
  · exact a
  · obtain ⟨j, j1, j2, j3⟩ := a
    have := h.size
    refine ⟨j, ?_, ?_, ?_⟩
    · show j < (R.ix.push i).size; rw [Array.size_push]; omega
    · show rd (R.ix.push i) j = _; rw [rd_push, if_neg (by omega)]; exact j2
    · show (rd (R.w.push x) j).testBit b = _; rw [rd_push, if_neg (by omega)]; exact j3
theorem Open.push_new {R : Open} (h : R.OK) (i x) {b} (a : x.testBit b = true) : (R.push i x).In i b := by
  unfold Open.push; split
  · next z => rw [z, Nat.zero_testBit] at a; exact absurd a (by decide)
  · have := h.size
    refine ⟨R.ix.size, ?_, ?_, ?_⟩
    · show _ < (R.ix.push i).size; rw [Array.size_push]; omega
    · show rd (R.ix.push i) _ = _; rw [rd_push, if_pos rfl]
    · show (rd (R.w.push x) _).testBit b = _; rw [rd_push, if_pos h.size]; exact a
theorem noOpen_ok : noOpen.OK := ⟨rfl⟩

theorem openRow_ok (V B : Array Nat) (base : Nat) : ∀ (r l : Nat) (R : Open), R.OK → (openRow V B base r l R).OK ∧
    (∀ i b, R.In i b → (openRow V B base r l R).In i b) ∧
    ∀ l', l ≤ l' → l' < l + r → ∀ b, (rd V l' ^^^ rd B l').testBit b = true → (openRow V B base r l R).In (base + l') b
  | 0, l, R, h => ⟨h, fun _ _ a => a, fun l' _ _ => by omega⟩
  | r + 1, l, R, h => by
    have e : openRow V B base (r + 1) l R = openRow V B base r (l + 1) (R.push (base + l) (rd V l ^^^ rd B l)) := by cases R; rfl
    rw [e]
    obtain ⟨a1, a2, a3⟩ := openRow_ok V B base r (l + 1) _ (R.push_ok h (base + l) (rd V l ^^^ rd B l))
    refine ⟨a1, fun i b q => a2 _ _ (R.push_old h _ _ q), fun l' l1 l2 b hb => ?_⟩
    by_cases q : l' = l
    · subst q; exact a2 _ _ (R.push_new h _ _ hb)
    · exact a3 l' (by omega) (by omega) b hb
theorem openOf_ok (S : Stage) (V B : Level) : (openOf S V B).OK ∧ ∀ h l b, h < S.H.N → l < S.L.N → (rd (seg V h) l ^^^ rd (seg B h) l).testBit b = true → (openOf S V B).In (h * S.L.N + l) b := by
  have := upto_ind (f := fun h R => openRow (seg V h) (seg B h) (h * S.L.N) S.L.N 0 R) (fun n (R : Open) => R.OK ∧
    ∀ h l b, h < n → l < S.L.N → (rd (seg V h) l ^^^ rd (seg B h) l).testBit b = true → R.In (h * S.L.N + l) b) (r := S.H.N) (i := 0) (a := noOpen)
    ⟨noOpen_ok, fun h l b c => by omega⟩ (fun j R _ _ ⟨a1, a2⟩ => by
      obtain ⟨b1, b2, b3⟩ := openRow_ok (seg V j) (seg B j) (j * S.L.N) S.L.N 0 R a1
      refine ⟨b1, fun h l b h1 h2 h3 => ?_⟩
      by_cases q : h = j
      · subst q; exact b3 l (Nat.zero_le _) (by omega) b h3
      · exact b2 _ _ (a2 h l b (by omega) h2 h3))
  rw [Nat.zero_add] at this
  exact this

theorem keepBig_ok (NL : Nat) (B : Level) (fh fl fb : Array Nat) (n : Nat) (ix w : Array Nat) : ∀ (r j h0 : Nat) (s0 : Array Nat) (R : Open), s0 = seg B (rd fh h0) → R.OK →
    (keepBig NL B fh fl (pullTab (rd fb) n) ix w r j h0 s0 R).OK ∧
    (∀ i' b, R.In i' b → (keepBig NL B fh fl (pullTab (rd fb) n) ix w r j h0 s0 R).In i' b) ∧
    ∀ j', j ≤ j' → j' < j + r → ∀ b, (rd w j').testBit b = true → (keepBig NL B fh fl (pullTab (rd fb) n) ix w r j h0 s0 R).In (rd ix j') b ∨
      (rd (seg B (rd fh (rd ix j' / NL))) (rd fl (rd ix j' % NL))).testBit (rd fb b) = true
  | 0, j, _, _, R, _, h => ⟨h, fun _ _ a => a, fun i' _ _ => by omega⟩
  | r + 1, j, h0, s0, R, hs, h => by
    have cache : (if rd ix j / NL = h0 then s0 else seg B (rd fh (rd ix j / NL))) = seg B (rd fh (rd ix j / NL)) := by
      split
      · next q => rw [q, hs]
      · rfl
    let u := rd (seg B (rd fh (rd ix j / NL))) (rd fl (rd ix j % NL))
    let y := if u = 0 then rd w j else rd w j &&& (rd w j ^^^ pull (pullTab (rd fb) n) 10 0 u 0)
    have e : keepBig NL B fh fl (pullTab (rd fb) n) ix w (r + 1) j h0 s0 R =
        keepBig NL B fh fl (pullTab (rd fb) n) ix w r (j + 1) (rd ix j / NL) (seg B (rd fh (rd ix j / NL))) (R.push (rd ix j) y) := by
      cases R
      conv => lhs; unfold keepBig
      dsimp only
      rw [cache]; rfl
    rw [e]
    obtain ⟨a1, a2, a3⟩ := keepBig_ok NL B fh fl fb n ix w r (j + 1) (rd ix j / NL) _ _ rfl (R.push_ok h (rd ix j) y)
    refine ⟨a1, fun i' b q => a2 _ _ (R.push_old h _ _ q), fun j' l1 l2 b hx => ?_⟩
    by_cases q : j' = j
    · subst q
      by_cases p : u.testBit (rd fb b) = true
      · exact Or.inr p
      · left
        apply a2; apply R.push_new h
        show (if u = 0 then rd w j' else _).testBit b = true
        split
        · exact hx
        · rw [Nat.testBit_and, Nat.testBit_xor, hx]
          have : (pull (pullTab (rd fb) n) 10 0 u 0).testBit b = false := (Bool.not_eq_true _).mp fun c => p (pull_sound c).2
          rw [this]; rfl
    · exact a3 j' (by omega) (by omega) b hx

theorem keepSmall_ok (S : Stage) (B : Level) (tH tL : Tab) (fb : Array Nat) (ix w : Array Nat) : ∀ (r j : Nat) (R : Open), R.OK →
    (keepSmall S B tH tL fb ix w r j R).OK ∧
    (∀ i' b, R.In i' b → (keepSmall S B tH tL fb ix w r j R).In i' b) ∧
    ∀ j', j ≤ j' → j' < j + r → ∀ b, (rd w j').testBit b = true → (keepSmall S B tH tL fb ix w r j R).In (rd ix j') b ∨
      (rd (seg B (S.H.act tH (rd ix j' / S.L.N))) (S.L.act tL (rd ix j' % S.L.N))).testBit (rd fb b) = true
  | 0, j, R, h => ⟨h, fun _ _ a => a, fun i' _ _ => by omega⟩
  | r + 1, j, R, h => by
    let u := rd (seg B (S.H.act tH (rd ix j / S.L.N))) (S.L.act tL (rd ix j % S.L.N))
    let y := clearBits (rd fb) u 64 (rd w j) (rd w j)
    have e : keepSmall S B tH tL fb ix w (r + 1) j R = keepSmall S B tH tL fb ix w r (j + 1) (R.push (rd ix j) y) := by cases R; rfl
    rw [e]
    obtain ⟨a1, a2, a3⟩ := keepSmall_ok S B tH tL fb ix w r (j + 1) _ (R.push_ok h (rd ix j) y)
    refine ⟨a1, fun i' b q => a2 _ _ (R.push_old h _ _ q), fun j' l1 l2 b hx => ?_⟩
    by_cases q : j' = j
    · subst q
      rcases clearBits_sound (rd fb) u b 64 (rd w j') (rd w j') hx with p | p
      · exact Or.inl (a2 _ _ (R.push_new h _ _ p))
      · exact Or.inr p
    · exact a3 j' (by omega) (by omega) b hx

/-! ## Words for a position of the first stage -/
section
variable {good : Array Nat} {F F' : List Nat} {u u' : Bool} {X : Ctx} (M : Model good F u X.S) (N : Model good F' u' X.P)
  (next : ∀ g, State good F u g → M.Home g → State good F' u' g)

/-- Some word of at most `T` turns brings the pieces of both stages home. -/
def Done (X : Ctx) (N : Model good F' u' X.P) (g : List Nat) : Prop := ∃ v, Legal v ∧ v.length ≤ X.T ∧ State good F' u' (g ++ v) ∧ N.Home (g ++ v)
def InS (N : Model good F' u' X.P) (R : Open) (g : List Nat) : Prop := R.In (N.x g * X.P.L.N + N.y g) (N.z g)
def Keep (X : Ctx) (N : Model good F' u' X.P) (g w0 : List Nat) (R : Open) : Prop := R.OK ∧ (InS N R (g ++ w0) ∨ Done X N g)

theorem wordOf_keeps {g} (hG : gensOK good F u g = true) (p) : Keeps good F u (wordOf g p) := by
  unfold wordOf
  have : ∀ (p : List Nat) w, Keeps good F u w → Keeps good F u (p.foldl (fun w j => g.getD j [] ++ w) w) := by
    intro p
    induction p with
    | nil => exact fun _ h => h
    | cons j p ih => exact fun w h => ih _ ((gens_keep hG j).append h)
  exact this p [] Keeps.nil

theorem solves_home {g w} (hg : State good F u g) (hw : Keeps good F u w) (h : solves X.S (rd (tabOf (follow w))) (M.x g) (M.y g) (M.z g) = true) : M.Home (g ++ w) := by
  unfold solves at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hg' := hg.append hw
  have e : ∀ q, q < 180 → rd (tabOf (follow w)) (follow g q) = follow (g ++ w) q := fun q hq => by rw [tabOf_spec (follow_lt hg.legal hq), follow_append]
  rw [M.H.act _ _ _ hg hg' e, M.L.act _ _ _ hg hg' e, M.B.act _ _ _ hg hg' e] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem leaf_keep {g w0 w R} (L : ∀ t, N.LevelOK t (X.L.getD t #[])) (hg : State good F u g) (hw0 : Keeps good F u w0) (h0 : M.Home (g ++ w0)) (hw : Keeps good F u w)
    (K : Keep X N g w0 R) : Keep X N g w0 (leaf X (invTab w0) (M.x g) (M.y g) (M.z g) w R) := by
  unfold leaf
  dsimp only
  split
  · exact K
  · next c =>
    rw [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at c
    have home := solves_home M hg hw c.1
    have s0 := next _ (hg.append hw0) h0
    have s1 := next _ (hg.append hw) home
    -- the map takes the position after the first word to the position after the new one
    have e : ∀ q, q < 180 → (fun q => rd (tabOf (follow w)) (rd (invTab w0) q)) (follow (g ++ w0) q) = follow (g ++ w) q := fun q hq => by
      have f := follow_lt hg.legal hq
      dsimp only
      rw [follow_append, invTab_spec hw0.legal f, tabOf_spec f, follow_append]
    generalize hf : (fun q => rd (tabOf (follow w)) (rd (invTab w0) q)) = f at e ⊢
    have ex := N.H.act _ _ _ s0 s1 e; have ey := N.L.act _ _ _ s0 s1 e; have ez := N.B.act _ _ _ s0 s1 e
    have lx := N.H.lt _ s0; have ly := N.L.lt _ s0; have lz := N.B.lt _ s0
    have fb : rd (Array.ofFn (n := X.P.B.N) fun v => X.P.B.act (X.P.B.prep f) v.val) (N.z (g ++ w0)) = N.z (g ++ w) := by rw [rd_ofFn lz]; exact ez
    have fin : N.Bit (X.L.getD (X.T - w.length) #[]) (g ++ w) → Done X N g := fun b => by
      obtain ⟨v, v1, v2, v3⟩ := L _ _ s1 b
      refine ⟨w ++ v, hw.legal.append v1.legal, by rw [List.length_append]; omega, ?_, ?_⟩
      · rw [← List.append_assoc]; exact s1.append v1
      · rw [← List.append_assoc]; exact v3
    split
    · have k := keepBig_ok X.P.L.N (X.L.getD (X.T - w.length) #[]) (Array.ofFn (n := X.P.H.N) fun v => X.P.H.act (X.P.H.prep f) v.val) (Array.ofFn (n := X.P.L.N) fun v => X.P.L.act (X.P.L.prep f) v.val)
        (Array.ofFn (n := X.P.B.N) fun v => X.P.B.act (X.P.B.prep f) v.val) X.P.B.N R.ix R.w R.ix.size 0 0 _ noOpen rfl noOpen_ok
      refine ⟨k.1, ?_⟩
      rcases K.2 with ⟨j, j1, j2, j3⟩ | d
      · rcases k.2.2 j (Nat.zero_le _) (by omega) _ j3 with r | r
        · left; rw [j2] at r; exact r
        · right; apply fin
          rw [j2, mul_add_div' ly, mul_add_mod' ly, fb, rd_ofFn lx, rd_ofFn ly] at r
          unfold Model.Bit; rw [← ex, ← ey]; exact r
      · exact Or.inr d
    · have k := keepSmall_ok X.P (X.L.getD (X.T - w.length) #[]) (X.P.H.prep f) (X.P.L.prep f) (Array.ofFn (n := X.P.B.N) fun v => X.P.B.act (X.P.B.prep f) v.val) R.ix R.w R.ix.size 0 noOpen noOpen_ok
      refine ⟨k.1, ?_⟩
      rcases K.2 with ⟨j, j1, j2, j3⟩ | d
      · rcases k.2.2 j (Nat.zero_le _) (by omega) _ j3 with r | r
        · left; rw [j2] at r; exact r
        · right; apply fin
          rw [j2, mul_add_div' ly, mul_add_mod' ly, fb] at r
          unfold Model.Bit; rw [← ex, ← ey]; exact r
      · exact Or.inr d

theorem search_keep {Q : Open → Prop} {iv a h l b} (hl : ∀ p R, Q R → Q (leaf X iv h l b (wordOf X.g p) R)) : ∀ r n s R, Q R → Q (search X iv a h l b r n s R)
  | 0, _, _, _, k => by unfold search; exact k
  | r + 1, n, s, R, k => by
    unfold search
    dsimp only
    split
    · exact k
    · apply search_keep hl r
      split
      · exact k
      · exact hl _ _ k

theorem single_ok {O lo g} (hG : gensOK good F u X.g = true) (L : ∀ t, N.LevelOK t (X.L.getD t #[]))
    (hO : ∀ t, t < O.size → O.getD t noOpen = openOf X.P (valid X.P) (X.L.getD (lo + t) #[])) (hg : State good F u g)
    (h : single X O lo (M.x g) (M.y g) (M.z g) = true) : Done X N g := by
  unfold single at h
  dsimp only at h
  generalize depth X.D (M.x g) (M.y g) (M.z g) X.D.size 0 = a at h
  split at h
  · exact absurd h (by decide)
  · next p _ =>
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    have hw := wordOf_keeps hG p
    have home := solves_home M hg hw h1
    have s0 := next _ (hg.append hw) home
    rw [hO _ h4, show lo + (X.T - a - lo) = X.T - a by omega] at h5
    have o := openOf_ok X.P (valid X.P) (X.L.getD (X.T - a) #[])
    have K : Keep X N g (wordOf X.g p) (openOf X.P (valid X.P) (X.L.getD (X.T - a) #[])) := by
      refine ⟨o.1, ?_⟩
      by_cases q : N.Bit (X.L.getD (X.T - a) #[]) (g ++ wordOf X.g p)
      · right
        obtain ⟨v, v1, v2, v3⟩ := L _ _ s0 q
        refine ⟨wordOf X.g p ++ v, hw.legal.append v1.legal, by rw [List.length_append]; omega, ?_, ?_⟩
        · rw [← List.append_assoc]; exact s0.append v1
        · rw [← List.append_assoc]; exact v3
      · left
        apply o.2 _ _ _ (N.H.lt _ s0) (N.L.lt _ s0)
        rw [Nat.testBit_xor]
        have v := N.valid s0
        unfold Model.Bit at v q
        rw [v, (Bool.not_eq_true _).mp q]; rfl
    have K := search_keep (X := X) (a := a) (fun p R K => leaf_keep M N next L hg hw home (wordOf_keeps hG p) K) X.tries 0 (nextSeed (M.y g * 7919 + M.x g * 104729 + M.z g)) _ K
    refine K.2.resolve_left ?_
    rintro ⟨j, j1, _⟩
    omega
end

theorem bits_ok {p : Nat → Bool} : ∀ {r w}, bits p r w = true → ∀ i, w.testBit i = true → p i = true
  | 0, w, h, i, hi => by
    unfold bits at h; rw [(beq_iff_eq _ _).1 h, Nat.zero_testBit] at hi; exact absurd hi (by decide)
  | r + 1, w, h, i, hi => by
    unfold bits at h
    split at h
    · next c => rw [c, Nat.zero_testBit] at hi; exact absurd hi (by decide)
    · next c =>
      dsimp only at h
      rw [Bool.and_eq_true] at h
      rw [testBit_sub_top c, Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with hi | hi
      · exact hi ▸ h.1
      · rw [← pow2_shl] at hi; exact bits_ok h.2 i hi
end Tuttminx
