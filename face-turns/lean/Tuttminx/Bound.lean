import Tuttminx.Parity
/-! # The programs prove what they should -/
namespace Tuttminx

/-- Every position with the points `F` home can be solved in at most `n` turns. -/
def Cap (good : Array Nat) (F : List Nat) (u : Bool) (n : Nat) : Prop :=
  ∀ g, State good F u g → ∃ v, Legal v ∧ v.length ≤ n ∧ ∀ q, q < 180 → follow (g ++ v) q = q

/-! ## From the description of a stage to a model -/
def Spec.both (s : Spec) (pts : List Nat) : Bool := pts.headD 0 / 60 == 2 && (s.u || s.fl)
def groupOK (good : Array Nat) (s : Spec) (pts : List Nat) : Bool :=
  let ty := pts.headD 0 / 60; let v := s.places good ty
  placesOK s.F ty v (indexOf v (s.both pts)) (s.both pts) && ptsOK s.F ty pts && rowsOK v.size pts.length
def Spec.pts (s : Spec) : List Nat := s.H.join ++ s.L.join ++ s.B.join
def specOK (good : Array Nat) (s : Spec) : Bool :=
  goodOK good && closedOK s.F && gensOK good s.F s.u s.gens && s.H.all (groupOK good s) && s.L.all (groupOK good s) && s.B.all (groupOK good s) &&
  distinct (s.pts.map (rd CN)) &&
  (!s.fl || (decide (0 < (s.places good 2).size) && edgesOK good s.F (s.edges good) (indexOf (s.edges good) true) (s.places good 2).size))
/-- What the next stage needs: its finished points are home after this one. -/
def nextOK (s : Spec) (F : List Nat) (u : Bool) : Bool :=
  (F.all fun q => decide (q < 180) && (s.F.contains q || s.pts.contains q || s.pts.contains (rd MT q))) && (!u || s.u || s.fl)

section
variable {good : Array Nat} {s : Spec}
/-- A tracked piece is home, except that its edge may be flipped. -/
def AtHome (s : Spec) (g : List Nat) (t : Nat) : Prop := follow g t = t ∨ (((s.u || s.fl) = true ∧ t / 60 = 2) ∧ follow g t = rd MT t)
abbrev Pos (good : Array Nat) (s : Spec) : List Nat → Prop := State good s.F s.u

theorem crd_law (hF : closedOK s.F = true) {pts} (h : groupOK good s pts = true) :
    ∃ x Q, Law (Pos good s) (s.crd good pts) pts x Q ∧ x [] = (s.crd good pts).home ∧ ∀ g, Q g → ∀ t ∈ pts, AtHome s g t := by
  unfold groupOK at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨x, l, e⟩ := tuple_law (good := good) (u := s.u) hF h.1.1 h.1.2 h.2
  refine ⟨x, _, l, e, fun g q t ht => ?_⟩
  rcases q t ht with a | a
  · exact .inl a
  · right
    have b := a.1
    unfold Spec.both at b
    rw [Bool.and_eq_true, beq_iff_eq] at b
    have p := h.1.2
    unfold ptsOK at p
    rw [Bool.and_eq_true, List.all_eq_true] at p
    have p := p.1 t ht
    simp only [Bool.and_eq_true, beq_iff_eq] at p
    exact ⟨⟨b.2, p.1.2.trans b.1⟩, a.2⟩

theorem home_lt {A c p x Q} (l : Law A c p x Q) (h : A []) (e : x [] = c.home) : c.home < c.N := e ▸ l.lt _ h
theorem fold_law (hF : closedOK s.F = true) : ∀ (l : List (List Nat)) (c : Crd) (p : List Nat) (x : List Nat → Nat) (Q : List Nat → Prop), Law (Pos good s) c p x Q → x [] = c.home →
    (∀ q ∈ l, groupOK good s q = true) → (∀ g, Q g → ∀ t ∈ p, AtHome s g t) →
    ∃ x Q, Law (Pos good s) (l.foldl (fun c p => prod c (s.crd good p)) c) (p ++ l.join) x Q ∧ x [] = (l.foldl (fun c p => prod c (s.crd good p)) c).home ∧ ∀ g, Q g → ∀ t ∈ p ++ l.join, AtHome s g t
  | [], c, p, x, Q, h, e, _, k => ⟨x, Q, by rw [List.join_nil, List.append_nil]; exact h, e, by rw [List.join_nil, List.append_nil]; exact k⟩
  | q :: l, c, p, x, Q, h, e, a, k => by
    obtain ⟨x', Q', h', e', k'⟩ := crd_law hF (a q (List.mem_cons_self _ _))
    have P := prod_law h h' (home_lt h' State.nil e')
    have := fold_law hF l _ _ _ _ P (by show x [] * _ + x' [] = c.home * _ + _; rw [e, e']) (fun r hr => a r (List.mem_cons_of_mem _ hr)) (fun g ⟨a, b⟩ t ht =>
      (List.mem_append.1 ht).elim (k g a t) (k' g b t))
    rw [List.join_cons, ← List.append_assoc]
    exact this
theorem crds_law (hF : closedOK s.F = true) (l : List (List Nat)) (a : ∀ q ∈ l, groupOK good s q = true) :
    ∃ x Q, Law (Pos good s) (s.crds good l) l.join x Q ∧ x [] = (s.crds good l).home ∧ ∀ g, Q g → ∀ t ∈ l.join, AtHome s g t := by
  match l with
  | [] => exact ⟨_, _, one_law _, rfl, fun _ _ t h => absurd h (List.not_mem_nil _)⟩
  | [p] =>
    obtain ⟨x, Q, h, e, k⟩ := crd_law hF (a p (List.mem_cons_self _ _))
    have j : [p].join = p := by simp
    exact ⟨x, Q, by rw [j]; exact h, e, by rw [j]; exact k⟩
  | p :: q :: l =>
    obtain ⟨x, Q, h, e, k⟩ := crd_law hF (a p (List.mem_cons_self _ _))
    have := fold_law hF (q :: l) _ _ _ _ h e (fun r hr => a r (List.mem_cons_of_mem _ hr)) k
    rw [List.join_cons]
    exact this

theorem distinct_append : ∀ {a b : List Nat}, distinct (a ++ b) = true → distinct a = true ∧ distinct b = true ∧ ∀ x ∈ a, ∀ y ∈ b, x ≠ y
  | [], b, h => ⟨rfl, h, fun x hx => absurd hx (List.not_mem_nil _)⟩
  | d :: a, b, h => by
    rw [List.cons_append] at h
    unfold distinct at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨i1, i2, i3⟩ := distinct_append h.2
    have n : ∀ x, x ∈ a ++ b → d ≠ x := fun x hx e => Bool.eq_false_iff.1 h.1 (contains_iff.2 (e ▸ hx))
    refine ⟨by
      unfold distinct
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨(Bool.not_eq_true _).mp fun c => n d (List.mem_append.2 (.inl (contains_iff.1 c))) rfl, i1⟩, i2, fun x hx y hy => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact n y (List.mem_append.2 (.inr hy))
    · exact i3 x hx y hy

/-- Different pieces are at different places. -/
theorem apart {g} (h : Legal g) {p q : List Nat} (hp : ∀ t ∈ p, t < 180) (hq : ∀ t ∈ q, t < 180) (d : ∀ x ∈ p.map (rd CN), ∀ y ∈ q.map (rd CN), x ≠ y) :
    ∀ a ∈ p, ∀ b ∈ q, rd CN (follow g a) ≠ rd CN (follow g b) := fun a ha b hb e => by
  apply d _ (List.mem_map.2 ⟨a, ha, rfl⟩) _ (List.mem_map.2 ⟨b, hb, rfl⟩)
  have a1 := hp a ha; have b1 := hq b hb
  rcases (mate_spec (follow_lt h b1)).2.2.2.2.2 _ (follow_lt h a1) e with c | c
  · rw [follow_inj h a1 b1 c]
  · rw [← follow_mate h b1] at c
    rw [follow_inj h a1 (mate_spec b1).1 c, place_of_mate b1]

theorem apart_self {g} (h : Legal g) {p : List Nat} (hp : ∀ t ∈ p, t < 180) (d : distinct (p.map (rd CN)) = true) :
    distinct (p.map fun t => rd CN (follow g t)) = true :=
  distinct_map (fun a ha b hb e => by
    have a1 := hp a ha; have b1 := hp b hb
    rcases (mate_spec (follow_lt h b1)).2.2.2.2.2 _ (follow_lt h a1) e with c | c
    · rw [follow_inj h a1 b1 c]
    · rw [← follow_mate h b1] at c
      rw [follow_inj h a1 (mate_spec b1).1 c, place_of_mate b1]) d

theorem model_of (h : specOK good s = true) : ∃ M : Model good s.F s.u (s.stage good), gensOK good s.F s.u s.gens = true ∧
    ∀ g, State good s.F s.u g → M.Home g → (∀ t ∈ s.pts, follow g t = t ∧ follow g (rd MT t) = rd MT t) ∧ ((s.u || s.fl) = true → ∀ q, q < 180 → rd good (follow g q) = rd good q) := by
  unfold specOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hg, hF⟩, hG⟩, a1⟩, a2⟩, a3⟩, d⟩, f⟩ := h
  obtain ⟨x, QH, h1, h2, h3⟩ := crds_law hF s.H a1
  obtain ⟨y, QL, l1, l2, l3⟩ := crds_law hF s.L a2
  obtain ⟨z, QB, b1, b2, b3⟩ := crds_law hF s.B a3
  -- the second number may also hold the flips
  obtain ⟨y', QL', l1', l2', l3'⟩ : ∃ y' QL', Law (Pos good s) (s.stage good).L s.L.join y' QL' ∧ y' [] = (s.stage good).L.home ∧
      ∀ g, QL' g → (∀ t ∈ s.L.join, AtHome s g t) ∧ (s.fl = true → ∀ q, q < 180 → rd good (follow g q) = rd good q) := by
    cases hfl : s.fl with
    | false =>
      have e : (s.stage good).L = s.crds good s.L := by unfold Spec.stage; dsimp only; rw [hfl, if_neg (by decide)]
      rw [e]; exact ⟨y, QL, l1, l2, fun g q => ⟨l3 g q, fun c => absurd c (by decide)⟩⟩
    | true =>
      rw [hfl, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at f
      have e : (s.stage good).L = prod (s.crds good s.L) (s.flip good) := by unfold Spec.stage; dsimp only; rw [hfl, if_pos rfl]
      obtain ⟨w, w1, w2⟩ := flip_law (u := s.u) hg f.2 (show (s.places good 2).size = (s.places good 2).size - 1 + 1 by omega)
      have w1 : Law (Pos good s) (s.flip good) [] w _ := w1
      have P := prod_law l1 w1 (home_lt w1 State.nil w2)
      rw [e]
      rw [List.append_nil] at P
      exact ⟨_, _, P, by show y [] * _ + w [] = _ * _ + _; rw [l2, w2]; rfl, fun g q => ⟨l3 g q.1, fun _ => q.2⟩⟩
  have lt : ∀ l : List (List Nat), (∀ q ∈ l, groupOK good s q = true) → ∀ t ∈ l.join, t < 180 := fun l a t ht => by
    obtain ⟨p, p1, p2⟩ := List.mem_join.1 ht
    have := a p p1
    unfold groupOK at this
    dsimp only at this
    rw [Bool.and_eq_true, Bool.and_eq_true] at this
    have := this.1.2
    unfold ptsOK at this
    rw [Bool.and_eq_true, List.all_eq_true] at this
    have := this.1 t p2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  have lH := lt _ a1; have lL := lt _ a2; have lB := lt _ a3
  unfold Spec.pts at d
  rw [List.map_append, List.map_append] at d
  obtain ⟨d1, _, d3⟩ := distinct_append d
  obtain ⟨eH, eL, d2⟩ := distinct_append d1
  let M : Model good s.F s.u (s.stage good) :=
    { x := x, y := y', z := z, pH := s.H.join, pL := s.L.join, pB := s.B.join, QH := QH, QL := QL', QB := QB, H := h1, L := l1', B := b1, h0 := h2, l0 := l2', b0 := b2
      dH := fun g hS => apart_self hS.legal lH eH
      dL := fun g hS => apart_self hS.legal lL eL
      dHL := fun g hS => apart hS.legal lH lL d2
      dHB := fun g hS => apart hS.legal lH lB fun x hx y hy => d3 x (List.mem_append.2 (.inl hx)) y hy
      dLB := fun g hS => apart hS.legal lL lB fun x hx y hy => d3 x (List.mem_append.2 (.inr hx)) y hy }
  refine ⟨M, hG, fun g hS ⟨m1, m2, m3⟩ => ?_⟩
  have qH := h3 g (h1.home g hS m1); have qL := l3' g (l1'.home g hS m2); have qB := b3 g (b1.home g hS m3)
  have flip : (s.u || s.fl) = true → ∀ q, q < 180 → rd good (follow g q) = rd good q := fun c => by
    rcases (Bool.or_eq_true _ _).mp c with c | c
    · exact hS.flip c
    · exact qL.2 c
  refine ⟨fun t ht => ?_, flip⟩
  have hS := hS.legal
  unfold Spec.pts at ht
  have t180 : t < 180 := by
    rcases List.mem_append.1 ht with a | a
    · rcases List.mem_append.1 a with a | a
      · exact lH t a
      · exact lL t a
    · exact lB t a
  have at' : AtHome s g t := by
    rcases List.mem_append.1 ht with a | a
    · rcases List.mem_append.1 a with a | a
      · exact qH t a
      · exact qL.1 t a
    · exact qB t a
  have r : follow g t = t := by
    rcases at' with a | ⟨⟨a1, a2⟩, a3⟩
    · exact a
    · have f := flip a1 t t180
      have m := good_mate hg t180 (by omega)
      rw [a3] at f; omega
  exact ⟨r, by rw [follow_mate hS t180, r]⟩

/-- After a stage, the next one can start. -/
theorem next_state {F u} (hn : nextOK s F u = true) {g} (hS : State good s.F s.u g)
    (h : (∀ t ∈ s.pts, follow g t = t ∧ follow g (rd MT t) = rd MT t) ∧ ((s.u || s.fl) = true → ∀ q, q < 180 → rd good (follow g q) = rd good q)) : State good F u g := by
  unfold nextOK at hn
  rw [Bool.and_eq_true, List.all_eq_true] at hn
  refine ⟨hS.legal, fun q hq => ?_, fun c => h.2 ?_⟩
  · have := hn.1 q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, contains_iff] at this
    obtain ⟨q180, (a | a) | a⟩ := this
    · exact hS.fix q a
    · exact (h.1 q a).1
    · have := (h.1 _ a).2
      rw [(mate_spec q180).2.1] at this; exact this
  · have := hn.2
    rw [c, Bool.not_true, Bool.false_or] at this; exact this
end

/-! ## The runs -/
theorem persistent {α : Type} (a : α) : Runtime.markPersistent a = a := rfl
theorem levels_size {S V M lo} : ∀ n t Bs L, (levels S V M lo n t Bs L).size = L.size + n + 1
  | 0, _, _, L => by unfold levels; rw [Array.size_push]
  | n + 1, t, Bs, L => by unfold levels; dsimp only; rw [levels_size n, Array.size_push]; omega

theorem link_ok {good s1 s2 F u T d n1 lo n2 tries c e} (h1 : specOK good s1 = true) (h2 : specOK good s2 = true) (k1 : nextOK s1 s2.F s2.u = true) (k2 : nextOK s2 F u = true)
    (c2 : Cap good s2.F s2.u c) (c3 : Cap good F u e) (hd : d + c ≤ T + e) (run : link good s1 s2 T d n1 lo n2 tries = true) : Cap good s1.F s1.u (T + e) := by
  obtain ⟨M, m1, m2⟩ := model_of h1
  obtain ⟨N, n1', n2'⟩ := model_of h2
  intro g hg
  unfold link at run
  dsimp only at run
  simp only [persistent] at run
  generalize hD : allLevels (s1.stage good) (valid (s1.stage good)) (moves (s1.stage good) s1.gens) 0 n1 = D at run
  have lD : ∀ i, M.LevelOK i (D.getD i #[]) := fun i => by rw [← hD]; exact M.allLevels m1 i
  generalize hL0 : allLevels (s2.stage good) (valid (s2.stage good)) (moves (s2.stage good) s2.gens) lo n2 = L0 at run
  have lL0 : ∀ i, N.LevelOK i (L0.getD i #[]) := fun i => by rw [← hL0]; exact N.allLevels n1' i
  have sL0 : L0.size = n2 + 1 := by rw [← hL0]; unfold allLevels; rw [levels_size]; show 0 + n2 + 1 = _; omega
  generalize hL : upto (fun _ L => L.push (L.getD n2 #[])) (T - n2) 0 L0 = L at run
  have lL : ∀ i, N.LevelOK i (L.getD i #[]) := by
    have := upto_ind (f := fun _ (L : Array Level) => L.push (L.getD n2 #[])) (fun j (L : Array Level) => L.size = n2 + 1 + j ∧ ∀ i, N.LevelOK i (L.getD i #[])) (r := T - n2) (i := 0) (a := L0)
      ⟨sL0, lL0⟩ (fun j L _ _ ⟨a, b⟩ => ⟨by rw [Array.size_push, a]; omega, fun i => by
        rw [getD_push]
        split
        · next c => exact fun g hg h => (b n2 g hg h).mono (by omega)
        · exact b i⟩)
    rw [hL] at this; exact this.2
  have hx := M.H.lt g hg; have hy := M.L.lt g hg
  -- a short way through the first stage
  by_cases q : M.Bit (D.getD d #[]) g
  · obtain ⟨v, v1, v2, v3⟩ := lD d g hg q
    have s := hg.append v1
    obtain ⟨w, w1, w2, w3⟩ := c2 _ (next_state k1 s (m2 _ s v3))
    exact ⟨v ++ w, v1.legal.append w1, by rw [List.length_append]; omega, by rw [← List.append_assoc]; exact w3⟩
  -- otherwise it was searched
  have cell := mul_add_lt hx hy
  generalize hi : M.x g * (s1.stage good).L.N + M.y g = i at cell
  have r := below_iff.1 run (i % 1024) (Nat.mod_lt _ (by decide))
  rw [getD_tasks (Nat.mod_lt _ (by decide))] at r
  have r := below_iff.1 r (i / 1024) (by omega)
  rw [show i / 1024 * 1024 + i % 1024 = i by omega, if_pos cell, ← hi, mul_add_div' hy, mul_add_mod' hy] at r
  have one := bits_ok r (M.z g) (by
    rw [Nat.testBit_xor]
    have v := M.valid hg
    unfold Model.Bit at v q
    rw [v, (Bool.not_eq_true _).mp q]; rfl)
  let X : Ctx := ⟨s1.stage good, s2.stage good, s1.gens, moves (s1.stage good) s1.gens, D, L, T, tries⟩
  obtain ⟨v, v1, v2, v3, v4⟩ := single_ok (X := X) (g := g) M N (fun g hS h => next_state k1 hS (m2 g hS h)) m1 lL (fun t ht => by
    rw [size_tasks] at ht; rw [getD_tasks ht]) hg one
  obtain ⟨w, w1, w2, w3⟩ := c3 _ (next_state k2 v3 (n2' _ v3 v4))
  have v2 : v.length ≤ T := v2
  exact ⟨v ++ w, v1.append w1, by rw [List.length_append]; omega, by rw [← List.append_assoc]; exact w3⟩

theorem full_ok {good s F u n e} (h : specOK good s = true) (k : nextOK s F u = true) (c : Cap good F u e) (run : full good s n = true) : Cap good s.F s.u (n + e) := by
  obtain ⟨M, m1, m2⟩ := model_of h
  intro g hg
  unfold full at run
  dsimp only at run
  simp only [persistent] at run
  have r := (beq_iff_eq _ _).1 (below_iff.1 (below_iff.1 run _ (M.H.lt g hg)) _ (M.L.lt g hg))
  have b := M.valid hg
  unfold Model.Bit at b
  rw [r] at b
  obtain ⟨v, v1, v2, v3⟩ := M.allLevels m1 n g hg b
  have s := hg.append v1
  obtain ⟨w, w1, w2, w3⟩ := c _ (next_state k s (m2 _ s v3))
  exact ⟨v ++ w, v1.legal.append w1, by rw [List.length_append]; omega, by rw [← List.append_assoc]; exact w3⟩
theorem end_cap {good vals ix F a0 b0 a1 b1 a2 b2} (ok : endOK good vals ix F a0 b0 a1 b1 a2 b2 = true) : Cap good F true 0 :=
  fun g h => ⟨[], Legal.nil, Nat.le_refl _, by rw [List.append_nil]; exact end_home ok h⟩

/-! ## The puzzle -/
def numOf (t : Turn) : Nat := pos' t turns.toList
  where pos' (t : Turn) : List Turn → Nat
    | [] => 0
    | a :: l => if t = a then 0 else pos' t l + 1
theorem turns_all : (all.all fun f => below (order f) fun k => k == 0 || (decide (numOf (f, k) < 88) && turns.getD (numOf (f, k)) (0, 0) == (f, k))) = true := by native_decide
theorem turns_on : (below 88 fun m => let t := turns.getD m (0, 0); all.contains t.1 && decide (1 ≤ t.2) && decide (t.2 < order t.1)) = true := by native_decide
theorem table {m q} (hm : m < 88) (hq : q < 180) : rd TM (180 * m + q) = spin (turns.getD m (0, 0)).1 (turns.getD m (0, 0)).2 q := by
  unfold TM
  rw [rd_ofFn (show 180 * m + q < 15840 by omega)]
  dsimp only
  rw [show (180 * m + q) / 180 = m by omega, show (180 * m + q) % 180 = q by omega]
theorem num_spec {t : Turn} (h : t.1 ∈ all ∧ 1 ≤ t.2 ∧ t.2 < order t.1) : numOf t < 88 ∧ turns.getD (numOf t) (0, 0) = t := by
  have := below_iff.1 (List.all_eq_true.1 turns_all t.1 h.1) t.2 h.2.2
  rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this.resolve_left (by omega)
theorem go_append (u v : List Turn) (q) : go (u ++ v) q = go v (go u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons m u ih => exact ih _
theorem go_numbers : ∀ {g : List Turn}, On all g → Legal (g.map numOf) ∧ ∀ q, q < 180 → follow (g.map numOf) q = go g q
  | [], _ => ⟨Legal.nil, fun q _ => follow_nil q⟩
  | t :: g, h => by
    have a := num_spec (h t (List.mem_cons_self _ _))
    obtain ⟨b1, b2⟩ := go_numbers (g := g) fun m hm => h m (List.mem_cons_of_mem _ hm)
    refine ⟨fun m hm => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact a.1
      · exact b1 m hm
    · rw [List.map_cons, follow_cons, b2 _ (turn_spec a.1 hq).1, table a.1 hq, a.2]; rfl
theorem go_words : ∀ {w : List Nat}, Legal w → On all (w.map fun m => turns.getD m (0, 0)) ∧ ∀ q, q < 180 → go (w.map fun m => turns.getD m (0, 0)) q = follow w q
  | [], _ => ⟨fun _ h => absurd h (List.not_mem_nil _), fun q _ => (follow_nil q).symm⟩
  | m :: w, h => by
    obtain ⟨b1, b2⟩ := go_words h.tail
    have t := below_iff.1 turns_on m h.head
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    refine ⟨fun x hx => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨List.mem_of_elem_eq_true t.1.1, t.1.2, t.2⟩
      · exact b1 x hx
    · rw [follow_cons, ← b2 _ (turn_spec h.head hq).1, table h.head hq]; rfl

theorem solvable {good n} (c : Cap good [] false n) : SolvableWithin all all n := by
  intro g hg
  obtain ⟨a, b⟩ := go_numbers hg
  obtain ⟨v, v1, v2, v3⟩ := c (g.map numOf) ⟨a, fun q h => absurd h (List.not_mem_nil _), fun h => absurd h (by decide)⟩
  obtain ⟨w1, w2⟩ := go_words v1
  refine ⟨_, w1, by rw [List.length_map]; exact v2, fun q hq => ?_⟩
  rw [← b q hq, w2 _ (follow_lt a hq), ← follow_append]
  exact v3 q hq
end Tuttminx
