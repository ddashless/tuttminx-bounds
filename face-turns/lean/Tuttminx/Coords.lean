import Tuttminx.Points
/-! # What a coordinate says about a position -/
namespace Tuttminx

/-- `x g` is the value of the coordinate `c` for the position `g`, among the positions in `A`. `pts` are the pieces that
it places, and `Q` is what we know when the coordinate is home. -/
structure Law (A : List Nat → Prop) (c : Crd) (pts : List Nat) (x : List Nat → Nat) (Q : List Nat → Prop) : Prop where
  lt : ∀ g, A g → x g < c.N
  act : ∀ f g h, A g → A h → (∀ q, q < 180 → f (follow g q) = follow h q) → c.act (c.prep f) (x g) = x h
  list : ∀ g, A g → c.places (x g) = pts.map fun t => rd CN (follow g t)
  home : ∀ g, A g → x g = c.home → Q g
theorem Law.places {A c pts x Q} (l : Law A c pts x Q) (g) (h : A g) (p) (hp : p ∈ c.places (x g)) : ∃ t, t ∈ pts ∧ p = rd CN (follow g t) := by
  rw [l.list g h] at hp; obtain ⟨t, a, b⟩ := List.mem_map.1 hp; exact ⟨t, a, b.symm⟩

theorem one_law (A) : Law A one [] (fun _ => 0) (fun _ => True) :=
  ⟨fun _ _ => Nat.one_pos, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => trivial⟩

theorem mul_add_div' {a b c : Nat} (h : b < c) : (a * c + b) / c = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
theorem mul_add_mod' {a b c : Nat} (h : b < c) : (a * c + b) % c = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
theorem mul_add_lt {a b n m : Nat} (h : a < n) (k : b < m) : a * m + b < n * m :=
  calc a * m + b < a * m + m := Nat.add_lt_add_left k _
    _ = (a + 1) * m := (Nat.succ_mul _ _).symm
    _ ≤ n * m := Nat.mul_le_mul_right _ h

theorem prod_law {A c d p1 p2 x1 x2 Q1 Q2} (h1 : Law A c p1 x1 Q1) (h2 : Law A d p2 x2 Q2) (hd : d.home < d.N) :
    Law A (prod c d) (p1 ++ p2) (fun g => x1 g * d.N + x2 g) (fun g => Q1 g ∧ Q2 g) where
  lt g h := mul_add_lt (h1.lt g h) (h2.lt g h)
  act f g h hg hh e := by
    show c.act (c.prep f) ((x1 g * d.N + x2 g) / d.N) * d.N + d.act (d.prep f) ((x1 g * d.N + x2 g) % d.N) = _
    rw [mul_add_div' (h2.lt g hg), mul_add_mod' (h2.lt g hg), h1.act f g h hg hh e, h2.act f g h hg hh e]
  list g hg := by
    show c.places ((x1 g * d.N + x2 g) / d.N) ++ d.places ((x1 g * d.N + x2 g) % d.N) = _
    rw [mul_add_div' (h2.lt g hg), mul_add_mod' (h2.lt g hg), h1.list g hg, h2.list g hg, List.map_append]
  home g hg e := by
    have e : x1 g * d.N + x2 g = c.home * d.N + d.home := e
    have a := congrArg (· / d.N) e; have b := congrArg (· % d.N) e
    dsimp only at a b
    rw [mul_add_div' (h2.lt g hg), mul_add_div' hd] at a
    rw [mul_add_mod' (h2.lt g hg), mul_add_mod' hd] at b
    exact ⟨h1.home g hg a, h2.home g hg b⟩

/-! ## Digits -/
theorem swapDigits_eq {n t F} : ∀ {k v : Nat}, (∀ d ∈ digits n k v, rd t d = F d) → swapDigits n t k v = undigits n ((digits n k v).map F)
  | 0, _, _ => rfl
  | k + 1, v, h => by
    show swapDigits n t k (v / n) * n + rd t (v % n) = undigits n ((digits n k (v / n)).map F) * n + F (v % n)
    rw [swapDigits_eq (k := k) fun d hd => h d (List.mem_cons_of_mem _ hd), h _ (List.mem_cons_self _ _)]
theorem undigits_lt {n} : ∀ {l : List Nat}, (∀ d ∈ l, d < n) → undigits n l < n ^ l.length
  | [], _ => Nat.one_pos
  | d :: l, h => by
    have a := undigits_lt (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show undigits n l * n + d < n ^ (l.length + 1)
    rw [Nat.pow_succ]; exact mul_add_lt a (h d (List.mem_cons_self _ _))
theorem digits_undigits {n} : ∀ {l : List Nat}, (∀ d ∈ l, d < n) → digits n l.length (undigits n l) = l
  | [], _ => rfl
  | d :: l, h => by
    have a := digits_undigits (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have b := h d (List.mem_cons_self _ _)
    show (undigits n l * n + d) % n :: digits n l.length ((undigits n l * n + d) / n) = _
    rw [mul_add_div' b, mul_add_mod' b, a]
theorem contains_iff {l : List Nat} {x} : l.contains x = true ↔ x ∈ l :=
  ⟨List.mem_of_elem_eq_true, List.elem_eq_true_of_mem⟩
theorem distinct_map {f f' : Nat → Nat} : ∀ {l : List Nat}, (∀ s ∈ l, ∀ t ∈ l, f s = f t → f' s = f' t) → distinct (l.map f') = true → distinct (l.map f) = true
  | [], _, _ => rfl
  | d :: l, h, k => by
    simp only [List.map_cons, distinct, Bool.and_eq_true, Bool.not_eq_true'] at k ⊢
    refine ⟨?_, distinct_map (fun s hs t ht => h s (List.mem_cons_of_mem _ hs) t (List.mem_cons_of_mem _ ht)) k.2⟩
    apply (Bool.not_eq_true _).mp
    intro c
    apply (Bool.eq_false_iff.1 k.1)
    rw [contains_iff] at c ⊢
    obtain ⟨t, t1, e⟩ := List.mem_map.1 c
    exact List.mem_map.2 ⟨t, t1, h t (List.mem_cons_of_mem _ t1) d (List.mem_cons_self _ _) e⟩

/-! ## Places -/
/-- The tables of possible places are right for the points of one type outside `F`. -/
def placesOK (F : List Nat) (ty : Nat) (vals ix : Array Nat) (both : Bool) : Bool :=
  (below 180 fun q => q / 60 != ty || F.contains q || (decide (rd ix q < vals.size) && decide (rd vals (rd ix q) < 180) &&
    (rd vals (rd ix q) == q || (both && rd vals (rd ix q) == rd MT q)))) &&
  (!both || below 180 fun q => rd ix (rd MT q) == rd ix q)
def ptsOK (F : List Nat) (ty : Nat) (pts : List Nat) : Bool :=
  pts.all (fun t => decide (t < 180) && t / 60 == ty && !F.contains t) && distinct (pts.map (rd CN))
def closedOK (F : List Nat) : Bool := F.all fun q => decide (q < 180) && F.contains (rd MT q)

section
variable {good : Array Nat} {F : List Nat} {u : Bool}
theorem State.nil : State good F u [] := ⟨Legal.nil, fun q _ => follow_nil q, fun _ q _ => by rw [follow_nil]⟩
theorem State.out {g} (h : State good F u g) (hF : closedOK F = true) {t} (ht : t < 180) (hn : t ∉ F) : follow g t ∉ F := fun c => by
  have a := h.fix _ c
  have := List.all_eq_true.1 hF _ c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [follow_inj h.legal this.1 ht a] at c
  exact hn c

theorem tuple_law {ty vals ix both pts} (hF : closedOK F = true) (hv : placesOK F ty vals ix both = true) (hp : ptsOK F ty pts = true) (hr : rowsOK vals.size pts.length = true) :
    ∃ x, Law (State good F u) (tupleCrd vals ix pts) pts x (fun g => ∀ t ∈ pts, follow g t = t ∨ (both = true ∧ follow g t = rd MT t)) ∧ x [] = (tupleCrd vals ix pts).home := by
  unfold placesOK at hv
  rw [Bool.and_eq_true, below_iff] at hv
  obtain ⟨v1, v2⟩ := hv
  unfold ptsOK at hp
  rw [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨p1, p2⟩ := hp
  have p1 : ∀ t ∈ pts, t < 180 ∧ t / 60 = ty ∧ t ∉ F := fun t ht => by
    have := p1 t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1, this.1.2, fun c => Bool.eq_false_iff.1 this.2 (contains_iff.2 c)⟩
  have v1 : ∀ q, q < 180 → q / 60 = ty → q ∉ F → rd ix q < vals.size ∧ rd vals (rd ix q) < 180 ∧ (rd vals (rd ix q) = q ∨ both = true ∧ rd vals (rd ix q) = rd MT q) := fun q h1 h2 h3 => by
    have := v1 q h1
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with (a | a) | a
    · exact absurd h2 a
    · exact absurd (contains_iff.1 a) h3
    · exact ⟨a.1.1, a.1.2, a.2⟩
  have v2 : both = true → ∀ q, q < 180 → rd ix (rd MT q) = rd ix q := fun b q hq => by
    rw [b, Bool.not_true, Bool.false_or, below_iff] at v2; exact (beq_iff_eq _ _).1 (v2 q hq)
  -- places of tracked pieces
  have at' : ∀ {g}, State good F u g → ∀ t ∈ pts, follow g t < 180 ∧ rd ix (follow g t) < vals.size ∧ rd vals (rd ix (follow g t)) < 180 ∧
      (rd vals (rd ix (follow g t)) = follow g t ∨ both = true ∧ rd vals (rd ix (follow g t)) = rd MT (follow g t)) := fun {g} hg t ht => by
    obtain ⟨a, b, c⟩ := p1 t ht
    exact ⟨follow_lt hg.legal a, v1 _ (follow_lt hg.legal a) ((follow_type hg.legal a).trans b) (hg.out hF a c)⟩
  have cn : ∀ {g}, State good F u g → ∀ t ∈ pts, rd CN (rd vals (rd ix (follow g t))) = rd CN (follow g t) := fun {g} hg t ht => by
    obtain ⟨a, _, _, b | b⟩ := at' hg t ht
    · rw [b]
    · rw [b.2, place_of_mate a]
  let raw := fun (g : List Nat) => pts.map fun t => rd ix (follow g t)
  have len : ∀ g, (raw g).length = pts.length := fun g => List.length_map _ _
  have small : ∀ {g}, State good F u g → ∀ d ∈ raw g, d < vals.size := fun {g} hg d hd => by
    obtain ⟨t, t1, rfl⟩ := List.mem_map.1 hd; exact (at' hg t t1).2.1
  have dist : ∀ {g}, State good F u g → distinct (raw g) = true := fun {g} hg => by
    refine distinct_map (fun s hs t ht e => ?_) p2
    have e := congrArg (fun i => rd CN (rd vals i)) e
    dsimp only at e
    rw [cn hg s hs, cn hg t ht] at e
    have ps := p1 s hs; have pt := p1 t ht
    rcases (mate_spec (follow_lt hg.legal pt.1)).2.2.2.2.2 _ (follow_lt hg.legal ps.1) e with a | a
    · rw [follow_inj hg.legal ps.1 pt.1 a]
    · rw [← follow_mate hg.legal pt.1] at a
      rw [follow_inj hg.legal ps.1 (mate_spec pt.1).1 a, place_of_mate pt.1]
  -- the rank tables
  unfold rowsOK at hr
  dsimp only at hr
  rw [below_iff] at hr
  generalize ht : rows vals.size pts.length = tup at hr
  generalize hk : ranks vals.size pts.length tup = rk at hr
  have back : ∀ {g}, State good F u g → rd rk (undigits vals.size (raw g)) < tup.size ∧ digits vals.size pts.length (rd tup (rd rk (undigits vals.size (raw g)))) = raw g := fun {g} hg => by
    have a := undigits_lt (small hg); have b := digits_undigits (small hg)
    rw [len] at a b
    have := hr _ a
    rw [b, dist hg] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1, by rw [this.2, b]⟩
  have crd : tupleCrd vals ix pts = { N := tup.size
                                      prep := fun f => .leaf (Array.ofFn (n := vals.size) fun d => rd ix (f (rd vals d.val)))
                                      act := fun t v => rd rk (swapDigits vals.size t.arr pts.length (rd tup v))
                                      home := rd rk (undigits vals.size (pts.map (rd ix)))
                                      places := fun v => (digits vals.size pts.length (rd tup v)).map fun d => rd CN (rd vals d) } := by
    subst hk; subst ht; rfl
  have hm : rd rk (undigits vals.size (raw [])) = rd rk (undigits vals.size (pts.map (rd ix))) := by
    show rd rk (undigits vals.size (pts.map fun t => rd ix (follow [] t))) = _
    simp only [follow_nil]
  rw [crd]
  refine ⟨fun g => rd rk (undigits vals.size (raw g)), ⟨fun g hg => (back hg).1, fun f g h hg hh e => ?_, fun g hg => ?_, fun g hg e t ht => ?_⟩, hm⟩
  · show rd rk (swapDigits _ (Array.ofFn (n := vals.size) fun d => rd ix (f (rd vals d.val))) _ _) = _
    rw [swapDigits_eq (F := fun d => rd ix (f (rd vals d))) (fun d hd => by rw [(back hg).2] at hd; exact rd_ofFn (small hg d hd)), (back hg).2, List.map_map]
    congr 2
    apply List.map_congr_left
    intro t ht
    show rd ix (f (rd vals (rd ix (follow g t)))) = rd ix (follow h t)
    have pt := p1 t ht
    obtain ⟨a, _, _, b | b⟩ := at' hg t ht
    · rw [b, e t pt.1]
    · rw [b.2, ← follow_mate hg.legal pt.1, e _ (mate_spec pt.1).1, follow_mate hh.legal pt.1, v2 b.1 _ (follow_lt hh.legal pt.1)]
  · dsimp only
    rw [(back hg).2, List.map_map]
    exact List.map_congr_left fun t t1 => cn hg t t1
  · dsimp only at e
    rw [← hm] at e
    have r := congrArg (fun v => digits vals.size pts.length (rd tup v)) e
    dsimp only at r
    rw [(back hg).2, (back State.nil).2] at r
    have r : rd ix (follow g t) = rd ix (follow [] t) := by
      have := List.map_inj_left.1 r t ht; exact this
    have pt := p1 t ht
    cases both with
    | false =>
      left
      have a := (at' hg t ht).2.2.2.resolve_right (fun c => by simp at c)
      have b := (at' State.nil t ht).2.2.2.resolve_right (fun c => by simp at c)
      rw [← a, r, b, follow_nil]
    | true =>
      have a := cn hg t ht
      rw [r, cn State.nil t ht, follow_nil] at a
      exact ((mate_spec pt.1).2.2.2.2.2 _ (follow_lt hg.legal pt.1) a.symm).imp id fun c => ⟨rfl, c⟩
end
end Tuttminx
