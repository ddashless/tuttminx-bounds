/-!
# The Tuttminx

The solid has 12 pentagons and 20 hexagons. Pentagons are `0` (top), `1 .. 5` (upper ring), `6 .. 10` (lower ring)
and `11` (bottom). Around pentagon `v` lie the pentagons `ring v`, clockwise seen from outside, each across an edge
between two hexagons. The pair `5 * v + i` names three things:
* corner `5 * v + i`: the corner of `v` that points to its `i`-th neighbour;
* edge `60 + 5 * v + i`: the edge between `v` and the hexagon that lies between its `i`-th and `(i+1)`-th neighbours;
* sticker `120 + 5 * v + i`: on that hexagon, the sticker at the edge opposite `v`. That edge joins two hexagons,
  so its piece has two such stickers, and it can be flipped.
Centres do not move. A corner piece, and an edge piece of the first kind, cannot be twisted in place: only one of its
faces is a pentagon, and turns keep it that way. So one number is enough for each of them.
-/
namespace Tuttminx

def ring : Nat → List Nat
  | 0 => [1, 2, 3, 4, 5]
  | 1 => [0, 5, 6, 7, 2]
  | 2 => [0, 1, 7, 8, 3]
  | 3 => [0, 2, 8, 9, 4]
  | 4 => [0, 3, 9, 10, 5]
  | 5 => [0, 4, 10, 6, 1]
  | 6 => [11, 7, 1, 5, 10]
  | 7 => [11, 8, 2, 1, 6]
  | 8 => [11, 9, 3, 2, 7]
  | 9 => [11, 10, 4, 3, 8]
  | 10 => [11, 6, 5, 4, 9]
  | 11 => [10, 9, 8, 7, 6]
  | _ => []

def pos (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: l => if a = b then 0 else pos a l + 1

/-- The pentagon that pair `p` points to. -/
def ahead (p : Nat) : Nat := (ring (p / 5)).getD (p % 5) 0
/-- One step clockwise around the same pentagon. -/
def rot (p : Nat) : Nat := p / 5 * 5 + (p % 5 + 1) % 5
/-- The pair that points back. -/
def back (p : Nat) : Nat := 5 * ahead p + pos (p / 5) (ring (ahead p))
/-- A hexagon lies between three pentagons, so it has three pairs: `p`, `next p` and `next (next p)`. -/
def next (p : Nat) : Nat := 5 * ahead p + pos (ahead (rot p)) (ring (ahead p))
/-- The number of a hexagon is its smallest pair. -/
def hexOf (p : Nat) : Nat := min p (min (next p) (next (next p)))
/-- The other sticker of an edge between two hexagons, both given by their pairs. -/
def other (p : Nat) : Nat := next (rot (rot (rot (back p))))

/-- Turn pentagon `v` clockwise by a fifth. -/
def turnPent (v q : Nat) : Nat :=
  if q < 60 then if q / 5 = v then rot q else q
  else if q < 120 then if (q - 60) / 5 = v then 60 + rot (q - 60) else q
  else q

/-- Turn the hexagon with number `h` by a third, always the same way round. -/
def turnHex (h q : Nat) : Nat :=
  if q < 60 then
    if hexOf q = h then next q
    else if hexOf (back q) = h then back (next (back q))
    else q
  else if q < 120 then if hexOf (q - 60) = h then 60 + next (q - 60) else q
  else if q < 180 then
    if hexOf (q - 120) = h then 120 + next (q - 120)
    else if hexOf (other (q - 120)) = h then 120 + other (next (other (q - 120)))
    else q
  else q

/-- Faces: pentagons are `0 .. 11`, and the hexagon with number `h` is `12 + h`. -/
def turn (f q : Nat) : Nat := if f < 12 then turnPent f q else turnHex (f - 12) q
def order (f : Nat) : Nat := if f < 12 then 5 else 3
def all : List Nat := (List.range 72).filter fun f => f < 12 || hexOf (f - 12) = f - 12

def spin (f : Nat) : Nat → Nat → Nat
  | 0, q => q
  | k + 1, q => turn f (spin f k q)

/-- One move turns a face by any amount. -/
abbrev Turn := Nat × Nat
def go : List Turn → Nat → Nat
  | [], q => q
  | m :: w, q => go w (spin m.1 m.2 q)

/-- Legal moves that turn only the listed faces. -/
def On (F : List Nat) (w : List Turn) : Prop := ∀ m ∈ w, m.1 ∈ F ∧ 1 ≤ m.2 ∧ m.2 < order m.1
/-- `s` solves the position made by `g`. -/
def Solves (g s : List Turn) : Prop := ∀ q, q < 180 → go s (go g q) = q
/-- Every position made by turning the faces `F` can be solved in `n` turns of the faces `M`. -/
def SolvableWithin (F M : List Nat) (n : Nat) : Prop := ∀ g, On F g → ∃ s, On M s ∧ s.length ≤ n ∧ Solves g s

theorem faces_32 : all.length = 32 := by decide
end Tuttminx
