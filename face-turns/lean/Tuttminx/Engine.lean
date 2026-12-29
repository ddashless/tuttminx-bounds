import Tuttminx.Defs
/-! # The linked search

One link joins two stages. The first stage brings home some more pieces, the second one the pieces after them.
A position of a stage is given by the places of the pieces that the stage has to bring home. It is split in three
numbers: `h` and `l` name a word, and `b` names a bit in that word. A level is a set of positions, stored as `level[h][l]`. -/
namespace Tuttminx
set_option compiler.extract_closed false

/-- `f (n - 1) (... (f 0 a))` -/
@[specialize] def loop {α : Type} (f : Nat → α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f n (loop f n a)
/-- `f (i + r - 1) (... (f i a))`, for long loops -/
@[specialize] def upto {α : Type} (f : Nat → α → α) : (r i : Nat) → α → α
  | 0, _, a => a
  | r + 1, i, a => upto f r (i + 1) (f i a)
/-- Does `p` hold for all numbers below `n`? -/
@[specialize] def below : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && below n p
@[inline] def rd (A : Array Nat) (i : Nat) : Nat := A.getD i 0

/-- Powers of two from a table: shifts of `Nat` are slow in compiled Lean. -/
def pows : Array Nat := #[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 137438953472, 274877906944, 549755813888, 1099511627776, 2199023255552, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 281474976710656, 562949953421312, 1125899906842624, 2251799813685248, 4503599627370496, 9007199254740992, 18014398509481984, 36028797018963968, 72057594037927936, 144115188075855872, 288230376151711744, 576460752303423488, 1152921504606846976, 2305843009213693952]
@[inline] def pow2 (i : Nat) : Nat := if i < 62 then rd pows i else 2 ^ i

/-! ## Turns -/
/-- The 88 turns. -/
def turns : Array Turn := (all.bind fun f => (List.range (order f - 1)).map fun k => (f, k + 1)).toArray
/-- Point `q` goes to entry `180 * m + q` under turn number `m`. -/
def TM : Array Nat := Array.ofFn (n := 15840) fun i => let t := turns.getD (i.val / 180) (0, 0); spin t.1 t.2 (i.val % 180)
def followIn (T : Array Nat) : List Nat → Nat → Nat
  | [], q => q
  | m :: w, q => followIn T w (rd T (180 * m + q))
/-- Where a point goes along a sequence of turn numbers. -/
def follow (w : List Nat) (q : Nat) : Nat := followIn TM w q
/-- The other sticker of an edge between two hexagons; other points are alone. -/
def mate (q : Nat) : Nat := if q < 120 then q else 120 + other (q - 120)
def MT : Array Nat := Array.ofFn (n := 180) fun q => mate q.val
/-- The place of a point: for an edge between two hexagons, its smaller sticker. -/
def CN : Array Nat := Array.ofFn (n := 180) fun q => min q.val (mate q.val)
/-- One reference sticker of every edge between two hexagons: turns of the last eight faces never change it. Set in `Data`. -/
def isGood (good : Array Nat) (q : Nat) : Bool := rd good q == 1

/-! ## One coordinate: the places of a few pieces of one type, or the flips of some edges -/
inductive Tab
  | leaf (t : Array Nat)
  | node (a b : Tab)
instance : Inhabited Tab := ⟨.leaf #[]⟩
@[inline] def Tab.arr : Tab → Array Nat
  | .leaf t => t
  | .node _ _ => #[]
structure Crd where
  N : Nat
  /-- a table made from a map of points -/
  prep : (Nat → Nat) → Tab
  /-- what the map does, by its table -/
  act : Tab → Nat → Nat
  home : Nat
  /-- places in use -/
  places : Nat → List Nat
instance : Inhabited Crd := ⟨⟨1, fun _ => .leaf #[], fun _ _ => 0, 0, fun _ => []⟩⟩

/-- Digits base `n`, last one first. -/
def digits (n : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => v % n :: digits n k (v / n)
def undigits (n : Nat) : List Nat → Nat
  | [] => 0
  | d :: l => undigits n l * n + d
/-- Look every digit up in `t`. -/
def swapDigits (n : Nat) (t : Array Nat) : (k v : Nat) → Nat
  | 0, _ => 0
  | k + 1, v => swapDigits n t k (v / n) * n + rd t (v % n)
def distinct : List Nat → Bool
  | [] => true
  | d :: l => !l.contains d && distinct l

/-- All rows of `k` different digits, and the number of each. -/
def rows (n k : Nat) : Array Nat := upto (fun v A => if distinct (digits n k v) then A.push v else A) (n ^ k) 0 #[]
def ranks (n k : Nat) (tup : Array Nat) : Array Nat := upto (fun r A => A.setD (rd tup r) r) tup.size 0 (mkArray (n ^ k) tup.size)
def rowsOK (n k : Nat) : Bool :=
  let tup := rows n k; let rk := ranks n k tup
  below (n ^ k) fun v => !distinct (digits n k v) || (decide (rd rk v < tup.size) && rd tup (rd rk v) == v)
/-- The places of the pieces `pts`. `vals` lists the possible places and `ix` finds them. -/
def tupleCrd (vals ix : Array Nat) (pts : List Nat) : Crd :=
  let n := vals.size; let k := pts.length
  let tup := rows n k; let rk := ranks n k tup
  { N := tup.size
    prep := fun f => .leaf (Array.ofFn (n := n) fun d => rd ix (f (rd vals d.val)))
    act := fun t v => rd rk (swapDigits n t.arr k (rd tup v))
    home := rd rk (undigits n (pts.map (rd ix)))
    places := fun v => (digits n k (rd tup v)).map fun d => rd CN (rd vals d) }

/-- Image of the first `k` flips. The edges are given by their reference stickers `vals`. -/
def flips (good vals ix : Array Nat) (f : Nat → Nat) : (k fl : Nat) → Nat
  | 0, _ => 0
  | k + 1, fl => flips good vals ix f k fl ^^^ (((fl >>> k) + rd good (f (rd vals k)) + 1) % 2) <<< rd ix (f (rd vals k))
/-- The same by tables. -/
def flipsBy (t s : Array Nat) : (k fl : Nat) → Nat
  | 0, _ => 0
  | k + 1, fl => flipsBy t s k fl ^^^ ((fl / pow2 k + rd s k + 1) % 2) * pow2 (rd t k)
def parityBy : (k fl : Nat) → Nat
  | 0, _ => 0
  | k + 1, fl => (parityBy k fl + fl / pow2 k) % 2
def parity : (k fl : Nat) → Nat
  | 0, _ => 0
  | k + 1, fl => (parity k fl + (fl >>> k)) % 2
/-- Flips of the first `k + 1` edges in `vals`; the last flip follows from the others. -/
def flipCrd (good vals ix : Array Nat) (k : Nat) : Crd :=
  { N := 2 ^ k
    prep := fun f => .node (.leaf (Array.ofFn (n := k + 1) fun j => rd ix (f (rd vals j.val)))) (.leaf (Array.ofFn (n := k + 1) fun j => rd good (f (rd vals j.val))))
    act := fun t v => match t with
      | .node a b => flipsBy a.arr b.arr (k + 1) (v + pow2 k * parityBy k v) % pow2 k
      | .leaf _ => 0
    home := 0
    places := fun _ => [] }

def prod (c d : Crd) : Crd :=
  { N := c.N * d.N
    prep := fun f => .node (c.prep f) (d.prep f)
    act := fun t v => match t with
      | .node a b => c.act a (v / d.N) * d.N + d.act b (v % d.N)
      | .leaf _ => 0
    home := c.home * d.N + d.home
    places := fun v => c.places (v / d.N) ++ d.places (v % d.N) }
def one : Crd := ⟨1, fun _ => .leaf #[], fun _ _ => 0, 0, fun _ => []⟩

/-! ## Stages -/
/-- What describes a stage. -/
structure Spec where
  /-- points that are home already -/
  F : List Nat
  /-- edges are not flipped -/
  u : Bool
  /-- this stage brings the flips home -/
  fl : Bool
  /-- detours of three and of four turns, each turn as one letter -/
  g3 : String
  g4 : String
  /-- pieces to bring home -/
  H : List (List Nat)
  L : List (List Nat)
  B : List (List Nat)
def letter (c : Char) : Nat := if c.toNat < 92 then c.toNat - 35 else c.toNat - 36
def chop (n : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | r + 1, l => if l.isEmpty then [] else l.take n :: chop n r (l.drop n)
def words (n : Nat) (s : String) : List (List Nat) := let l := s.toList.map letter; chop n l.length l
/-- Turns that leave the finished points alone. -/
def Spec.turnsOf (s : Spec) : List Nat := (List.range 88).filter fun m => s.F.all fun q => rd TM (180 * m + q) == q
def Spec.gens (s : Spec) : Array (List Nat) := (s.turnsOf.map ([·]) ++ words 3 s.g3 ++ words 4 s.g4).toArray

def Spec.places (good : Array Nat) (s : Spec) (ty : Nat) : Array Nat :=
  ((List.range 60).filterMap fun i => let q := 60 * ty + i
    if s.F.contains q then none else if ty == 2 && (s.u || s.fl) && rd good q == 0 then none else some q).toArray
def indexOf (vals : Array Nat) (both : Bool) : Array Nat :=
  let A := loop (fun i A => A.setD (rd vals i) i) vals.size (mkArray 180 vals.size)
  if both then loop (fun i A => A.setD (rd MT (rd vals i)) i) vals.size A else A
def Spec.crd (good : Array Nat) (s : Spec) (pts : List Nat) : Crd :=
  let ty := pts.headD 0 / 60
  let v := s.places good ty
  tupleCrd v (indexOf v (ty == 2 && (s.u || s.fl))) pts
def Spec.crds (good : Array Nat) (s : Spec) (l : List (List Nat)) : Crd :=
  match l with
  | [] => one
  | [p] => s.crd good p
  | p :: l => l.foldl (fun c p => prod c (s.crd good p)) (s.crd good p)

/-- Reference stickers of all edges, those that are not home first. -/
def Spec.edges (good : Array Nat) (s : Spec) : Array Nat := s.places good 2 ++ ((List.range 180).filter fun q => rd good q == 1 && s.F.contains q).toArray
def Spec.flip (good : Array Nat) (s : Spec) : Crd := let v := s.edges good; flipCrd good v (indexOf v true) ((s.places good 2).size - 1)

/-- A stage ready for use. -/
structure Stage where
  H : Crd
  L : Crd
  B : Crd
def Spec.stage (good : Array Nat) (s : Spec) : Stage :=
  let L := s.crds good s.L
  { H := s.crds good s.H
    L := if s.fl then prod L (s.flip good) else L
    B := s.crds good s.B }

/-! ## Words of bits -/
/-- Table for `pull`: ten blocks of 64 entries. Entry `v` of block `k` collects the `i < n` whose image is a set bit of `v` in block `k`. -/
def pullTab (g : Nat → Nat) (n : Nat) : Array Nat :=
  let one := loop (fun i (A : Array Nat) => A.modify (g i) (· ||| pow2 i)) n (mkArray 60 0)
  let rec block (k : Nat) : (r v : Nat) → Array Nat → Array Nat
    | 0, _, A => A
    | r + 1, v, A =>
      let x := if v = 0 then 0 else
        let j := v.log2
        rd A (64 * k + (v - pow2 j)) ||| rd one (6 * k + j)
      block k r (v + 1) (A.push x)
  loop (fun k A => block k 64 0 A) 10 (Array.mkEmpty 640)
/-- Bit `i` of the result is bit `g i` of `w`. -/
def pull (T : Array Nat) : (r k w : Nat) → Nat → Nat
  | 0, _, _, x => x
  | r + 1, k, w, x => if w = 0 then x else pull T r (k + 64) (w / 64) (x ||| rd T (k + (w &&& 63)))

abbrev Level := Array (Array Nat)
@[inline] def seg (B : Level) (h : Nat) : Array Nat := B.getD h #[]
def tasks {α : Type} [Inhabited α] (n : Nat) (f : Nat → α) : Array α :=
  (Array.ofFn (n := n) fun i => Task.spawn fun _ => f i.val).map Task.get

def clash (a b : List Nat) : Bool := a.any fun p => b.contains p
/-- Bits of places that are taken. -/
def taken (c B : Crd) : Array Nat := Array.ofFn (n := c.N) fun v => let p := c.places v; loop (fun b w => if clash p (B.places b) then w ||| pow2 b else w) B.N 0
/-- All bits that belong to real placements. -/
def valid (S : Stage) : Level :=
  let tH := taken S.H S.B; let tL := taken S.L S.B; let full := 2 ^ S.B.N - 1
  let pL := Array.ofFn (n := S.L.N) fun l => S.L.places l.val
  let dL := Array.ofFn (n := S.L.N) fun l => distinct (S.L.places l.val)
  tasks S.H.N fun h => let p := S.H.places h; let t := rd tH h; let dH := distinct p
    Array.ofFn (n := S.L.N) fun l => if !dH || !dL.getD l.val true || clash p (pL.getD l.val []) then 0 else full ^^^ (t ||| rd tL l.val)
def start (S : Stage) : Level :=
  Array.ofFn (n := S.H.N) fun h => if h.val = S.H.home then Array.ofFn (n := S.L.N) fun l => if l.val = S.L.home then pow2 S.B.home else 0 else #[]

/-- What a turn or a detour does to a stage. -/
structure Move where
  c : Nat
  h : Array Nat
  l : Array Nat
  b : Array Nat
  p : Array Nat
instance : Inhabited Move := ⟨⟨0, #[], #[], #[], #[]⟩⟩
def tabOf (f : Nat → Nat) : Array Nat := Array.ofFn (n := 180) fun q => f q.val
def moves (S : Stage) (g : Array (List Nat)) : Array Move := tasks g.size fun j =>
  let w := g.getD j []; let f := rd (tabOf (follow w))
  let tH := S.H.prep f; let tL := S.L.prep f; let tB := S.B.prep f
  let b := Array.ofFn (n := S.B.N) fun v => S.B.act tB v.val
  { c := w.length
    h := Array.ofFn (n := S.H.N) fun v => S.H.act tH v.val
    l := Array.ofFn (n := S.L.N) fun v => S.L.act tL v.val
    b := b, p := pullTab (rd b) S.B.N }

/-- Places in a row that are not full yet. -/
def todo (V out : Array Nat) : (r l : Nat) → Array Nat → Array Nat
  | 0, _, A => A
  | r + 1, l, A => todo V out r (l + 1) (if rd V l = rd out l then A else A.push l)
/-- Use one move on the listed places of a row. -/
def rowMove (B l p td : Array Nat) : (r i : Nat) → Array Nat → Array Nat
  | 0, _, out => out
  | r + 1, i, out =>
    let x := rd td i
    let w := rd B (rd l x)
    if w = 0 then rowMove B l p td r (i + 1) out else rowMove B l p td r (i + 1) (out.setD x (pull p 10 0 w (rd out x)))
/-- `Bs[c]` is the level from which a move of cost `c` leads to the new one. -/
def rowMoves (Bs : Array Level) (M : Array Move) (h : Nat) (td : Array Nat) : (r j : Nat) → Array Nat → Array Nat
  | 0, _, out => out
  | r + 1, j, out =>
    if M.size ≤ j then out else
    let m := M.getD j default
    let B := seg (Bs.getD m.c #[]) (rd m.h h)
    rowMoves Bs M h td r (j + 1) (if B.size = 0 then out else rowMove B m.l m.p td td.size 0 out)
def rowBlocks (Bs : Array Level) (M : Array Move) (V : Array Nat) (h NL : Nat) : (r j : Nat) → Array Nat → Array Nat
  | 0, _, out => out
  | r + 1, j, out =>
    let td := todo V out NL 0 #[]
    if td.size = 0 then out else rowBlocks Bs M V h NL r (j + 64) (rowMoves Bs M h td 64 j out)
/-- One more turn. -/
def spread (S : Stage) (V : Level) (M : Array Move) (Bs : Array Level) : Level :=
  let old := Bs.getD 1 #[]
  tasks S.H.N fun h =>
    let o := seg old h
    let o := if o.size = 0 then mkArray S.L.N 0 else o
    let o := rowBlocks Bs M (seg V h) h S.L.N ((M.size + 63) / 64) 0 o
    if o.any (· != 0) then o else #[]
/-- Levels `t, t + 1, ...`; those below `lo` are not kept. `Bs[c]` is level `t + 1 - c`. -/
def levels (S : Stage) (V : Level) (M : Array Move) (lo : Nat) : (n t : Nat) → (Bs : Array Level) → Array Level → Array Level
  | 0, _, Bs, L => L.push (Bs.getD 1 #[])
  | n + 1, t, Bs, L =>
    let L := L.push (if t < lo then #[] else Bs.getD 1 #[])
    let N := spread S V M Bs
    levels S V M lo n (t + 1) #[#[], N, Bs.getD 1 #[], Bs.getD 2 #[], Bs.getD 3 #[]] L
def allLevels (S : Stage) (V : Level) (M : Array Move) (lo n : Nat) : Array Level := levels S V M lo n 0 #[#[], start S, #[], #[], #[]] #[]
/-! ## The second stage: positions that are still open -/
/-- Rows and their words. -/
structure Open where
  ix : Array Nat
  w : Array Nat
def noOpen : Open := ⟨#[], #[]⟩
instance : Inhabited Open := ⟨noOpen⟩
def openRow (V B : Array Nat) (base : Nat) : (r l : Nat) → Open → Open
  | 0, _, R => R
  | r + 1, l, ⟨ix, w⟩ =>
    let x := rd V l ^^^ rd B l
    openRow V B base r (l + 1) (if x = 0 then ⟨ix, w⟩ else ⟨ix.push (base + l), w.push x⟩)
def openOf (S : Stage) (V B : Level) : Open := upto (fun h R => openRow (seg V h) (seg B h) (h * S.L.N) S.L.N 0 R) S.H.N 0 noOpen

/-- Clear the bits `i` of `w` for which bit `g i` of `u` is set. -/
def clearBits (g : Nat → Nat) (u : Nat) : (r : Nat) → (rest w : Nat) → Nat
  | 0, _, w => w
  | r + 1, rest, w => if rest = 0 then w else
    let i := rest.log2
    clearBits g u r (rest - pow2 i) (if u / pow2 (g i) % 2 = 1 then w ^^^ pow2 i else w)
/-- Keep only the positions that a map does not bring into `B`. The map is given by tables. -/
def keepBig (NL : Nat) (B : Level) (fh fl T : Array Nat) (ix w : Array Nat) : (r j h0 : Nat) → (s0 : Array Nat) → Open → Open
  | 0, _, _, _, R => R
  | r + 1, j, h0, s0, ⟨ix', w'⟩ =>
    let i := rd ix j; let x := rd w j
    let h := i / NL
    let s := if h = h0 then s0 else seg B (rd fh h)
    let u := rd s (rd fl (i % NL))
    let y := if u = 0 then x else x &&& (x ^^^ pull T 10 0 u 0)
    keepBig NL B fh fl T ix w r (j + 1) h s (if y = 0 then ⟨ix', w'⟩ else ⟨ix'.push i, w'.push y⟩)
/-- The same without tables. -/
def keepSmall (S : Stage) (B : Level) (tH tL : Tab) (fb : Array Nat) (ix w : Array Nat) : (r j : Nat) → Open → Open
  | 0, _, R => R
  | r + 1, j, ⟨ix', w'⟩ =>
    let i := rd ix j; let x := rd w j
    let u := rd (seg B (S.H.act tH (i / S.L.N))) (S.L.act tL (i % S.L.N))
    let y := clearBits (rd fb) u 64 x x
    keepSmall S B tH tL fb ix w r (j + 1) (if y = 0 then ⟨ix', w'⟩ else ⟨ix'.push i, w'.push y⟩)

/-! ## The first stage: words that solve it -/
structure Ctx where
  S : Stage
  P : Stage
  g : Array (List Nat)
  M : Array Move
  /-- levels of the first stage, only used to find words -/
  D : Array Level
  /-- levels of the second stage -/
  L : Array Level
  T : Nat
  tries : Nat

@[inline] def inside (B : Level) (h l b : Nat) : Bool := rd (seg B h) l / pow2 b % 2 == 1
@[inline] def nextSeed (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648
/-- First move, counting from `j`, that leads to a position solvable in the rest of `n` turns. -/
def pick (M : Array Move) (D : Array Level) (n h l b : Nat) : (r j : Nat) → Option Nat
  | 0, _ => none
  | r + 1, j =>
    let j := if j < M.size then j else 0
    let m := M.getD j default
    if m.c ≤ n && inside (D.getD (n - m.c) #[]) (rd m.h h) (rd m.l l) (rd m.b b) then some j else pick M D n h l b r (j + 1)
/-- A random way home in `n` turns, last move first. -/
def walk (X : Ctx) : (r n h l b s : Nat) → List Nat → Option (List Nat)
  | 0, _, _, _, _, _, _ => none
  | r + 1, n, h, l, b, s, p =>
    if n = 0 then some p else
    match pick X.M X.D n h l b X.M.size (s / 65536 % X.M.size) with
    | none => none
    | some j => let m := X.M.getD j default
      walk X r (n - m.c) (rd m.h h) (rd m.l l) (rd m.b b) (nextSeed s) (j :: p)
def wordOf (g : Array (List Nat)) (p : List Nat) : List Nat := p.foldl (fun w j => g.getD j [] ++ w) []

/-- Does the map bring the pieces of the first stage home? -/
def solves (S : Stage) (f : Nat → Nat) (h l b : Nat) : Bool := S.H.act (S.H.prep f) h == S.H.home && S.L.act (S.L.prep f) l == S.L.home && S.B.act (S.B.prep f) b == S.B.home
def invTab (w : List Nat) : Array Nat := loop (fun q A => A.setD (follow w q) q) 180 (mkArray 180 0)
/-- Use the word `w` on the open positions; `iv` undoes the first word. -/
def leaf (X : Ctx) (iv : Array Nat) (h l b : Nat) (w : List Nat) (R : Open) : Open :=
  let U := tabOf (follow w)
  if !(solves X.S (rd U) h l b && decide (w.length ≤ X.T)) then R else
  let B := X.L.getD (X.T - w.length) #[]
  let f := fun q => rd U (rd iv q)
  let tH := X.P.H.prep f; let tL := X.P.L.prep f; let tB := X.P.B.prep f
  let fb := Array.ofFn (n := X.P.B.N) fun v => X.P.B.act tB v.val
  if R.ix.size > X.P.H.N + X.P.L.N then
    let fh := Array.ofFn (n := X.P.H.N) fun v => X.P.H.act tH v.val
    keepBig X.P.L.N B fh (Array.ofFn (n := X.P.L.N) fun v => X.P.L.act tL v.val) (pullTab (rd fb) X.P.B.N) R.ix R.w R.ix.size 0 0 (seg B (rd fh 0)) noOpen
  else keepSmall X.P B tH tL fb R.ix R.w R.ix.size 0 noOpen
/-- Try random words, first of the least length `a`, then longer ones, until nothing is open. -/
def search (X : Ctx) (iv : Array Nat) (a h l b : Nat) : (r n s : Nat) → Open → Open
  | 0, _, _, R => R
  | r + 1, n, s, R => if R.ix.size = 0 then R else
    let e := if n < 8 then 0 else s / 65536 % (min 5 (2 + n / 8))
    let s := nextSeed s
    let R := match walk X (a + e + 1) (a + e) h l b s [] with
      | none => R
      | some p => leaf X iv h l b (wordOf X.g p) R
    search X iv a h l b r (n + 1) (nextSeed (s + 7 * n)) R
/-- Depth of a position of the first stage. -/
def depth (D : Array Level) (h l b : Nat) : (r a : Nat) → Nat
  | 0, a => a
  | r + 1, a => if inside (D.getD a #[]) h l b then a else depth D h l b r (a + 1)
/-- Words for one position of the first stage. `O[t]` lists the positions of the second stage that are not in level `lo + t`. -/
def single (X : Ctx) (O : Array Open) (lo h l b : Nat) : Bool :=
  let a := depth X.D h l b X.D.size 0
  match walk X (a + 1) a h l b (nextSeed (h * 7919 + l * 104729 + b)) [] with
  | none => false
  | some p =>
    let w := wordOf X.g p
    solves X.S (rd (tabOf (follow w))) h l b && decide (w.length ≤ a ∧ a + lo ≤ X.T ∧ X.T - a - lo < O.size) &&
    (search X (invTab w) a h l b X.tries 0 (nextSeed (l * 7919 + h * 104729 + b)) (O.getD (X.T - a - lo) noOpen)).ix.size == 0
/-- All positions of a word. -/
def bits (p : Nat → Bool) : (r w : Nat) → Bool
  | 0, w => w == 0
  | r + 1, w => if w = 0 then true else let i := w.log2; p i && bits p r (w - pow2 i)

/-- One link: every position of the first stage is either solved in at most `d` turns, or it has words that together bring
all positions of the second stage home within `T` turns. The first stage has at most `n1` levels, the second `n2`. -/
def link (good : Array Nat) (s1 s2 : Spec) (T d n1 lo n2 tries : Nat) : Bool :=
  let S := Runtime.markPersistent (s1.stage good); let P := Runtime.markPersistent (s2.stage good)
  let V := Runtime.markPersistent (valid S); let W := Runtime.markPersistent (valid P)
  let g := Runtime.markPersistent s1.gens
  let M := Runtime.markPersistent (moves S g)
  let D := Runtime.markPersistent (allLevels S V M 0 n1)
  let L := Runtime.markPersistent (allLevels P W (Runtime.markPersistent (moves P s2.gens)) lo n2)
  let L := Runtime.markPersistent (upto (fun _ L => L.push (L.getD n2 #[])) (T - n2) 0 L)
  let O := Runtime.markPersistent (tasks (T + 1 - lo) fun t => openOf P W (L.getD (lo + t) #[]))
  let X := Runtime.markPersistent (Ctx.mk S P g M D L T tries)
  let E := D.getD d #[]
  let R := tasks 1024 fun k => below (S.H.N * S.L.N / 1024 + 1) fun j =>
    let i := j * 1024 + k; let h := i / S.L.N; let l := i % S.L.N
    if i < S.H.N * S.L.N then bits (single X O lo h l) 64 (rd (seg V h) l ^^^ rd (seg E h) l) else true
  below 1024 fun k => R.getD k false
/-- Is every position of the stage solved in at most `n` turns? -/
def full (good : Array Nat) (s : Spec) (n : Nat) : Bool :=
  let S := Runtime.markPersistent (s.stage good); let V := Runtime.markPersistent (valid S)
  let B := (allLevels S V (Runtime.markPersistent (moves S s.gens)) n n).getD n #[]
  below S.H.N fun h => below S.L.N fun l => rd (seg V h) l == rd (seg B h) l

def count (V : Level) : Nat := V.foldl (fun s r => r.foldl (fun s w => s + loop (fun i c => c + w / pow2 i % 2) 60 0) s) 0
end Tuttminx
