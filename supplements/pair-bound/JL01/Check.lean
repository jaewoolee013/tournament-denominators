import Mathlib.Algebra.BigOperators.Fin

/-!
# Table A and the finite check

Table A of J-R03 (rows S00–S29), read by two renaming-invariant numbers:
`key` for the whole tournament and `ident` for a team (`JL01.Rule`).
For `n = 3 t + r` the entry `(ident, a, b₀, b₁, b₂)` means the mass `a t + b_r`; a team that is
neither a team with at most two losses nor a team that beat such a team has `ident = 0` and mass `c`.

The rest of the file is a list computation: `gen k` lists all local pictures of a match `i → j`
together with `k` further teams with one or two losses, and `check testA` tests every inequality.
Nothing in this file is trusted: that `gen` is complete is proved in `JL01.Config`.
-/

namespace JL01

/-- (key, c, entries (ident, a, b₀, b₁, b₂)) -/
def tab : List (ℕ × ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ)) := [
  (0, 6, []),  -- S00
  (1, 2, [(1, 4, 4, 6, 7), (4, 8, 0, 2, 5)]),  -- S01
  (16, 4, [(4, 0, 8, 8, 8), (16, 3, 2, 3, 4)]),  -- S02
  (10, 0, [(3, 2, 1, 2, 2), (4, 6, 0, 2, 4), (13, 10, -1, 2, 6)]),  -- S03
  (41, 2, [(5, 2, 6, 8, 7), (16, 1, 1, 1, 2), (24, 8, 0, 2, 5)]),  -- S04
  (58, 1, [(7, 0, 3, 3, 3), (31, 7, 1, 4, 6), (40, 8, -1, 1, 4)]),  -- S05
  (37, 1, [(4, 8, -1, 1, 4), (6, 0, 3, 3, 3), (24, 1, 0, 1, 1), (25, 6, 2, 4, 6)]),  -- S06
  (80, 2, [(8, 0, 6, 6, 6), (16, 3, 0, 1, 2), (32, 3, 0, 1, 2), (36, 3, 4, 5, 6)]),  -- S07
  (136, 3, [(10, 0, 5, 5, 5), (24, 3, 1, 2, 3), (46, 3, 3, 4, 5), (64, 3, 3, 4, 5)]),  -- S08
  (27, 0, [(15, 6, 0, 2, 4)]),  -- S09
  (70, 0, [(17, 9, 0, 3, 6), (24, 0, 0, 0, 0), (26, 6, 0, 2, 4), (27, 3, 0, 1, 2)]),  -- S10
  (107, 0, [(4, 6, 0, 2, 4), (9, 0, 0, 0, 0), (41, 3, 0, 1, 2), (57, 9, 0, 3, 6)]),  -- S11
  (189, 1, [(30, 8, -1, 1, 4), (37, 5, 3, 5, 6), (48, 1, 2, 2, 3), (72, 1, 0, 1, 1)]),  -- S12
  (125, 0, [(24, 1, -1, 0, 0), (28, 8, 0, 3, 5), (29, 7, 0, 2, 4), (32, 1, -1, -1, 0), (38, 1, 2, 2, 3)]),  -- S13
  (186, 1, [(11, 0, 3, 3, 3), (16, 1, 0, 0, 1), (51, 5, 3, 6, 6), (76, 8, -1, 1, 4)]),  -- S14
  (209, 1, [(4, 8, -1, 1, 4), (12, 0, 1, 1, 1), (32, 1, 0, 1, 1), (56, 1, 0, 1, 1), (81, 5, 5, 6, 8)]),  -- S15
  (234, 1, [(12, 0, 1, 1, 1), (48, 8, -1, 1, 4), (57, 1, 0, 1, 1), (87, 6, 4, 6, 8)]),  -- S16
  (376, 2, [(14, 0, 4, 4, 4), (24, 3, 0, 1, 2), (68, 3, 0, 1, 2), (72, 3, 2, 3, 4), (110, 3, 4, 5, 6)]),  -- S17
  (312, 1, [(14, 0, 3, 3, 3), (16, 3, -1, 0, 1), (40, 3, -1, 0, 1), (66, 3, 2, 3, 4), (100, 3, 4, 5, 6)]),  -- S18
  (432, 2, [(60, 3, 2, 3, 4), (144, 3, 2, 3, 4)]),  -- S19
  (264, 1, [(32, 3, -1, 0, 1), (42, 3, 1, 2, 3), (48, 3, 3, 4, 5), (50, 3, 1, 2, 3), (80, 3, 1, 2, 3)]),  -- S20
  (192, 0, [(32, 3, -2, -1, 0), (40, 3, 2, 3, 4)]),  -- S21
  (315, 0, [(32, 6, 0, 2, 4), (59, 0, 0, 0, 0), (69, 9, 0, 3, 6), (97, 3, 0, 1, 2)]),  -- S22
  (481, 0, [(32, 1, -1, 0, 0), (34, 8, 0, 3, 5), (70, 1, -1, -1, 0), (93, 7, 0, 2, 5), (120, 1, 2, 2, 2)]),  -- S23
  (426, 0, [(32, 1, -1, -1, 0), (44, 1, 2, 2, 2), (61, 1, -1, 0, 0), (88, 8, 0, 3, 5), (107, 7, 0, 2, 5)]),  -- S24
  (589, 0, [(4, 8, -2, 0, 3), (70, 1, 1, 2, 2), (169, 7, -1, 0, 3)]),  -- S25
  (696, 1, [(54, 3, 1, 2, 3), (72, 3, -1, 0, 1), (88, 3, 1, 2, 3), (122, 3, 3, 4, 5), (132, 3, 1, 2, 3)]),  -- S26
  (616, 0, [(32, 3, -2, -1, 0), (40, 3, -2, -1, 0), (46, 3, 0, 1, 2), (72, 3, -2, -1, 0), (112, 3, 4, 5, 6), (130, 3, 2, 3, 4)]),  -- S27
  (784, 0, [(16, 3, -2, -1, 0), (80, 3, 0, 1, 2), (196, 3, 4, 5, 6)]),  -- S28
  (1280, 1, [(144, 3, 1, 2, 3)])]  -- S29

/-- mass of the team with invariant `id` in a row, as a pair `(a, b)` meaning `a t + b` -/
def cell (row : ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ)) (id r : ℕ) : ℤ × ℤ :=
  if id = 0 then (0, row.1) else
    match row.2.lookup id with
    | some (a, b0, b1, b2) => (a, if r = 0 then b0 else if r = 1 then b1 else b2)
    | none => (0, 0)

def rowOf (key : ℕ) : ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ) := (tab.lookup key).getD (0, [])

/-! ### Invariants of a picture -/

/-- weight of a team with `l` losses -/
def wt (l : ℕ) : ℕ := if l ≤ 2 then l else 0

def dot : List Bool → List ℕ → ℕ
  | true :: r, x :: w => x + dot r w
  | false :: r, _ :: w => dot r w
  | _, _ => 0

def addRow (r : List Bool) (h : ℕ) (acc : List ℕ) : List ℕ :=
  List.zipWith (fun x s => if x then h + s else s) r acc

/-- `cols rows hs acc`: column sums of `rows`, the row `x` weighted by the entry of `hs` -/
def cols : List (List Bool) → List ℕ → List ℕ → List ℕ
  | r :: rs, h :: hs, acc => addRow r h (cols rs hs acc)
  | _, _, acc => acc

/-- The invariants computed from the weights `w` of the listed teams, their results `B`
(`B[a][b]`: `a` beat `b`) and the results `E` of the further teams against them:
`(key, idents of the listed teams, idents of the further teams)`. -/
def invs (w : List ℕ) (B E : List (List Bool)) : ℕ × List ℕ × List ℕ :=
  let hK := List.zipWith (fun r x => dot r w + 2 * x) B w
  let hE := E.map (fun r => dot r w)
  let s := cols B hK (cols E hE (w.map (fun _ => 0)))
  let g := List.zipWith (fun x y => if x = 0 then 0 else y) w s
  ((g.map (fun x => x * x)).sum,
    List.zipWith (fun r x => x + 4 * dot r g) B g, E.map (fun r => 4 * dot r g))

/-! ### All pictures -/

/-- Full result matrix from its upper triangle. -/
def full : List (List Bool) → List (List Bool)
  | [] => []
  | row :: t => (false :: row) :: List.zipWith (fun x r => (!x) :: r) row (full t)

/-- `none`: no condition, `some m`: at most `m` further losses. -/
def dec : Option ℕ → Option (Option ℕ)
  | none => some none
  | some 0 => none
  | some (m + 1) => some (some m)

/-- All results of one team (bound `x`) against the teams with bounds `ds`. -/
def rows : Option ℕ → List (Option ℕ) → List (List Bool × Option ℕ × List (Option ℕ))
  | x, [] => [([], x, [])]
  | x, y :: ds =>
    (match dec y with
      | some y' => (rows x ds).map (fun p => (true :: p.1, p.2.1, y' :: p.2.2))
      | none => []) ++
    (match dec x with
      | some x' => (rows x' ds).map (fun p => (false :: p.1, p.2.1, y :: p.2.2))
      | none => [])

/-- All upper triangles respecting the bounds, with the remaining bounds. -/
def genTri : ℕ → List (Option ℕ) → List (List (List Bool) × List (Option ℕ))
  | _, [] => [([], [])]
  | 0, _ :: _ => []
  | k + 1, x :: ds =>
    (rows x ds).flatMap (fun p => (genTri k p.2.2).map (fun q => (p.1 :: q.1, p.2.1 :: q.2)))

/-- All sets of teams that lose to one further team, with the losses still to be explained. -/
def subs : List ℕ → List (List Bool × List ℕ)
  | [] => [([], [])]
  | 0 :: d => (subs d).map (fun p => (false :: p.1, 0 :: p.2))
  | (x + 1) :: d => (subs d).map (fun p => (true :: p.1, x :: p.2)) ++
      (subs d).map (fun p => (false :: p.1, (x + 1) :: p.2))

/-- The same, the first team with an unexplained loss being among the losers. -/
def subs1 : List ℕ → List (List Bool × List ℕ)
  | [] => []
  | 0 :: d => (subs1 d).map (fun p => (false :: p.1, 0 :: p.2))
  | (x + 1) :: d => (subs d).map (fun p => (true :: p.1, x :: p.2))

/-- All lists of further teams explaining the losses `d`. -/
def genE : ℕ → List ℕ → List (List (List Bool))
  | 0, _ => [[]]
  | f + 1, d => if d.all (fun x => x == 0) then [[]] else
      (subs1 d).flatMap (fun p => (genE f p.2).map (fun e => p.1 :: e))

/-! ### The test of one picture -/

def okF (t0 : ℕ) (q : ℤ × ℤ) : Bool := decide (0 ≤ q.1) && decide (0 ≤ q.1 * t0 + q.2)

def sumP : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | p :: l => (p.1 + (sumP l).1, p.2 + (sumP l).2)

/-- first two entries of a list -/
def two : List ℕ → ℕ × ℕ
  | a :: b :: _ => (a, b)
  | _ => (0, 0)

/-- Test for `n = 3 t + r`, all `t ≥ t0`.  `li`, `lj`: losses (capped) of `i`, `j`;
`I`, `I'`: invariants before and after the reversal; `N`: number of teams in the picture. -/
def checkR (li lj N : ℕ) (I I' : ℕ × List ℕ × List ℕ) (r : ℕ) : Bool :=
  let R := rowOf I.1
  let R' := rowOf I'.1
  let t0 := (max N (max (li + 1) (lj + 1)) + 2 - r) / 3
  let D : ℤ × ℤ := (18, 6 * r)
  let a := if li = 0 then D else cell R (two I.2.1).1 r
  let b := if li = 0 then (0, 0) else cell R (two I.2.1).2 r
  let a' := if lj = 1 then (0, 0) else cell R' (two I'.2.1).1 r
  let b' := if lj = 1 then D else cell R' (two I'.2.1).2 r
  okF t0 a && okF t0 b &&
  okF t0 (2 * a.1 - 2 * a'.1 - b'.1 + b.1, 2 * a.2 - 2 * a'.2 - b'.2 + b.2) &&
  okF t0 (2 * b'.1 - 2 * b.1 - a.1 + a'.1, 2 * b'.2 - 2 * b.2 - a.2 + a'.2) &&
  (li == 0 ||
    (let s := sumP ((I.2.1 ++ I.2.2).map (fun x => cell R x r))
     decide (s.1 + 3 * R.1 = 18) && decide (s.2 + ((r : ℤ) - N) * R.1 = 6 * r)))

/-- The matrix after the reversal of the match between the first two teams. -/
def flipB : List (List Bool) → List (List Bool)
  | (x :: _ :: r) :: (_ :: y :: r') :: t => (x :: false :: r) :: (true :: y :: r') :: t
  | m => m

/-- A test of a picture: capped losses of `i` and `j`, losses of the further teams, number of teams in
the picture, invariants before and after the reversal. -/
abbrev Test := ℕ → ℕ → List ℕ → ℕ → (ℕ × List ℕ × List ℕ) → (ℕ × List ℕ × List ℕ) → Bool

/-- the test for table A: all three remainders modulo 3 -/
def testA : Test := fun li lj _ N I I' =>
  checkR li lj N I I' 0 && checkR li lj N I I' 1 && checkR li lj N I I' 2

def check (t : Test) (li lj : ℕ) (lo : List ℕ) (tri E : List (List Bool)) : Bool :=
  let B := full tri
  let w := wt li :: wt lj :: lo.map wt
  let w' := wt (li + 1) :: wt (lj - 1) :: lo.map wt
  t li lj lo (2 + lo.length + E.length) (invs w B E) (invs w' (flipB B) E)

/-- does the first team beat the second one? -/
def headWins : List (List Bool) → Bool
  | (true :: _) :: _ => true
  | _ => false

/-- losses that must be explained: at most two losses of `i`, at most three losses of `j`. -/
def capI (li : ℕ) : Option ℕ := if li ≤ 2 then some li else none
def capJ (lj : ℕ) : Option ℕ := if lj ≤ 3 then some lj else none

def getZ (x : Option ℕ) : ℕ := x.getD 0

/-- all pictures with given numbers of losses pass -/
def checkL (t : Test) (li lj : ℕ) (lo : List ℕ) : Bool :=
  (genTri (2 + lo.length) (capI li :: capJ lj :: lo.map some)).all (fun p =>
    !headWins p.1 || (genE (p.2.map getZ).sum (p.2.map getZ)).all (fun E => check t li lj lo p.1 E))

/-- all lists of `k` numbers from `{1, 2}` -/
def ones : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (ones k).flatMap (fun l => [1 :: l, 2 :: l])

/-- all pictures with `k` further teams and (capped) `li` losses of `i` pass -/
def checkLi (t : Test) (k li : ℕ) : Bool :=
  [1, 2, 3, 4].all (fun lj => (ones k).all (fun lo => checkL t li lj lo))

end JL01
