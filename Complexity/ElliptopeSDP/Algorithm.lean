module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Size
public import Mathlib.Logic.Function.Iterate

/-!
# An integer path-following algorithm for the elliptope program

Input: the rows of a symmetric integer matrix `B` of size `n` and a number `k ≥ 1`. Output: the rows
of an integer matrix and a positive denominator; the rational matrix they give belongs to the
elliptope and maximizes `tr (B X)` over it up to `1 / k`.

The algorithm follows the central path of the dual program, with the slack `S = diag(z) - B`, for
a barrier parameter `t` that grows. With `b = ∑ i j, |B i j|`, `q = 8 n k + 4 b` and `Q = 8 n q`,
the parameter is `t = m / Q` and the point is `z = Z / Q`, for integers `m` and `Z i`. It starts at
`t = 1 / q`, `z = q`. A round

* increases `m` to `m + ⌊m / (8 n)⌋`, and to at most `2 n k Q`, where `t = 2 n k`;
* computes the inverse `N / D` of the integer matrix `Q S` by the method of Faddeev and LeVerrier,
  and in the same way the inverse of the entrywise square of `N`, which is the Hessian of the
  barrier function up to a factor;
* moves `Z` by the Newton step, rounded to integers.

At the end, the first-order prediction of `(S + diag(d))⁻¹ / t` for the Newton step `d` is returned.

Matrices are lists of rows, read with the value zero outside.

## Main definitions

* `ElliptopeSDP.leVerrierL`, `ElliptopeSDP.invL`: the method of Faddeev and LeVerrier on lists.
* `ElliptopeSDP.newtonL`: the data of the Newton step.
* `ElliptopeSDP.step`, `ElliptopeSDP.run`: a round, and the path.
* `ElliptopeSDP.approx`: the algorithm.
-/

@[expose] public section

namespace ElliptopeSDP

/-! ### Matrices as lists of rows -/

/-- The entry of a list of rows, zero outside. -/
def ent (M : List (List ℤ)) (i j : ℕ) : ℤ := (M.getD i []).getD j 0

/-- The rows of the `n × n` matrix with entries `f i j`. -/
def tab (n : ℕ) (f : ℕ → ℕ → ℤ) : List (List ℤ) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

/-- The sum of the first `n` values of `f`. -/
def sumTo (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

/-- A step of the method of Faddeev and LeVerrier: from `(M, c)` to `M' = A M + c` and
`- tr (A M') / (j + 1)`. -/
def leVerrierStepL (n : ℕ) (A : List (List ℤ)) (s : List (List ℤ) × ℤ) (j : ℕ) :
    List (List ℤ) × ℤ :=
  let M := tab n fun i l => sumTo n (fun r => ent A i r * ent s.1 r l) + if i = l then s.2 else 0
  (M, (-sumTo n fun i => sumTo n fun r => ent A i r * ent M r i).tdiv ((j : ℤ) + 1))

/-- The method of Faddeev and LeVerrier, on lists of rows. -/
def leVerrierL (n : ℕ) (A : List (List ℤ)) : List (List ℤ) × ℤ :=
  (List.range n).foldl (leVerrierStepL n A) ([], 1)

/-- A matrix `N` and a number `D` with `A N = D`, and `D ≠ 0` when `A` is invertible. -/
def invL (n : ℕ) (A : List (List ℤ)) : List (List ℤ) × ℤ :=
  ((leVerrierL n A).1, -(leVerrierL n A).2)

/-! ### The constants -/

/-- An input: the rows of the matrix and the precision `k`. -/
abbrev Input : Type := List (List ℤ) × ℕ

/-- The size `n` of the matrix. -/
def size (x : Input) : ℕ := x.1.length

/-- The sum `b` of the absolute values of the entries. -/
def absSum (x : Input) : ℕ := (x.1.map fun r => (r.map Int.natAbs).sum).sum

/-- The number `q = 8 n k + 4 b`: the path starts at the point `z = q` and the parameter `1 / q`. -/
def scale (x : Input) : ℕ := 8 * size x * x.2 + 4 * absSum x

/-- The common denominator `Q = 8 n q` of the points and of the parameters. -/
def den (x : Input) : ℕ := 8 * size x * scale x

/-- The last parameter, `2 n k`, over the denominator `Q`. -/
def goal (x : Input) : ℕ := 2 * size x * x.2 * den x

/-- A bound on the coordinates of the points, over the denominator `Q`. -/
def bound (x : Input) : ℕ := 4 * size x * scale x * den x

/-- The number of rounds. -/
def rounds (x : Input) : ℕ := 16 * size x * Nat.size (2 * size x * x.2 * scale x)

/-! ### The path -/

/-- The integer matrix `diag(Z) - Q B`. -/
def slackL (x : Input) (Z : List ℤ) : List (List ℤ) :=
  tab (size x) fun i j => (if i = j then Z.getD i 0 else 0) - (den x : ℤ) * ent x.1 i j

/-- The entrywise square. -/
def sqL (n : ℕ) (N : List (List ℤ)) : List (List ℤ) := tab n fun i j => ent N i j * ent N i j

/-- The data `((N, D), D', u)` of the Newton step at the point `Z` for the parameter `m`: the
inverse `N / D` of the slack, the inverse `N' / D'` of the entrywise square of `N`, and `u = N' v`
for `v i = Q ^ 2 * N i i - m * D`. The step for the numerators `Z i`, in units of `1 / Q`, is
`D * u i / (Q ^ 2 * D')`. -/
def newtonL (x : Input) (m : ℕ) (Z : List ℤ) : (List (List ℤ) × ℤ) × ℤ × List ℤ :=
  let p := invL (size x) (slackL x Z)
  let r := invL (size x) (sqL (size x) p.1)
  (p, r.2, (List.range (size x)).map fun i => sumTo (size x) fun j =>
    ent r.1 i j * ((den x : ℤ) * den x * ent p.1 j j - m * p.2))

/-- The next parameter. -/
def nextParam (x : Input) (m : ℕ) : ℕ :=
  if goal x ≤ m + m / (8 * size x) then goal x else m + m / (8 * size x)

/-- Values above the bound are replaced by zero. The points of the path stay below it. -/
def clamp (x : Input) (v : ℤ) : ℤ := if v.natAbs ≤ bound x then v else 0

/-- The point after the Newton step for the parameter `m`, rounded. -/
def nextPoint (x : Input) (m : ℕ) (Z : List ℤ) : List ℤ :=
  let w := newtonL x m Z
  (List.range (size x)).map fun i => clamp x
    (Z.getD i 0 + (w.1.2 * w.2.2.getD i 0).tdiv ((den x : ℤ) * den x * w.2.1))

/-- A round: the next parameter, and the Newton step for it. -/
def step (x : Input) (s : ℕ × List ℤ) : ℕ × List ℤ :=
  (nextParam x s.1, nextPoint x (nextParam x s.1) s.2)

/-- The start of the path: the parameter `1 / q` and the point `z = q`. -/
def start (x : Input) : ℕ × List ℤ :=
  (8 * size x, (List.range (size x)).map fun _ => ((scale x * den x : ℕ) : ℤ))

/-- The end of the path. -/
def run (x : Input) : ℕ × List ℤ := (step x)^[rounds x] (start x)

/-- The rows and the denominator of the primal prediction
`(Q ^ 2 * D' * N i j - ∑ l, N i l * u l * N l j) / (m * D * D')`. The sign of the denominator moves
to the rows, and a zero denominator is replaced by one. -/
def primalL (x : Input) (s : ℕ × List ℤ) : List (List ℤ) × ℕ :=
  let w := newtonL x s.1 s.2
  let e : ℤ := s.1 * w.1.2 * w.2.1
  (tab (size x) fun i j => e.sign * ((den x : ℤ) * den x * w.2.1 * ent w.1.1 i j -
    sumTo (size x) fun l => ent w.1.1 i l * w.2.2.getD l 0 * ent w.1.1 l j),
    if e = 0 then 1 else e.natAbs)

/-- **The algorithm**: the primal prediction at the end of the path. -/
def approx (x : Input) : List (List ℤ) × ℕ := primalL x (run x)

/-! ### Reading the lists -/

theorem getD_map_range {α : Type*} {n i : ℕ} (hi : i < n) (f : ℕ → α) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem ent_tab {n i j : ℕ} (hi : i < n) (hj : j < n) (f : ℕ → ℕ → ℤ) :
    ent (tab n f) i j = f i j := by
  rw [ent, tab, getD_map_range hi, getD_map_range hj]

theorem sumTo_eq (n : ℕ) (f : ℕ → ℤ) : sumTo n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range f n, sumTo]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

end ElliptopeSDP
