module

public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# The elliptope

The elliptope of size `n` is the set of real correlation matrices: the positive semidefinite
`n × n` matrices with ones on the diagonal. Maximizing a linear function `X ↦ tr (B X)` over it is
the semidefinite relaxation of maximum cut (Goemans, Williamson 1995) and of the other quadratic
programs over signs `x ∈ {-1, 1}ⁿ`, since `x xᵀ` belongs to the elliptope and
`tr (B x xᵀ) = xᵀ B x`.

## Main definitions

* `ElliptopeSDP.elliptope n`: the positive semidefinite matrices with unit diagonal.
* `ElliptopeSDP.rows B`: an integer matrix as the list of its rows.
* `ElliptopeSDP.ratMat n y`: the rational matrix given by a list of rows of integers and a common
  denominator.
-/

@[expose] public section

namespace ElliptopeSDP

/-- The elliptope: the positive semidefinite real matrices whose diagonal entries are one. -/
def elliptope (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.PosSemidef ∧ ∀ i, X i i = 1}

theorem mem_elliptope {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ elliptope n ↔ X.PosSemidef ∧ ∀ i, X i i = 1 := Iff.rfl

/-- The rows of an integer matrix. -/
def rows {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn (B i)

/-- The `n × n` rational matrix whose entry at `i`, `j` is that of the list `y.1` of rows, over the
common denominator `y.2`. Entries outside the lists are zero. -/
def ratMat (n : ℕ) (y : List (List ℤ) × ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ((y.1.getD i []).getD j 0 : ℚ) / y.2

end ElliptopeSDP
