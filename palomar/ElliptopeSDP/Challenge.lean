module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Encoding.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# Challenge: the semidefinite program over the elliptope is approximated in polynomial time

The elliptope of size `n` is the set of positive semidefinite real `n × n` matrices with ones on the
diagonal. For a symmetric integer matrix `B`, the program maximizes `tr (B X)` over it. It is the
semidefinite relaxation of maximum cut (M. X. Goemans, D. P. Williamson, J. ACM 42 (1995) 1115–1145,
doi:10.1145/227683.227684) and of the maximum of `xᵀ B x` over sign vectors `x`. The theorem says
that it is solved to any additive error `1 / k` in polynomial time on a Turing machine, by an
algorithm whose output is a rational matrix in the elliptope. The symmetry of `B` is no restriction,
since `tr ((B + Bᵀ) X) = 2 tr (B X)` for symmetric `X`. The definitions below and the theorems are
in the namespace `ElliptopeSDPChallenge`.

## The objects (the shared definitions below)

* Polynomial time is that of CSLib's deterministic multi-tape Turing machines with a binary
  alphabet and finitely many states, with time and space bounded by polynomially bounded functions
  of the length of the encoded input (`PolyTime`).
* The input is the list of the rows of `B`, with entries in signed binary, and the number `k` in
  binary (`encMatrixNat`), so the error may be exponentially small in the length of the input. The
  output is an integer matrix and a denominator, encoded alike.
* `elliptope n` is the elliptope, `ratio A d` the matrix `A / d`, and `value B X` the number
  `tr (B X)`. The matrices of the elliptope that the output is compared with are real.

Compared theorems, which tie the definitions to known facts:

* `vecMulVec_mem_elliptope`, `value_vecMulVec`: the program is a relaxation of the maximum of a
  quadratic form over sign vectors.
* `mem_elliptope_two_iff`: the elliptope of size two.
* `isGreatest_value_triangle`: the value of a program of size three.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ElliptopeSDPChallenge

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- `f` is computable in polynomial time: a machine with a binary alphabet and finitely many states
computes `encOut (f a)` from `encIn a` within time and space bounded by polynomially bounded
functions of the length of `encIn a`. -/
def PolyTime {α β : Type} (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s

/-- An integer is encoded in signed binary: the bit `z < 0`, followed by the binary digits of the
absolute value. -/
def encInt : ℤ ↪ List Bool :=
  ⟨fun z => decide (z < 0) :: encNat z.natAbs, fun z w h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [decide_eq_decide] at h1
    rcases Int.natAbs_eq_natAbs_iff.1 (encNat.injective h2) with h3 | rfl
    · exact h3
    · rcases lt_trichotomy w 0 with hw | rfl | hw
      · exact absurd (h1.2 hw) (not_lt.2 (Int.neg_nonneg_of_nonpos hw.le))
      · exact Int.neg_zero
      · exact absurd (h1.1 (Int.neg_neg_of_pos hw)) (not_lt.2 hw.le)⟩

/-- A list of rows of integers, followed by a natural number in binary: a matrix with the precision
`k` in the input, and a matrix with a common denominator in the output. -/
def encMatrixNat : List (List ℤ) × ℕ ↪ List Bool :=
  encProd (encList (encList encInt)) encNat

/-- The rows of an integer matrix. -/
def rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn (A i)

/-- The elliptope: the positive semidefinite real matrices whose diagonal entries are one. -/
def elliptope (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.PosSemidef ∧ ∀ i, X i i = 1}

/-- The rational matrix `A / d`, for an integer matrix `A` and a denominator `d`, as a real
matrix. -/
noncomputable def ratio {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (A i j : ℝ) / d

/-- The value `tr (B X)` of the program at `X`. -/
def value {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (B.map (Int.cast : ℤ → ℝ) * X).trace

end ElliptopeSDPChallenge
-- END SHARED DEFINITIONS

namespace ElliptopeSDPChallenge

/-- **The semidefinite program over the elliptope is approximated in polynomial time.** One function
`f`, computable in polynomial time, takes the rows of a symmetric integer matrix `B` and a number
`k ≥ 1` in binary to the rows of an integer matrix `A` of the same size and a denominator `d > 0`,
such that `A / d` belongs to the elliptope and no matrix of the elliptope has a value above
`tr (B A) / d + 1 / k`. -/
theorem exists_polyTime_approx : ∃ f : List (List ℤ) × ℕ → List (List ℤ) × ℕ,
    PolyTime f encMatrixNat encMatrixNat ∧
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm → ∀ k : ℕ, 0 < k →
      ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : ℕ), 0 < d ∧ f (rows B, k) = (rows A, d) ∧
        ratio A d ∈ elliptope n ∧
          ∀ Y ∈ elliptope n, value B Y ≤ value B (ratio A d) + 1 / k := by
  sorry

/-- The matrices `x xᵀ` of the sign vectors `x` belong to the elliptope. -/
theorem vecMulVec_mem_elliptope {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i = 1 ∨ x i = -1) :
    Matrix.vecMulVec x x ∈ elliptope n := by
  sorry

/-- The value of the program at `x xᵀ` is the quadratic form of `B` at `x`. -/
theorem value_vecMulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) :
    value B (Matrix.vecMulVec x x) = ∑ i, ∑ j, B i j * x i * x j := by
  sorry

/-- The elliptope of size two is a segment: the off-diagonal entry is between `-1` and `1`. -/
theorem mem_elliptope_two_iff (r : ℝ) : !![1, r; r, 1] ∈ elliptope 2 ↔ |r| ≤ 1 := by
  sorry

/-- The program of the triangle, with the entries `-1` off the diagonal, has the value `3`, which
the matrix with the entries `-1 / 2` off the diagonal attains. -/
theorem isGreatest_value_triangle :
    IsGreatest (value !![0, -1, -1; -1, 0, -1; -1, -1, 0] '' elliptope 3) 3 := by
  sorry

end ElliptopeSDPChallenge
