module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Encoding.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# The statement of the polynomial-time approximation of the elliptope program

The definitions that the Palomar entry `ElliptopeSDP` states its theorems with, between the markers
of `scripts/sync_challenge_defs.py`, which copies them word for word into
`palomar/ElliptopeSDP/Challenge.lean`. They use only Mathlib and CSLib: polynomial time on CSLib's
multi-tape Turing machines with a binary alphabet and finitely many states, integers in signed
binary, the elliptope and the value of the program. `Complexity.ElliptopeSDP.Bridge` proves that
they agree with the library's.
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
