module

public import Complexity.ElliptopeSDP.Statement
public import Complexity.ElliptopeSDP.Approximation

/-!
# The statement and the library agree

The definitions of `Complexity.ElliptopeSDP.Statement`, which use only Mathlib and CSLib, are those
of the library: polynomial time and the encoding of integers of the CSLib frontier library, and the
elliptope. The output of `ElliptopeSDP.approx` on the rows of an `n × n` matrix consists of the rows
of an `n × n` integer matrix and a positive denominator, which gives the theorem in the form that
the Palomar entry states.
-/

@[expose] public section

namespace ElliptopeSDPChallenge

open Matrix Cslib Turing.MultiTapeTM

theorem polyTime_iff {α β : Type} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} :
    PolyTime f encIn encOut ↔ ComputableInPolyTime f encIn encOut :=
  ⟨fun h => ⟨h⟩, fun h => h.exists_bounds⟩

theorem encInt_eq : encInt = encIntBin := rfl

theorem rows_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : rows B = ElliptopeSDP.rows B := rfl

theorem elliptope_eq (n : ℕ) : elliptope n = ElliptopeSDP.elliptope n := rfl

/-- The integer matrix with the rows `l`. -/
def ofRows (n : ℕ) (l : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (l.getD i []).getD j 0

theorem rows_ofRows {n : ℕ} {l : List (List ℤ)} (h : l.length = n) (h' : ∀ r ∈ l, r.length = n) :
    rows (ofRows n l) = l := by
  subst h
  refine List.ext_getElem (by simp [rows]) fun i _ hi => ?_
  refine List.ext_getElem (by simp [rows, h' _ (List.getElem_mem hi)]) fun j _ hj => ?_
  simp [rows, ofRows, hj]

theorem ratio_ofRows (n : ℕ) (y : List (List ℤ) × ℕ) :
    ratio (ofRows n y.1) y.2 = (ElliptopeSDP.ratMat n y).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [ratio, ofRows, ElliptopeSDP.ratMat]

/-- **The semidefinite program over the elliptope is approximated in polynomial time**, in the
vocabulary of Mathlib and CSLib. -/
theorem exists_approx : ∃ f : List (List ℤ) × ℕ → List (List ℤ) × ℕ,
    PolyTime f encMatrixNat encMatrixNat ∧
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm → ∀ k : ℕ, 0 < k →
      ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : ℕ), 0 < d ∧ f (rows B, k) = (rows A, d) ∧
        ratio A d ∈ elliptope n ∧
          ∀ Y ∈ elliptope n, value B Y ≤ value B (ratio A d) + 1 / k := by
  refine ⟨ElliptopeSDP.approx, polyTime_iff.2 ElliptopeSDP.computableInPolyTime_approx,
    fun n B hB k hk => ?_⟩
  set y := ElliptopeSDP.approx (rows B, k) with hy
  have hlen : (rows B).length = n := by simp [rows]
  have hrows : rows (ofRows n y.1) = y.1 :=
    rows_ofRows ((ElliptopeSDP.length_approx _).trans hlen)
      fun r hr => (ElliptopeSDP.length_of_mem_approx hr).trans hlen
  refine ⟨ofRows n y.1, y.2, ElliptopeSDP.approx_snd_pos _, by rw [hrows], ?_, fun Y hY => ?_⟩
  · rw [ratio_ofRows]
    exact ElliptopeSDP.approx_mem_elliptope hB hk
  · rw [ratio_ofRows]
    exact ElliptopeSDP.trace_le_approx hB hk hY

end ElliptopeSDPChallenge
