module

public import Mathlib.Data.Fin.Basic

/-!
# Satisfiability with three literals per clause

A formula in conjunctive normal form over the variables `Fin r`, with three literals in each
clause, given as the list `Fin p → Literal r × Literal r × Literal r` of its `p` clauses. A literal
is a variable `u` or its negation `ū`.

## Main definitions

* `SAT.Literal r`, `SAT.Literal.Holds`: literals and their values under an assignment.
* `SAT.CNF3 r p`, `SAT.CNF3.Satisfiable`: formulas with three literals per clause, and their
  satisfiability.
* `SAT.CNF3.IsOrdered`: the variables of each clause are distinct and in increasing order.
-/

@[expose] public section

namespace SAT

/-- A literal over the variables `Fin r`: `(u, true)` is the variable `u`, `(u, false)` its
negation `ū`. -/
abbrev Literal (r : ℕ) := Fin r × Bool

/-- The literal holds under the assignment `σ`. -/
def Literal.Holds {r : ℕ} (σ : Fin r → Bool) (ℓ : Literal r) : Prop := σ ℓ.1 = ℓ.2

instance {r : ℕ} (σ : Fin r → Bool) (ℓ : Literal r) : Decidable (ℓ.Holds σ) := by
  unfold Literal.Holds
  infer_instance

/-- A formula in conjunctive normal form with three literals in each clause: its `p` clauses
`x ∨ y ∨ z`. -/
abbrev CNF3 (r p : ℕ) := Fin p → Literal r × Literal r × Literal r

namespace CNF3

variable {r p : ℕ}

/-- The formula is satisfiable: some assignment makes a literal of each clause hold. -/
def Satisfiable (F : CNF3 r p) : Prop :=
  ∃ σ : Fin r → Bool, ∀ ν, (F ν).1.Holds σ ∨ (F ν).2.1.Holds σ ∨ (F ν).2.2.Holds σ

/-- The variables of each clause are distinct and in increasing order. -/
def IsOrdered (F : CNF3 r p) : Prop :=
  ∀ ν, (F ν).1.1 < (F ν).2.1.1 ∧ (F ν).2.1.1 < (F ν).2.2.1

end CNF3

end SAT
