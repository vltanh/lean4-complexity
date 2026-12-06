module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Cyclic Ordering

An instance of Cyclic Ordering (Galil, Megiddo 1977) is a set of `n` elements, here `Fin n`, and a
list of ordered triples `(a, b, c)` of them. A linear ordering of the elements, given by the
position `π x` of each element `x`, satisfies `(a, b, c)` when going around the ordering, made
cyclic by joining its last element to its first, meets `a`, then `b`, then `c`: when
`π a < π b < π c`, `π b < π c < π a` or `π c < π a < π b`. The instance is satisfiable when some
linear ordering satisfies all its triples.

## Main definitions

* `CyclicOrdering.IsCyclic π t`: the ordering with positions `π` satisfies the triple `t`.
* `CyclicOrdering.Satisfiable C`: some ordering satisfies every triple of `C`.
-/

@[expose] public section

namespace CyclicOrdering

/-- The linear ordering with positions `π` satisfies the triple `(a, b, c)`: `π a < π b < π c`,
`π b < π c < π a` or `π c < π a < π b`. -/
def IsCyclic {n : ℕ} (π : Fin n ≃ Fin n) (t : Fin n × Fin n × Fin n) : Prop :=
  (π t.1 < π t.2.1 ∧ π t.2.1 < π t.2.2) ∨ (π t.2.1 < π t.2.2 ∧ π t.2.2 < π t.1) ∨
    (π t.2.2 < π t.1 ∧ π t.1 < π t.2.1)

/-- An instance of Cyclic Ordering is satisfiable when some linear ordering of its elements
satisfies all its triples. -/
def Satisfiable {n : ℕ} (C : List (Fin n × Fin n × Fin n)) : Prop :=
  ∃ π : Fin n ≃ Fin n, ∀ t ∈ C, IsCyclic π t

end CyclicOrdering
