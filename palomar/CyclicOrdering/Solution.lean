module

public import Complexity.CyclicOrdering.Bridge

/-! # Cyclic Ordering is NP-complete: the proofs of the statements of record

Restates each theorem of `CyclicOrdering.Challenge` word for word, in the namespace
`CyclicOrderingChallenge`, and proves it from the library, through the agreement of the
Challenge's definitions with those of the library (`Complexity.CyclicOrdering.Bridge`).
-/

@[expose] public section

namespace CyclicOrderingChallenge

/-- **Cyclic Ordering is NP-complete** (Galil, Megiddo 1977). -/
theorem cyclicOrdering_npComplete : NPComplete encInstance CyclicOrdering := by
  refine ⟨?_, ?_⟩
  · rw [np_eq, cyclicOrdering_eq, encInstance_eq]
    exact _root_.CyclicOrdering.problem_mem_NP
  · rw [npHard_iff, cyclicOrdering_eq, encInstance_eq]
    exact _root_.CyclicOrdering.problem_npHard

/-- The triples `012` and `120` are derived from one cyclic ordering. -/
theorem mem_cyclicOrdering_example : [(0, 1, 2), (1, 2, 0)] ∈ CyclicOrdering :=
  ⟨id, Function.injective_id, by simp [CyclicBy]⟩

/-- A triple and its reverse are not derived from one cyclic ordering. -/
theorem not_mem_cyclicOrdering_example : [(0, 1, 2), (2, 1, 0)] ∉ CyclicOrdering := by
  rintro ⟨f, -, h⟩
  have h1 := h (0, 1, 2) (by simp)
  have h2 := h (2, 1, 0) (by simp)
  simp only [CyclicBy] at h1 h2
  omega

/-- The triples `012` and `023` force `123`, so they are not derived from one cyclic ordering
together with `321`. -/
theorem not_mem_cyclicOrdering_chain : [(0, 1, 2), (0, 2, 3), (3, 2, 1)] ∉ CyclicOrdering := by
  rintro ⟨f, -, h⟩
  have h1 := h (0, 1, 2) (by simp)
  have h2 := h (0, 2, 3) (by simp)
  have h3 := h (3, 2, 1) (by simp)
  simp only [CyclicBy] at h1 h2 h3
  omega

end CyclicOrderingChallenge
