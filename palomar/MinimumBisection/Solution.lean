module

public import Complexity.MinBisection.Bridge

/-! # Minimum Bisection is NP-complete: the proofs of the statements of record

Restates each theorem of `MinimumBisection.Challenge` word for word, in the namespace
`MinimumBisectionChallenge`, and proves it from the library, through the agreement of the
Challenge's definitions with those of the library (`Complexity.MinBisection.Bridge`).
-/

@[expose] public section

namespace MinimumBisectionChallenge

/-- **Minimum Bisection is NP-complete**, by the argument of Garey, Johnson and Stockmeyer (1976,
Theorem 1.3), whose problem has two distinguished vertices. -/
theorem minimumBisection_npComplete : NPComplete encInstance MinimumBisection :=
  npComplete

/-- The problem on a simple graph `G` with the vertices `0, …, n - 1`, given by any list `E` of its
edges: `((0, …, n - 1), E)` with the bound `K` is an instance exactly when some set of half of the
vertices has at most `K` edges to its complement in `G`. -/
theorem mem_minimumBisection_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {E : List (ℕ × ℕ)} (hE : ∀ i j : Fin n, G.Adj i j ↔
      i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)) (K : ℕ) :
    ((List.range n, E), K) ∈ MinimumBisection ↔
      ∃ S : Finset (Fin n), 2 * S.card = n ∧ (G.interedges S Sᶜ).card ≤ K :=
  (mem_minimumBisection_iff_toInstance _).trans <|
    MinBisection.mem_iff_of_fin (x := toInstance ((List.range n, E), K)) G (fun _ => List.mem_range)
      fun i j => by
        rw [hE, Cslib.Complexity.Graph.toSimpleGraph_adj, Ne, Ne, Fin.ext_iff]
        rfl

/-- The cycle `0123` has a bisection of two edges. -/
theorem mem_minimumBisection_cycle :
    (([0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]), 2) ∈ MinimumBisection :=
  (mem_minimumBisection_iff (n := 4) (SimpleGraph.fromRel fun i j : Fin 4 =>
    (i.val, j.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)]) (fun _ _ => SimpleGraph.fromRel_adj ..)
      2).2 (by decide)

/-- The cycle `0123` has no bisection of one edge. -/
theorem not_mem_minimumBisection_cycle :
    (([0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]), 1) ∉ MinimumBisection :=
  fun h => absurd ((mem_minimumBisection_iff (n := 4) (SimpleGraph.fromRel fun i j : Fin 4 =>
    (i.val, j.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)]) (fun _ _ => SimpleGraph.fromRel_adj ..)
      1).1 h) (by decide)

/-- The star with the center `0` and the leaves `1`, `2`, `3` has no bisection of one edge, although
one edge joins each leaf to the rest: the two sides must have the same size. -/
theorem not_mem_minimumBisection_star :
    (([0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]), 1) ∉ MinimumBisection :=
  fun h => absurd ((mem_minimumBisection_iff (n := 4) (SimpleGraph.fromRel fun i j : Fin 4 =>
    (i.val, j.val) ∈ [(0, 1), (0, 2), (0, 3)]) (fun _ _ => SimpleGraph.fromRel_adj ..)
      1).1 h) (by decide)

/-- A graph with an odd number of vertices has no bisection, whatever the bound. -/
theorem not_mem_minimumBisection_odd {n : ℕ} (hn : Odd n) (E : List (ℕ × ℕ)) (K : ℕ) :
    ((List.range n, E), K) ∉ MinimumBisection := by
  classical
  intro h
  obtain ⟨S, hS, -⟩ := (mem_minimumBisection_iff (SimpleGraph.fromRel fun i j : Fin n =>
    (i.val, j.val) ∈ E) (fun _ _ => SimpleGraph.fromRel_adj ..) K).1 h
  obtain ⟨m, rfl⟩ := hn
  omega

end MinimumBisectionChallenge
