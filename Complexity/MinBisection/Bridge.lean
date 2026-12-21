module

public import Complexity.MinBisection.Statement
public import Complexity.MinBisection.NPComplete

/-!
# The statement and the library agree

The definitions of `Complexity.MinBisection.Statement`, which use only Mathlib and CSLib, are those
of the library: polynomial time, NP and NP-hardness of the CSLib frontier library, and the problem
`MinBisection`, whose instances are the same data in a structure, with the same encoding.
-/

@[expose] public section

namespace MinimumBisectionChallenge

open Cslib Turing.MultiTapeTM

theorem polyTime_iff {α β : Type} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} :
    PolyTime f encIn encOut ↔ ComputableInPolyTime f encIn encOut :=
  ⟨fun h => ⟨h⟩, fun h => h.exists_bounds⟩

theorem np_eq {α : Type} (enc : α ↪ List Bool) : NP enc = Cslib.Complexity.NP enc := by
  ext A
  simp only [NP, Cslib.Complexity.NP, Cslib.Complexity.IsVerifier, Set.mem_ofPred_eq, polyTime_iff]
  rfl

theorem npHard_iff {β : Type} (encB : β ↪ List Bool) (B : Set β) :
    NPHard encB B ↔ Cslib.Complexity.NPHard encB B := by
  simp only [NPHard, Cslib.Complexity.NPHard, Cslib.Complexity.PolyTimeHard,
    Cslib.Complexity.HardUnder, np_eq, PolyTimeReducible, Cslib.Complexity.PolyTimeReducible,
    polyTime_iff]

/-- The instance `((V, E), K)` as an instance of the library. -/
def toInstance (x : (List ℕ × List (ℕ × ℕ)) × ℕ) : MinBisectionInstance :=
  ⟨⟨x.1.1, x.1.2⟩, x.2⟩

/-- An instance of the library as `((V, E), K)`. -/
def ofInstance (x : MinBisectionInstance) : (List ℕ × List (ℕ × ℕ)) × ℕ :=
  ((x.graph.vertices, x.graph.edges), x.bound)

/-- The two encodings give the same words. -/
theorem encInstance_eq (x : (List ℕ × List (ℕ × ℕ)) × ℕ) :
    encInstance x = encMinBisection (toInstance x) := rfl

/-- The graph of an instance is that of the library. -/
theorem graph_eq (V : List ℕ) (E : List (ℕ × ℕ)) :
    graph V E = (⟨V, E⟩ : Cslib.Complexity.Graph).induced := by
  ext u v
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj, graph,
    SimpleGraph.fromRel_adj, Ne, Subtype.ext_iff]

/-- A set has as many elements as its complement exactly when it holds half of the elements, and
the edges between them do not depend on the instances that decide equality and adjacency. -/
theorem exists_bisection_iff {V : Type*} {G H : SimpleGraph V} (h : G = H) {f₁ f₂ : Fintype V}
    {d₁ d₂ : DecidableEq V} {r₁ : DecidableRel G.Adj} {r₂ : DecidableRel H.Adj} {K : ℕ} :
    (∃ S : Finset V, S.card = (@compl _ (@Finset.booleanAlgebra V f₁ d₁).toCompl S).card ∧
      (@SimpleGraph.interedges V G r₁ S
        (@compl _ (@Finset.booleanAlgebra V f₁ d₁).toCompl S)).card ≤ K) ↔
      ∃ S : Finset V, 2 * S.card = @Fintype.card V f₂ ∧
        (@SimpleGraph.interedges V H r₂ S
          (@compl _ (@Finset.booleanAlgebra V f₂ d₂).toCompl S)).card ≤ K := by
  subst h
  obtain rfl := Subsingleton.elim f₁ f₂
  obtain rfl := Subsingleton.elim d₁ d₂
  obtain rfl := Subsingleton.elim r₁ r₂
  refine exists_congr fun S => and_congr_left fun _ => ?_
  have := S.card_add_card_compl
  omega

/-- The two problems have the same instances. -/
theorem mem_minimumBisection_iff_toInstance (x : (List ℕ × List (ℕ × ℕ)) × ℕ) :
    x ∈ MinimumBisection ↔ toInstance x ∈ MinBisection :=
  exists_bisection_iff (graph_eq x.1.1 x.1.2)

/-- **Minimum Bisection is NP-complete**, in the vocabulary of Mathlib and CSLib. -/
theorem npComplete : NPComplete encInstance MinimumBisection := by
  have hNP := MinBisection.mem_NP
  have hHard := MinBisection_npHard
  rw [← np_eq] at hNP
  rw [← npHard_iff] at hHard
  constructor
  · obtain ⟨p, V, ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩, hV⟩ := hNP
    exact ⟨p, fun y => V (toInstance y.1, y.2),
      ⟨t, s, ht, hs, k, State, hfin, tm, fun y => htm (toInstance y.1, y.2)⟩,
      fun x => (mem_minimumBisection_iff_toInstance x).trans (hV (toInstance x))⟩
  · intro α enc A hA
    obtain ⟨f, ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩, hf⟩ := hHard enc A hA
    exact ⟨fun a => ofInstance (f a), ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩,
      fun a => (hf a).trans (mem_minimumBisection_iff_toInstance (ofInstance (f a))).symm⟩

end MinimumBisectionChallenge
