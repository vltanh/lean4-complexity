module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Encoding.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# Challenge: Minimum Bisection is NP-complete

The NP-completeness of Minimum Bisection, by the argument of M. R. Garey, D. S. Johnson and L.
Stockmeyer, *Some simplified NP-complete graph problems*, Theor. Comput. Sci. 1 (1976) 237–267,
doi:10.1016/0304-3975(76)90059-1, Theorem 1.3, stated in the vocabulary of Mathlib and CSLib. The
problem of the source, Minimum Cut into Equal-Sized Subsets, has moreover two distinguished
vertices, which the two sides must separate; Minimum Bisection has none. The definitions below and
the theorems are in the namespace `MinimumBisectionChallenge`.

## The objects (the shared definitions below)

* Polynomial time is that of CSLib's deterministic multi-tape Turing machines with a binary
  alphabet and finitely many states, with time and space bounded by polynomially bounded functions
  of the length of the encoded input (`PolyTime`).
* NP is the class of problems with polynomial-time verifiers and certificates of polynomial length
  (`NP`); a problem is NP-hard when every problem of NP, with any encoding of its instances,
  reduces to it by a polynomial-time map (`NPHard`).
* An instance of Minimum Bisection is a graph, as the list of its vertices and the list of its
  edges, and a bound `K`, with all numbers in binary (`encInstance`). It is read as a simple graph
  on the listed vertices (`graph`), and belongs to the problem when some set `S` of vertices has as
  many elements as its complement and at most `K` edges to it (`MinimumBisection`). The edges have
  no weights.

Compared theorems, which tie the definitions to known facts:

* `mem_minimumBisection_iff`: on the simple graphs of Mathlib with the vertices `0, …, n - 1`, the
  problem asks for a set of half of the vertices with at most `K` edges to its complement.
* `mem_minimumBisection_cycle`, `not_mem_minimumBisection_cycle`: the smallest bisection of a cycle
  of four vertices has two edges.
* `not_mem_minimumBisection_star`: a cut of one edge into unequal sides is not a bisection.
* `not_mem_minimumBisection_odd`: a graph with an odd number of vertices has no bisection.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace MinimumBisectionChallenge

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- `f` is computable in polynomial time: a machine with a binary alphabet and finitely many states
computes `encOut (f a)` from `encIn a` within time and space bounded by polynomially bounded
functions of the length of `encIn a`. -/
def PolyTime {α β : Type} (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s

/-- The problems with polynomial-time verifiers: `a ∈ A` exactly when some certificate of length
`p (enc a).length` is accepted. -/
def NP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool), PolyTime V (encProd enc encBits) encBool ∧
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true}

/-- `A` reduces to `B` in polynomial time. -/
def PolyTimeReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) (A : Set α)
    (B : Set β) : Prop :=
  ∃ f : α → β, PolyTime f encA encB ∧ ∀ a, a ∈ A ↔ f a ∈ B

/-- Every problem of NP, with any encoding of its instances, reduces to `B` in polynomial time. -/
def NPHard {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  ∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (A : Set α), A ∈ NP enc → PolyTimeReducible enc encB A B

/-- `B` is in NP and NP-hard. -/
def NPComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  B ∈ NP encB ∧ NPHard encB B

/-- The simple graph with the vertices listed in `V` and the edges listed in `E`: two distinct
vertices are adjacent when `E` lists their pair, in either order. Repetitions, loops and pairs with
an unlisted vertex change nothing. -/
def graph (V : List ℕ) (E : List (ℕ × ℕ)) : SimpleGraph {v // v ∈ V} :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ E

open scoped Classical in
/-- **Minimum Bisection**: the instances `((V, E), K)`, of a graph and a bound, such that some set
`S` of vertices has as many elements as its complement, and at most `K` edges to it. An edge
between `S` and its complement is counted once, as the pair `(u, v)` with `u ∈ S` and `v ∉ S`. -/
def MinimumBisection : Set ((List ℕ × List (ℕ × ℕ)) × ℕ) :=
  {x | ∃ S : Finset {v // v ∈ x.1.1},
    S.card = Sᶜ.card ∧ ((graph x.1.1 x.1.2).interedges S Sᶜ).card ≤ x.2}

/-- An instance is encoded as the list of its vertices, the list of its edges and its bound, with
all numbers in binary. -/
def encInstance : (List ℕ × List (ℕ × ℕ)) × ℕ ↪ List Bool :=
  encProd (encProd (encList encNat) (encList (encProd encNat encNat))) encNat

end MinimumBisectionChallenge
-- END SHARED DEFINITIONS

namespace MinimumBisectionChallenge

/-- **Minimum Bisection is NP-complete**, by the argument of Garey, Johnson and Stockmeyer (1976,
Theorem 1.3), whose problem has two distinguished vertices. -/
theorem minimumBisection_npComplete : NPComplete encInstance MinimumBisection := by
  sorry

/-- The problem on a simple graph `G` with the vertices `0, …, n - 1`, given by any list `E` of its
edges: `((0, …, n - 1), E)` with the bound `K` is an instance exactly when some set of half of the
vertices has at most `K` edges to its complement in `G`. -/
theorem mem_minimumBisection_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {E : List (ℕ × ℕ)} (hE : ∀ i j : Fin n, G.Adj i j ↔
      i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)) (K : ℕ) :
    ((List.range n, E), K) ∈ MinimumBisection ↔
      ∃ S : Finset (Fin n), 2 * S.card = n ∧ (G.interedges S Sᶜ).card ≤ K := by
  sorry

/-- The cycle `0123` has a bisection of two edges. -/
theorem mem_minimumBisection_cycle :
    (([0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]), 2) ∈ MinimumBisection := by
  sorry

/-- The cycle `0123` has no bisection of one edge. -/
theorem not_mem_minimumBisection_cycle :
    (([0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]), 1) ∉ MinimumBisection := by
  sorry

/-- The star with the center `0` and the leaves `1`, `2`, `3` has no bisection of one edge, although
one edge joins each leaf to the rest: the two sides must have the same size. -/
theorem not_mem_minimumBisection_star :
    (([0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]), 1) ∉ MinimumBisection := by
  sorry

/-- A graph with an odd number of vertices has no bisection, whatever the bound. -/
theorem not_mem_minimumBisection_odd {n : ℕ} (hn : Odd n) (E : List (ℕ × ℕ)) (K : ℕ) :
    ((List.range n, E), K) ∉ MinimumBisection := by
  sorry

end MinimumBisectionChallenge
