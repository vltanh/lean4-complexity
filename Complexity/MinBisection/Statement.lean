module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Encoding.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# The statement of the NP-completeness of Minimum Bisection

The definitions that the Palomar entry `MinimumBisection` states its theorems with, between the
markers of `scripts/sync_challenge_defs.py`, which copies them word for word into
`palomar/MinimumBisection/Challenge.lean`. They use only Mathlib and CSLib: polynomial time on
CSLib's multi-tape Turing machines with a binary alphabet and finitely many states, NP by
polynomial-time verifiers, polynomial-time many-one reductions, NP-hardness, and Minimum Bisection.
`Complexity.MinBisection.Bridge` proves that they agree with the library's.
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
