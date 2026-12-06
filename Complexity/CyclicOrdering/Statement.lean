module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Encoding.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# The statement of the NP-completeness of Cyclic Ordering

The definitions that the Palomar entry `CyclicOrdering` states its theorem with, between the
markers of `scripts/sync_challenge_defs.py`, which copies them word for word into
`palomar/CyclicOrdering/Challenge.lean`. They use only Mathlib and CSLib: polynomial time on
CSLib's multi-tape Turing machines with a binary alphabet and finitely many states, NP by
polynomial-time verifiers, polynomial-time many-one reductions, NP-hardness, and Cyclic Ordering.
`Complexity.CyclicOrdering.Bridge` proves that they agree with the library's.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace CyclicOrderingChallenge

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

/-- The positions `f` satisfy the triple `(a, b, c)`: `f a < f b < f c`, `f b < f c < f a` or
`f c < f a < f b`. -/
def CyclicBy (f : ℕ → ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  (f t.1 < f t.2.1 ∧ f t.2.1 < f t.2.2) ∨ (f t.2.1 < f t.2.2 ∧ f t.2.2 < f t.1) ∨
    (f t.2.2 < f t.1 ∧ f t.1 < f t.2.1)

/-- **Cyclic Ordering**: the lists of triples of natural numbers that injective positions satisfy,
that is, that are derived from one cyclic ordering of the elements. -/
def CyclicOrdering : Set (List (ℕ × ℕ × ℕ)) :=
  {C | ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ t ∈ C, CyclicBy f t}

/-- An instance is encoded as the list of its triples, in binary. -/
def encInstance : List (ℕ × ℕ × ℕ) ↪ List Bool :=
  encList (encProd encNat (encProd encNat encNat))

end CyclicOrderingChallenge
-- END SHARED DEFINITIONS
