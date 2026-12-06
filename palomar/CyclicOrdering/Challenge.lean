module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Encoding.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# Challenge: Cyclic Ordering is NP-complete

Z. Galil, N. Megiddo, *Cyclic ordering is NP-complete*, Theor. Comput. Sci. 5 (1977) 179–182,
doi:10.1016/0304-3975(77)90005-6, stated in the vocabulary of Mathlib and CSLib. The definitions
below and the theorems are in the namespace `CyclicOrderingChallenge`.

## The objects (the shared definitions below)

* Polynomial time is that of CSLib's deterministic multi-tape Turing machines with a binary
  alphabet and finitely many states, with time and space bounded by polynomially bounded functions
  of the length of the encoded input (`PolyTime`).
* NP is the class of problems with polynomial-time verifiers and certificates of polynomial length
  (`NP`); a problem is NP-hard when every problem of NP, with any encoding of its instances,
  reduces to it by a polynomial-time map (`NPHard`).
* An instance of Cyclic Ordering is a list of triples of natural numbers, encoded in binary; it
  belongs to the problem when injective positions of the natural numbers put each triple
  `(a, b, c)` in one of the cyclic orders `a b c`, `b c a`, `c a b` (`CyclicOrdering`), that is,
  when the triples are derived from one cyclic ordering of the elements.

Compared theorems, which tie the definitions to known facts:

* `mem_cyclicOrdering_example`: the triples `012` and `120` are derived from one cyclic ordering.
* `not_mem_cyclicOrdering_example`: a triple and its reverse, `012` and `210`, are not.
* `not_mem_cyclicOrdering_chain`: `012`, `023` and `321` are not: the first two force `123`, the
  reverse of the third.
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

namespace CyclicOrderingChallenge

/-- **Cyclic Ordering is NP-complete** (Galil, Megiddo 1977). -/
theorem cyclicOrdering_npComplete : NPComplete encInstance CyclicOrdering := by
  sorry

/-- The triples `012` and `120` are derived from one cyclic ordering. -/
theorem mem_cyclicOrdering_example : [(0, 1, 2), (1, 2, 0)] ∈ CyclicOrdering := by
  sorry

/-- A triple and its reverse are not derived from one cyclic ordering. -/
theorem not_mem_cyclicOrdering_example : [(0, 1, 2), (2, 1, 0)] ∉ CyclicOrdering := by
  sorry

/-- The triples `012` and `023` force `123`, so they are not derived from one cyclic ordering
together with `321`. -/
theorem not_mem_cyclicOrdering_chain : [(0, 1, 2), (0, 2, 3), (3, 2, 1)] ∉ CyclicOrdering := by
  sorry

end CyclicOrderingChallenge
