module

public import Complexity.CyclicOrdering.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Galil and Megiddo's gadget for a clause

Z. Galil, N. Megiddo, *Cyclic ordering is NP-complete*, Theor. Comput. Sci. 5 (1977) 179–182.
To the clause `x ∨ y ∨ z` the reduction associates the cyclically ordered triples `abc`, `def`,
`ghi` of its literals, five new elements `j, k, l, m, n`, and the ten triples

`Δ⁰ = {acj, bjk, ckl, dfj, ejl, flm, gik, hkm, imn, nml}`.

For a set `S` of literals, `Δ` adds to `Δ⁰` the triple of each literal of the clause not in `S`,
and the reverse of the triple (`acb` for `abc`) of each literal in `S`.

## Main results

* `CyclicOrdering.GalilMegiddo.table_spec`: the source's table, a linear ordering of the fourteen
  elements for each `S` that meets the clause, satisfying `Δ`.
* `CyclicOrdering.GalilMegiddo.not_consistent_delta0`: the source's chains of implications: no
  ordering satisfies `Δ⁰ ∪ {abc, def, ghi}`.
* `CyclicOrdering.GalilMegiddo.lemma1`: **Lemma 1**, `S` meets the clause exactly when `Δ` is
  consistent.
-/

@[expose] public section

namespace CyclicOrdering.GalilMegiddo

open Function

/-- The fourteen elements of the gadget of a clause `x ∨ y ∨ z`: `a, b, c`, `d, e, f` and `g, h, i`,
those of the triples of `x`, `y` and `z`, and the new elements `j, k, l, m, n`. -/
inductive Pt
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n
  deriving DecidableEq, Fintype

/-- `Δ⁰ = {acj, bjk, ckl, dfj, ejl, flm, gik, hkm, imn, nml}`. -/
def delta0 : List (Pt × Pt × Pt) :=
  [(.a, .c, .j), (.b, .j, .k), (.c, .k, .l), (.d, .f, .j), (.e, .j, .l), (.f, .l, .m),
    (.g, .i, .k), (.h, .k, .m), (.i, .m, .n), (.n, .m, .l)]

/-- The triple of `x` in `Δ`: `abc` if `x ∉ S`, its reverse `acb` if `x ∈ S`. -/
def cotX (sx : Bool) : Pt × Pt × Pt := if sx then (.a, .c, .b) else (.a, .b, .c)

/-- The triple of `y` in `Δ`: `def` if `y ∉ S`, `dfe` if `y ∈ S`. -/
def cotY (sy : Bool) : Pt × Pt × Pt := if sy then (.d, .f, .e) else (.d, .e, .f)

/-- The triple of `z` in `Δ`: `ghi` if `z ∉ S`, `gih` if `z ∈ S`. -/
def cotZ (sz : Bool) : Pt × Pt × Pt := if sz then (.g, .i, .h) else (.g, .h, .i)

/-- `Δ`, for the set `S` of literals, where `sx`, `sy`, `sz` say whether `x`, `y`, `z` are in
`S`. -/
def delta (sx sy sz : Bool) : List (Pt × Pt × Pt) := delta0 ++ [cotX sx, cotY sy, cotZ sz]

/-- The source's table: for each `S` that meets the clause, a linear ordering of the fourteen
elements that satisfies `Δ`. -/
def table : Bool → Bool → Bool → List Pt
  | true, false, false => [.a, .c, .k, .m, .b, .d, .e, .f, .j, .l, .n, .g, .h, .i]
  | false, true, false => [.a, .b, .c, .j, .k, .d, .m, .f, .l, .n, .e, .g, .h, .i]
  | false, false, true => [.a, .b, .c, .d, .e, .f, .j, .k, .l, .n, .g, .i, .m, .h]
  | true, true, false => [.a, .c, .k, .m, .b, .d, .f, .e, .j, .l, .n, .g, .h, .i]
  | true, false, true => [.a, .c, .k, .m, .b, .d, .e, .f, .j, .l, .n, .g, .i, .h]
  | false, true, true => [.a, .b, .c, .j, .k, .d, .m, .f, .l, .n, .e, .g, .i, .h]
  | true, true, true => [.a, .c, .b, .j, .k, .d, .m, .f, .l, .n, .e, .g, .i, .h]
  | false, false, false => []

/-- The position of an element in the row of the table. -/
def tablePos (sx sy sz : Bool) (u : Pt) : ℕ := (table sx sy sz).idxOf u

/-- **The table** (Galil, Megiddo 1977, Lemma 1, proof of "only if"). For each `S` that meets the
clause, the row of the table is a linear ordering of the fourteen elements that satisfies `Δ`. -/
theorem table_spec (sx sy sz : Bool) (hs : (sx || sy || sz) = true) :
    Injective (tablePos sx sy sz) ∧ ∀ t ∈ delta sx sy sz, CyclicBy (tablePos sx sy sz) t := by
  revert sx sy sz
  decide +kernel

/-- **The chains of implications** (Galil, Megiddo 1977, Lemma 1, proof of "if"). No ordering
satisfies `Δ⁰ ∪ {abc, def, ghi}`:
`abc → bcj → cjk → jkl` (by `acj`, `bjk`, `ckl`), `def → efj → fjl → jlm` (by `dfj`, `ejl`, `flm`),
`ghi → hik → ikm → kmn` (by `gik`, `hkm`, `imn`) and `jkl → klm → lmn` (by `jlm`, `kmn`), and `lmn`
contradicts `nml`. -/
theorem not_consistent_delta0 (p : Pt → ℕ) (h0 : ∀ t ∈ delta0, CyclicBy p t)
    (habc : CyclicBy p (.a, .b, .c)) (hdef : CyclicBy p (.d, .e, .f))
    (hghi : CyclicBy p (.g, .h, .i)) : False := by
  have acj := h0 (.a, .c, .j) (by simp [delta0])
  have bjk := h0 (.b, .j, .k) (by simp [delta0])
  have ckl := h0 (.c, .k, .l) (by simp [delta0])
  have dfj := h0 (.d, .f, .j) (by simp [delta0])
  have ejl := h0 (.e, .j, .l) (by simp [delta0])
  have flm := h0 (.f, .l, .m) (by simp [delta0])
  have gik := h0 (.g, .i, .k) (by simp [delta0])
  have hkm := h0 (.h, .k, .m) (by simp [delta0])
  have imn := h0 (.i, .m, .n) (by simp [delta0])
  have nml := h0 (.n, .m, .l) (by simp [delta0])
  have jkl := ((habc.trans acj).trans bjk).trans ckl
  have jlm := ((hdef.trans dfj).trans ejl).trans flm
  have kmn := ((hghi.trans gik).trans hkm).trans imn
  have lmn := (jkl.trans jlm).trans kmn
  exact lmn.not_reverse nml

/-- **Lemma 1** (`lem1`, Galil, Megiddo 1977), for one clause. The set `S` of literals meets the clause
`x ∨ y ∨ z` exactly when `Δ` is consistent. -/
theorem lemma1 (sx sy sz : Bool) : (sx || sy || sz) = true ↔ SatisfiableOn (delta sx sy sz) := by
  constructor
  · intro hs
    exact ⟨_, table_spec sx sy sz hs⟩
  · rintro ⟨p, -, hp⟩
    by_contra hs
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
    exact not_consistent_delta0 p (fun t ht => hp t (List.mem_append_left _ ht))
      (hp _ (by simp [delta, cotX])) (hp _ (by simp [delta, cotY])) (hp _ (by simp [delta, cotZ]))

end CyclicOrdering.GalilMegiddo
