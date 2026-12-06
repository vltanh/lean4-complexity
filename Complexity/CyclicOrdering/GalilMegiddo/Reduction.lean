module

public import Complexity.CyclicOrdering.GalilMegiddo.Gadget
public import Complexity.SAT.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Galil and Megiddo's reduction from 3-SAT to Cyclic Ordering

Z. Galil, N. Megiddo, *Cyclic ordering is NP-complete*, Theor. Comput. Sci. 5 (1977) 179–182.
A formula with clauses `x_ν ∨ y_ν ∨ z_ν` over the variables `u₁, …, u_r` gives an instance of
Cyclic Ordering on `3r + 5p` elements: `α_τ, β_τ, γ_τ` for each variable `u_τ`, whose triple is
`α_τ β_τ γ_τ` and that of `ū_τ` the reverse `α_τ γ_τ β_τ`, and five new elements for each clause;
its triples are the sets `Δ⁰_ν` of the clauses.

The source assumes, without loss of generality, that the variables of each clause are distinct
and in increasing order (`SAT.CNF3.IsOrdered`).

## Main results

* `CyclicOrdering.GalilMegiddo.corollary2`: **Corollary 2**, an assignment satisfies every clause
  exactly when the sets `Δ_ν` of the clauses, for the set `S` of its true literals, are consistent
  together.
* `CyclicOrdering.GalilMegiddo.theorem3`: **Theorem 3**, the formula is satisfiable exactly when
  `Δ⁰_1 ∪ … ∪ Δ⁰_p` is consistent.
* `CyclicOrdering.GalilMegiddo.length_reduce`: the instance has `10p` triples.
-/

@[expose] public section

namespace CyclicOrdering.GalilMegiddo

open Function SAT

variable {r p : ℕ}

/-! ### The instance -/

/-- The elements of the instance: `(τ, 0)`, `(τ, 1)`, `(τ, 2)` are `α_τ`, `β_τ`, `γ_τ`, which form
the set `A`, and `(ν, q)` the five new elements of the clause `ν`, which form the set `B_ν`. -/
abbrev Elem (r p : ℕ) := (Fin r × Fin 3) ⊕ (Fin p × Fin 5)

/-- The triple associated with a literal: `α_τ β_τ γ_τ` with `u_τ`, `α_τ γ_τ β_τ` with `ū_τ`. -/
def cot (ℓ : Literal r) : Elem r p × Elem r p × Elem r p :=
  if ℓ.2 then (.inl (ℓ.1, 0), .inl (ℓ.1, 1), .inl (ℓ.1, 2))
  else (.inl (ℓ.1, 0), .inl (ℓ.1, 2), .inl (ℓ.1, 1))

/-- The elements of the gadget of the clause `ν`: `abc`, `def`, `ghi` are the triples of its
literals, and `j, k, l, m, n` its new elements. -/
def emb (F : CNF3 r p) (ν : Fin p) : Pt → Elem r p
  | .a => (cot (F ν).1).1
  | .b => (cot (F ν).1).2.1
  | .c => (cot (F ν).1).2.2
  | .d => (cot (F ν).2.1).1
  | .e => (cot (F ν).2.1).2.1
  | .f => (cot (F ν).2.1).2.2
  | .g => (cot (F ν).2.2).1
  | .h => (cot (F ν).2.2).2.1
  | .i => (cot (F ν).2.2).2.2
  | .j => .inr (ν, 0)
  | .k => .inr (ν, 1)
  | .l => .inr (ν, 2)
  | .m => .inr (ν, 3)
  | .n => .inr (ν, 4)

/-- The triples of the instance: `Δ⁰_ν` for each clause `ν`. -/
def instanceOn (F : CNF3 r p) : List (Elem r p × Elem r p × Elem r p) :=
  (List.finRange p).flatMap fun ν => delta0.map (mapTriple (emb F ν))

/-- The elements numbered: `Fin (3r + 5p)`. -/
def elemEquiv (r p : ℕ) : Elem r p ≃ Fin (r * 3 + p * 5) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- **The reduction**: the instance of Cyclic Ordering of the formula `F`. -/
def reduce (F : CNF3 r p) :
    List (Fin (r * 3 + p * 5) × Fin (r * 3 + p * 5) × Fin (r * 3 + p * 5)) :=
  (instanceOn F).map (mapTriple (elemEquiv r p))

/-- The instance has `10p` triples (`size`, Galil, Megiddo 1977: "not more than `10p`"). -/
theorem length_reduce (F : CNF3 r p) : (reduce F).length = 10 * p := by
  simp [reduce, instanceOn, delta0, List.length_flatMap]
  omega

/-- `Δ_ν` for the set `S` of the literals that hold under `σ`. -/
def deltaOf (F : CNF3 r p) (σ : Fin r → Bool) (ν : Fin p) :
    List (Elem r p × Elem r p × Elem r p) :=
  (delta (decide ((F ν).1.Holds σ)) (decide ((F ν).2.1.Holds σ))
    (decide ((F ν).2.2.Holds σ))).map (mapTriple (emb F ν))

/-- `Δ_1 ∪ … ∪ Δ_p` for the set `S` of the literals that hold under `σ`. -/
def deltaAll (F : CNF3 r p) (σ : Fin r → Bool) : List (Elem r p × Elem r p × Elem r p) :=
  (List.finRange p).flatMap (deltaOf F σ)

theorem instanceOn_subset (F : CNF3 r p) (σ : Fin r → Bool) : instanceOn F ⊆ deltaAll F σ := by
  intro t ht
  simp only [instanceOn, deltaAll, deltaOf, delta, List.mem_flatMap, List.mem_map] at ht ⊢
  obtain ⟨ν, hν, t', ht', rfl⟩ := ht
  exact ⟨ν, hν, t', List.mem_append_left _ ht', rfl⟩

/-- The fourteen elements of a gadget are distinct. -/
theorem emb_injective {F : CNF3 r p} (hF : F.IsOrdered) (ν : Fin p) : Injective (emb F ν) := by
  obtain ⟨h1, h2⟩ := hF ν
  rw [Fin.lt_def] at h1 h2
  intro u v huv
  cases u <;> cases v <;> simp only [emb, cot] at huv <;> (try rfl) <;> (try split_ifs at huv) <;>
    simp [Fin.ext_iff] at huv <;> omega

/-! ### Corollary 2: one ordering for all the clauses -/

/-- The position of `α_τ, β_τ, γ_τ` in the ordering `C₀` of `A`, within the block of `u_τ`:
`α_τ β_τ γ_τ` if `u_τ` is false, `α_τ γ_τ β_τ` if it is true. -/
def slot (σ : Fin r → Bool) (x : Fin r × Fin 3) : ℕ :=
  if x.2 = 0 then 0 else if x.2 = 1 then (if σ x.1 then 2 else 1) else (if σ x.1 then 1 else 2)

/-- The position of an element of `A` in `C₀`, the blocks of the variables in increasing order. -/
def aKey (σ : Fin r → Bool) (x : Fin r × Fin 3) : ℕ := 3 * x.1 + slot σ x

/-- Whether an element of the gadget is one of `a, …, i`, of the set `A`. -/
def Pt.isA : Pt → Bool
  | .a | .b | .c | .d | .e | .f | .g | .h | .i => true
  | _ => false

/-- The block of an element of `A` in the gadget: `0` for `a, b, c`, `1` for `d, e, f`, `2` for
`g, h, i`. -/
def Pt.block : Pt → ℕ
  | .d | .e | .f => 1
  | .g | .h | .i => 2
  | _ => 0

/-- The index of a new element: `0, …, 4` for `j, …, n`. -/
def Pt.bIdx : Pt → ℕ
  | .k => 1
  | .l => 2
  | .m => 3
  | .n => 4
  | _ => 0

/-- The new element of index `q`. -/
def bPt : Fin 5 → Pt := ![.j, .k, .l, .m, .n]

/-- The place of an element of `A` within its block in the row of the table. -/
def slotL (sx sy sz : Bool) : Pt → ℕ
  | .b => if sx then 2 else 1
  | .c => if sx then 1 else 2
  | .e => if sy then 2 else 1
  | .f => if sy then 1 else 2
  | .h => if sz then 2 else 1
  | .i => if sz then 1 else 2
  | _ => 0

/-- The last element of `A` before `u` in the row `row`. -/
def predA (row : List Pt) (u : Pt) : Pt :=
  ((row.take (row.idxOf u)).filter Pt.isA).getLast?.getD .a

/-- The element of `A` that an element of the gadget follows in the row of the table: itself for an
element of `A`. -/
def pa (sx sy sz : Bool) (u : Pt) : Pt := if u.isA then u else predA (table sx sy sz) u

/-- The place of `u` after `pa u`: `0` for an element of `A`, `1 + q` for the new element `q`. -/
def offL (u : Pt) : ℕ := if u.isA then 0 else 1 + u.bIdx

/-- The place in the row of the element of `A` that `u` follows, by blocks. -/
def lkey (sx sy sz : Bool) (u : Pt) : ℕ :=
  3 * (pa sx sy sz u).block + slotL sx sy sz (pa sx sy sz u)

/-- In each row of the table, the elements of `A` are in blocks in the order `abc`, `def`, `ghi`,
each block in the order of its triple or of its reverse, and each new element follows an element of
`A`, after the other new elements of lower index that follow it. -/
theorem table_lex (sx sy sz : Bool) (hs : (sx || sy || sz) = true) :
    (∀ u, (pa sx sy sz u).isA = true) ∧ ∀ u v,
      (lkey sx sy sz u < lkey sx sy sz v ∨ (lkey sx sy sz u = lkey sx sy sz v ∧ offL u < offL v)) ↔
        tablePos sx sy sz u < tablePos sx sy sz v := by
  revert sx sy sz
  decide +kernel

theorem slotL_le (sx sy sz : Bool) (u : Pt) : slotL sx sy sz u ≤ 2 := by
  revert sx sy sz u
  decide

theorem block_le (u : Pt) : u.block ≤ 2 := by
  revert u
  decide

/-- An element of `A` of the gadget: its variable and its place in the triples. -/
def embA (F : CNF3 r p) (ν : Fin p) (u : Pt) : Fin r × Fin 3 :=
  match emb F ν u with
  | .inl x => x
  | .inr _ => ((F ν).1.1, 0)

/-- The variable of the block `b` of the clause `ν`. -/
def blockVar (F : CNF3 r p) (ν : Fin p) : ℕ → ℕ
  | 0 => (F ν).1.1
  | 1 => (F ν).2.1.1
  | _ => (F ν).2.2.1

theorem emb_of_isA (F : CNF3 r p) (ν : Fin p) {u : Pt} (hu : u.isA = true) :
    emb F ν u = .inl (embA F ν u) := by
  cases u <;> simp [Pt.isA] at hu <;> simp only [embA, emb, cot] <;> split_ifs <;> rfl

theorem emb_of_not_isA (F : CNF3 r p) (ν : Fin p) {u : Pt} (hu : u.isA = false) :
    ∃ h : u.bIdx < 5, emb F ν u = .inr (ν, ⟨u.bIdx, h⟩) ∧ bPt ⟨u.bIdx, h⟩ = u := by
  cases u <;> simp [Pt.isA] at hu <;> exact ⟨by simp [Pt.bIdx], rfl, rfl⟩

/-- The position in `C₀` of an element of `A` of the gadget, by the block and the place in the row of
the table. -/
theorem aKey_embA (F : CNF3 r p) (σ : Fin r → Bool) (ν : Fin p) {u : Pt} (hu : u.isA = true) :
    aKey σ (embA F ν u) = 3 * blockVar F ν u.block +
      slotL (decide ((F ν).1.Holds σ)) (decide ((F ν).2.1.Holds σ)) (decide ((F ν).2.2.Holds σ))
        u := by
  cases u <;> simp [Pt.isA] at hu <;>
    simp only [aKey, slot, embA, emb, cot, blockVar, Pt.block, slotL, Literal.Holds] <;>
    split_ifs <;> simp_all

/-- `G = 5p + 1`: the positions of `C₀` are spaced by `G`, and the new elements go in between. -/
def gap (p : ℕ) : ℕ := 5 * p + 1

/-- The positions of the ordering `C` of all the elements: `C₀` on `A`, spaced by `gap p`, and each
new element of the clause `ν` after the element of `A` that it follows in the row of the table for
`ν`. -/
def pos (F : CNF3 r p) (σ : Fin r → Bool) : Elem r p → ℕ
  | .inl x => gap p * aKey σ x
  | .inr (ν, q) => gap p * aKey σ (embA F ν (pa (decide ((F ν).1.Holds σ))
      (decide ((F ν).2.1.Holds σ)) (decide ((F ν).2.2.Holds σ)) (bPt q))) + (1 + 5 * ν + q)

theorem mul_add_lt_mul_add_iff {G X Y o₁ o₂ : ℕ} (h₁ : o₁ < G) (h₂ : o₂ < G) :
    G * X + o₁ < G * Y + o₂ ↔ X < Y ∨ (X = Y ∧ o₁ < o₂) := by
  constructor
  · intro h
    rcases lt_trichotomy X Y with hXY | rfl | hXY
    · exact Or.inl hXY
    · exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_left G (Nat.succ_le_of_lt hXY)
      rw [Nat.mul_succ] at this
      omega
  · rintro (hXY | ⟨rfl, ho⟩)
    · have := Nat.mul_le_mul_left G (Nat.succ_le_of_lt hXY)
      rw [Nat.mul_succ] at this
      omega
    · omega

/-- The ordering `C` restricted to the gadget of a satisfied clause is the row of the table. -/
theorem pos_emb_lt_iff {F : CNF3 r p} (hF : F.IsOrdered) (σ : Fin r → Bool) (ν : Fin p)
    (hs : (decide ((F ν).1.Holds σ) || decide ((F ν).2.1.Holds σ) ||
      decide ((F ν).2.2.Holds σ)) = true) (u v : Pt) :
    pos F σ (emb F ν u) < pos F σ (emb F ν v) ↔
      tablePos (decide ((F ν).1.Holds σ)) (decide ((F ν).2.1.Holds σ))
        (decide ((F ν).2.2.Holds σ)) u <
      tablePos (decide ((F ν).1.Holds σ)) (decide ((F ν).2.1.Holds σ))
        (decide ((F ν).2.2.Holds σ)) v := by
  set sx := decide ((F ν).1.Holds σ)
  set sy := decide ((F ν).2.1.Holds σ)
  set sz := decide ((F ν).2.2.Holds σ)
  obtain ⟨hA, hlex⟩ := table_lex sx sy sz hs
  rw [← hlex]
  have hν := ν.isLt
  -- the position of an element of the gadget: `gap p * (3 * var + slot) + offset`
  have key : ∀ w : Pt, pos F σ (emb F ν w) = gap p * (3 * blockVar F ν (pa sx sy sz w).block +
      slotL sx sy sz (pa sx sy sz w)) + (if w.isA then 0 else 1 + 5 * ν + w.bIdx) := by
    intro w
    cases hw : w.isA
    · obtain ⟨hb, he, hbPt⟩ := emb_of_not_isA F ν hw
      rw [he, pos, hbPt, aKey_embA F σ ν (hA w)]
      simp only [Bool.false_eq_true, ite_false]
      rfl
    · rw [emb_of_isA F ν hw, pos, aKey_embA F σ ν hw]
      simp only [pa, hw, ite_true, add_zero]
      rfl
  have hoff : ∀ w : Pt, (if w.isA then 0 else 1 + 5 * ν + w.bIdx) < gap p := by
    intro w
    have : w.bIdx ≤ 4 := by cases w <;> simp [Pt.bIdx]
    unfold gap
    split_ifs <;> omega
  rw [key, key, mul_add_lt_mul_add_iff (hoff u) (hoff v)]
  -- the variables of the blocks increase
  obtain ⟨h1, h2⟩ := hF ν
  rw [Fin.lt_def] at h1 h2
  have hbu := block_le (pa sx sy sz u)
  have hbv := block_le (pa sx sy sz v)
  have hsu := slotL_le sx sy sz (pa sx sy sz u)
  have hsv := slotL_le sx sy sz (pa sx sy sz v)
  have hou : u.bIdx ≤ 4 := by cases u <;> simp [Pt.bIdx]
  have hov : v.bIdx ≤ 4 := by cases v <;> simp [Pt.bIdx]
  unfold lkey offL
  generalize (pa sx sy sz u).block = bu at *
  generalize (pa sx sy sz v).block = bv at *
  interval_cases bu <;> interval_cases bv <;> simp only [blockVar] <;> split_ifs <;> omega

/-- The positions `pos` are injective. -/
theorem pos_injective (F : CNF3 r p) (σ : Fin r → Bool) : Injective (pos F σ) := by
  have hslot : ∀ x : Fin r × Fin 3, slot σ x ≤ 2 := fun x => by
    unfold slot
    split_ifs <;> omega
  have hoff : ∀ (ν : Fin p) (q : Fin 5), 1 + 5 * (ν : ℕ) + q < gap p := fun ν q => by
    have := ν.isLt
    have := q.isLt
    unfold gap
    omega
  have hG : 0 < gap p := by unfold gap; omega
  have heq : ∀ {X Y o₁ o₂ : ℕ}, o₁ < gap p → o₂ < gap p → gap p * X + o₁ = gap p * Y + o₂ →
      X = Y ∧ o₁ = o₂ := by
    intro X Y o₁ o₂ h₁ h₂ h
    have a := mul_add_lt_mul_add_iff h₁ h₂ (X := X) (Y := Y)
    have b := mul_add_lt_mul_add_iff h₂ h₁ (X := Y) (Y := X)
    omega
  rintro (x | ⟨ν, q⟩) (y | ⟨ν', q'⟩) h
  · simp only [pos] at h
    have hk : aKey σ x = aKey σ y := by
      have := heq hG hG (by simpa using h)
      exact this.1
    unfold aKey at hk
    have hx := hslot x
    have hy := hslot y
    have h1 : (x.1 : ℕ) = y.1 := by omega
    have h2 : slot σ x = slot σ y := by omega
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    obtain rfl : x1 = y1 := Fin.ext h1
    unfold slot at h2
    fin_cases x2 <;> fin_cases y2 <;> simp at h2 ⊢ <;> split_ifs at h2 <;> omega
  · simp only [pos] at h
    have := (heq hG (hoff ν' q') (by simpa using h)).2
    omega
  · simp only [pos] at h
    have := (heq (hoff ν q) hG (by simpa using h)).2
    omega
  · simp only [pos] at h
    have := (heq (hoff ν q) (hoff ν' q') h).2
    have hq := q.isLt
    have hq' := q'.isLt
    have hνν : (ν : ℕ) = ν' := by omega
    have hqq : (q : ℕ) = q' := by omega
    rw [Fin.ext hνν, Fin.ext hqq]

/-- **Corollary 2** (`cor2`, Galil, Megiddo 1977). The set `S` of the literals that hold under `σ` meets
every clause exactly when `Δ_1 ∪ … ∪ Δ_p` is consistent.

For "only if", the source takes the cyclic ordering `C₀` of `A` whose block of `u_τ` is
`α_τ β_τ γ_τ` if `ū_τ ∈ S` and `α_τ γ_τ β_τ` if `u_τ ∈ S`, and extends it by the new elements of
each clause, placed as in the row of the table for that clause (`pos`). -/
theorem corollary2 {F : CNF3 r p} (hF : F.IsOrdered) (σ : Fin r → Bool) :
    (∀ ν, (F ν).1.Holds σ ∨ (F ν).2.1.Holds σ ∨ (F ν).2.2.Holds σ) ↔
      SatisfiableOn (deltaAll F σ) := by
  constructor
  · intro hσ
    refine ⟨pos F σ, pos_injective F σ, fun t ht => ?_⟩
    simp only [deltaAll, deltaOf, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨ν, -, t', ht', rfl⟩ := ht
    have hs : (decide ((F ν).1.Holds σ) || decide ((F ν).2.1.Holds σ) ||
        decide ((F ν).2.2.Holds σ)) = true := by
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hσ ν
    rw [cyclicBy_mapTriple]
    exact (cyclicBy_congr (f := pos F σ ∘ emb F ν) (fun u v => pos_emb_lt_iff hF σ ν hs u v) t').2
      ((table_spec _ _ _ hs).2 t' ht')
  · rintro ⟨f, hf, h⟩ ν
    have hν : SatisfiableOn (delta (decide ((F ν).1.Holds σ)) (decide ((F ν).2.1.Holds σ))
        (decide ((F ν).2.2.Holds σ))) :=
      ⟨f ∘ emb F ν, hf.comp (emb_injective hF ν), fun t ht =>
        h _ (List.mem_flatMap.2 ⟨ν, List.mem_finRange ν, List.mem_map_of_mem ht⟩)⟩
    simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using (lemma1 _ _ _).2 hν

/-! ### Theorem 3 -/

/-- With injective positions, a literal is in `S`, the literals whose triple is not satisfied,
exactly when it holds under the assignment that makes `u_τ` true when `α_τ β_τ γ_τ` is not
satisfied. -/
theorem holds_iff {f : Elem r p → ℕ} (hf : Injective f) (ℓ : Literal r) :
    ℓ.Holds (fun τ => !decide (CyclicBy f (.inl (τ, 0), .inl (τ, 1), .inl (τ, 2)))) ↔
      ¬ CyclicBy f (cot ℓ) := by
  obtain ⟨τ, s⟩ := ℓ
  have h01 : f (.inl (τ, 0)) ≠ f (.inl (τ, 1)) := fun e => by simpa using hf e
  have h12 : f (.inl (τ, 1)) ≠ f (.inl (τ, 2)) := fun e => by simpa using hf e
  have h20 : f (.inl (τ, 2)) ≠ f (.inl (τ, 0)) := fun e => by simpa using hf e
  have hor := cyclicBy_or_cyclicBy_swap h01 h12 h20
  have hnot : ¬ (CyclicBy f (.inl (τ, 0), .inl (τ, 1), .inl (τ, 2)) ∧
      CyclicBy f (.inl (τ, 0), .inl (τ, 2), .inl (τ, 1))) := fun ⟨h1, h2⟩ => by
    simp only [CyclicBy] at h1 h2
    omega
  cases s <;> simp only [Literal.Holds, cot] <;> simp
  exact ⟨fun h1 h2 => hnot ⟨h1, h2⟩, fun h => hor.resolve_right h⟩

/-- **Theorem 3** (`thm3`, Galil, Megiddo 1977). A formula with three literals in each clause, on distinct
variables in increasing order, is satisfiable exactly when its instance of Cyclic Ordering,
`Δ⁰_1 ∪ … ∪ Δ⁰_p`, is satisfiable. -/
theorem theorem3 {F : CNF3 r p} (hF : F.IsOrdered) : F.Satisfiable ↔ Satisfiable (reduce F) := by
  rw [satisfiable_iff_satisfiableOn, reduce, satisfiableOn_map_equiv]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ((corollary2 hF σ).1 hσ).mono (instanceOn_subset F σ)
  · rintro ⟨f, hf, h⟩
    set σ : Fin r → Bool := fun τ => !decide (CyclicBy f (.inl (τ, 0), .inl (τ, 1), .inl (τ, 2)))
    refine ⟨σ, fun ν => ?_⟩
    -- the triples of `Δ_ν` for this `S` are all satisfied, so `S` meets the clause by Lemma 1
    have hcot : ∀ (ℓ : Literal r) (s : Bool), s = decide (ℓ.Holds σ) →
        CyclicBy f (if s then ((cot (p := p) ℓ).1, (cot ℓ).2.2, (cot ℓ).2.1) else cot ℓ) := by
      rintro ℓ s rfl
      have hℓ := holds_iff hf ℓ
      by_cases hh : ℓ.Holds σ
      · simp only [hh, decide_true, ite_true]
        have hn := hℓ.1 hh
        obtain ⟨τ, s⟩ := ℓ
        have h01 : f (.inl (τ, 0)) ≠ f (.inl (τ, 1)) := fun e => by simpa using hf e
        have h12 : f (.inl (τ, 1)) ≠ f (.inl (τ, 2)) := fun e => by simpa using hf e
        have h20 : f (.inl (τ, 2)) ≠ f (.inl (τ, 0)) := fun e => by simpa using hf e
        cases s <;> simp only [cot] at hn ⊢ <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] at hn ⊢
        · exact (cyclicBy_or_cyclicBy_swap h01 h12 h20).resolve_right hn
        · exact (cyclicBy_or_cyclicBy_swap h01 h12 h20).resolve_left hn
      · simp only [hh, decide_false, Bool.false_eq_true, ite_false]
        exact not_not.1 (mt hℓ.2 hh)
    have hν : SatisfiableOn (delta (decide ((F ν).1.Holds σ)) (decide ((F ν).2.1.Holds σ))
        (decide ((F ν).2.2.Holds σ))) := by
      refine ⟨f ∘ emb F ν, hf.comp (emb_injective hF ν), fun t ht => ?_⟩
      simp only [delta, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ht | rfl | rfl | rfl
      · exact h _ (List.mem_flatMap.2 ⟨ν, List.mem_finRange ν, List.mem_map_of_mem ht⟩)
      · have := hcot (F ν).1 _ rfl
        unfold cotX
        split_ifs at this ⊢ <;> exact this
      · have := hcot (F ν).2.1 _ rfl
        unfold cotY
        split_ifs at this ⊢ <;> exact this
      · have := hcot (F ν).2.2 _ rfl
        unfold cotZ
        split_ifs at this ⊢ <;> exact this
    simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using (lemma1 _ _ _).2 hν

end CyclicOrdering.GalilMegiddo
