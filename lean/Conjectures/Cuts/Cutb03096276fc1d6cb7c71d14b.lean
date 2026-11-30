import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- child 1 zh: 每列有三个候选点时，每列抽出两个。证明存在恰好 2n 个点的样本，使加权三元组总量至多为非全同列原三元组权重的 8/27。权重可以任意指定。
-- child 1 en: Retain two of three candidates in each column. Find a sample of size 2n with total triple weight at most eight twenty-sevenths of the original weight excluding triples in a single column, for arbitrary weights on distinct triples.
-- child 2 zh: 构造无界的每列三点方格模板，使不全在同列的三元组的三段横移总权重至多为 (27/16−ε)n²，其中 ε 为固定正常数。
-- child 2 en: Construct unbounded three-per-column grids whose total three-region horizontal wrap weight for triples outside a single column is at most (27/16−ε)n² for a fixed positive ε.

set_option maxHeartbeats 850000 in
theorem Conjectures.Cuts.Cutb03096276fc1d6cb7c71d14b
    (hsample : ∀ (n : ℕ) (U : Finset (ℕ × ℕ)),
      (∀ a ∈ U, a.1 < n) → (∀ j < n, (U.filter (fun a => a.1 = j)).card = 3) →
      ∀ (E : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))),
      (∀ t ∈ E, t.1.1 ∈ U ∧ t.1.2 ∈ U ∧ t.2 ∈ U ∧
        t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2) →
      ∀ w : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → ℕ,
      ∃ S ⊆ U, S.card = 2*n ∧ (∀ j < n, (S.filter (fun a => a.1 = j)).card = 2) ∧
        27*(∑ t ∈ E.filter (fun t => t.1.1 ∈ S ∧ t.1.2 ∈ S ∧ t.2 ∈ S), w t) ≤
        8*(∑ t ∈ E.filter (fun t => ¬(t.1.1.1 = t.1.2.1 ∧ t.1.2.1 = t.2.1)), w t))
    (hgrid : have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ U : Finset (ℕ × ℕ),
      (∀ a ∈ U, a.1 < n ∧ a.2 < n) ∧
      (∀ j < n, (U.filter (fun a => a.1 = j)).card = 3) ∧
      (↑(∑ t ∈ (x4 U).filter (fun t => ¬(t.1.1.1 = t.1.2.1 ∧ t.1.2.1 = t.2.1)),
        x2 n t.1.1 t.1.2 t.2) : ℝ) ≤ (27/16-ε)*(n:ℝ)*(n:ℝ)) :
    (have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x2 : ℕ) (x3 x4 x5 : ℕ × ℕ) => ((if x1 x3 x4 x5 = (0 : ℤ) then x2 - (x5.1 - x3.1) else (0 : ℕ)) + if x1 x3 x4 x5 = -↑x2 * (↑x4.2 - ↑x3.2) then x5.1 - x4.1 else (0 : ℕ)) + if x1 x3 x4 x5 = ↑x2 * (↑x5.2 - ↑x4.2) then x4.1 - x3.1 else (0 : ℕ); let x3 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x3 x4 : ℕ × ℕ) => x3.1 < x4.1 ∨ x3.1 = x4.1 ∧ x3.2 < x4.2; have x4 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x4 : Finset (ℕ × ℕ)) => {x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x3 x5.1.1 x5.1.2 ∧ x3 x5.1.2 x5.2}; ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ ∃ (x8 : Finset (ℕ × ℕ)), (∀ x9 ∈ x8, x9.1 < x7 ∧ x9.2 < x7) ∧ ((3 / 2 : ℝ) + x5) * ↑x7 * ↑x7 + ↑(∑ x9 ∈ x4 x8, x2 x7 x9.1.1 x9.1.2 x9.2) ≤ ↑x8.card * ↑x7) := by
  classical
  dsimp only at hgrid ⊢
  obtain ⟨ε, hε, grid⟩ := hgrid
  refine ⟨8*ε/27, by positivity, ?_⟩
  intro B
  obtain ⟨n, hn, U, hU, hcols, hcost⟩ := grid B
  let ltxy (a b : ℕ × ℕ) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
  let triples (A : Finset (ℕ × ℕ)) :=
    ((A ×ˢ A) ×ˢ A).filter (fun t => ltxy t.1.1 t.1.2 ∧ ltxy t.1.2 t.2)
  let weight (t : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : ℕ := by
    let a := t.1.1
    let b := t.1.2
    let c := t.2
    let det : ℤ := ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2)-((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1)
    exact ((if det = 0 then n-(c.1-a.1) else 0) +
      (if det = -(n:ℤ)*((b.2:ℤ)-a.2) then c.1-b.1 else 0)) +
      (if det = (n:ℤ)*((c.2:ℤ)-b.2) then b.1-a.1 else 0)
  let mixed := (triples U).filter (fun t => ¬(t.1.1.1 = t.1.2.1 ∧ t.1.2.1 = t.2.1))
  change (↑(∑ t ∈ mixed, weight t) : ℝ) ≤ _ at hcost
  have hdistinct : ∀ t ∈ triples U, t.1.1 ∈ U ∧ t.1.2 ∈ U ∧ t.2 ∈ U ∧
      t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 := by
    rintro ⟨⟨a,b⟩,c⟩ ht
    obtain ⟨hmem, hab, hbc⟩ := Finset.mem_filter.mp ht
    obtain ⟨habU,hc⟩ := Finset.mem_product.mp hmem
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp habU
    refine ⟨ha,hb,hc,?_,?_,?_⟩ <;> intro h <;> dsimp [ltxy] at hab hbc h <;> subst_vars <;> omega
  obtain ⟨S, hSU, hcard, _, hsum⟩ :=
    hsample n U (fun a ha => (hU a ha).1) hcols (triples U) hdistinct weight
  have heq : (triples U).filter (fun t => t.1.1 ∈ S ∧ t.1.2 ∈ S ∧ t.2 ∈ S) = triples S := by
    apply Finset.ext
    intro t
    simp only [triples, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨_, ho⟩, ha, hb, hc⟩
      exact ⟨⟨⟨ha,hb⟩,hc⟩, ho⟩
    · rintro ⟨⟨⟨ha,hb⟩,hc⟩, ho⟩
      exact ⟨⟨⟨⟨hSU ha,hSU hb⟩,hSU hc⟩,ho⟩, ha,hb,hc⟩
  rw [heq] at hsum
  have hreal : 27*(↑(∑ t ∈ triples S, weight t) : ℝ) ≤ 8*(↑(∑ t ∈ mixed, weight t) : ℝ) := by
    exact_mod_cast hsum
  refine ⟨n, hn, S, fun a ha => hU a (hSU ha), ?_⟩
  change (3/2+8*ε/27)*(n:ℝ)*(n:ℝ) + ↑(∑ t ∈ triples S, weight t) ≤ (S.card:ℝ)*n
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hreal, hcost]
