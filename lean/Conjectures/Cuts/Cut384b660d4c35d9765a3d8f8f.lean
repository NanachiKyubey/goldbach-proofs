import Mathlib

noncomputable section

open MeasureTheory

/-! A cut of the wide-arc signed-remainder floor. The frozen target integrates the
prime-weight square against the phase over the set `x12 n` with both `x10 n` and
`x13 n` removed. Two independent inputs are isolated: a floor for the integral over
`x12 n`, and an upper bound for the part that the two removed arc families cut out.
The gluing is the pointwise indicator identity plus additivity of the interval
integral. -/

-- child 1 zh: 对 `x12 n` 上同一复积分的实部给出与冻结目标同形的单侧下界，预算取一半。
-- child 1 en: Floor for the real part of the same integral over `x12 n`, half budget.
-- child 2 zh: 被剔除的两族弧与 `x12 n` 的交集上的实部积分不超过另一半预算。
-- child 2 en: The overlap of the removed arc families with `x12 n` stays under half budget.

set_option maxHeartbeats 2000000 in

theorem Conjectures.Cuts.Cut384b660d4c35d9765a3d8f8f (h1 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; ∀ (e : ℝ), 0 < e → ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → Even n → -(e / (4 : ℝ) * (n : ℝ)) ≤ x14 n (x12 n)) (h2 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; ∀ (e : ℝ), 0 < e → ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → Even n → x14 n (x12 n ∩ (x10 n ∪ x13 n)) ≤ e / (4 : ℝ) * (n : ℝ)) :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 / (4 : ℝ) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => ((x12 x16 \ x13 x16) \ x10 x16) \ x13 x16 := by
  let x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ)
  let x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I)
  let x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5)
  let x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ)
  let x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}
  let x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7)
  let x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8
  let x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}
  let x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}
  let x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11
  let x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12
  let x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}
  let x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re
  let x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 / (4 : ℝ) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19)
  change x15 (fun n => ((x12 n \ x13 n) \ x10 n) \ x13 n)
  have measurableArc : ∀ (Q : ℕ) (r : ℕ → ℝ),
      MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ r q} := by
    intro Q r
    let P : Type := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1}
    have eqn : {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ r q}
        = ⋃ p : P, {t : ℝ | |t - (p.1.2 : ℝ) / (p.1.1 : ℝ)| ≤ r p.1.1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, hq1, hq2, ha, hc, ht⟩
        exact ⟨⟨(q, a), hq1, hq2, ha, hc⟩, ht⟩
      · rintro ⟨⟨⟨q, a⟩, hq1, hq2, ha, hc⟩, ht⟩
        exact ⟨q, a, hq1, hq2, ha, hc, ht⟩
    rw [eqn]
    apply MeasurableSet.iUnion
    intro p
    exact measurableSet_le (by fun_prop) measurable_const
  intro e he
  have hhalf : 0 < e / 2 := by linarith
  obtain ⟨N1, hN1⟩ := h1 (e / 2) hhalf
  obtain ⟨N2, hN2⟩ := h2 (e / 2) hhalf
  refine ⟨max N1 N2, ?_⟩
  intro n hn hEven
  have h1' : -(e / 2 / 4 * (n : ℝ)) ≤ x14 n (x12 n) :=
    hN1 n (le_trans (le_max_left N1 N2) hn) hEven
  have h2' : x14 n (x12 n ∩ (x10 n ∪ x13 n)) ≤ e / 2 / 4 * (n : ℝ) :=
    hN2 n (le_trans (le_max_right N1 N2) hn) hEven
  have hset : (fun n => ((x12 n \ x13 n) \ x10 n) \ x13 n) n
      = x12 n \ (x10 n ∪ x13 n) := by
    show (((x12 n \ x13 n) \ x10 n) \ x13 n) = x12 n \ (x10 n ∪ x13 n)
    ext t
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto
  rw [hset]
  have h5 : MeasurableSet (x5 n) :=
    measurableArc (x4 n) (fun q => (x4 n : ℝ) / ((q : ℝ) * (n : ℝ)))
  have h9 : MeasurableSet (x9 n) :=
    measurableArc (x7 n) (fun q => (x8 n : ℝ) / ((q : ℝ) * (n : ℝ)))
  have h10 : MeasurableSet (x10 n) :=
    measurableArc (x4 n) (fun q => (x8 n : ℝ) / ((q : ℝ) * (n : ℝ)))
  have h13 : MeasurableSet (x13 n) :=
    measurableArc (x7 n)
      (fun q => (x4 n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ)))
  have hA : MeasurableSet (x12 n) := (h9.diff h5).diff (h10.diff h5)
  have hC : MeasurableSet (x10 n ∪ x13 n) := h10.union h13
  have h2c : Continuous x2 := by
    show Continuous (fun t : ℝ => Complex.exp ((↑((2 : ℝ) * Real.pi * t) : ℂ) * Complex.I))
    fun_prop
  have h3c : Continuous (fun t : ℝ => x3 n x1 t) := by
    show Continuous (fun t : ℝ =>
      ∑ k ∈ Finset.range (n + 1), (↑(x1 k) : ℂ) * x2 ((↑k : ℝ) * t))
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul (h2c.comp (by fun_prop)))
  have hcont : Continuous (x6 n) := by
    show Continuous (fun t : ℝ => x3 n x1 t ^ 2 * x2 (-(↑n) * t))
    exact (h3c.pow 2).mul (h2c.comp (by fun_prop))
  have hiA : IntervalIntegrable ((x12 n).indicator (x6 n)) volume 0 1 := by
    have hh := hcont.intervalIntegrable (μ := volume) 0 1
    exact ⟨hh.1.indicator hA, hh.2.indicator hA⟩
  have hiI : IntervalIntegrable (((x12 n ∩ (x10 n ∪ x13 n))).indicator (x6 n)) volume 0 1 := by
    have hh := hcont.intervalIntegrable (μ := volume) 0 1
    exact ⟨hh.1.indicator (hA.inter hC), hh.2.indicator (hA.inter hC)⟩
  have hind : (x12 n \ (x10 n ∪ x13 n)).indicator (x6 n)
      = fun t => (x12 n).indicator (x6 n) t
          - (x12 n ∩ (x10 n ∪ x13 n)).indicator (x6 n) t := by
    funext t
    by_cases h1t : t ∈ x12 n
    · by_cases h2t : t ∈ x10 n ∪ x13 n
      · simp [Set.indicator, Set.mem_sdiff, Set.mem_inter_iff, h1t, h2t]
      · simp [Set.indicator, Set.mem_sdiff, Set.mem_inter_iff, h1t, h2t]
    · simp [Set.indicator, Set.mem_sdiff, Set.mem_inter_iff, h1t]
  have hsplit : x14 n (x12 n \ (x10 n ∪ x13 n))
      = x14 n (x12 n) - x14 n (x12 n ∩ (x10 n ∪ x13 n)) := by
    change (∫ t in (0 : ℝ)..1, (x12 n \ (x10 n ∪ x13 n)).indicator (x6 n) t).re
      = (∫ t in (0 : ℝ)..1, (x12 n).indicator (x6 n) t).re
        - (∫ t in (0 : ℝ)..1, ((x12 n ∩ (x10 n ∪ x13 n))).indicator (x6 n) t).re
    rw [hind, intervalIntegral.integral_sub hiA hiI]
    exact Complex.sub_re _ _
  rw [hsplit]
  linarith
