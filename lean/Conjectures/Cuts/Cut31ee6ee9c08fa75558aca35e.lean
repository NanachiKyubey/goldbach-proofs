import Mathlib

open Finset MeasureTheory

-- child 1 zh: 对所有充分大的偶数 n，任意掩模上的奇整数频率对数素数对积分，其复范数一致不超过 εn。
-- child 1 en: Uniformly over masks, the complex norm of the odd-frequency log-prime pair integral is at most εn for all sufficiently large even n.
-- child 2 zh: 在原平方根分母弧与立方根分母弧的差集上，所有正负非零偶整数频率的对数素数对积分实部至少为 −εn。
-- child 2 en: On the prescribed square-root minus cube-root arc mask, the real integral over all positive and negative nonzero even frequencies is at least −εn for all sufficiently large even n.

-- child 3 zh: 对任意可测掩模，有限连续频率和的非零部分积分等于奇频积分加上非零偶频积分。
-- child 3 en: For every measurable mask, the integral of a finite continuous sum over nonzero frequencies splits into the odd and nonzero even frequencies.

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut31ee6ee9c08fa75558aca35e
    (hOdd :
      let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ M : Set ℝ,
      ‖∫ t in (0:ℝ)..1, M.indicator (fun u =>
        ∑ p ∈ ((range (n+1)).product (range (n+1))).filter
          (fun p => Odd ((p.1 : ℤ)+(p.2 : ℤ)-(n : ℤ))),
          ((w p.1 * w p.2 : ℝ) : ℂ) * E (((p.1 : ℝ)+(p.2 : ℝ)-(n : ℝ))*u)) t‖ ≤ ε*n)
    (hEven : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
      let L := Nat.log 2 (n+2)
      let B := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let C := ⌊Real.sqrt n / (L:ℝ)^4⌋₊
      let H := fun A : ℕ => 256*A*L^2
      let arc := fun A h : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ a.Coprime q ∧
        |t-(a:ℝ)/q| ≤ (h:ℝ)/((q:ℝ)*n)}
      let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let R := range (n+1);
      -(ε*n) ≤ (∫ t in (0:ℝ)..1, (arc C (H C) \ arc B (H B)).indicator (fun u =>
        ∑ p ∈ (R.product R).filter (fun p =>
          let d := (p.1:ℤ)+(p.2:ℤ)-(n:ℤ)
          d ≠ 0 ∧ Even d),
          ((w p.1 * w p.2 : ℝ):ℂ) * E (((p.1:ℝ)+(p.2:ℝ)-(n:ℝ))*u)) t).re)
    (splitIntegral : ∀ (s : Finset (ℕ × ℕ)) (d : (ℕ × ℕ) → ℤ) (f : (ℕ × ℕ) → ℝ → ℂ), (∀ i, Continuous (f i)) → ∀ M : Set ℝ, MeasurableSet M →
      let J := fun (u : Finset (ℕ × ℕ)) => ∫ t in (0:ℝ)..1, M.indicator (fun v => ∑ i ∈ u, f i v) t
      J (s.filter (fun i => d i ≠ 0)) = J (s.filter (fun i => Odd (d i))) +
        J (s.filter (fun i => d i ≠ 0 ∧ Even (d i)))) : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));           have x8 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;           have x9 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;           have x10 : ℕ → ℕ := fun (x10 : ℕ) => (256 : ℕ) * x10 * x7 ^ (2 : ℕ);           have x11 : ℕ → ℕ → Set ℝ := fun (x11 x12 : ℕ) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x11 ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ |x13 - (↑x15 : ℝ) / (↑x14 : ℝ)| ≤ (↑x12 : ℝ) / ((↑x14 : ℝ) * (↑x4 : ℝ))};           have x12 : ℕ → ℝ := fun (x12 : ℕ) => if Nat.Prime x12 then Real.log (↑x12 : ℝ) else (0 : ℝ);           have x13 : ℝ → ℂ := fun (x13 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x13) : ℂ) * Complex.I);           have x14 : Finset ℕ := Finset.range (x4 + (1 : ℕ));           have x15 : ℝ → ℂ := fun (x15 : ℝ) => ∑ x16 ∈ x14.product x14 with x16.1 + x16.2 ≠ x4, (↑(x12 x16.1 * x12 x16.2) : ℂ) * x13 (((↑x16.1 : ℝ) + (↑x16.2 : ℝ) - (↑x4 : ℝ)) * x15);           -(x1 * (↑x4 : ℝ)) ≤ (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (x11 x9 (x10 x9) \ x11 x8 (x10 x8)).indicator x15 x16).re) := by
  have measurableArcs (B : ℕ) (r : ℕ → ℝ) :
      MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / q| ≤ r q} := by
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    simp only [← and_assoc]
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter
      ((isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet)
  intro ε hε
  obtain ⟨N₁, ho⟩ := hOdd (ε/2) (half_pos hε)
  obtain ⟨N₂, hv⟩ := hEven (ε/2) (half_pos hε)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn he
  let L := Nat.log 2 (n+2)
  let B := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let C := ⌊Real.sqrt n / (L:ℝ)^4⌋₊
  let H := fun A : ℕ => 256*A*L^2
  let arc := fun A h : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ a.Coprime q ∧
    |t-(a:ℝ)/q| ≤ (h:ℝ)/((q:ℝ)*n)}
  let M := arc C (H C) \ arc B (H B)
  have hArc (A h : ℕ) : MeasurableSet (arc A h) := measurableArcs A (fun q => (h:ℝ)/((q:ℝ)*n))
  have hM : MeasurableSet M := (hArc _ _).diff (hArc _ _)
  let R := range (n+1)
  let P := R.product R
  let d := fun p : ℕ × ℕ => (p.1:ℤ)+(p.2:ℤ)-(n:ℤ)
  let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  let term := fun (p : ℕ × ℕ) (t : ℝ) =>
    ((w p.1 * w p.2 : ℝ):ℂ) * E (((p.1:ℝ)+(p.2:ℝ)-(n:ℝ))*t)
  let J := fun (s : Finset (ℕ × ℕ)) => ∫ t in (0:ℝ)..1, M.indicator (fun u => ∑ p ∈ s, term p u) t
  have hsum : J (P.filter (fun p => d p ≠ 0)) = J (P.filter (fun p => Odd (d p))) +
      J (P.filter (fun p => d p ≠ 0 ∧ Even (d p))) :=
    splitIntegral P d term (fun p => by dsimp only [term,E]; fun_prop) M hM
  have hnz : P.filter (fun p => p.1 + p.2 ≠ n) = P.filter (fun p => d p ≠ 0) := by
    apply Finset.filter_congr
    intro p _
    dsimp only [d]
    omega
  have oddNorm : ‖J (P.filter (fun p => Odd (d p)))‖ ≤ ε/2*n :=
    ho n ((le_max_left _ _).trans hn) he M
  have evenLower : -(ε/2*n) ≤ (J (P.filter (fun p => d p ≠ 0 ∧ Even (d p)))).re :=
    hv n ((le_max_right _ _).trans hn) he
  have oddLower := (neg_le_neg oddNorm).trans ((abs_le.mp (Complex.abs_re_le_norm _)).1)
  change -(ε*n) ≤ (J (P.filter (fun p => p.1+p.2 ≠ n))).re
  rw [hnz, hsum, Complex.add_re]
  linarith only [oddLower, evenLower]
