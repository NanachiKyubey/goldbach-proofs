import Mathlib

-- Circle-method cut of L-goldbach-cut-cfc4456e5e267b2e38aabc8b (central prime pairs for n = 2^k).
-- Separates finite Fourier orthogonality and prime-weight comparison (provable from Mathlib),
-- the Siegel-Walfisz major-arc main term floor on Q(n) = (Nat.log 2 (n + 2))^2,
-- and the one-sided minor-arc saving o(n) on the complement arcs(n)^c.

-- child 1 zh: 圆法正交与素数权上界：对每个 k ≥ 1 与 n = 2^k，中央窗素数多项式与全区间素数多项式配对 e(-nt) 在 [0,1] 上积分的实部不超过 (log n)² 乘以中央窗内的素数对数。
-- child 1 en: Circle-method orthogonality and weight bound: for every k >= 1 and n = 2^k, the real part of the integral on [0, 1] of the central-window prime polynomial times the full prime polynomial times e(-nt) is at most (log n)^2 times the central prime-pair count.
-- child 2 zh: 主弧显式下界：存在常数 c > 0 与阈值 K，使对所有 k ≥ K 与 n = 2^k，上述被积函数限制在模数与半径均不超 (log₂(n+2))² 的主弧并集上时，积分实部至少为 c·n。
-- child 2 en: Major-arc lower bound: there exist c > 0 and K such that for all k >= K and n = 2^k, the real part of the same integrand restricted to the union of major arcs with modulus and numerator cutoff (log_2(n+2))^2 is at least c * n.
-- child 3 zh: 次弧单侧下界：对每个 e > 0 存在阈值 K，使对所有 k ≥ K 与 n = 2^k，上述被积函数在主弧并集补集上的积分实部至少为 -e·n。
-- child 3 en: Minor-arc one-sided floor: for every e > 0 there exists K such that for all k >= K and n = 2^k, the real part of the same integrand on the complement of those major arcs is at least -(e * n).

theorem Conjectures.Cuts.Cutcae761edb2797c4c1802da66
    (hFourier :
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
      let S : Finset ℕ → ℝ → ℂ := fun A t =>
        ∑ m ∈ A, (if Nat.Prime m then (Real.log (m : ℝ) : ℂ) else 0) * E ((m : ℝ) * t);
      ∀ k : ℕ, 1 ≤ k →
        let n : ℕ := 2 ^ k;
        let I : Finset ℕ := {p ∈ Finset.range (n + 1) | n ≤ 3 * p ∧ 3 * p ≤ 2 * n};
        (∫ t in (0 : ℝ)..1, S I t * S (Finset.range (n + 1)) t * E (-(n : ℝ) * t)).re ≤
          Real.log (n : ℝ) ^ 2 * ↑{p ∈ I | Nat.Prime p ∧ Nat.Prime (n - p)}.card)
    (hMajor :
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
      let S : Finset ℕ → ℝ → ℂ := fun A t =>
        ∑ m ∈ A, (if Nat.Prime m then (Real.log (m : ℝ) : ℂ) else 0) * E ((m : ℝ) * t);
      let Q : ℕ → ℕ := fun n => Nat.log 2 (n + 2) ^ 2;
      let arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
        Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))};
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        let n : ℕ := 2 ^ k;
        let I : Finset ℕ := {p ∈ Finset.range (n + 1) | n ≤ 3 * p ∧ 3 * p ≤ 2 * n};
        c * (n : ℝ) ≤ (∫ t in (0 : ℝ)..1,
          (arcs n).indicator (fun u => S I u * S (Finset.range (n + 1)) u * E (-(n : ℝ) * u)) t).re)
    (hMinor :
      let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
      let S : Finset ℕ → ℝ → ℂ := fun A t =>
        ∑ m ∈ A, (if Nat.Prime m then (Real.log (m : ℝ) : ℂ) else 0) * E ((m : ℝ) * t);
      let Q : ℕ → ℕ := fun n => Nat.log 2 (n + 2) ^ 2;
      let arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
        Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))};
      ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        let n : ℕ := 2 ^ k;
        let I : Finset ℕ := {p ∈ Finset.range (n + 1) | n ≤ 3 * p ∧ 3 * p ≤ 2 * n};
        -(e * (n : ℝ)) ≤ (∫ t in (0 : ℝ)..1,
          (arcs n)ᶜ.indicator (fun u => S I u * S (Finset.range (n + 1)) u * E (-(n : ℝ) * u)) t).re) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ (x3 : ℕ),         x2 ≤ x3 →           have x5 : ℕ := (2 : ℕ) ^ x3;           have x6 : Finset ℕ := {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x5 ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x5};           x1 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ) ≤ ↑{x7 ∈ x6 | Nat.Prime x7 ∧ Nat.Prime (x5 - x7)}.card) := by
  classical
  dsimp only at hFourier hMajor hMinor
  obtain ⟨c, hc, K₁, hK₁⟩ := hMajor
  obtain ⟨K₂, hK₂⟩ := hMinor (c / 2) (by linarith)
  refine ⟨c / 2, by linarith, max 1 (max K₁ K₂), ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkM : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkmin : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  set n : ℕ := 2 ^ k
  set I : Finset ℕ := {p ∈ Finset.range (n + 1) | n ≤ 3 * p ∧ 3 * p ≤ 2 * n}
  let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S : Finset ℕ → ℝ → ℂ := fun A t =>
    ∑ m ∈ A, (if Nat.Prime m then (Real.log (m : ℝ) : ℂ) else 0) * E ((m : ℝ) * t)
  let Q : ℕ → ℕ := fun m => Nat.log 2 (m + 2) ^ 2
  let arcs : ℕ → Set ℝ := fun m => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q m ∧ a ≤ q ∧
    Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q m : ℝ) / ((q : ℝ) * (m : ℝ))}
  let f : ℝ → ℂ := fun u => S I u * S (Finset.range (n + 1)) u * E (-(n : ℝ) * u)
  have harcs : MeasurableSet (arcs n) := by
    have hEq : arcs n = ⋃ q ∈ Finset.Icc 1 (Q n),
        ⋃ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
          {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))} := by
      ext t
      simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_Icc,
        Nat.zero_le, true_and, exists_prop]
      constructor
      · rintro ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩
        exact ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, hdist⟩
      · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, hdist⟩
        exact ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩
    rw [hEq]
    refine Finset.measurableSet_biUnion _ fun q _ => Finset.measurableSet_biUnion _ fun a _ => ?_
    exact (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have hf_cont : Continuous f := by
    dsimp [f, S, E]
    fun_prop
  have hi_full : IntervalIntegrable f MeasureTheory.volume 0 1 := hf_cont.intervalIntegrable 0 1
  have hi_maj : IntervalIntegrable ((arcs n).indicator f) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (hi_full.1).indicator harcs
  have hi_min : IntervalIntegrable ((arcs n)ᶜ.indicator f) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (hi_full.1).indicator harcs.compl
  have hdecomp :
      (∫ t in (0 : ℝ)..1, (arcs n).indicator f t) + (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator f t) =
        ∫ t in (0 : ℝ)..1, f t := by
    rw [← intervalIntegral.integral_add hi_maj hi_min]
    congr 1
    exact Set.indicator_self_add_compl (arcs n) f
  have hre :
      (∫ t in (0 : ℝ)..1, (arcs n).indicator f t).re + (∫ t in (0 : ℝ)..1, (arcs n)ᶜ.indicator f t).re =
        (∫ t in (0 : ℝ)..1, f t).re := by
    rw [← Complex.add_re, hdecomp]
  have hM := hK₁ k hkM
  have hm := hK₂ k hkmin
  have hF := hFourier k hk1
  have hcomb : (c / 2) * (n : ℝ) ≤ Real.log (n : ℝ) ^ 2 *
      ↑{x7 ∈ I | Nat.Prime x7 ∧ Nat.Prime (n - x7)}.card := by
    linarith
  have hlogpos : 0 < Real.log (n : ℝ) ^ 2 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      have : 2 ≤ n := by
        dsimp [n]
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      exact_mod_cast this
    have hlog1 : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    positivity
  rw [div_le_iff₀ hlogpos]
  linarith [mul_comm (Real.log (n : ℝ) ^ 2)
    (↑{x7 ∈ I | Nat.Prime x7 ∧ Nat.Prime (n - x7)}.card : ℝ)]
