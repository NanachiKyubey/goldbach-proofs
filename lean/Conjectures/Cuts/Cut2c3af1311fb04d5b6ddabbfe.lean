import Mathlib

-- child 1 zh: 扩宽至 X^(3/7) 尺度的中层环带（固定扩宽主弧减去原主弧）上负部贡献的平方和为 O(X^(18/7+e))。
-- child 1 en: Squared negative-part energy on the intermediate annulus between the original major arcs and fixed X^(3/7)-scale wide arcs is O(X^(18/7+e)).
-- child 2 zh: 固定 X^(3/7) 尺度深次弧补集上（掩码仅依赖二进尺度 X，不随 n 变动）的二阶矩为 O(X^(18/7+e))。
-- child 2 en: Second moment on the fixed X^(3/7)-scale deep minor arcs (mask depending only on X, independent of n) is O(X^(18/7+e)).

theorem Conjectures.Cuts.Cut2c3af1311fb04d5b6ddabbfe
    (h₁ :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t))
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
      let Q₁ := fun X : ℕ => max ((Nat.log 2 (2*X+2))^2) ⌊(X:ℝ)^(3/7:ℝ)⌋₊
      let wideArcs := fun X : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ X ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q₁ X:ℝ)/((q:ℝ)*(X:ℝ))}
      let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t)
      let annulus := fun (X n : ℕ) => (intervalIntegral (fun t => (wideArcs X \ arcs n).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re
      ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X →
        (Finset.sum ((Finset.Icc X (2*X)).filter Even) (fun n => (max 0 (-annulus X n))^2))
          ≤ C * (X:ℝ) ^ (18/7 + e))
    (h₂ :
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t))
      let Q₁ := fun X : ℕ => max ((Nat.log 2 (2*X+2))^2) ⌊(X:ℝ)^(3/7:ℝ)⌋₊
      let wideArcs := fun X : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ X ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q₁ X:ℝ)/((q:ℝ)*(X:ℝ))}
      let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t)
      let deep := fun (X n : ℕ) => intervalIntegral (fun t => (wideArcs X)ᶜ.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume
      ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X →
        (Finset.sum ((Finset.Icc X (2*X)).filter Even) (fun n => ‖deep X n‖^2))
          ≤ C * (X:ℝ) ^ (18/7 + e)) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let major := fun n : ℕ => intervalIntegral (fun t => (arcs n).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume; let minor := fun n : ℕ => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X → (Finset.sum ((Finset.Icc X (2*X)).filter Even) (fun n => (max 0 (-minor n))^2)) ≤ C * (X:ℝ) ^ (18/7 + e)) := by
  dsimp only at h₁ h₂ ⊢
  intro e he
  rcases h₁ e he with ⟨C₁, N₁, hC₁, hbound₁⟩
  rcases h₂ e he with ⟨C₂, N₂, hC₂, hbound₂⟩
  refine ⟨2 * C₁ + 2 * C₂, max 1 (max N₁ N₂), by linarith, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hXN₁ : N₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXN₂ : N₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  set w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  set E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  set S : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun n u t => Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))
  set Q : ℕ → ℕ := fun n => (Nat.log 2 (n + 2)) ^ 2
  set arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}
  set Q₁ : ℕ → ℕ := fun Y => max ((Nat.log 2 (2 * Y + 2)) ^ 2) ⌊(Y : ℝ) ^ (3 / 7 : ℝ)⌋₊
  set wideArcs : ℕ → Set ℝ := fun Y => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₁ Y ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (Q₁ Y : ℝ) / ((q : ℝ) * (Y : ℝ))}
  set f : ℕ → ℝ → ℂ := fun n t => (S n w t) ^ 2 * E (-(n : ℝ) * t)
  have hmeas_arcs : ∀ n : ℕ, MeasurableSet (arcs n) := by
    intro n
    have heq : arcs n = ⋃ (q : ℕ), ⋃ (a : ℕ),
        ⋃ (_ : 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q),
          {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))} := by
      ext t
      simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
        exact ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨q, a, h1, h2, h3, h4, h5⟩
    rw [heq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => ?_
    exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
  have hmeas_wide : MeasurableSet (wideArcs X) := by
    have heq : wideArcs X = ⋃ (q : ℕ), ⋃ (a : ℕ),
        ⋃ (_ : 1 ≤ q ∧ q ≤ Q₁ X ∧ a ≤ q ∧ Nat.Coprime a q),
          {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q₁ X : ℝ) / ((q : ℝ) * (X : ℝ))} := by
      ext t
      simp only [wideArcs, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
        exact ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨q, a, h1, h2, h3, h4, h5⟩
    rw [heq]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => ?_
    exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
  have hcont_E : Continuous E := by
    unfold E
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hcont_f : ∀ n : ℕ, Continuous (f n) := by
    intro n
    have hcont_S : Continuous (fun t : ℝ => S n w t) := by
      unfold S
      refine continuous_finsetSum _ fun k _ => ?_
      exact continuous_const.mul (hcont_E.comp (continuous_const.mul continuous_id))
    exact (hcont_S.pow 2).mul (hcont_E.comp (continuous_const.mul continuous_id))
  have hpoint : ∀ n ∈ (Finset.Icc X (2 * X)).filter Even,
      (max 0 (-(intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume).re)) ^ 2
        ≤ 2 * (max 0 (-(intervalIntegral (fun t => (wideArcs X \ arcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume).re)) ^ 2
          + 2 * ‖intervalIntegral (fun t => (wideArcs X)ᶜ.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume‖ ^ 2 := by
    intro n hn
    have hn_lo : X ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn_hi : n ≤ 2 * X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hsub : arcs n ⊆ wideArcs X := by
      intro t ht
      rcases ht with ⟨q, a, hq1, hqQ, haq, hcop, hdist⟩
      have hQ_le : Q n ≤ Q₁ X := by
        have hlog : Nat.log 2 (n + 2) ≤ Nat.log 2 (2 * X + 2) := Nat.log_mono_right (by omega)
        have hsq : (Nat.log 2 (n + 2)) ^ 2 ≤ (Nat.log 2 (2 * X + 2)) ^ 2 := Nat.pow_le_pow_left hlog 2
        exact le_trans hsq (le_max_left _ _)
      refine ⟨q, a, hq1, le_trans hqQ hQ_le, haq, hcop, ?_⟩
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hn_ge_X : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
      have hQ_r : (Q n : ℝ) ≤ (Q₁ X : ℝ) := by exact_mod_cast hQ_le
      calc
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := hdist
        _ ≤ (Q₁ X : ℝ) / ((q : ℝ) * (n : ℝ)) := div_le_div_of_nonneg_right hQ_r (by positivity)
        _ ≤ (Q₁ X : ℝ) / ((q : ℝ) * (X : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left hn_ge_X hq_pos.le)
    have hind_add : ∀ t : ℝ,
        (arcs n)ᶜ.indicator (f n) t =
          (wideArcs X \ arcs n).indicator (f n) t + (wideArcs X)ᶜ.indicator (f n) t := by
      intro t
      by_cases h1 : t ∈ arcs n
      · have h2 : t ∈ wideArcs X := hsub h1
        simp [Set.indicator, h1, h2]
      · by_cases h2 : t ∈ wideArcs X
        · simp [Set.indicator, h1, h2]
        · simp [Set.indicator, h1, h2]
    have hf_int : IntervalIntegrable (f n) MeasureTheory.volume (0 : ℝ) 1 :=
      (hcont_f n).intervalIntegrable 0 1
    have hf_on : MeasureTheory.IntegrableOn (f n) (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hf_int
    have hint₁ : IntervalIntegrable (fun t => (wideArcs X \ arcs n).indicator (f n) t)
        MeasureTheory.volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hf_on.indicator (hmeas_wide.diff (hmeas_arcs n)))
    have hint₂ : IntervalIntegrable (fun t => (wideArcs X)ᶜ.indicator (f n) t)
        MeasureTheory.volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hf_on.indicator hmeas_wide.compl)
    have hsplit :
        intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume =
          intervalIntegral (fun t => (wideArcs X \ arcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume
          + intervalIntegral (fun t => (wideArcs X)ᶜ.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume := by
      rw [← intervalIntegral.integral_add hint₁ hint₂]
      refine intervalIntegral.integral_congr (fun t _ => hind_add t)
    set A : ℝ := (intervalIntegral (fun t => (wideArcs X \ arcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume).re
    set B : ℂ := intervalIntegral (fun t => (wideArcs X)ᶜ.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume
    have hre : (intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume).re =
        A + B.re := by
      rw [hsplit, Complex.add_re]
    rw [hre]
    have hB_le : -B.re ≤ ‖B‖ := by
      have h1 : |B.re| ≤ ‖B‖ := Complex.abs_re_le_norm B
      linarith [(abs_le.mp h1).1]
    have hmax_le : max 0 (-(A + B.re)) ≤ max 0 (-A) + ‖B‖ := by
      apply max_le
      · linarith [le_max_left (0 : ℝ) (-A), norm_nonneg B]
      · linarith [le_max_right (0 : ℝ) (-A)]
    have hsq1 : (max 0 (-(A + B.re))) ^ 2 ≤ (max 0 (-A) + ‖B‖) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
    nlinarith [sq_nonneg (max 0 (-A) - ‖B‖)]
  have hsum_le := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hb₁ := hbound₁ X hXN₁
  have hb₂ := hbound₂ X hXN₂
  nlinarith
