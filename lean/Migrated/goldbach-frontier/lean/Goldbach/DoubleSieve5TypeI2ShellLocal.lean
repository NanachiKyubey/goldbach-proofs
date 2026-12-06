import Goldbach.DoubleSieve5LocalFourier
import Goldbach.DoubleSieve5LocalFourierAuxCutoffBounds
import Goldbach.DoubleSieve5LocalFourierAuxEndpoint
import Goldbach.DoubleSieve5LocalFourierAuxContinuous

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan DoubleSieve5LocalFourier
open scoped Classical FourierTransform SchwartzMap

noncomputable section

private def atomMeasure (I : Finset ℕ) (p : ℕ → ℝ) : Measure ℝ :=
  ∑ n ∈ I, Measure.dirac (p n)

private theorem integrable_atomMeasure {E : Type*} [NormedAddCommGroup E]
    (I : Finset ℕ) (p : ℕ → ℝ) (F : ℝ → E) : Integrable F (atomMeasure I p) :=
  integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac ENNReal.coe_lt_top

private theorem integral_atomMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (I : Finset ℕ) (p : ℕ → ℝ) (F : ℝ → E) :
    (∫ y, F y ∂atomMeasure I p) = ∑ n ∈ I, F (p n) := by
  rw [atomMeasure, integral_finsetSum_measure (fun _ _ => integrable_dirac ENNReal.coe_lt_top)]
  exact sum_congr rfl fun n _ => integral_dirac F (p n)

/-- Apply the local Fourier bound to a polynomial with finite positive integer support. -/
theorem finite_local_fourier (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (I : Finset ℕ) (c : ℕ → ℂ) (V Δ : ℝ),
      3 ≤ X → (∀ n ∈ I, (n : ℝ) ∈ Set.Icc (x X / 16) (4 * x X)) →
      (∑ n ∈ I, ‖c n‖) ≤ x X ^ A → x X ^ (-A) ≤ V → 0 < Δ → Δ ≤ 1 →
      (∀ t : ℝ, |t| ≤ x X ^ (2 : ℕ) →
        ‖∑ n ∈ I, c n * mellin ((n : ℝ) / x X) t‖ ≤ V) →
      (∫ β in Set.Icc (-Δ) Δ, ‖∑ n ∈ I, c n * e (β * n)‖ ^ 2) ≤
        C * V ^ 2 * x X ^ ε * Δ := by
  obtain ⟨C, hC, hf⟩ := ds5_local_fourier A ε hA hε
  refine ⟨C, hC, fun X I c V Δ hX hI hvar hV hΔ htΔ hm => ?_⟩
  let p : ℕ → ℝ := fun n => n
  let g (y : ℝ) := c ⌊y⌋₊
  have hgp (n : ℕ) : g (p n) = c n := by simp [g, p]
  have hS : atomMeasure I p (Set.Icc (x X / 16) (4 * x X))ᶜ = 0 := by
    rw [atomMeasure, Measure.finsetSum_apply]
    refine sum_eq_zero fun n hn => ?_
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
      Set.indicator_of_notMem (by simpa [p] using hI n hn)]
  have hi := hf X (atomMeasure I p) g V Δ hX (integrable_atomMeasure I p g) hS
  have hvar' : (∫ y, ‖g y‖ ∂atomMeasure I p) ≤ x X ^ A := by
    rw [integral_atomMeasure]
    simpa only [hgp] using hvar
  have hm' (t : ℝ) (ht : |t| ≤ x X ^ (2 : ℕ)) :
      ‖∫ y, g y * mellin (y / x X) t ∂atomMeasure I p‖ ≤ V := by
    rw [integral_atomMeasure]
    simpa only [hgp, p] using hm t ht
  have heq (β : ℝ) :
      (∫ y, g y * e (β * y) ∂atomMeasure I p) = ∑ n ∈ I, c n * e (β * n) := by
    rw [integral_atomMeasure]
    simp only [hgp, p]
  simpa only [heq] using hi hvar' hV hΔ htΔ hm'

private theorem cutoff_bounds (ε : ℝ) (hε : 0 < ε) (k : ℕ) (hk : 0 < k) :
    ∃ C T : ℝ, 0 < C ∧ 0 ≤ T ∧ ∀ (X : ℕ) (l r : ℝ) (hp : 0 < x X),
      32 ≤ X → x X / 8 ≤ l → r ≤ 2 * x X → l ≤ r →
      let ψ := productLogCutoff (x X) l r hp
      (∫ u, ‖𝓕 ψ u‖) ≤ C * x X ^ ε ∧
      (∫ u in (Set.Icc (-(x X ^ (2 : ℕ))) (x X ^ (2 : ℕ)))ᶜ, ‖𝓕 ψ u‖) ≤
        T / x X ^ k := by
  obtain ⟨C, hC, hn⟩ := logIntervalCutoff_integral_norm
  obtain ⟨T, hT, ht⟩ := logIntervalCutoff_integral_tail k hk
  obtain ⟨B, hB, hL⟩ := height_subpower ε hε
  refine ⟨(98 + 2 * Real.log 100 + C) * B, T * 100 ^ k, by positivity, by positivity,
    fun X l r hp hX hl hr hlr => ?_⟩
  have hx : 32 ≤ x X := by unfold x; exact_mod_cast hX
  have hX₃ : 3 ≤ X := by omega
  obtain ⟨hlog, hlen⟩ := productLogCutoff_length hx hl hr hlr
  let s := productLogRadius (x X)
  have hs : 0 < s := productLogRadius_pos hp
  have hInv : s⁻¹ = 100 * x X := by simp [s, productLogRadius]
  have hs₁ : s ≤ 1 := by
    dsimp [s, productLogRadius]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hL₁ := smooth_height_le_log X hX₃
  have hlogX : Real.log (x X) ≤ L X := by
    unfold L
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hls := hn s _ _ hs hs₁ hlog
  have hts := ht s (Real.log (halfInteger l / x X)) (Real.log (halfInteger r / x X)) (x X ^ (2 : ℕ))
    hs hlog (by positivity)
  constructor
  · calc
      _ ≤ 2 * (Real.log (halfInteger r / x X) - Real.log (halfInteger l / x X)) + 2 * Real.log s⁻¹ + C := by
        simpa only [SchwartzMap.fourier_coe, productLogCutoff] using hls
      _ ≤ 96 + 2 * Real.log 100 + 2 * L X + C := by
        rw [hInv, Real.log_mul (by norm_num) hp.ne']
        linarith
      _ ≤ (98 + 2 * Real.log 100 + C) * L X := by
        have hnonneg : 0 ≤ 96 + 2 * Real.log 100 + C := by positivity
        nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hL₁)]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hL X hX₃) (by positivity)
  · have hsprod : s * x X ^ (2 : ℕ) = x X / 100 := by
      dsimp [s, productLogRadius]
      field_simp
    rw [hsprod, div_pow] at hts
    simpa only [SchwartzMap.fourier_coe, productLogCutoff, div_div_eq_mul_div, mul_comm T] using hts

/-- Impose the joint sharp product cutoff on a discrete Mellin polynomial.
The cutoff agrees atom by atom, including any endpoint at an integer. -/
theorem finite_joint_mellin (ε A : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (I : Finset ℕ) (c : ℕ → ℂ) (l r V : ℝ),
      32 ≤ X → (∀ n ∈ I, 0 < n) → x X / 8 ≤ l → r ≤ 2 * x X → l ≤ r →
      (∑ n ∈ I, ‖c n‖) ≤ x X ^ A → x X ^ (-A) ≤ V →
      (∀ t : ℝ, |t| ≤ x X ^ (4 : ℕ) → ‖∑ n ∈ I, c n * mellin ((n : ℝ) / x X) t‖ ≤ V) →
      ∀ t : ℝ, |t| ≤ x X ^ (2 : ℕ) →
        ‖∑ n ∈ I.filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioc l r),
          c n * mellin ((n : ℝ) / x X) t‖ ≤ C * V * x X ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * A)
  have hk₀ : 0 < k := Nat.cast_pos.mp ((by positivity : (0 : ℝ) ≤ 2 * A).trans_lt hk)
  obtain ⟨C, T, hC, hT, hbounds⟩ := cutoff_bounds ε hε k hk₀
  refine ⟨C + T, by positivity, fun X I c l r V hX hI hl hr hlr hvar hV hm t ht => ?_⟩
  have hx : 32 ≤ x X := by unfold x; exact_mod_cast hX
  have hp : 0 < x X := by linarith
  have hone : 1 ≤ x X := by linarith
  have hVp : 0 < V := (Real.rpow_pos_of_pos hp _).trans_le hV
  have hpow : 1 ≤ x X ^ ε := Real.one_le_rpow hone hε.le
  let p (n : ℕ) := Real.log ((n : ℝ) / x X)
  let g (z : ℝ) := c ⌊x X * Real.exp z⌋₊
  let ψ := productLogCutoff (x X) l r hp
  let μ := atomMeasure I p
  let : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [show μ Set.univ = ∑ n ∈ I, Measure.dirac (p n) Set.univ from Measure.finsetSum_apply ..]
    simp
  have hgi : Integrable g μ := integrable_atomMeasure I p g
  have hgp (n : ℕ) (hn : n ∈ I) : g (p n) = c n := by
    dsimp [g, p]
    rw [Real.exp_log (div_pos (by exact_mod_cast hI n hn) hp),
      mul_div_cancel₀ _ hp.ne', Nat.floor_natCast]
  have htest {u : ℝ} (n : ℕ) : e (u * p n) = mellin ((n : ℝ) / x X) (2 * Real.pi * u) := by
    have he : 2 * Real.pi ≠ 0 := by positivity
    unfold p DS5Plan.mellin
    congr 1
    field_simp
  have hπ : 0 < 2 * Real.pi := by positivity
  have hM (u : ℝ) (hu : |u| ≤ x X ^ (4 : ℕ) / (2 * Real.pi)) :
      ‖∫ z, g z * e (u * z) ∂μ‖ ≤ V := by
    have huq : |2 * Real.pi * u| ≤ x X ^ (4 : ℕ) := by
      rw [abs_mul, abs_of_pos hπ, mul_comm]
      exact (le_div_iff₀ hπ).mp hu
    rw [integral_atomMeasure]
    rw [sum_congr rfl fun n hn => by rw [hgp n hn, htest]]
    exact hm _ huq
  have hheight : |t / (2 * Real.pi)| + x X ^ (2 : ℕ) ≤ x X ^ (4 : ℕ) / (2 * Real.pi) := by
    rw [abs_div, abs_of_pos hπ, add_comm, add_div_eq_mul_add_div _ _ hπ.ne',
      div_le_div_iff_of_pos_right hπ]
    have hπ₁ := Real.pi_lt_four
    have hsq : 9 ≤ x X ^ (2 : ℕ) := by nlinarith only [hx, sq_nonneg (x X - 32)]
    calc
      _ ≤ x X ^ (2 : ℕ) * 8 + x X ^ (2 : ℕ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ht
      _ = x X ^ (2 : ℕ) * 9 := by ring
      _ ≤ x X ^ (4 : ℕ) := by rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]; gcongr
  have hconv := cutoff_mellin_le hgi ψ hheight hM
  have hsharp :
      (∫ z, (g z * e ((t / (2 * Real.pi)) * z)) * ψ z ∂μ) =
      ∑ n ∈ I.filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioc l r), c n * mellin ((n : ℝ) / x X) t := by
    rw [integral_atomMeasure, sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have ht' : e (t / (2 * Real.pi) * p n) = mellin ((n : ℝ) / x X) t := by
      unfold p DS5Plan.mellin
      rw [div_mul_eq_mul_div]
    rw [hgp n hn, ht', productLogCutoff_at_nat hx hp hl hr hlr (hI n hn)]
    split_ifs <;> simp
  have hvar' : (∫ z, ‖g z‖ ∂μ) ≤ x X ^ A := by
    rw [integral_atomMeasure, sum_congr rfl (fun n hn => by rw [hgp n hn])]
    exact hvar
  obtain ⟨hn, ht⟩ := hbounds X l r hp hX hl hr hlr
  rw [← hsharp]
  have htail :
      x X ^ A * (T / x X ^ k) ≤ T * V * x X ^ ε := calc
    _ = T * x X ^ (A - (k : ℝ)) := by
      rw [Real.rpow_sub hp, Real.rpow_natCast]
      ring
    _ ≤ T * x X ^ (-A) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hone (by linarith)) hT
    _ ≤ T * V * x X ^ ε := (mul_le_mul_of_nonneg_left hV hT).trans
      (le_mul_of_one_le_right (by positivity) hpow)
  calc
    _ ≤ _ := hconv
    _ ≤ V * (C * x X ^ ε) + x X ^ A * (T / x X ^ k) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral (𝓕 ψ).integrable.norm
          (.of_forall fun _ => norm_nonneg _)).trans hn) hVp.le
      · exact mul_le_mul hvar' ht (integral_nonneg fun _ => norm_nonneg _) (by positivity)
    _ ≤ _ := (add_le_add (le_refl _) htail).trans_eq (by ring)

/-- The local square estimate for the sharp product interval, taking its
Mellin hypothesis from the uncut discrete product. -/
theorem finite_joint_local_fourier (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (I : Finset ℕ) (c : ℕ → ℂ) (l r V Δ : ℝ),
      32 ≤ X → (∀ n ∈ I, 0 < n) → x X / 8 ≤ l → r ≤ 2 * x X → l ≤ r →
      (∑ n ∈ I, ‖c n‖) ≤ x X ^ A → x X ^ (-A) ≤ V → 0 < Δ → Δ ≤ 1 →
      (∀ t : ℝ, |t| ≤ x X ^ (4 : ℕ) →
        ‖∑ n ∈ I, c n * mellin ((n : ℝ) / x X) t‖ ≤ V) →
      (∫ β in Set.Icc (-Δ) Δ, ‖∑ n ∈ I.filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioc l r),
        c n * e (β * n)‖ ^ 2) ≤ C * V ^ 2 * x X ^ ε * Δ := by
  obtain ⟨C₁, hC₁, hcut⟩ := finite_joint_mellin (ε / 4) A (by positivity) hA
  obtain ⟨C₂, hC₂, hlocal⟩ := finite_local_fourier A (ε / 2) hA (by positivity)
  let B := max 1 C₁
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨C₂ * B ^ 2, by positivity, fun X I c l r V Δ hX hI hl hr hlr hvar hV hΔ hΔ' hm => ?_⟩
  let J := I.filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioc l r)
  let W := B * V * x X ^ (ε / 4)
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hp := zero_lt_one.trans_le hx
  have hV₀ := (Real.rpow_pos_of_pos hp _).trans_le hV
  have hW : x X ^ (-A) ≤ W := calc
    _ ≤ V := hV
    _ ≤ B * V := le_mul_of_one_le_left hV₀.le hB
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx (by positivity))
  have hJ (n : ℕ) (hn : n ∈ J) : (n : ℝ) ∈ Set.Icc (x X / 16) (4 * x X) := by
    have hn' := (Finset.mem_filter.mp hn).2
    exact ⟨by linarith only [hp, hl, hn'.1], by linarith only [hp, hr, hn'.2]⟩
  have hvarJ : ∑ n ∈ J, ‖c n‖ ≤ x X ^ A :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans hvar
  have hM (t : ℝ) (ht : |t| ≤ x X ^ (2 : ℕ)) :
      ‖∑ n ∈ J, c n * mellin ((n : ℝ) / x X) t‖ ≤ W :=
    (hcut X I c l r V hX hI hl hr hlr hvar hV hm t ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) hV₀.le) (by positivity))
  calc
    _ ≤ C₂ * W ^ 2 * x X ^ (ε / 2) * Δ :=
      hlocal X J c W Δ (by omega) hJ hvarJ hW hΔ hΔ' hM
    _ = _ := by
      dsimp [W]
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hp.le]
      have he : (x X ^ (ε / 4 * (2 : ℕ))) * x X ^ (ε / 2) = x X ^ ε := by
        rw [← Real.rpow_add hp]
        congr 1
        push_cast
        ring
      rw [← he]
      ring

end

end Goldbach.DoubleSieve5TypeI2Shell
