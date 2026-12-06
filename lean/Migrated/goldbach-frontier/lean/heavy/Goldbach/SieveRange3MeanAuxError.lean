import Goldbach.SieveRange3MeanAuxBad

/-! The three vanishing parts of the normalized mass: root deductions, square deductions and
the replacement of the cells relative to `n` by the cells relative to `X`. -/

namespace Goldbach.SieveRange3Mean

open Finset Filter
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical Topology

noncomputable section

lemma tendsto_L' : Tendsto L atTop atTop := by
  have hscale : Tendsto (fun X : ℕ => 2 * x X) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  exact tendsto_atTop_add_const_left atTop (1 : ℝ) (Real.tendsto_log_atTop.comp hscale)

lemma tendsto_C_div_L (C : ℝ) : Tendsto (fun X : ℕ => C / L X) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
    tendsto_L'.inv_tendsto_atTop.const_mul C

/-- The common hypotheses of the analytic estimates. -/
structure SliceBounds (C F : ℝ) (X₀ : ℕ) : Prop where
  two_le : 2 ≤ X₀
  est : ∀ X : ℕ, X₀ ≤ X → ∀ d : ℕ, 0 < d → (d : ℝ) ≤ x X ^ sr3Level →
    |d * slice X d - sr3F (1 - primeExponent X d)| ≤ C / L X
  density : ∀ s ∈ Set.Icc (1 - sr3Level) 1, |sr3F s| ≤ F

lemma SliceBounds.slice_le {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀) {X d : ℕ}
    (hX : X₀ ≤ X) (hd : 0 < d) (hdx : (d : ℝ) ≤ x X ^ sr3Level) :
    slice X d ≤ (F + C / L X) * (d : ℝ)⁻¹ := by
  have hx : 1 < x X := by unfold x; exact_mod_cast (show 1 < X by have := hb.two_le; omega)
  have hs : 1 - primeExponent X d ∈ Set.Icc (1 - sr3Level) 1 :=
    ⟨by linarith [(primeExponent_le_iff hx hd).mpr hdx],
      by linarith [primeExponent_nonneg hx hd]⟩
  exact SieveRange3Mean.slice_le hd (hb.density _ hs) (hb.est X hX d hd hdx)

lemma pow_le_level {X : ℕ} (hX : 1 ≤ X) {u : ℝ} (hu : u ≤ 549 / 960) {q : ℕ}
    (hq : (q : ℝ) ≤ x X ^ u) : (q : ℝ) ≤ x X ^ sr3Level := by
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast hX
  exact hq.trans (Real.rpow_le_rpow_of_exponent_le hx (by rw [level_eq]; exact hu))

/-- A prime sum dominated by moving windows tends to zero. -/
lemma prime_slices_tendsto {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀) {ι : Type*}
    (U : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ U, u i ∈ Set.Icc sr3Theta sr3Level)
    (S : ℕ → Finset ℕ) (hS : ∀ X q, q ∈ S X → 0 < q ∧ ∃ i ∈ U, q ∈ windowSet X (u i)) :
    Tendsto (fun X : ℕ => ∑ q ∈ S X, srPhi (sr2Z X sr3Theta) q * slice X q) atTop (𝓝 0) := by
  have hW := windows_tendsto U u hu
  have hlim : Tendsto (fun X : ℕ => (F + C / L X) *
      ∑ i ∈ U, ∑ q ∈ windowSet X (u i), (q : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_C_div_L C).const_add F).mul hW
  refine squeeze_zero' (Eventually.of_forall fun X => sum_nonneg fun q _ =>
    mul_nonneg (phi_nonneg _ _) (slice_nonneg _ _)) ?_ hlim
  filter_upwards [eventually_ge_atTop X₀] with X hX
  have hFC : 0 ≤ F + C / L X := by
    have hd := hb.density 1 ⟨by rw [level_eq]; norm_num, le_rfl⟩
    have hL : 0 < L X := by
      have := PowerSavingGap.one_le_L X
      linarith
    have hC : 0 ≤ C := by
      have := hb.est X hX 1 one_pos (by
        have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by have := hb.two_le; omega)
        simpa using Real.one_le_rpow hx (by rw [level_eq]; norm_num))
      have := (abs_nonneg _).trans this
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hL))
    have := (abs_nonneg _).trans hd
    positivity
  calc ∑ q ∈ S X, srPhi (sr2Z X sr3Theta) q * slice X q
      ≤ ∑ q ∈ S X, (F + C / L X) * (q : ℝ)⁻¹ := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq0, i, hi, hqW⟩ := hS X q hq
        have hle : (q : ℝ) ≤ x X ^ sr3Level := by
          have hu' := hu i hi
          refine pow_le_level (by have := hb.two_le; omega) ?_ (mem_filter.mp hqW).2.2.2
          rw [← level_eq]
          exact hu'.2
        exact (mul_le_of_le_one_left (slice_nonneg _ _) (phi_le_one _ _)).trans
          (hb.slice_le hX hq0 hle)
    _ = (F + C / L X) * ∑ q ∈ S X, (q : ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ (F + C / L X) * ∑ i ∈ U, ∑ q ∈ windowSet X (u i), (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_inv_le_windows U u fun q hq => (hS X q hq).2) hFC

lemma root_window {X q : ℕ} (hX : 1 < X) (hq : q.Prime) (hroot : sr3Root X q) :
    ∃ j : ℕ, j ∈ Icc 2 6 ∧ q ∈ windowSet X (1 / (j : ℝ)) := by
  obtain ⟨j, hj, hjI⟩ := hroot
  refine ⟨j, hj, ?_⟩
  have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hlo : x X / 4 < ((q ^ j : ℕ) : ℝ) := real_gt_of_mem_I hjI
  have hhi : ((q ^ j : ℕ) : ℝ) < x X := real_lt_of_mem_I hjI (by omega)
  push_cast at hlo hhi
  have hroot : ((q : ℝ) ^ j) ^ (1 / (j : ℝ)) = q := by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast hq0 hj0
  have hqle : q ≤ q ^ j := Nat.le_self_pow hj0 q
  have hqX : q ^ j ≤ X / 2 := (mem_Ioc.mp hjI).2
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos, by unfold Y; omega⟩, hq, ?_, ?_⟩
  · rw [← hroot]
    exact Real.rpow_le_rpow (by unfold x; positivity) hlo.le (by positivity)
  · rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) hhi.le (by positivity)

/-- The root deductions vanish in the limit. -/
lemma roots_tendsto {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀) :
    Tendsto (fun X : ℕ => (Real.log (x X) / (x X / 4)) *
      ∑ n ∈ srI X, srPhi (sr2Z X sr3Theta) n * (rootCount X n : ℝ)) atTop (𝓝 0) := by
  have h := prime_slices_tendsto hb (Icc 2 6) (fun j : ℕ => 1 / (j : ℝ))
    (fun j hj => by
      obtain ⟨h1, h2⟩ := mem_Icc.mp hj
      have h1' : (2 : ℝ) ≤ j := by exact_mod_cast h1
      have h2' : (j : ℝ) ≤ 6 := by exact_mod_cast h2
      constructor
      · rw [le_div_iff₀ (by linarith)]
        unfold sr3Theta
        linarith
      · rw [div_le_iff₀ (by linarith), level_eq]
        linarith)
    (fun X => (Icc 1 (X / 2)).filter fun q => q.Prime ∧ sr3Root X q)
    (fun X q hq => by
      obtain ⟨hI, hp, hr⟩ := mem_filter.mp hq
      have hX : 1 < X := by
        obtain ⟨j, hj, hjI⟩ := hr
        have h1 := (mem_Ioc.mp hjI).1
        have h2 := (mem_Ioc.mp hjI).2
        omega
      exact ⟨hp.pos, root_window hX hp hr⟩)
  refine h.congr fun X => ?_
  have hcount : ∀ n, (rootCount X n : ℝ) =
      ∑ d ∈ n.divisors.filter (fun d => d.Prime ∧ sr3Root X d), (1 : ℝ) := by
    intro n
    simp [rootCount]
  simp_rw [hcount]
  rw [divisor_swap X _ (fun _ => (1 : ℝ)), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  unfold slice
  ring

/-- The cell replacement error vanishes in the limit. -/
lemma replacement_tendsto {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds C F X₀) :
    Tendsto (fun X : ℕ => (Real.log (x X) / (x X / 4)) *
      ∑ n ∈ srI X, srPhi (sr2Z X sr3Theta) n * badCount X n) atTop (𝓝 0) := by
  have h := prime_slices_tendsto hb (Icc 139 549) (fun c : ℕ => (c : ℝ) / 960)
    (fun c hc => by
      obtain ⟨h1, h2⟩ := mem_Icc.mp hc
      have h1' : (139 : ℝ) ≤ c := by exact_mod_cast h1
      have h2' : (c : ℝ) ≤ 549 := by exact_mod_cast h2
      refine ⟨?_, ?_⟩
      · unfold sr3Theta
        linarith
      · rw [level_eq]
        linarith)
    (fun X => (Icc 1 (X / 2)).filter fun q => q.Prime ∧ badPrime X q)
    (fun X q hq => by
      obtain ⟨hI, hp, c, hc, hw⟩ := mem_filter.mp hq
      exact ⟨hp.pos, c, hc, hw⟩)
  refine h.congr fun X => ?_
  have hcount : ∀ n, badCount X n =
      ∑ d ∈ n.divisors.filter (fun d => d.Prime ∧ badPrime X d), (1 : ℝ) := by
    intro n
    simp [badCount]
  simp_rw [hcount]
  rw [divisor_swap X _ (fun _ => (1 : ℝ)), mul_sum]
  refine sum_congr rfl fun q _ => ?_
  unfold slice
  ring

end
end Goldbach.SieveRange3Mean
