import Conjectures.Goldbach.EstermannAlmostAllPolylog

section
open Finset ArithmeticFunction Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337
namespace VaughanEffectiveSum

noncomputable def raw (x : ℝ) (m : ℕ) : ℂ :=
  (vonMangoldt m : ℂ) * Complex.exp (((2*Real.pi*(m:ℝ)*x:ℝ):ℂ)*Complex.I)

private theorem phase_match (x : ℝ) (m : ℕ) :
    (vonMangoldt m : ℂ)*VaughanBilinear.phase (x*m) = raw x m := by
  unfold raw VaughanBilinear.phase
  rw [Real.fourierChar_apply]
  congr 3; push_cast; ring

private theorem norm_range_le_Ioc_add_endpoint (f : ℕ → ℂ) (N : ℕ) (hzero : f 0 = 0) :
    ‖∑ m ∈ range N, f m‖ ≤ ‖∑ m ∈ Ioc 0 N, f m‖ + ‖f N‖ := by
  have incl : Ioc 0 N ⊆ range (N + 1) := fun m hm =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hm).2)
  have hs : (∑ m ∈ Ioc 0 N, f m) = ∑ m ∈ range (N + 1), f m := by
    apply sum_subset incl
    intro m hm hnot
    have hmN := mem_range.mp hm
    have hzeroIndex : m = 0 := by
      by_contra h
      exact hnot (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h, by omega⟩)
    exact hzeroIndex ▸ hzero
  have remove : (∑ m ∈ range N, f m) = (∑ m ∈ Ioc 0 N, f m) - f N := by
    rw [hs, sum_range_succ, add_sub_cancel_right]
  calc
    ‖∑ m ∈ range N, f m‖ = ‖(∑ m ∈ Ioc 0 N, f m) - f N‖ := congrArg norm remove
    _ ≤ ‖∑ m ∈ Ioc 0 N, f m‖ + ‖f N‖ := norm_sub_le _ _

/-- The frozen convention omits the endpoint and has a zero summand at zero. -/
theorem frozen_from_vaughan (N : ℕ) (x : ℝ) :
    ‖∑ m ∈ range N, raw x m‖ ≤
      ‖Vaughan.weightedSum (Ioc 0 N) (fun m => VaughanBilinear.phase (x*m)) vonMangoldt‖ + Real.log N := by
  have hzero : raw x 0 = 0 := by simp [raw]
  have hsum : (∑ m ∈ Ioc 0 N, raw x m) =
      Vaughan.weightedSum (Ioc 0 N) (fun m => VaughanBilinear.phase (x*m)) vonMangoldt := by
    unfold Vaughan.weightedSum
    exact Finset.sum_congr rfl fun m _ => (phase_match x m).symm
  have hend : ‖raw x N‖ ≤ Real.log N := by
    rw [raw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log
  calc
    ‖∑ m ∈ range N, raw x m‖ ≤ ‖∑ m ∈ Ioc 0 N, raw x m‖ + ‖raw x N‖ :=
      norm_range_le_Ioc_add_endpoint (raw x) N hzero
    _ ≤ ‖∑ m ∈ Ioc 0 N, raw x m‖ + Real.log N := add_le_add le_rfl hend
    _ = _ := congrArg (fun z : ℂ => ‖z‖ + Real.log N) hsum

end VaughanEffectiveSum
end

section
open Finset Filter ArithmeticFunction
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337

theorem RationalVaughanAbsorption :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, (2 : ℕ) ≤ x4 → ∀ (x7 : ℚ), ∀ x8 ≤ x4, (↑x8 : ℝ)^(4/5:ℝ) ≤ ↑x4 / √↑x7.den + √(↑x4 * ↑x7.den) → ‖∑ x10 ∈ Finset.range x8, ↑(ArithmeticFunction.vonMangoldt x10) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x10 * ↑x7) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den)) := by
  intro η hη
  obtain ⟨M, hM⟩ := eventually_atTop.mp Vaughan.eventually_vonMangoldt_sum_log_bound
  let K : ℝ := (M : ℝ) + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hcoeff := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) hη).const_mul_left (32400 : ℝ)).add
    ((isLittleO_log_rpow_atTop hη).const_mul_left K)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    ((hcoeff.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound one_pos)
  refine ⟨N₀, ?_⟩
  intro N hn hN t Y hYN hmid
  let S := (N : ℝ) / Real.sqrt t.den + Real.sqrt ((N : ℝ) * t.den)
  change ‖∑ m ∈ range Y, VaughanEffectiveSum.raw (t : ℝ) m‖ ≤ (N : ℝ)^η * S
  change (Y : ℝ)^(4/5 : ℝ) ≤ S at hmid
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hd1 : 1 ≤ (t.den : ℝ) := by exact_mod_cast t.den_pos
  have hd0 : 0 ≤ (t.den : ℝ) := Nat.cast_nonneg _
  have hYS : (Y : ℝ) ≤ N := by exact_mod_cast hYN
  have hroot : Real.sqrt ((N : ℝ)*t.den) ≤ S := le_add_of_nonneg_left (by positivity)
  have hS : 1 ≤ S := by
    have hprod : (1 : ℝ) ≤ (N : ℝ)*t.den := one_le_mul_of_one_le_of_one_le hn1 hd1
    exact (show 1 ≤ Real.sqrt ((N : ℝ)*t.den) by simpa using Real.sqrt_le_sqrt hprod).trans hroot
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hlog := Real.log_nonneg hn1
  have hsmall := hN₀ N hn
  change ‖32400 * Real.log (N : ℝ)^(4 : ℝ) + K * Real.log N‖ ≤ 1 * ‖(N : ℝ)^η‖ at hsmall
  norm_num only [Real.rpow_ofNat, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) η),
    Real.norm_of_nonneg (by positivity : 0 ≤ 32400*(Real.log N)^4 + K*Real.log N)] at hsmall
  apply le_trans _ (mul_le_mul_of_nonneg_right hsmall hS0)
  by_cases good : M ≤ Y ∧ t.den ≤ Y
  · have happ : |(t : ℝ) - (t.num : ℝ) / t.den| ≤ 1 / (t.den : ℝ)^2 := by
      rw [Rat.cast_def, sub_self, abs_zero]; positivity
    have hv := hM Y good.1 (t : ℝ) t.num t.den t.den_pos t.isCoprime_num_den happ good.2
    have hy : 0 < (Y : ℝ) := by exact_mod_cast (t.den_pos.trans_le good.2)
    have hlogY := Real.log_natCast_nonneg Y
    have hlogYN := Real.log_le_log hy hYS
    have henv : Vaughan.approximationEnvelope Y t.den ≤ 2*S := by
      have houter := add_le_add (div_le_div_of_nonneg_right hYS (Real.sqrt_nonneg (t.den : ℝ)))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hYS hd0))
      change (Y : ℝ) / Real.sqrt t.den + Real.sqrt ((Y : ℝ)*t.den) ≤ S at houter
      unfold Vaughan.approximationEnvelope
      linarith only [houter, hmid]
    calc
      _ ≤ _ := VaughanEffectiveSum.frozen_from_vaughan Y (t : ℝ)
      _ ≤ 16200 * (Real.log Y)^4 * Vaughan.approximationEnvelope Y t.den + Real.log Y :=
        by linarith only [hv]
      _ ≤ 16200 * (Real.log N)^4 * (2*S) + Real.log N := by
        have henv0 : 0 ≤ Vaughan.approximationEnvelope Y t.den := by unfold Vaughan.approximationEnvelope; positivity
        gcongr
      _ ≤ _ := by
        have hKlog := mul_le_mul_of_nonneg_right hK hlog
        have hmore := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hK) hlog) hS
        nlinarith only [hKlog,hmore]
  · have hshort : (Y : ℝ) ≤ K*S := by
      by_cases hstart : M ≤ Y
      · have hyd : (Y : ℝ) ≤ t.den := by exact_mod_cast (show Y ≤ t.den by omega)
        have hyroot : (Y : ℝ) ≤ Real.sqrt ((N : ℝ)*t.den) := by
          apply (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr
          rw [pow_two]; exact mul_le_mul hYS hyd (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact (hyroot.trans hroot).trans (le_mul_of_one_le_left hS0 hK)
      · have hyK : (Y : ℝ) ≤ K := by dsimp [K]; exact_mod_cast (show Y ≤ M+1 by omega)
        exact hyK.trans (le_mul_of_one_le_right (zero_le_one.trans hK) hS)
    have htriv : ‖∑ m ∈ range Y, VaughanEffectiveSum.raw (t : ℝ) m‖ ≤ (Y : ℝ)*Real.log N := by
      apply (norm_sum_le ..).trans
      calc _ ≤ ∑ _m ∈ range Y, Real.log (N : ℝ) := by
               apply sum_le_sum; intro m hm
               rw [VaughanEffectiveSum.raw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                 Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
               apply vonMangoldt_le_log.trans
               rcases Nat.eq_zero_or_pos m with rfl | hmpos
               · simpa using hlog
               · exact Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast (mem_range.mp hm).le.trans hYN)
           _ = _ := by simp
    calc _ ≤ _ := htriv
         _ ≤ (K*S) * Real.log N := mul_le_mul_of_nonneg_right hshort hlog
         _ ≤ _ := by nlinarith only [mul_nonneg (by positivity : 0 ≤ 32400*(Real.log N)^4) hS0]
end

theorem Conjectures.Cuts.Task339ef1fa6123270ad7640031 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, (2 : ℕ) ≤ x4 → ∀ (x7 : ℚ), ∀ x8 ≤ x4, ↑x8 ^ (4 / 5 : ℝ) ≤ ↑x4 / √↑x7.den + √(↑x4 * ↑x7.den) → ‖∑ x11 ∈ Finset.range x8, ↑(ArithmeticFunction.vonMangoldt x11) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x11 * ↑x7) * Complex.I)‖ ≤ ↑x4 ^ x1 * (↑x4 / √↑x7.den + √(↑x4 * ↑x7.den))) := by
  exact RationalVaughanAbsorption
