import GBLinnikMajorWeightMoments

open Finset GBLinnikCircle GBLinnikFourier GBLinnikWeights
namespace GBLinnikMajor

noncomputable def modelMean (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, ‖modelSpectrum N t‖^2*f t) / ((3:ℝ)*N/8)

theorem modelSpectrum_cont {N : ℕ} (hN : 0 < N) : Continuous (modelSpectrum N) := by
  have h : modelSpectrum N = primeSpectrum N (fun _ => 1) := funext (modelSpectrum_eq N hN)
  rw [h]
  exact primeSpectrum_cont N _

theorem transfer_mean {N : ℕ} (hN : 2 < N) {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf : Continuous f) (hb : ∀ t, f t ≤ B*‖wave 1 t-1‖^2) :
    modelMean N f ≤ B*(4*Real.pi^2/(3*N^2)) := by
  have hd : 0 < ((3:ℝ)*N/8) := by positivity
  have hM := modelSpectrum_cont (by omega : 0<N)
  have hG : Continuous (fun t : ℝ => wave 1 t-1) := by unfold wave; fun_prop
  have hh : (∫ t in (0:ℝ)..1, ‖modelSpectrum N t‖^2 * f t) ≤
      ∫ t in (0:ℝ)..1, B * ‖(wave 1 t-1)*modelSpectrum N t‖^2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact ((hM.norm.pow 2).mul hf).intervalIntegrable 0 1
    · have hc : Continuous (fun t : ℝ => B * ‖(wave 1 t-1)*modelSpectrum N t‖^2) := by
        exact continuous_const.mul ((hG.mul hM).norm.pow 2)
      exact hc.intervalIntegrable 0 1
    · intro t ht
      rw [norm_mul, mul_pow]
      calc
        _ ≤ ‖modelSpectrum N t‖^2*(B*‖wave 1 t-1‖^2) :=
          mul_le_mul_of_nonneg_left (hb t) (sq_nonneg _)
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at hh
  unfold modelMean
  calc
    _ ≤ (B * (∫ t in (0:ℝ)..1, ‖(wave 1 t-1)*modelSpectrum N t‖^2)) / ((3:ℝ)*N/8) :=
      div_le_div_of_nonneg_right hh hd.le
    _ = B*((∫ t in (0:ℝ)..1, ‖(wave 1 t-1)*modelSpectrum N t‖^2) / ((3:ℝ)*N/8)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (normalized_shift_loss_upper hN) hB

theorem mean_linear {N L : ℕ} (hN : 2<N) (hL : 4≤L) {c : ℝ} (hc : 0≤c)
    (hC : (2:ℝ)^L ≤ c*N) :
    modelMean N (fun t => 1-(shiftSpectrum L t).re) ≤
       (7:ℝ)*Real.pi^2*c^2/(18*((L-2:ℕ):ℝ)) := by
  have hC2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2^L) hC 2
  have hpow : ((2:ℝ)^L)^2 = (4:ℝ)^L := by rw [← pow_mul,mul_comm L,pow_mul]; norm_num
  rw [hpow,mul_pow] at hC2
  let ell : ℝ := ((L-2:ℕ):ℝ)
  have hell : 0 < ell := by dsimp [ell]; exact_mod_cast (show 0<L-2 by omega)
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have HM : moment2 L ≤ (7/12:ℝ)*(c^2*N^2)/ell := by
    exact (moment2_le hL).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC2 (by norm_num)) hell.le)
  have hF : Continuous (fun t => 1-(shiftSpectrum L t).re) :=
    continuous_const.sub (Complex.continuous_re.comp (shiftSpectrum_cont L))
  calc
    _ ≤ (moment2 L/2)*(4*Real.pi^2/(3*N^2)) :=
      transfer_mean hN (by exact div_nonneg (moment2_nonneg _) (by norm_num)) hF
        (fun t => by simpa only [div_mul_eq_mul_div] using shift_linear_point hL t)
    _ ≤ ((7/12:ℝ)*(c^2*N^2)/ell/2)*(4*Real.pi^2/(3*N^2)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right HM (by norm_num)) (by positivity)
    _ = _ := by change _ = 7*Real.pi^2*c^2/(18*ell); field_simp; ring

theorem mean_quadratic {N L : ℕ} (hN : 2<N) (hL : 4≤L) {c : ℝ} (hc : 0≤c)
    (hC : (2:ℝ)^L ≤ c*N) :
    modelMean N (fun t => ‖1-shiftSpectrum L t‖^2) ≤
       (49:ℝ)*Real.pi^2*c^2/(27*((L-2:ℕ):ℝ)^2) := by
  let ell : ℝ := ((L-2:ℕ):ℝ)
  have hell : 0 < ell := by dsimp [ell]; exact_mod_cast (show 0<L-2 by omega)
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have HM : moment1 L ≤ (7/6:ℝ)*(c*N)/ell := by
    exact (moment1_le hL).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (by norm_num)) hell.le)
  have hF : Continuous (fun t => ‖1-shiftSpectrum L t‖^2) :=
    ((continuous_const.sub (shiftSpectrum_cont L)).norm.pow 2)
  calc
    _ ≤ moment1 L^2*(4*Real.pi^2/(3*N^2)) :=
      transfer_mean hN (sq_nonneg _) hF (shift_quadratic_point hL)
    _ ≤ ((7/6:ℝ)*(c*N)/ell)^2*(4*Real.pi^2/(3*N^2)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (moment1_nonneg _) HM 2) (by positivity)
    _ = _ := by change _ = 49*Real.pi^2*c^2/(27*ell^2); field_simp; ring

end GBLinnikMajor
#print axioms GBLinnikMajor.mean_linear
#print axioms GBLinnikMajor.mean_quadratic
