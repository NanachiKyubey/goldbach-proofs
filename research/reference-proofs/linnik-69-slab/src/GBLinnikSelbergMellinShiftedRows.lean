import GBLinnikSelbergMellinStrip
import GBLinnikMajorAnalyticPoissonMoments

open Complex
noncomputable section
namespace GBLinnikSelbergMellinShiftedRows
open GBLinnikSelbergMellinIBP GBLinnikSelbergMellinStrip
open GBLinnikMajorAnalyticPoissonMoments

def ave (t : ℝ) : ℝ := (K (t-(5/2:ℝ)) + K (t+5/2))/2

private def D (x : ℝ) := (x+41/4)^2-25*x

private lemma den_pos (t : ℝ) : 0<D (t^2) := by
  have h : D (t^2)= (4+(t-5/2)^2)*(4+(t+5/2)^2) := by unfold D; ring
  rw [h]
  positivity

private lemma ave_eq (t : ℝ) : ave t = 4*(t^2+41/4)/D (t^2) := by
  have hd : D (t^2)≠0 := (den_pos t).ne'
  have h1 : (4+(t-5/2)^2:ℝ)≠0 := by positivity
  have h2 : (4+(t+5/2)^2:ℝ)≠0 := by positivity
  unfold ave K
  field_simp [hd,h1,h2]
  unfold D
  ring

private lemma ave_small (t : ℝ) (ht : t^2≤6) : 61/160 ≤ ave t := by
  rw [ave_eq]
  apply (le_div_iff₀ (den_pos t)).mpr
  have h := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  unfold D
  nlinarith only [h,sq_nonneg t]

private lemma point_sq (σ t : ℝ) : ‖point σ t‖^2 = σ^2+t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have h₁ : (point σ t).re = σ := by simp [point,mul_re]
  have h₂ : (point σ t).im = t := by simp [point,mul_im]
  rw [h₁,h₂]
  ring

private lemma ave_large (t : ℝ) (ht : 6≤t^2) :
    4/(‖point (1/2) t‖ * ‖point (1/2) t+1‖) ≤ ave t := by
  have hz : point (1/2) t+1 = point (3/2) t := by
    unfold point
    push_cast
    ring
  rw [hz,ave_eq]
  have h₀ : 0<‖point (1/2) t‖ := by
    have h := point_sq (1/2) t
    exact lt_of_le_of_ne (norm_nonneg _) (fun hh => by rw [← hh] at h; nlinarith)
  have h₁ : 0<‖point (3/2) t‖ := by
    have h := point_sq (3/2) t
    exact lt_of_le_of_ne (norm_nonneg _) (fun hh => by rw [← hh] at h; nlinarith)
  apply (div_le_div_iff₀ (mul_pos h₀ h₁) (den_pos t)).mpr
  have hmain : D (t^2) ≤ (t^2+41/4)*(‖point (1/2) t‖*‖point (3/2) t‖) := by
    apply (sq_le_sq₀ (den_pos t).le (by positivity)).mp
    rw [mul_pow,mul_pow,point_sq,point_sq]
    let y := t^2-6
    have hy : 0≤y := by unfold y; linarith
    have hpos : 0 ≤ (32:ℝ)*y^3+(1005/2)*y^2+(15175/4)*y+19375/32 := by positivity
    have he :
        (t^2+41/4)^2*((1/2:ℝ)^2+t^2)*((3/2:ℝ)^2+t^2) - D (t^2)^2 =
          (32:ℝ)*y^3+(1005/2)*y^2+(15175/4)*y+19375/32 := by
      unfold D y
      ring
    rw [← he] at hpos
    nlinarith only [hpos]
  nlinarith only [hmain]

theorem kernel_le {δ : ℝ} (hδ : δ≤1)
    (hM₀ : moment δ (f δ) (-1/2)≤61/100)
    (hM₂ : moment δ (f2 δ) (3/2)≤32/5) (t : ℝ) :
    ‖mellin δ (point (1/2) t)‖ ≤ (8/5)*ave t := by
  let z := point (1/2) t
  have hre : z.re=1/2 := by simp [z,point,mul_re]
  have h := mellin_envelope hδ (s:=z) (by rw [hre]; norm_num)
  rw [hre,show (1/2:ℝ)-1 = -1/2 by norm_num, show (1/2:ℝ)+1=3/2 by norm_num] at h
  by_cases ht : t^2≤6
  · have hA := ave_small t ht
    have hh := (h.trans (min_le_left _ _)).trans hM₀
    change ‖mellin δ z‖ ≤ _
    linarith
  · have hA := ave_large t (le_of_lt (lt_of_not_ge ht))
    have hh := (h.trans (min_le_right _ _)).trans (min_le_right _ _)
    change ‖mellin δ z‖ ≤ _
    have h0 := div_le_div_of_nonneg_right hM₂ (show 0≤‖z‖*‖z+1‖ by positivity)
    refine (hh.trans h0).trans ?_
    rw [show (32/5:ℝ) = (8/5)*4 by norm_num, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hA (by norm_num)

end GBLinnikSelbergMellinShiftedRows
#print axioms GBLinnikSelbergMellinShiftedRows.kernel_le
