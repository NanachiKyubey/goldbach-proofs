import GBLinnikMajorAnalyticCompactAngularNearComplete

namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikCircle

noncomputable section

def mass2 : ℝ := 1.001*(4/3)*(2/3-2*Real.log (4/3))
def mass3 : ℝ := 1.15*2/(135*Real.pi^2)+10^(-30:ℤ)
def mass4 : ℝ := 1.15/(720*Real.pi^2)+10^(-30:ℤ)

def annularEnvelope (d : ℕ) (r s δ : ℝ) : ℝ :=
  (min 1 (r+δ))^(12-d) * (min 1 ((5/4)*(s+δ)))^d

def exceptionalEnvelope (d : ℕ) (r s δ : ℝ) : ℝ :=
  annularEnvelope d r s δ +
  mass2*annularEnvelope d r s (2*δ) +
  mass3*annularEnvelope d r s (3*δ) + mass4

lemma annular_power_mono {d : ℕ} {z : ℂ} {r s δ Δ : ℝ}
    (hr : ‖z‖≤r) (hs : ‖z-1/5‖≤s) (hδ : 0≤δ) (hh : δ≤Δ) :
    zonePower d z δ≤annularEnvelope d r s Δ := by
  unfold zonePower annularEnvelope
  have h1 : 0≤min 1 (‖z‖+δ) := le_min (by norm_num) (by positivity)
  have h2 : 0≤min 1 ((5/4)*(‖z-1/5‖+δ)) := le_min (by norm_num) (by positivity)
  have h3 : min 1 (‖z‖+δ)≤min 1 (r+Δ) := min_le_min le_rfl (add_le_add hr hh)
  have h4 : min 1 ((5/4)*(‖z-1/5‖+δ))≤min 1 ((5/4)*(s+Δ)) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_left (add_le_add hs hh) (by norm_num))
  exact mul_le_mul (pow_le_pow_left₀ h1 h3 _) (pow_le_pow_left₀ h2 h4 _)
    (pow_nonneg h2 _) (pow_nonneg (h1.trans h3) _)

lemma zonePower_nonneg (d : ℕ) (z : ℂ) {δ : ℝ} (hδ : 0≤δ) : 0≤zonePower d z δ := by
  unfold zonePower
  exact mul_nonneg (pow_nonneg (le_min (by norm_num) (by positivity)) _)
    (pow_nonneg (le_min (by norm_num) (by positivity)) _)

lemma zoneMass_nonneg (N : ℕ) (s : Set ℝ) : 0≤zoneMass N s := by
  unfold zoneMass
  exact div_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (by positivity)

theorem mass2_nonneg : 0≤mass2 := by
  have h : (10:ℕ)^20≤10^20 := le_rfl
  exact (zoneMass_nonneg ((10:ℕ)^20) _).trans (zone2_exact_bound h)

theorem mass3_nonneg : 0≤mass3 := by unfold mass3; positivity

/-- All four continuous pieces of the exceptional replay are now reduced to
two pointwise enclosures of one finite Fejér value per reduced fraction. -/
theorem exceptional_angular_envelope {N K d q a : ℕ} (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    {c r s δ : ℝ} (hc : 0≤c) (hC : (2:ℝ)^K≤c*N)
    (hr : ‖shiftSpectrum K ((a:ℝ)/q)‖≤r)
    (hs : ‖shiftSpectrum K ((a:ℝ)/q)-1/5‖≤s)
    (hδ : zoneSlope K c≤δ) :
    angularMean N K d q a≤exceptionalEnvelope d r s δ := by
  have hn : 2<N := by omega
  have hD : 0≤zoneSlope K c := by unfold zoneSlope; positivity
  have h := angular_four_zones (q:=q) (a:=a) hn hK hd hc hC
  dsimp only at h
  obtain ⟨hm,_,_,_⟩ := zone_measurable N
  let z := shiftSpectrum K ((a:ℝ)/q)
  have h1 := mul_le_mul_of_nonneg_left (zoneMass_le_one hn _ hm) (zonePower_nonneg d z hD)
  have h2 : zoneMass N (zone2 N)≤mass2 := zone2_exact_bound hN
  have h3 : zoneMass N (zone3 N)≤mass3 := zone3_bound hN
  have h4 : zoneMass N (zone4 N)≤mass4 := zone4_bound hN
  unfold exceptionalEnvelope
  apply h.trans
  have h1' := (show zonePower d z (zoneSlope K c)*zoneMass N (zone1 N)≤zonePower d z (zoneSlope K c) by
    simpa only [mul_one] using h1).trans (annular_power_mono hr hs hD hδ)
  have hD2 : 0≤zoneSlope K c*2 := by positivity
  have hD3 : 0≤zoneSlope K c*3 := by positivity
  have hδ2 : zoneSlope K c*2≤2*δ := by linarith
  have hδ3 : zoneSlope K c*3≤3*δ := by linarith
  have he2 := mul_le_mul (annular_power_mono (d:=d) hr hs hD2 hδ2) h2
    (zoneMass_nonneg N _) ((zonePower_nonneg d z hD2).trans (annular_power_mono hr hs hD2 hδ2))
  have he3 := mul_le_mul (annular_power_mono (d:=d) hr hs hD3 hδ3) h3
    (zoneMass_nonneg N _) ((zonePower_nonneg d z hD3).trans (annular_power_mono hr hs hD3 hδ3))
  linarith only [h1',he2,he3,h4]

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.exceptional_angular_envelope
