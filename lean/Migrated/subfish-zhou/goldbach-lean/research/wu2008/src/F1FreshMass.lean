import F1BFullFresh
namespace F1FreshMass
open Real Set MeasureTheory FirstCRationalPayment F1BFullFTC
open Wu2008DoubleSieve SharpLogRecurrence
open scoped Interval
noncomputable section

private theorem payment_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt F1LowerResidual.payment x := by
  unfold F1LowerResidual.payment F1LowerResidual.denom
  fun_prop (disch := positivity)

private theorem splitFresh_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt splitFresh x := by
  have hleft : ContinuousAt (fun t : ℝ => (1+t)/2) x := by fun_prop
  have hright : ContinuousAt (fun t : ℝ => 2*t/(1+t)) x := by
    fun_prop (disch := positivity)
  have hp : 0 < (1+x)/2 := by positivity
  have hq : 0 < 2*x/(1+x) := by positivity
  have hp' := ContinuousAt.comp (f := fun t : ℝ => (1+t)/2)
    (g := F1LowerResidual.payment) (x := x) (payment_continuousAt hp) hleft
  have hq' := ContinuousAt.comp (f := fun t : ℝ => 2*t/(1+t))
    (g := F1LowerResidual.payment) (x := x) (payment_continuousAt hq) hright
  change ContinuousAt ((fun t : ℝ => F1LowerResidual.payment ((1+t)/2)) +
    (fun t : ℝ => F1LowerResidual.payment (2*t/(1+t)))) x
  exact hp'.add hq'

theorem fresh_continuousOn : ContinuousOn freshA (Icc 2 (927/200)) ∧
    ContinuousOn freshB (Icc 2 (927/200)) := by
  constructor <;> intro u hu
  · have hu0 : 0<u := by linarith [hu.1]
    have hum : 0<u-1 := by linarith [hu.1]
    have hs : ContinuousAt (fun t : ℝ => splitFresh (t-1)) u :=
      ContinuousAt.comp (f := fun t : ℝ => t-1) (g := splitFresh) (x := u)
        (splitFresh_continuousAt hum) (continuous_id.sub continuous_const).continuousAt
    have hl : ContinuousAt linearB u := by
      unfold linearB
      fun_prop (disch := positivity)
    exact ((hs.div continuous_id.continuousAt hu0.ne').mul hl).continuousWithinAt
  · have hu0 : 0<u := by linarith [hu.1]
    have hut : 0<3*u-2 := by linarith [hu.1]
    have hk : 0<(1327:ℝ)/200-1 := by norm_num
    have hr : 0<((1327:ℝ)/200-1)/(u+1) := by positivity
    have harg : ContinuousAt (fun t : ℝ => ((1327:ℝ)/200-1)/(t+1)) u := by
      fun_prop (disch := positivity)
    have hs : ContinuousAt (fun t : ℝ => splitFresh (((1327:ℝ)/200-1)/(t+1))) u :=
      ContinuousAt.comp (f := fun t : ℝ => ((1327:ℝ)/200-1)/(t+1)) (g := splitFresh) (x := u)
        (splitFresh_continuousAt hr) harg
    have hl : ContinuousAt linearA u := by
      unfold linearA
      fun_prop (disch := positivity)
    exact ((hl.div continuous_id.continuousAt hu0.ne').mul hs).continuousWithinAt

def massA : ℝ := ∫ u in (2:ℝ)..(927/200), freshA u
def massB : ℝ := ∫ u in (2:ℝ)..(927/200), freshB u

theorem mass_bounds : 0 ≤ massA ∧ massA ≤ unpaidMassA ∧ 0 ≤ massB ∧ massB ≤ unpaidMassB := by
  refine ⟨?_,?_,?_,?_⟩
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun _ hu => (fresh_covers hu).1)
  · exact intervalIntegral.integral_mono_on (by norm_num)
      (fresh_continuousOn.1.intervalIntegrable_of_Icc (by norm_num))
      (unpaid_continuousOn.1.intervalIntegrable_of_Icc (by norm_num))
      (fun _ hu => (fresh_covers hu).2.1)
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun _ hu => (fresh_covers hu).2.2.1)
  · exact intervalIntegral.integral_mono_on (by norm_num)
      (fresh_continuousOn.2.intervalIntegrable_of_Icc (by norm_num))
      (unpaid_continuousOn.2.intervalIntegrable_of_Icc (by norm_num))
      (fun _ hu => (fresh_covers hu).2.2.2)

theorem charged_once : cPayment+massA+massB ≤ FirstActualRecovery.kernelRecovery := by
  linarith only [mass_bounds.2.1,mass_bounds.2.2.2,residual_integral_exact]

theorem joint_le_actual : 8*(jointMass+massA+massB) ≤ Wu08TerminalAlignment.firstMain := by
  have hc := charged_once
  have he := EJoint.payment_le
  rw [jointMass_exact,FirstActualRecovery.actual_first_recoveries,← finiteMainPayment_exact]
  unfold logRecovery
  linarith only [hc,he]

def lower : ℝ := jointLower+massA+massB

theorem lower_le_actual : 8*lower ≤ Wu08TerminalAlignment.firstMain := by
  unfold lower
  linarith only [jointLower_le_mass,joint_le_actual]

theorem actual_count {ε : ℝ} (hε : 0<ε) :
    ∃ T : ℕ, 4≤T ∧ ∀ N : ℕ, T≤N → Even N →
      (8*lower-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) := by
  have he : 0<Wu08TerminalAlignment.firstMain-8*lower+ε := by
    linarith only [lower_le_actual,hε]
  obtain ⟨T,hT,h⟩ := Wu08TerminalAlignment.first_actual_count he
  refine ⟨T,hT,?_⟩
  intro N hN hEven
  have hid : Wu08TerminalAlignment.firstMain-(Wu08TerminalAlignment.firstMain-8*lower+ε)=
      8*lower-ε := by ring
  simpa only [hid] using h N hN hEven
end
end F1FreshMass
