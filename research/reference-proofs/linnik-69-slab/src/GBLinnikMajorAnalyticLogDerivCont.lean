import GBLinnikMajorAnalyticContourVertical

open Complex
namespace GBLinnikMajorAnalyticLogDerivCont

lemma logDeriv_continuousAt {F : ℂ → ℂ} {x : ℂ} (hF : AnalyticAt ℂ F x) (hn : F x ≠ 0) :
    ContinuousAt (logDeriv F) x := by
  unfold logDeriv
  exact (hF.deriv.div hF hn).continuousAt

theorem negLogDeriv_continuous {F : ℂ → ℂ} {g : ℝ → ℂ} (hg : Continuous g)
    (hF : ∀ t, AnalyticAt ℂ F (g t)) (hn : ∀ t, F (g t) ≠ 0) :
    Continuous (fun t => -logDeriv F (g t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := logDeriv_continuousAt (hF t) (hn t)
  exact (h.comp (f:=g) hg.continuousAt).neg

end GBLinnikMajorAnalyticLogDerivCont
#print axioms GBLinnikMajorAnalyticLogDerivCont.negLogDeriv_continuous
