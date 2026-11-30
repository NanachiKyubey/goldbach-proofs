import GBLinnikMajorAnalyticCompactParseval

open MeasureTheory Finset Set Complex
namespace GBLinnikMajorAnalyticCompactPerQ
open GBLinnikMajorAnalyticCompactParseval
noncomputable section

def angleEnergy {q : ℕ} [NeZero q] (a : ZMod q) (x : DirichletCharacter ℂ q → ℂ) : ℝ :=
    ‖(∑ χ, gaussMatrix a χ*x χ)/(q.totient:ℂ)‖^2

theorem arc_energy {q : ℕ} [NeZero q] (s : Finset (ZMod q)) {L A : ℝ}
    (hL : 0≤L) (x : DirichletCharacter ℂ q → ℝ → ℂ)
    (hI : ∀ χ, IntervalIntegrable (fun β => ‖x χ β‖^2) volume (-L) L)
    (hE : ∀ χ, (∫ β in -L..L, ‖x χ β‖^2)≤A) :
    (∫ β in -L..L, ∑ a ∈ s, angleEnergy a (fun χ => x χ β)) ≤ (q:ℝ)*A := by
  classical
  have hL' : -L≤L := by linarith
  have hTot : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hT : (q.totient:ℝ)≠0 := hTot.ne'
  let μ := (volume : Measure ℝ).restrict (Ioc (-L) L)
  let F (β : ℝ) : ℝ := (q:ℝ)/q.totient*(∑ χ, ‖x χ β‖^2)
  have hPos (β : ℝ) : 0≤∑ a ∈ s, angleEnergy a (fun χ => x χ β) :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hI' : Integrable F μ := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro χ _
    exact (hI χ).1
  have hBound (β : ℝ) : ∑ a ∈ s, angleEnergy a (fun χ => x χ β) ≤ F β := by
    calc
      _ ≤ ∑ a : ZMod q, angleEnergy a (fun χ => x χ β) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) fun a _ _ => sq_nonneg _
      _ = _ := by
        unfold angleEnergy F
        simp_rw [norm_div,Complex.norm_natCast,div_pow]
        rw [← sum_div,gauss_parseval]
        field_simp
  rw [intervalIntegral.integral_of_le hL']
  apply (integral_mono_of_nonneg (ae_of_all _ hPos) hI' (ae_of_all _ hBound)).trans
  unfold F
  rw [integral_const_mul,integral_finsetSum]
  · have hS := sum_le_sum (s:=Finset.univ) (fun χ _ => (by
      have h := hE χ
      rw [intervalIntegral.integral_of_le hL'] at h
      exact h : (∫ β, ‖x χ β‖^2 ∂μ)≤A))
    have hCard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    simp only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,hCard] at hS
    apply (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq
    field_simp
  · exact fun χ _ => (hI χ).1

end
end GBLinnikMajorAnalyticCompactPerQ
#print axioms GBLinnikMajorAnalyticCompactPerQ.arc_energy
