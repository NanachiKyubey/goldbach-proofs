import GBLinnikMajorAnalyticCompactDiscrete

open Finset MeasureTheory
namespace GBLinnikMajorAnalyticCompactAggregate
open GBLinnikMajorAnalyticCompactAssembly GBLinnikMajorAnalyticCompactFullQ
open GBLinnikMajorAnalyticCompactDiscrete GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactProfile (shiftRate)
open GBLinnikMajorAnalyticPoissonActual (D)
noncomputable section

lemma odd_weight_sum (k : ℕ) :
    (∑ j : Fin k, (2*(j.val:ℝ)+1)) = (k:ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      rw [ih]
      push_cast
      ring

def localBound (N Q : ℕ) (L U Y : ℝ) : ℝ :=
    (2.0069*√(19.8664:ℝ))*√U*D Q U 0 +
        (6*(4*√(2:ℝ))/Real.pi)*(15*(Real.log Y+5))*√U*(paramN N)^(-(1/4:ℝ))*√(2*L)

lemma localBound_mono {N q Q : ℕ} [NeZero q] {L U Y : ℝ}
    (hU : 0<U) (hq : q≤Q) :
    localBound N q L U Y≤localBound N Q L U Y := by
  have h0 : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hh : (q:ℝ)≤Q := by exact_mod_cast hq
  have hD : D q U 0≤D Q U 0 := by
    unfold D
    exact add_le_add (add_le_add (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hh hU.le)) le_rfl) le_rfl
  unfold localBound
  exact add_le_add (mul_le_mul_of_nonneg_left hD (by positivity)) le_rfl

lemma localBound_nonneg {N Q : ℕ} [NeZero Q] {L U Y : ℝ}
    (hL : 0≤L) (hU : 60≤U) (hYU : (Q:ℝ)*U≤Y) :
    0≤localBound N Q L U Y := by
  have hQ : (1:ℝ)≤Q := by exact_mod_cast NeZero.pos Q
  have hY : 1≤Y := by nlinarith only [hYU,hU,mul_nonneg (show (0:ℝ)≤Q-1 by linarith) (show 0≤U by linarith)]
  have hlog := Real.log_nonneg hY
  have hD := GBLinnikMajorAnalyticPoissonActual.six_le_D (q:=Q) hU (by norm_num : (0:ℝ)≤0)
  have hD0 : 0≤D Q U 0 := by linarith
  have hU0 : 0≤U := by linarith
  unfold localBound paramN
  positivity

/-- All odd denominators up to Q at a common modulus/radius upper envelope.
The twin multiplicity two is kept explicit, as in the 104-row certificate. -/
theorem major_odd_twin_energy {N Q : ℕ} [NeZero Q] (hGRH : rightNonvanishing)
    (hN : 10^20≤N) (hQ : Q≤2^100)
    {L U Y : ℝ} (hL : 0≤L) (hU : 60≤U) (hYU : (Q:ℝ)*U≤Y)
    (hUx : U≤(N:ℝ)^(1/4:ℝ))
    (hV : 2*Real.pi*L/paramN N+16*shiftRate≤U)
    (s : ∀ j : Fin ((Q+1)/2), Finset (ZMod (2*j.val+1)))
    (hs : ∀ j a, a∈s j → a.val.Coprime (2*j.val+1)) :
    2*(∑ j, (arcNorm (s j) L (discreteCentered N))^2) ≤
      2*((((Q+1)/2:ℕ):ℝ)^2)*(localBound N Q L U Y)^2 := by
  have hOne (j : Fin ((Q+1)/2)) :
      (arcNorm (s j) L (discreteCentered N))^2 ≤ (2*(j.val:ℝ)+1)*(localBound N Q L U Y)^2 := by
    let q := 2*j.val+1
    letI : NeZero q := ⟨by unfold q; omega⟩
    have hqQ : q≤Q := by have := j.isLt; unfold q; omega
    have hqQ' : (q:ℝ)≤Q := by exact_mod_cast hqQ
    have hqYU : (q:ℝ)*U≤Y := (mul_le_mul_of_nonneg_right hqQ' (by linarith)).trans hYU
    have hE := discrete_arc_paper_budget (s j) (hs j) hGRH hN (hqQ.trans hQ) hL hU hqYU hUx hV
    have he := hE.trans (mul_le_mul_of_nonneg_left
      (localBound_mono (N:=N) (L:=L) (Y:=Y) (show 0<U by linarith) hqQ) (Real.sqrt_nonneg (q:ℝ)))
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h
    push_cast at h
    exact h
  have hSum := sum_le_sum (s:=Finset.univ) (fun j _ => hOne j)
  rw [← sum_mul,odd_weight_sum] at hSum
  linarith only [hSum]

end
end GBLinnikMajorAnalyticCompactAggregate
#print axioms GBLinnikMajorAnalyticCompactAggregate.major_odd_twin_energy
