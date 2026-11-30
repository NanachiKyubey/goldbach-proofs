import GBLinnikMajorAnalyticCompactWeightedTail
import GBLinnikMajorAnalyticCompactAggregate
import GBLinnikMajorAnalyticCompactNormalization

namespace GBLinnikMajorAnalyticCompactFirstCharge
open GBLinnikMajorAnalyticCompactAggregate
open GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactNormalization
open GBLinnikMajorAnalyticCompactWeightedTail (betaUnit)
open GBLinnikMajorAnalyticPoissonActual (D)
noncomputable section

def lo : ℕ := 18888854245460153466880
def hi : ℕ := 21167004218167241980517
def Q : ℕ := 129753
local instance : NeZero Q := ⟨by norm_num [Q]⟩
def W : ℝ := 1.298*(1+(1/2)*Real.log (Q:ℝ))

def J (N : ℕ) : ℝ :=
  (√(2:ℝ)*64877*localBound N Q (32/(N:ℝ)) 252 (N:ℝ)+√(pp N))/√((3/4:ℝ)*N)

lemma lo_real {N : ℕ} (h : lo≤N) : (18888854245460153466880:ℝ)≤N := by
  exact_mod_cast (show 18888854245460153466880≤N from h)

lemma log_bound_pow_two {x : ℝ} (hx : 0<x) (k : ℕ) (hu : x≤(2:ℝ)^k) :
    Real.log x ≤ (k:ℝ)*0.6931471808 := by
  have hh := Real.log_le_log hx hu
  rw [Real.log_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg _))

lemma logN_le {N : ℕ} (hN : lo≤N) (hHi : N≤hi) : Real.log (N:ℝ)≤52 := by
  have hn0 : 0<N := by unfold lo at hN; omega
  have hN' : (N:ℝ)≤(2:ℝ)^75 := by
    have h : N≤2^75 := hHi.trans (by norm_num [hi])
    exact_mod_cast h
  exact (log_bound_pow_two (by exact_mod_cast hn0) 75 hN').trans (by norm_num)

lemma model_cap : W≤9.1 := by
  have h := log_bound_pow_two (show 0<(Q:ℝ) by norm_num [Q]) 17 (by norm_num [Q])
  unfold W
  linarith only [h]

lemma local_cap {N : ℕ} (hN : lo≤N) (hHi : N≤hi) :
    localBound N Q (32/(N:ℝ)) 252 (N:ℝ)≤3000 := by
  have hn0 : 0<N := by unfold lo at hN; omega
  have hn : 0<(N:ℝ) := by exact_mod_cast hn0
  have hN' : (lo:ℝ)≤N := by exact_mod_cast hN
  have hNhi : (N:ℝ)≤hi := by exact_mod_cast hHi
  have hS : √(252:ℝ)≤16 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hG : √(19.8664:ℝ)≤4.46 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hD : D Q 252 0≤20 := by
    have ht := log_bound_pow_two (x:=(Q:ℝ)*252) (by norm_num [Q]) 25 (by norm_num [Q])
    unfold D
    linarith only [ht]
  have hLog := logN_le hN hHi
  have hG0 : 0≤D Q 252 0 := by
    unfold D
    have h := Real.log_nonneg (show 1≤(Q:ℝ)*252 by norm_num [Q])
    linarith
  have hs : √(2:ℝ)≤1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hV1 : (6*(4*√(2:ℝ))/Real.pi)≤12 := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.pi_gt_three]
  have hV2 : (paramN N)^(-(1/4:ℝ)) ≤400000 := by
    have hp : 0<paramN N := by unfold paramN; positivity
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (4:ℕ)≠0)).mp
    have hEq : ((paramN N)^(-(1/4:ℝ)))^4=(paramN N)⁻¹ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
      norm_num [Real.rpow_neg_one]
    rw [hEq]
    have hInv : (paramN N)⁻¹ ≤ (N:ℝ) := by
      unfold paramN
      rw [inv_div]
      exact div_le_self hn.le (by norm_num)
    exact hInv.trans (hNhi.trans (show (hi:ℝ)≤(400000:ℝ)^4 by norm_num [hi]))
  have hV3 : √(2*(32/(N:ℝ)))≤0.00000000006 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).2
    exact (show (2*32:ℝ)≤0.00000000006^2*18888854245460153466880 by norm_num).trans
      (mul_le_mul_of_nonneg_left (lo_real hN) (sq_nonneg _))
  have hSp : (2.0069*√(19.8664:ℝ))*√252*D Q 252 0≤(2.0069*4.46)*16*20 := by
    have h1 := mul_le_mul_of_nonneg_left hG (show (0:ℝ)≤2.0069 by norm_num)
    have h2 := mul_le_mul h1 hS (Real.sqrt_nonneg _) (show (0:ℝ)≤2.0069*4.46 by norm_num)
    exact mul_le_mul h2 hD hG0 (by norm_num)
  have hVe : (6*(4*√(2:ℝ))/Real.pi)*(15*(Real.log (N:ℝ)+5))*√252*
      (paramN N)^(-(1/4:ℝ))*√(2*(32/(N:ℝ))) ≤
      12*(15*57)*16*400000*0.00000000006 := by
    have hlog : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hn0)
    have h1 := mul_le_mul hV1 (show 15*(Real.log (N:ℝ)+5)≤15*57 by linarith)
      (show 0≤15*(Real.log (N:ℝ)+5) by linarith) (by norm_num)
    have h2 := mul_le_mul h1 hS (Real.sqrt_nonneg _) (show (0:ℝ)≤12*(15*57) by norm_num)
    have h3 := mul_le_mul h2 hV2 (show 0≤(paramN N)^(-(1/4:ℝ)) by unfold paramN; positivity) (by norm_num)
    exact mul_le_mul h3 hV3 (Real.sqrt_nonneg _) (by norm_num)
  unfold localBound
  linarith only [hSp,hVe]

lemma J_cap {N : ℕ} (hN : lo≤N) (hHi : N≤hi) : J N≤0.0025 := by
  have hn0 : 0<N := by unfold lo at hN; omega
  have hn : 0<(N:ℝ) := by exact_mod_cast hn0
  have hN' : (lo:ℝ)≤N := by exact_mod_cast hN
  have hNhi : (N:ℝ)≤hi := by exact_mod_cast hHi
  have hBase : 118000000000≤√((3/4:ℝ)*N) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    exact (show (118000000000:ℝ)^2≤(3/4)*18888854245460153466880 by norm_num).trans
      (mul_le_mul_of_nonneg_left (lo_real hN) (by norm_num))
  have hSN : √(N:ℝ)≤146000000000 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,hNhi.trans (by norm_num [hi])⟩
  have hPP : √(pp N)≤3300000 := by
    unfold pp
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (logN_le hN hHi) (by norm_num : (0:ℝ)≤1.4262))
       hSN (Real.sqrt_nonneg _) (by norm_num)
    exact h.trans (by norm_num)
  have hs : √(2:ℝ)≤1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hN2 := local_cap hN hHi
  have hE := mul_le_mul (mul_le_mul_of_nonneg_right hs (show (0:ℝ)≤64877 by norm_num))
    hN2 (localBound_nonneg (by positivity) (by norm_num) (show (Q:ℝ)*252≤N by
      have hl : (Q*252:ℕ)≤N := (by norm_num [Q,lo] : Q*252≤lo).trans hN
      exact_mod_cast hl) (N:=N)) (by norm_num)
  unfold J
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hE,hPP,hBase]

lemma beta_cap : betaUnit 32≤0.000000002 := by
  unfold betaUnit
  have hPi : (9:ℝ)≤Real.pi^2 := by
    nlinarith only [Real.pi_gt_three,mul_nonneg (show 0≤Real.pi-3 by linarith [Real.pi_gt_three])
      (show 0≤Real.pi+3 by positivity)]
  have hD : 0 < 15*Real.pi^2*(1-1/(32:ℝ)^2)^2*(32:ℝ)^5 := by positivity
  refine add_le_add ?_ (show (10:ℝ)^(-30:ℤ)≤0.000000000001 by norm_num)
    |>.trans (by norm_num : (0.0000000019:ℝ)+0.000000000001≤0.000000002)
  apply (div_le_iff₀ hD).2
  norm_num at *
  nlinarith only [hPi]

/-- Certified representative analytic charge on the first frozen cell.
The three inputs and all logarithm/π losses are outward-bounded in Lean.
The RHS is exact decimal strictly below the recorded major-all charge. -/
theorem first_cell_charge {N : ℕ} (hN : lo≤N) (hHi : N≤hi) :
    2*√W*J N+(J N)^2+W*betaUnit 32≤0.0152 := by
  have hM := model_cap
  have hW0 : 0≤W := by
    unfold W
    have h := Real.log_nonneg (show 1≤(Q:ℝ) by norm_num [Q])
    linarith
  have hJ := J_cap hN hHi
  have hJ0 : 0≤J N := by
    unfold J
    have hn : 0<N := by unfold lo at hN; omega
    have h0 : (0:ℝ)<N := by exact_mod_cast hn
    have hN' : (lo:ℝ)≤N := by exact_mod_cast hN
    have hL := localBound_nonneg (N:=N) (Q:=Q) (L:=32/(N:ℝ))
      (by positivity) (by norm_num : (60:ℝ)≤252) (show (Q:ℝ)*252≤N by
        have hl : (Q*252:ℕ)≤N := (by norm_num [Q,lo] : Q*252≤lo).trans hN
        exact_mod_cast hl)
    positivity
  have hM2 : √W≤3.02 := Real.sqrt_le_iff.mpr ⟨by norm_num,hM.trans (by norm_num)⟩
  have hB := beta_cap
  have hB0 : 0≤betaUnit 32 := by unfold betaUnit; positivity
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hM2 (by norm_num : (0:ℝ)≤2)) hJ hJ0 (by norm_num)
  have h2 := pow_le_pow_left₀ hJ0 hJ 2
  have h3 := mul_le_mul hM hB hB0 (by norm_num)
  linarith only [h1,h2,h3]

def Jone (N : ℕ) : ℝ :=
  √(2:ℝ)*(localBound N 1 (32/(N:ℝ)) 252 (N:ℝ) +
    √(2*(32/(N:ℝ)))*(3*Real.log (N:ℝ)*√(N:ℝ)))/√((3/4:ℝ)*N)

lemma Jone_cap {N : ℕ} (hN : lo≤N) (hHi : N≤hi) : Jone N≤0.0000001 := by
  have hN0 : 0<N := by unfold lo at hN; omega
  have hN0' : 0<(N:ℝ) := by exact_mod_cast hN0
  have hN' : (lo:ℝ)≤N := by exact_mod_cast hN
  have hNhi : (N:ℝ)≤hi := by exact_mod_cast hHi
  have hBase : 118000000000≤√((3/4:ℝ)*N) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    exact (show (118000000000:ℝ)^2≤(3/4)*18888854245460153466880 by norm_num).trans
      (mul_le_mul_of_nonneg_left (lo_real hN) (by norm_num))
  have hSN : √(N:ℝ)≤146000000000 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,hNhi.trans (by norm_num [hi])⟩
  have hD : √(2*(32/(N:ℝ)))≤0.00000000006 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hN0').2
    exact (show (2*32:ℝ)≤0.00000000006^2*18888854245460153466880 by norm_num).trans
      (mul_le_mul_of_nonneg_left (lo_real hN) (sq_nonneg _))
  have hA := (localBound_mono (N:=N) (q:=1) (Q:=Q) (L:=32/(N:ℝ)) (Y:=N)
      (by norm_num : (0:ℝ)<252) (by norm_num [Q])).trans (local_cap hN hHi)
  have hP : √(2*(32/(N:ℝ)))*(3*Real.log (N:ℝ)*√(N:ℝ))≤1400 := by
    have hL := logN_le hN hHi
    have hL0 : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN0)
    have hPP := mul_le_mul (mul_le_mul_of_nonneg_left hL (show 0≤(3:ℝ) by norm_num))
      hSN (Real.sqrt_nonneg _) (by norm_num)
    exact (mul_le_mul hD hPP (by positivity) (by norm_num)).trans (by norm_num)
  have hs : √(2:ℝ)≤1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hAA : 0≤localBound N 1 (32/(N:ℝ)) 252 (N:ℝ) := by
    have hW : (1:ℝ)*252≤N := by
      have hn : 252≤N := (by norm_num [lo] : 252≤lo).trans hN
      simpa using (show (252:ℝ)≤N by exact_mod_cast hn)
    exact localBound_nonneg (by positivity) (by norm_num) hW
  have hL0 : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN0)
  have hE := mul_le_mul hs (add_le_add hA hP) (by positivity) (by norm_num)
  unfold Jone
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hE,hBase]

theorem first_cell_q1_charge {N : ℕ} (hN : lo≤N) (hHi : N≤hi) :
    2*Jone N+(Jone N)^2+betaUnit 32≤0.00000021 := by
  have hj := Jone_cap hN hHi
  have hj0 : 0≤Jone N := by
    unfold Jone
    have hn : 0<N := by unfold lo at hN; omega
    have hnR : 0<(N:ℝ) := by exact_mod_cast hn
    have hW : (1:ℝ)*252≤N := by
      have hh : 252≤N := (by norm_num [lo] : 252≤lo).trans hN
      simpa using (show (252:ℝ)≤N by exact_mod_cast hh)
    have hL := localBound_nonneg (N:=N) (Q:=1) (L:=32/(N:ℝ))
      (by positivity) (by norm_num : (60:ℝ)≤252) hW
    have hl : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  have hB := beta_cap
  have hSq := pow_le_pow_left₀ hj0 hj 2
  linarith only [hj,hSq,hB]


def majorRecorded : ℝ :=
  357617019692584927133923967095999819831/20000000000000000000000000000000000000000

def q1Recorded : ℝ :=
  4434933760704063195581695974843912939931/1000000000000000000000000000000000000000000000

theorem first_cell_recorded {N : ℕ} (hN : lo≤N) (hHi : N≤hi) :
    2*√W*J N+(J N)^2+W*betaUnit 32≤majorRecorded :=
  (first_cell_charge hN hHi).trans (by norm_num [majorRecorded])

theorem first_cell_q1_recorded {N : ℕ} (hN : lo≤N) (hHi : N≤hi) :
    2*Jone N+(Jone N)^2+betaUnit 32≤q1Recorded :=
  (first_cell_q1_charge hN hHi).trans (by norm_num [q1Recorded])


end
end GBLinnikMajorAnalyticCompactFirstCharge
#print axioms GBLinnikMajorAnalyticCompactFirstCharge.first_cell_charge

#print axioms GBLinnikMajorAnalyticCompactFirstCharge.first_cell_q1_charge
