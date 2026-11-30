import GBLinnikMajorAnalyticCompactMersenneTail
import GBLinnikMajorAnalyticCompactMersenneFinite

open Finset Nat ArithmeticFunction
open scoped zeta
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactPhi

noncomputable section
set_option maxHeartbeats 700000

def smallPrimes (P h : ℕ) : Finset ℕ := h.primeFactors.filter (fun p => p≤P)
def largePrimes (P h : ℕ) : Finset ℕ := h.primeFactors.filter (fun p => P<p)
def rad (h : ℕ) : ℕ := ∏ p ∈ h.primeFactors,p
def smallRad (P h : ℕ) : ℕ := ∏ p ∈ smallPrimes P h,p

lemma smallPrime_mem {P h p : ℕ} (hh : h≠0) :
    p∈smallPrimes P h ↔ p.Prime ∧ p∣h ∧ p≤P := by
  unfold smallPrimes
  simp only [Finset.mem_filter,Nat.mem_primeFactors,hh,not_false_eq_true,and_true]
  tauto

lemma smallRad_dvd_rad (P h : ℕ) : smallRad P h ∣ rad h := by
  unfold smallRad rad smallPrimes
  exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

lemma large_prime_count {P h R T : ℕ} (hh : 0<h)
    (hT : h≤T) (hP : 0<P) (hPR : T<P^(R+1)) :
    (largePrimes P h).card≤R := by
  let A := largePrimes P h
  have h1 : (∏ p ∈ A,p) ∣ h :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd h)
  have h2 : P^A.card≤∏ p ∈ A,p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => (mem_filter.mp hp).2.le)
  by_contra! hc
  change R < A.card at hc
  have h3 : P^(R+1)≤P^A.card := Nat.pow_le_pow_right hP (Nat.succ_le_of_lt hc)
  exact (not_le_of_gt hPR) (h3.trans (h2.trans ((Nat.le_of_dvd hh h1).trans hT)))

lemma inverse_divisor_euler {M : ℕ} (hM : Squarefree M) :
    (∑ d∈M.divisors,invPhi d)=∏ p∈M.primeFactors,(1+invPhi p) := by
  have h := IsMultiplicative.prodPrimeFactors_add_of_squarefree isMultiplicative_zeta.natCast invPhi_mult hM
  rw [ArithmeticFunction.prodPrimeFactors_apply hM.ne_zero,coe_zeta_mul_apply] at h
  rw [←h]
  apply Finset.prod_congr rfl
  intro p hp
  rw [ArithmeticFunction.add_apply,natCoe_apply,zeta_apply_ne (Nat.prime_of_mem_primeFactors hp).ne_zero,Nat.cast_one]

lemma smallRad_sqfree (P h : ℕ) : Squarefree (smallRad P h) :=
  (Nat.squarefree_prod_primeFactors h).squarefree_of_dvd (smallRad_dvd_rad P h)

lemma smallRad_primeFactors (P h : ℕ) : (smallRad P h).primeFactors=smallPrimes P h := by
  unfold smallRad
  apply Nat.primeFactors_prod
  exact fun p hp => Nat.prime_of_mem_primeFactors ((mem_filter.mp hp).1)

lemma inverse_rad_tail {P h R T : ℕ} (hh : 0<h) (hT : h≤T)
    (hP : 2≤P) (hPR : T<P^(R+1)) :
    (∑ d ∈ ((rad h).divisors.filter (fun d => ¬d∣smallRad P h)), invPhi d) ≤
      (∑ d∈(smallRad P h).divisors,invPhi d)*((1+1/((P:ℝ)-1))^R-1) := by
  have hRad : Squarefree (rad h) := Nat.squarefree_prod_primeFactors h
  have hPS : Squarefree (smallRad P h) := smallRad_sqfree P h
  have hSplit : ((rad h).divisors.filter (fun d => d∣smallRad P h))=(smallRad P h).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hPS.ne_zero⟩,fun he => ⟨⟨he.1.trans (smallRad_dvd_rad P h),hRad.ne_zero⟩,he.1⟩⟩
  have hFull := Finset.sum_filter_add_sum_filter_not (rad h).divisors (fun d => d∣smallRad P h) invPhi
  rw [hSplit,inverse_divisor_euler hRad] at hFull
  have he : (rad h).primeFactors=h.primeFactors := Nat.primeFactors_prod_primeFactors h
  rw [he] at hFull
  have hFac : (∏ p∈h.primeFactors, (1+invPhi p)) =
      (∑ d∈(smallRad P h).divisors,invPhi d)*(∏ p∈largePrimes P h,(1+invPhi p)) := by
    rw [inverse_divisor_euler hPS,smallRad_primeFactors]
    symm
    simpa only [smallPrimes,largePrimes,not_le] using
      prod_filter_mul_prod_filter_not h.primeFactors (fun p => p≤P) (fun p => 1+invPhi p)
  rw [hFac] at hFull
  have h0 : 0 ≤ ∑ d∈(smallRad P h).divisors,invPhi d := Finset.sum_nonneg fun _ _ => by rw [invPhi_apply]; positivity
  have hLP : (∏ p∈largePrimes P h,(1+invPhi p))≤(1+1/((P:ℝ)-1))^R := by
    have hP' : (2:ℝ)≤P := by exact_mod_cast hP
    have hp0 : 0<(P:ℝ)-1 := by linarith
    have hb : 1≤1+1/((P:ℝ)-1) := by linarith [one_div_nonneg.mpr hp0.le]
    calc
      _ ≤ ∏ _p∈largePrimes P h, (1+1/((P:ℝ)-1)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by rw [invPhi_apply]; positivity)
        intro p hp
        obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
        rw [primeInvPhi (Nat.prime_of_mem_primeFactors hp₁)]
        apply add_le_add_right
        rw [←one_div]
        apply one_div_le_one_div_of_le hp0
        have ht : (P:ℝ)≤p := by exact_mod_cast hp₂.le
        linarith
      _ = (1+1/((P:ℝ)-1))^(largePrimes P h).card := by simp
      _ ≤ _ := pow_le_pow_right₀ hb (large_prime_count hh hT (by omega) hPR)
  have ht := mul_le_mul_of_nonneg_left hLP h0
  nlinarith only [ht,hFull]

/-- A uniform upper bound for the unlisted factors of Mersenne lag s≤138.
This does not factor any of the enormous cofactors. -/
theorem mersenne_large_divisor_mass {s : ℕ} (hs : 0<s) (hs' : s≤138) :
    let h : ℕ := 2^s-1
    (∑ d ∈ ((rad h).divisors.filter (fun d => ¬d∣smallRad 8192 h)),invPhi d)≤
      (∑ d∈(smallRad 8192 h).divisors,invPhi d)*((1+1/(8191:ℝ))^10-1) := by
  intro h
  have hs0 : 2^1≤(2:ℕ)^s := Nat.pow_le_pow_right (by norm_num) hs
  have hN : 0<h := Nat.sub_pos_of_lt (show 1<(2:ℕ)^s from (show 1<(2:ℕ)^1 by norm_num).trans_le hs0)
  have hT : h≤(2:ℕ)^138 := (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) hs')
  have hPR : (2:ℕ)^138<8192^(10+1) := by norm_num
  have he : (((8192:ℕ):ℝ)-1)=8191 := by norm_num
  simpa only [he] using inverse_rad_tail (P:=8192) (h:=h) (R:=10) (T:=2^138) hN hT (by norm_num) hPR

theorem mersenne_variable_divisor_mass {s : ℕ} (hs : 0<s) :
    let h : ℕ := 2^s-1
    (∑ d ∈ ((rad h).divisors.filter (fun d => ¬d∣smallRad 2048 h)),invPhi d)≤
      (∑ d∈(smallRad 2048 h).divisors,invPhi d)*((1+1/(2047:ℝ))^(s/11)-1) := by
  intro h
  have hs0 : 2^1≤(2:ℕ)^s := Nat.pow_le_pow_right (by norm_num) hs
  have hN : 0<h := Nat.sub_pos_of_lt ((show 1<(2:ℕ)^1 by norm_num).trans_le hs0)
  have hLT : s<11*(s/11+1) := by omega
  have hPR : (2:ℕ)^s<2048^(s/11+1) := by
    rw [show (2048:ℕ)=2^11 by norm_num,←pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) hLT
  have he : (((2048:ℕ):ℝ)-1)=2047 := by norm_num
  simpa only [he] using inverse_rad_tail (P:=2048) (h:=h) (R:=s/11) (T:=2^s) hN
    (Nat.sub_le _ _) (by norm_num) hPR

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.mersenne_large_divisor_mass
