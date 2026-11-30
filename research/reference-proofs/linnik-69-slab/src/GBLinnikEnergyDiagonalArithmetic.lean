import GBLinnikMajorAnalyticCompactPhiEuler
import Mathlib.Algebra.Ring.GeomSum

open Finset Nat ArithmeticFunction
open scoped zeta
namespace GBLinnikEnergyDiagonalArithmetic
open GBLinnikMajorAnalyticCompactPhi GBLinnikMajorAnalyticCompactPhiCumulative
noncomputable section

def recip : ArithmeticFunction ℝ where
  toFun n := (n:ℝ)⁻¹
  map_zero' := by simp

lemma recip_mult : recip.IsMultiplicative := by
  constructor
  · norm_num [recip]
  · intro a b _
    change ((↑(a*b):ℝ))⁻¹ = (a:ℝ)⁻¹*(b:ℝ)⁻¹
    push_cast
    rw [mul_inv]

def divsum : ArithmeticFunction ℝ := (↑ζ:ArithmeticFunction ℝ)*recip

lemma divsum_eq (n : ℕ) : divsum n = ∑ e ∈ n.divisors, (e:ℝ)⁻¹ := by
  unfold divsum
  rw [coe_zeta_mul_apply]
  rfl

lemma divsum_mult : divsum.IsMultiplicative := isMultiplicative_zeta.natCast.mul recip_mult

lemma prime_pow_bound {p : ℕ} (hp : p.Prime) (Q : ℕ) :
    divsum (p^Q) ≤ 1/(1-(p:ℝ)⁻¹) := by
  rw [divsum_eq, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow, ← inv_pow]
  have hp1 : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have hx : 0<1-(p:ℝ)⁻¹ := by
    exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr hp1)
  have hM := geom_sum_mul_neg ((p:ℝ)⁻¹) (Q+1)
  apply (le_div_iff₀ hx).mpr
  have hv : 0≤((p:ℝ)⁻¹)^(Q+1) := by positivity
  nlinarith only [hM,hv]

lemma sum_power_bound {d : ℕ} (hd : Squarefree d) (Q : ℕ) :
    (d:ℝ)⁻¹ * divsum (d^Q) ≤ invPhi d := by
  have hfac := Nat.prod_primeFactors_of_squarefree hd
  have hpow : d^Q = ∏ p ∈ d.primeFactors, p^Q := by rw [Finset.prod_pow,hfac]
  have hmap := divsum_mult.map_prod (fun p : ℕ => p^Q) d.primeFactors
    (fun p hp r hr hpr => ((coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr)).mpr hpr).pow _ _)
  have hphi := invPhi_mult.map_prod_of_subset_primeFactors d d.primeFactors (by rfl)
  rw [hfac] at hphi
  rw [hpow,hmap,hphi]
  have he : (d:ℝ)⁻¹ = ∏ p∈d.primeFactors, (p:ℝ)⁻¹ := by
    nth_rw 1 [← hfac]
    simp only [Nat.cast_prod,Finset.prod_inv_distrib]
  rw [he,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp
    rw [divsum_eq]
    positivity
  · intro p hp
    have hP := Nat.prime_of_mem_primeFactors hp
    rw [primeInvPhi hP]
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hP.one_lt
    calc
      _ ≤ (p:ℝ)⁻¹*(1/(1-(p:ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left (prime_pow_bound hP _) (by positivity)
      _ = _ := by
        field_simp
        <;> ring

private lemma odd_harmonic_lower (k : ℕ) :
    (1/2:ℝ)*Real.log (2*(k:ℝ)+1) ≤ ∑ j ∈ range k, 1/(2*(j:ℝ)+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0<2*(k:ℝ)+1 := by positivity
    have hb : 0<2*(k:ℝ)+3 := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at hh
    have he : (2*(k:ℝ)+3)/(2*(k:ℝ)+1)-1 = 2*(1/(2*(k:ℝ)+1)) := by
      field_simp
      ring
    rw [he] at hh
    rw [sum_range_succ]
    have hs : 2*((k+1:ℕ):ℝ)+1 = 2*(k:ℝ)+3 := by push_cast; ring
    rw [hs]
    linarith

private lemma odds_lower (Q : ℕ) :
    (1/2:ℝ)*Real.log ((Q:ℝ)+1) ≤ ∑ n∈odds Q, 1/(n:ℝ) := by
  have he : (∑ j ∈ range ((Q+1)/2), 1/(2*(j:ℝ)+1)) = ∑ n ∈ odds Q, 1/(n:ℝ) := by
    apply sum_nbij' (fun j => 2*j+1) (fun n => n/2)
    · intro j hj
      have jt := mem_range.mp hj
      exact odds_mem.mpr ⟨by omega,by omega,⟨j,by omega⟩⟩
    · intro n hn
      obtain ⟨_,hn,hOdd⟩ := odds_mem.mp hn
      obtain ⟨k,hk⟩ := hOdd
      exact mem_range.mpr (by omega)
    · intro i _
      omega
    · intro n hn
      obtain ⟨_,_,hOdd⟩ := odds_mem.mp hn
      obtain ⟨k,hk⟩ := hOdd
      omega
    · intro i _
      push_cast
      rfl
  rw [←he]
  have h : Q+1≤2*((Q+1)/2)+1 := by omega
  have hr : (Q:ℝ)+1≤2*(((Q+1)/2 : ℕ):ℝ)+1 := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hr) (by norm_num)).trans
    (odd_harmonic_lower _)

private def radical (n : ℕ) : ℕ := ∏ p∈n.primeFactors, p

private lemma radical_squarefree (n : ℕ) : Squarefree (radical n) := Nat.squarefree_prod_primeFactors n
private lemma radical_nonzero (n : ℕ) : radical n ≠ 0 := (radical_squarefree n).ne_zero

private lemma rad_mem {n Q : ℕ} (hn : n∈odds Q) : radical n∈sqOdds Q := by
  obtain ⟨hn0,hnQ,hOdd⟩ := odds_mem.mp hn
  have hD : radical n ∣ n := Nat.prod_primeFactors_dvd n
  have hR := Nat.pos_of_ne_zero (radical_nonzero n)
  have hL := (Nat.le_of_dvd hn0 hD).trans hnQ
  obtain ⟨k,hk⟩ := hD
  have hOdd' := Nat.odd_mul.mp (hk ▸ hOdd)
  exact sqOdds_mem.mpr ⟨hR,hL,hOdd'.1,radical_squarefree n⟩

private lemma dvd_rad_power {n Q : ℕ} (hn : n≠0) (hN : n≤Q) :
    n ∣ (radical n)^Q := by
  apply (Nat.factorization_le_iff_dvd hn (pow_ne_zero _ (radical_nonzero n))).mp
  intro p
  rw [Nat.factorization_pow]
  change n.factorization p ≤ Q * (radical n).factorization p
  by_cases hp : p∈n.primeFactors
  · have hP := Nat.prime_of_mem_primeFactors hp
    have hpR : p ∈ (radical n).primeFactors := by simpa only [radical, Nat.primeFactors_prod_primeFactors] using hp
    have hv := Nat.factorization_eq_one_of_squarefree (radical_squarefree n) hP (Nat.dvd_of_mem_primeFactors hpR)
    rw [hv,mul_one]
    have hp1 : (1:ℕ) ≤ p := hP.pos
    have hL := Nat.mul_le_mul_right (n.factorization p) hp1
    exact (by simpa only [one_mul] using hL : n.factorization p ≤ p * n.factorization p).trans
      (Nat.mul_factorization_le.trans hN)
  · have hz : n.factorization p = 0 := by
      have : p∉n.factorization.support := hp
      exact Finsupp.notMem_support_iff.mp this
    simp [hz]

private lemma rad_fiber_sum {Q d : ℕ} (hd : d∈sqOdds Q) :
    (∑ n∈(odds Q).filter (fun n => radical n=d), 1/(n:ℝ)) ≤ invPhi d := by
  classical
  let S := (odds Q).filter (fun n => radical n=d)
  let T := (d^Q).divisors
  let f (n : ℕ) : ℝ := 1/(n:ℝ)
  let g (m : ℕ) : ℝ := (d:ℝ)⁻¹*(m:ℝ)⁻¹
  have hD0 : d≠0 := (sqOdds_mem.mp hd).1.ne'
  have hdiv (n : ℕ) (hn : n∈S) : d∣n := by
    rw [←(mem_filter.mp hn).2]
    exact Nat.prod_primeFactors_dvd n
  have hQ (n : ℕ) (hn : n∈S) : n∣d^Q := by
    obtain ⟨hn0,hnQ,_⟩ := odds_mem.mp (mem_filter.mp hn).1
    rw [←(mem_filter.mp hn).2]
    exact dvd_rad_power hn0.ne' hnQ
  calc
    _ ≤ ∑ m∈T, g m := by
      apply Finset.sum_le_sum_of_injOn (fun n => n/d)
      · intro a ha b hb he
        have hv := congrArg (fun x => d*x) he
        simpa only [Nat.mul_div_cancel' (hdiv a ha),Nat.mul_div_cancel' (hdiv b hb)] using hv
      · intro m hm
        obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
        exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd (hdiv n hn)).trans (hQ n hn),
          pow_ne_zero _ hD0⟩
      · intro n hn
        change f n ≤ g (n/d)
        unfold f g
        rw [←mul_inv,←Nat.cast_mul,Nat.mul_div_cancel' (hdiv n hn),one_div]
      · intro m _ _
        exact by unfold g; positivity
    _ = (d:ℝ)⁻¹*divsum (d^Q) := by
      unfold T g
      rw [divsum_eq,mul_sum]
    _ ≤ _ := sum_power_bound (sqOdds_mem.mp hd).2.2.2 _

theorem harmonic_le_invPhi (Q : ℕ) :
    (∑ n∈odds Q, 1/(n:ℝ)) ≤ ∑ d∈sqOdds Q, invPhi d := by
  classical
  rw [←Finset.sum_fiberwise_of_maps_to (g:=radical) (t:=sqOdds Q) (fun n hn => rad_mem hn)]
  exact sum_le_sum (fun d hd => rad_fiber_sum hd)

theorem invPhi_lower (Q : ℕ) :
    (1/2:ℝ)*Real.log ((Q:ℝ)+1) ≤ ∑ d∈sqOdds Q, invPhi d :=
  (odds_lower Q).trans (harmonic_le_invPhi Q)

end
end GBLinnikEnergyDiagonalArithmetic
#print axioms GBLinnikEnergyDiagonalArithmetic.invPhi_lower
