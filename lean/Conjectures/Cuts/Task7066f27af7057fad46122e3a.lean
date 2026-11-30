import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.DynShiftSieve

-- Use the verified linear-shift Selberg bound on a translated interval.
-- The admissible change of variables preserves every prime local root count.
-- Normalize by the terminal sieve volume before choosing the exponent width.

open Finset Real Filter Topology ErdosStraus.PrimeEstimates.Mertens

namespace ChenPowerEdgeNormalization

noncomputable section

def J (n : ℕ) := Icc ((n+2)/3) (2*n/3)
def V (n : ℕ) : ℝ := ((J n).card:ℝ)*n.totient/n *
    ∏ p ∈ (Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1-2/(p:ℝ))

def m (p : ℕ) : ℝ := 1-1/(p:ℝ)
def localWeight (n p : ℕ) : ℝ := if p ∣ n then m p else 1-2/(p:ℝ)
def base (p : ℕ) : ℝ := if p=2 then 1 else 1-1/((p:ℝ)-1)^2
def factor (n p : ℕ) : ℝ := if p ∣ n then (p:ℝ)/((p:ℝ)-1) else 1-1/((p:ℝ)-1)^2

private theorem local_eq (n p : ℕ) (hp : p.Prime) :
    localWeight n p = (m p)^2 * factor n p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (p:ℝ) ≠ 0 := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  by_cases hd : p ∣ n <;> simp only [localWeight,m,factor,hd,ite_true,ite_false]
  all_goals field_simp
  ring

private theorem base_bounds {n p : ℕ} (hn : Even n) (hp : p.Prime) :
    0 ≤ base p ∧ base p ≤ 1 ∧ base p ≤ factor n p := by
  by_cases h2 : p=2
  · subst p
    simp [base,factor,even_iff_two_dvd.mp hn]
    norm_num
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hsq : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  have hd : 1 / ((p:ℝ)-1)^2 ≤ 1 := (div_le_one (sq_pos_of_pos hpos)).mpr hsq
  simp only [base,ite_eq_right h2,factor]
  refine ⟨by linarith, sub_le_self _ (by positivity), ?_⟩
  split_ifs
  · exact (sub_le_self _ (by positivity)).trans ((one_le_div hpos).mpr (by linarith))
  · rfl

private theorem full_local_product (n : ℕ) (hn : 7 ≤ n) (he : Even n) :
    (J n).card * (∏ p ∈ primesUpTo n, localWeight n p) ≤ V n := by
  let P := primesUpTo n
  let Q := (Icc 2 n.sqrt).filter Nat.Prime
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have htot : (n.totient:ℝ)/(n:ℝ) = ∏ p ∈ n.primeFactors, m p := by
    have h := congrArg (fun v : ℚ => (v:ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    apply (div_eq_iff hn0).2
    simpa [m,one_div,mul_comm] using h
  have hset : P.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [P,mem_filter,mem_primesUpTo,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hh,hpn⟩,hd⟩; exact ⟨hh,hd,by omega⟩
    · rintro ⟨hh,hd,hz⟩; exact ⟨⟨hh,Nat.le_of_dvd (by omega) hd⟩,hd⟩
  have splitP : (∏ p ∈ P, localWeight n p) =
       ((n.totient:ℝ)/(n:ℝ)) * ∏ p ∈ P.filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)) := by
    rw [htot,←hset,←prod_filter_mul_prod_filter_not P (fun p => p ∣ n) (localWeight n)]
    congr 1
    · apply prod_congr rfl
      intro p hp
      simp [localWeight,(mem_filter.mp hp).2]
    · apply prod_congr rfl
      intro p hp
      simp [localWeight,(mem_filter.mp hp).2]
  have sub : Q.filter (fun p => ¬ p ∣ n) ⊆ P.filter (fun p => ¬ p ∣ n) := by
    intro p hp
    obtain ⟨hq,hd⟩ := mem_filter.mp hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hp,(mem_Icc.mp hi).2.trans (Nat.sqrt_le_self _)⟩,hd⟩
  have he2 : 2 ∣ n := even_iff_two_dvd.mp he
  have hnon (p : ℕ) (hp : p ∈ P.filter (fun r => ¬ r ∣ n)) : 0 ≤ 1-2/(p:ℝ) := by
    have hpp := (mem_primesUpTo.mp (mem_filter.mp hp).1).1
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hpp.pos)).mpr (by exact_mod_cast hpp.two_le))
  have small : (∏ p ∈ P.filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))) ≤
      ∏ p ∈ Q.filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)) := by
    apply prod_le_prod_of_subset_of_le_one₀ sub
    · intro p hp; exact hnon p hp
    · intro p _ _; exact sub_le_self _ (by positivity)
  change (J n).card * (∏ p ∈ P, localWeight n p) ≤ _
  rw [splitP]
  calc
    _ ≤ (J n).card * (((n.totient:ℝ)/n) * ∏ p ∈ Q.filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small (by positivity)) (by positivity)
    _ = V n := by unfold V; dsimp only [Q]; ring

private theorem factor_normalized_lower (n : ℕ) (S : Finset ℕ) (hn : 7 ≤ n) (he : Even n)
    (hS : S ⊆ primesUpTo n) :
    ((1/2:ℝ)*(J n).card*(primeProduct n)^2) * (∏ p ∈ S, factor n p) ≤ V n := by
  let P := primesUpTo n
  let O := P.erase 2
  have hO (p : ℕ) (hp : p ∈ O) : p.Prime ∧ 2<p := by
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    have hh := (mem_primesUpTo.mp hp).1
    exact ⟨hh,by have := hh.two_le; omega⟩
  have h357 : ({3,5,7} : Finset ℕ) ⊆ O := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> apply mem_erase.mpr <;>
      exact ⟨by decide,mem_primesUpTo.mpr ⟨by decide,by omega⟩⟩
  have hfull : (1/2:ℝ) ≤ ∏ p ∈ P, base p := by
    have h2 : 2 ∈ P := mem_primesUpTo.mpr ⟨Nat.prime_two,by omega⟩
    rw [← mul_prod_erase P base h2]
    rw [show base 2 = 1 by norm_num [base],one_mul]
    have hh := Conjectures.Goldbach.FiniteSingularProductLower O hO h357
    have eq : (∏ p ∈ O, (if p=2 then (1:ℝ) else 1-1/((p:ℝ)-1)^2)) =
        ∏ p ∈ O, (1-1/((p:ℝ)-1)^2) :=
      prod_congr rfl (fun p hp => ite_eq_right (mem_erase.mp hp).1)
    change _ ≤ ∏ p ∈ O, (if p=2 then (1:ℝ) else 1-1/((p:ℝ)-1)^2)
    rw [eq]
    linarith
  have bnd (p : ℕ) (hp : p∈P) := base_bounds he (mem_primesUpTo.mp hp).1
  have hrest : (1/2:ℝ) ≤ ∏ p ∈ P \ S, factor n p := by
    apply hfull.trans
    calc
      _ ≤ ∏ p ∈ P \ S, base p := prod_le_prod_of_subset_of_le_one₀ sdiff_subset
        (fun p hp => (bnd p hp).1) (fun p hp _ => (bnd p hp).2.1)
      _ ≤ _ := Finset.prod_le_prod₀ (fun p hp => (bnd p (mem_sdiff.mp hp).1).1)
        (fun p hp => (bnd p (mem_sdiff.mp hp).1).2.2)
  have hgood : 0 ≤ ∏ p ∈ S, factor n p := prod_nonneg fun p hp =>
    (bnd p (hS hp)).1.trans (bnd p (hS hp)).2.2
  have hscale : (primeProduct n)^2*(∏ p ∈ P, factor n p) = ∏ p ∈ P, localWeight n p := by
    calc
      _ = (∏ p ∈ P, (m p)^2)*(∏ p ∈ P, factor n p) := by
        rw [prod_pow]; rfl
      _ = _ := (prod_mul_distrib (s:=P)).symm.trans (prod_congr rfl
        (fun p hp => (local_eq n p (mem_primesUpTo.mp hp).1).symm))
  have hprod := (mul_le_mul_of_nonneg_right hrest hgood).trans_eq (prod_sdiff hS)
  calc
    _ = ((J n).card*(primeProduct n)^2)*((1/2:ℝ)*(∏ p ∈ S, factor n p)) := by ring
    _ ≤ ((J n).card*(primeProduct n)^2)*(∏ p ∈ P, factor n p) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (J n).card*(∏ p ∈ P, localWeight n p) := by rw [mul_assoc,hscale]
    _ ≤ V n := full_local_product n hn he

private theorem mertens_lower : ∃ c : ℝ, 0 < c ∧ ∀ z : ℕ, 3 ≤ z →
    c ≤ primeProduct z * log (z:ℝ) := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  let A := ∑' k : ℕ, 1/(k:ℝ)^2
  let K := mertensSecondConstant+C+2*A
  refine ⟨exp (-K),exp_pos _,?_⟩
  intro z hz
  have hzR : (3:ℝ) ≤ z := by exact_mod_cast hz
  have hL : 1 ≤ log (z:ℝ) := by
    calc 1 = log (exp 1) := (log_exp 1).symm
         _ ≤ _ := log_le_log (exp_pos _) (exp_one_lt_three.le.trans hzR)
  have hlpos : 0 < log (z:ℝ) := by linarith
  have hr := (abs_le.mp (hM z (by linarith))).2
  rw [Nat.floor_natCast] at hr
  have hdiv : C/log (z:ℝ) ≤ C := (div_le_iff₀ hlpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hL hC.le])
  have hs : (∑ p ∈ primesUpTo z, (1/(p:ℝ)^2)) ≤ A :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))).sum_le_tsum _ (fun _ _ => by positivity)
  have ht : (∑ p ∈ primesUpTo z, (-(1/(p:ℝ))-2*(1/(p:ℝ)^2))) ≤
      ∑ p ∈ primesUpTo z, log (1-1/(p:ℝ)) := by
    apply sum_le_sum
    intro p hp
    have h := (abs_le.mp (abs_log_primeFactor_add_le (mem_primesUpTo.mp hp).1)).1
    rw [show 2/(p:ℝ)^2 = 2*(1/(p:ℝ)^2) by ring] at h
    linarith only [h]
  rw [← log_primeProduct] at ht
  simp only [sum_sub_distrib,sum_neg_distrib,← mul_sum] at ht
  change -primeReciprocalSum z - 2*(∑ p ∈ primesUpTo z, 1/(p:ℝ)^2) ≤ _ at ht
  have hl : -K ≤ log (primeProduct z)+log (log (z:ℝ)) := by dsimp [K]; linarith
  calc exp (-K) ≤ exp (log (primeProduct z)+log (log (z:ℝ))) := exp_le_exp.mpr hl
       _ = _ := by rw [exp_add, exp_log (primeProduct_pos _), exp_log hlpos]

def singularWeight (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2<p), (1+1/((p:ℝ)-2))

-- Compare the full arithmetic factor of the upper-bound sieve with the
-- terminal volume on the exact central interval, uniformly in n.
theorem singular_floor : ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, 36≤n → Even n →
    c*(n:ℝ)*singularWeight n ≤ V n*(log (n:ℝ))^2 := by
  obtain ⟨c,hc,hM⟩ := mertens_lower
  refine ⟨c^2/16,by positivity,?_⟩
  intro n hn he
  let S := n.primeFactors.filter (fun p => 2<p)
  have hs (p : ℕ) (hp : p∈S) : p.Prime ∧ 2<p :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have hsub : S ⊆ primesUpTo n := by
    intro p hp
    exact mem_primesUpTo.mpr ⟨(hs p hp).1,
      Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1⟩
  have hSbase : (1/2:ℝ) ≤ ∏ p ∈ S, base p := by
    let T := S ∪ ({3,5,7}:Finset ℕ)
    have hST : S ⊆ T := subset_union_left
    have ht (p : ℕ) (hp : p∈T) : p.Prime ∧ 2<p := by
      rcases mem_union.mp hp with h|h
      · exact hs p h
      · simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> decide
    have hf := Conjectures.Goldbach.FiniteSingularProductLower T ht (show ({3,5,7}:Finset ℕ) ⊆ T from subset_union_right)
    have heq : (∏ p ∈ T, base p) = ∏ p ∈ T, (1-1/((p:ℝ)-1)^2) :=
      prod_congr rfl (fun p hp => by simp [base,ne_of_gt (ht p hp).2])
    have hmono : (∏ p ∈ T, base p) ≤ ∏ p ∈ S, base p := prod_le_prod_of_subset_of_le_one₀ hST
      (fun p hp => (base_bounds he (ht p hp).1).1) (fun p hp _ => (base_bounds he (ht p hp).1).2.1)
    rw [heq] at hmono
    linarith
  have hfac : (∏ p ∈ S, factor n p) = (∏ p ∈ S, base p)*singularWeight n := by
    change _ = (∏ p ∈ S, base p)*(∏ p ∈ S, (1+1/((p:ℝ)-2)))
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hpd := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1
    have hr : (2:ℝ)<p := by exact_mod_cast (hs p hp).2
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith
    have h2 : (p:ℝ)-2 ≠ 0 := by linarith
    simp only [factor,ite_eq_left hpd,base,ite_eq_right (ne_of_gt (hs p hp).2)]
    field_simp [h1,h2]
    ring
  have hs0 : 0 ≤ singularWeight n := prod_nonneg fun p hp => by
    have hr : (2:ℝ)<p := by exact_mod_cast (hs p hp).2
    positivity
  have hweight := (mul_le_mul_of_nonneg_right hSbase hs0).trans_eq hfac.symm
  have hfloor := factor_normalized_lower n S (by omega) he hsub
  let M := primeProduct n
  let L := log (n:ℝ)
  have hL : 0<L := log_pos (by exact_mod_cast (show 1<n by omega))
  have hmul : c^2 ≤ (M*L)^2 := pow_le_pow_left₀ hc.le (hM n (by omega)) 2
  have hcI : n ≤ 4*(J n).card := by unfold J; rw [Nat.card_Icc]; omega
  have hI : (n:ℝ)/4 ≤ (J n).card := by
    have h : (n:ℝ) ≤ 4*((J n).card:ℝ) := by exact_mod_cast hcI
    linarith
  have h := mul_le_mul_of_nonneg_right hfloor (sq_nonneg L)
  calc
    _ ≤ ((M*L)^2/16)*(n:ℝ)*singularWeight n := by
      nlinarith only [mul_le_mul_of_nonneg_right hmul (mul_nonneg (Nat.cast_nonneg n) hs0)]
    _ ≤ ((J n).card/2*M^2)*((1/2:ℝ)*singularWeight n)*L^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hI (show 0 ≤ M^2*singularWeight n*L^2 by positivity)]
    _ ≤ ((1/2:ℝ)*(J n).card*M^2)*(∏ p ∈ S,factor n p)*L^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hweight
        (show 0≤((J n).card:ℝ)*M^2*L^2 by positivity)]
    _ ≤ _ := h

end
end ChenPowerEdgeNormalization

open Finset Filter Topology Real ErdosStraus.PrimeEstimates.Mertens
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open OAI.Problem337 CentralSelberg

namespace ChenPowerEdgeAffine

-- A shift of the counting interval turns n-r*s into a second linear
-- form of slope one modulo the sieve product. No prime distribution
-- theorem for a modulus varying with n or r is required.
theorem shift_exists (n r P : ℕ) (hP : 0<P) (hr : r.Coprime P) :
    ∃ d : ℕ, P ∣ r*d+n := by
  let : NeZero P := ⟨hP.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime r P).2 hr
  let u := hu.unit
  let x : ZMod P := -(n:ZMod P)*((u⁻¹:(ZMod P)ˣ):ZMod P)
  refine ⟨x.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  have hru : (u:ZMod P) = r := hu.unit_spec
  rw [←hru]
  change (u:ZMod P)*(-(n:ZMod P)*((u⁻¹:(ZMod P)ˣ):ZMod P)) + n = 0
  calc
    _ = -(n:ZMod P)*((u:ZMod P)*((u⁻¹:(ZMod P)ˣ):ZMod P))+n := by ring
    _ = 0 := by simp

private theorem same_prime_divisors {n r d y : ℕ} (hr : r.Coprime (primorial y))
    (hc : primorial y ∣ r*d+n) {p : ℕ} (hp : p ∈ y.primesLE) :
    p ∣ d ↔ p ∣ n := by
  obtain ⟨hpy,hpp⟩ := Nat.mem_primesLE.mp hp
  have hP := hpp.dvd_primorial_iff.mpr hpy
  have hdvd := hP.trans hc
  have hnr : ¬ p ∣ r := fun h => (Nat.not_coprime_of_dvd_of_dvd hpp.one_lt h hP) hr
  constructor
  · intro hd
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd r)).mpr hdvd
  · intro hn
    have hmul := (Nat.dvd_add_iff_left hn).mpr hdvd
    exact (hpp.dvd_mul.mp hmul).resolve_left hnr

theorem denominator_eq {n r d y : ℕ} (hr : r.Coprime (primorial y))
    (hc : primorial y ∣ r*d+n) (z : ℕ) :
    GoldbachSelberg.denominator d (primorial y) z =
      GoldbachSelberg.denominator n (primorial y) z := by
  rw [denominator_as_sum,denominator_as_sum]
  apply sum_congr rfl
  intro t ht
  by_cases hz : index t ≤ z
  · simp only [hz,ite_true,weight]
    apply prod_congr rfl
    intro p hp
    have hpy := mem_powerset.mp ht hp
    have hpp := Nat.prime_of_mem_primesLE hpy
    simp only [wgt,rho,goldbachSieveDensity_prime d p hpp,goldbachSieveDensity_prime n p hpp,
      same_prime_divisors hr hc hpy]
  · simp [hz]

def safe (n r T y : ℕ) := (range T).filter fun s =>
  s.Prime ∧ (n-r*s).Prime ∧ y<s ∧ y<n-r*s

theorem shifted_injection {n r T y d : ℕ} (hc : primorial y ∣ r*d+n) :
    (safe n r T y).card ≤ ((Ico d (d+T)).filter
      (fun t => (primorial y).Coprime (t*(t-d)))).card := by
  let f (s : ℕ) := d+s
  have maps : Set.MapsTo f (safe n r T y : Set ℕ) (((Ico d (d+T)).filter
      (fun t => (primorial y).Coprime (t*(t-d)))) : Set ℕ) := by
    intro s hs
    obtain ⟨hst,hsp,hq,hys,hyq⟩ := mem_filter.mp hs
    have hlt := mem_range.mp hst
    have hsc : (primorial y).Coprime s := (hsp.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hys) (hsp.dvd_primorial_iff.mp h))).symm
    have hqc : (primorial y).Coprime (n-r*s) := (hq.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hyq) (hq.dvd_primorial_iff.mp h))).symm
    have hrs : r*s ≤ n := by omega
    have hf : (primorial y).Coprime (d+s) := by
      apply Nat.coprime_of_dvd
      intro p hp hP hds
      have hd := hP.trans hc
      have eq : r*d+n = r*(d+s)+(n-r*s) := by
        rw [Nat.mul_add]; omega
      rw [eq] at hd
      have hx := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hds r)).mpr hd
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hP hx) hqc
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,?_⟩
    simpa [f] using hf.mul_right hsc
  exact card_le_card_of_injOn f maps (fun a _ b _ h => by dsimp [f] at h; omega)

theorem finite_affine_bound (n r T y z : ℕ) (hn : Even n) (hy : 2≤y)
    (hr : r.Coprime (primorial y)) (hz : 1≤z) :
    ((safe n r T y).card:ℝ) ≤ (T:ℝ)/GoldbachSelberg.denominator n (primorial y) z +
      (z:ℝ)^2*(1+log (z:ℝ))^4 := by
  obtain ⟨d,hc⟩ := shift_exists n r (primorial y) (primorial_pos _) hr
  have h2 : 2∈y.primesLE := Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩
  have hd := (same_prime_divisors hr hc h2).2 (even_iff_two_dvd.mp hn)
  have h := Conjectures.Goldbach.ShiftPairSieve.sifted_bound d T (primorial y) z hd (squarefree_primorial _) hz
  rw [denominator_eq hr hc z] at h
  exact le_trans (by exact_mod_cast (shifted_injection (T:=T) hc)) h

def primeForms (n r T : ℕ) := (range T).filter fun s => s.Prime ∧ (n-r*s).Prime

private theorem restore_small (n r T y : ℕ) (hr : 0<r) :
    (primeForms n r T).card ≤ (safe n r T y).card + 2*y := by
  let F := primeForms n r T
  let A := F.filter (fun s => s≤y)
  let B := F.filter (fun s => n-r*s≤y)
  have cover : F ⊆ safe n r T y ∪ (A ∪ B) := by
    intro s hs
    obtain ⟨hT,hp,hq⟩ := mem_filter.mp hs
    by_cases h1 : s≤y
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hs,h1⟩))
    by_cases h2 : n-r*s≤y
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hs,h2⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hT,hp,hq,by omega,by omega⟩)
  have ha : A ⊆ Icc 1 y := by
    intro s hs
    have h := mem_filter.mp hs
    exact mem_Icc.mpr ⟨(mem_filter.mp h.1).2.1.one_le,h.2⟩
  have hAc : A.card ≤ y := by simpa [Nat.card_Icc] using card_le_card ha
  let f := fun s => n-r*s
  have hm : Set.MapsTo f (B : Set ℕ) (Icc 1 y : Finset ℕ) := by
    intro s hs
    obtain ⟨hF,hy⟩ := mem_filter.mp hs
    exact mem_Icc.mpr ⟨(mem_filter.mp hF).2.2.one_le,hy⟩
  have hi : (B : Set ℕ).InjOn f := by
    intro a ha b hb he
    have h1 := (mem_filter.mp (mem_filter.mp ha).1).2.2.pos
    have h2 := (mem_filter.mp (mem_filter.mp hb).1).2.2.pos
    change n-r*a=n-r*b at he
    exact Nat.eq_of_mul_eq_mul_left hr (by omega)
  have hBc : B.card ≤ y := by simpa [Nat.card_Icc] using card_le_card_of_injOn f hm hi
  have h := (card_le_card cover).trans (card_union_le _ _)
  have hu := card_union_le A B
  change F.card ≤ _
  omega

-- Quantitative two-linear-form upper bound. The onset is independent of the
-- target and prime coefficient. The singular factor uses n itself.
theorem uniform_affine_upper :
    ∃ T₀ : ℕ, ∀ T n r : ℕ, T₀≤T → 0<n → Even n → r.Prime → 8≤r → T≤2*r^2 →
      ((primeForms n r T).card:ℝ)*(log (T:ℝ))^2 ≤ 4114*(T:ℝ)*singular n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp scales
  refine ⟨max M 4,?_⟩
  intro T n r hT hn he hr hr8 hTr
  obtain ⟨y,hy,hlog,herr⟩ := hM T (by omega)
  let z := y^8
  let D := GoldbachSelberg.denominator n (primorial y) z
  have hz : 1 ≤ z := Nat.pow_pos (show 0<y by omega)
  have hTpos : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  have hlog1 : 1 ≤ log (T:ℝ) := by
    calc 1 = log (exp 1) := (log_exp 1).symm
         _ ≤ _ := log_le_log (exp_pos _) (exp_one_lt_three.le.trans
            (by exact_mod_cast (show 3≤T by omega)))
  have hl2 : 1≤(log (T:ℝ))^2 := by nlinarith [sq_nonneg (log (T:ℝ)-1)]
  let E := (z:ℝ)^2*(1+log (z:ℝ))^4
  change (E+2*(y:ℝ))*(log (T:ℝ))^2 ≤ 18*(T:ℝ) at herr
  have hlogz : 1 ≤ 1+log (z:ℝ) := by linarith [log_nonneg (show (1:ℝ)≤z by exact_mod_cast hz)]
  have hef : (z:ℝ)^2 ≤ E := by
    simpa [E] using mul_le_mul_of_nonneg_left (one_le_pow₀ hlogz (n:=4)) (sq_nonneg (z:ℝ))
  have herr0 : E+2*(y:ℝ) ≤ 18*(T:ℝ) := by
    calc _ ≤ (E+2*(y:ℝ))*(log (T:ℝ))^2 := by
          simpa using mul_le_mul_of_nonneg_left hl2 (show 0≤E+2*(y:ℝ) by dsimp [E]; positivity)
         _ ≤ _ := herr
  have hyr : y<r := by
    by_contra! h
    have hyR : (r:ℝ)≤y := by exact_mod_cast h
    have hrR : (8:ℝ)≤r := by exact_mod_cast hr8
    have ht2 : (T:ℝ)≤2*(r:ℝ)^2 := by exact_mod_cast hTr
    have hpow : (r:ℝ)^4 ≤ (y:ℝ)^16 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hyR 4).trans (pow_le_pow_right₀
        (show (1:ℝ)≤y by exact_mod_cast (show 1≤y by omega)) (by decide))
    have hz2 : (z:ℝ)^2=(y:ℝ)^16 := by dsimp [z]; push_cast; ring
    rw [hz2] at hef
    have hr2 : (36:ℝ)<(r:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hrR (Nat.cast_nonneg r)]
    nlinarith only [hpow,hef,herr0,ht2,(Nat.cast_nonneg y : (0:ℝ) ≤ y),
      mul_lt_mul_of_pos_right hr2 (sq_pos_of_pos (show (0:ℝ)<r by linarith))]
  have hcop := hr.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hyr) (hr.dvd_primorial_iff.mp hd))
  have ht := finite_affine_bound n r T y z he hy hcop hz
  change ((safe n r T y).card:ℝ) ≤ (T:ℝ)/D + E at ht
  have he' := even_iff_two_dvd.mp he
  have hD : 0<D := GoldbachSelberg.denominator_pos n _ he' (squarefree_primorial _) hz
  have hsing := singular_one_le n
  have hden : (log (T:ℝ))^2 ≤ 4096*singular n*D := by
    have hs := pow_le_pow_left₀ (show 0 ≤ log (T:ℝ) by linarith) hlog 2
    have h1 := euler_mass n y he' hn
    have h2 := retained n y he' hy
    change _ ≤ 2*singular n*mass n y at h1
    change mass n y ≤ 2*D at h2
    nlinarith only [hs,h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ singular n by linarith)]
  have main : ((T:ℝ)/D)*(log (T:ℝ))^2 ≤ 4096*(T:ℝ)*singular n := by
    calc _ ≤ ((T:ℝ)/D)*(4096*singular n*D) := mul_le_mul_of_nonneg_left hden (by positivity)
         _ = _ := by field_simp
  have hrestore : ((primeForms n r T).card:ℝ) ≤ (safe n r T y).card+2*(y:ℝ) :=
    by exact_mod_cast restore_small n r T y hr.pos
  have htot : ((primeForms n r T).card:ℝ) ≤ (T:ℝ)/D + (E+2*(y:ℝ)) := by linarith only [hrestore,ht]
  have h := mul_le_mul_of_nonneg_right htot (sq_nonneg (log (T:ℝ)))
  nlinarith only [h,main,herr,mul_le_mul_of_nonneg_left hsing hTpos.le]


end ChenPowerEdgeAffine

open Finset Filter Topology Real ErdosStraus.PrimeEstimates.Mertens

namespace ChenPowerEdgeEstimate

noncomputable section

def strip (n : ℕ) (θ : ℝ) := primesUpTo n.sqrt \ primesUpTo ⌊(n:ℝ)^(1/2-θ:ℝ)⌋₊

-- For each fixed exponent width, the reciprocal mass has a uniform bound.
-- The scale is taken to infinity only after the exponent has been chosen.
theorem strip_budget (θ : ℝ) (hθ : 0<θ) (hsmall : θ≤1/6) :
    ∀ᶠ n : ℕ in atTop, (∑ r ∈ strip n θ, 1/(r:ℝ)) ≤ 4*θ := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  let b := 1/2-θ
  have hb : (1/3:ℝ) ≤ b := by dsimp [b]; linarith
  have hbpos : 0<b := by linarith
  have hbhi : b≤1/2 := by dsimp [b]; linarith
  have hpow := (tendsto_rpow_atTop hbpos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hpow.eventually_ge_atTop 2,hlog.eventually_ge_atTop (6*C/θ),
    eventually_ge_atTop (2:ℕ)] with n h2 hlarge hn
  let X := (n:ℝ)^(1/2:ℝ)
  let Y := (n:ℝ)^b
  change (2:ℝ) ≤ Y at h2
  change 6*C/θ ≤ log (n:ℝ) at hlarge
  have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hL := log_pos hnR
  have hYX : Y≤X := rpow_le_rpow_of_exponent_le hnR.le hbhi
  have hfloor : ⌊X⌋₊ = n.sqrt := by dsimp [X]; rw [←sqrt_eq_rpow]; simp
  have hsub : primesUpTo ⌊Y⌋₊ ⊆ primesUpTo ⌊X⌋₊ := by
    intro p hp
    obtain ⟨hh,hy⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨hh,hy.trans (Nat.floor_mono hYX)⟩
  have sumId : (∑ r ∈ strip n θ, 1/(r:ℝ)) =
      primeReciprocalSum ⌊X⌋₊ - primeReciprocalSum ⌊Y⌋₊ := by
    unfold strip
    rw [←hfloor]
    apply eq_sub_of_add_eq
    exact sum_sdiff hsub
  have hx := (abs_le.mp (hM X (h2.trans hYX))).2
  have hy := (abs_le.mp (hM Y h2)).1
  have lx : log X = (1/2:ℝ)*log n := log_rpow hn0 _
  have ly : log Y = b*log n := log_rpow hn0 _
  have lyp : 0<log Y := by rw [ly]; positivity
  have lxp : 0<log X := by rw [lx]; positivity
  have hratio : log (log X) - log (log Y) = log ((1/2:ℝ)/b) := by
    rw [←log_div lxp.ne' lyp.ne',lx,ly]
    congr 1
    field_simp
  have hmain : log ((1/2:ℝ)/b) ≤ 3*θ := by
    have h := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<1/2) hbpos)
    apply h.trans
    rw [sub_le_iff_le_add,div_le_iff₀ hbpos]
    dsimp [b] at *
    nlinarith only [mul_le_mul_of_nonneg_right hb hθ.le]
  have hCL : 6*C ≤ log (n:ℝ)*θ := (div_le_iff₀ hθ).mp hlarge
  have her (t : ℝ) (ht : 1/3 ≤ t) (ht0 : 0<t*log (n:ℝ)) :
      C/(t*log (n:ℝ)) ≤ θ/2 := by
    apply (div_le_iff₀ ht0).mpr
    nlinarith only [hCL,mul_le_mul_of_nonneg_right ht (mul_nonneg hL.le hθ.le)]
  have hxerr : C / log X ≤ θ/2 := by rw [lx]; exact her _ (by norm_num) (by positivity)
  have hyerr : C / log Y ≤ θ/2 := by rw [ly]; exact her _ hb (by positivity)
  linarith only [sumId,hx,hy,hratio,hmain,hxerr,hyerr]

def powerBand (n : ℕ) (θ : ℝ) := (ChenPowerEdgeNormalization.J n).filter fun u =>
  u.minFac.Prime ∧ (u/u.minFac).Prime ∧ (n-u).Prime ∧
    (n:ℝ)^(1/2-θ:ℝ) < (u.minFac:ℝ)

private theorem cap_sum (n : ℕ) (θ : ℝ) :
    (powerBand n θ).card ≤ ∑ r ∈ strip n θ, (ChenPowerEdgeAffine.primeForms n r (n/r+1)).card := by
  classical
  let f (u : ℕ) : Σ _ : ℕ, ℕ := ⟨u.minFac,u/u.minFac⟩
  have maps : Set.MapsTo f (powerBand n θ : Set ℕ)
      (((strip n θ).sigma (fun r => ChenPowerEdgeAffine.primeForms n r (n/r+1))) : Set _) := by
    intro u hu
    obtain ⟨hI,hp,hq,ht,hlo⟩ := mem_filter.mp hu
    obtain ⟨_,hi⟩ := mem_Icc.mp hI
    have huN : u ≤ n := by omega
    have hm := Nat.mul_div_cancel' (Nat.minFac_dvd u)
    have hpq : u.minFac ≤ u/u.minFac := Nat.minFac_le_of_dvd hq.two_le ⟨u.minFac,by simpa [mul_comm] using hm.symm⟩
    have hroot : u.minFac ≤ n.sqrt := Nat.le_sqrt'.mpr
      ((show u.minFac^2 ≤ u by simpa [sq,hm] using Nat.mul_le_mul_left u.minFac hpq).trans huN)
    apply mem_sigma.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_primesUpTo.mpr ⟨hp,hroot⟩,?_⟩,?_⟩
    · intro hh
      have he := (mem_primesUpTo.mp hh).2
      exact (not_le_of_gt hlo) ((Nat.le_floor_iff (rpow_nonneg (Nat.cast_nonneg _) _)).mp he)
    · apply mem_filter.mpr
      exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right huN)),hq,by simpa [f,hm] using ht⟩
  have inj : (powerBand n θ : Set ℕ).InjOn f := by
    intro u _ v _ hh
    have eq := congrArg (fun z : Σ _ : ℕ, ℕ => z.1*z.2) hh
    change u.minFac*(u/u.minFac)=v.minFac*(v/v.minFac) at eq
    simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd _)] using eq
  simpa only [card_sigma] using card_le_card_of_injOn f maps inj

theorem quantitative_power_band (θ : ℝ) (hθ : 0<θ) (ht : θ ≤ 1/6) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ((powerBand n θ).card:ℝ)*(log (n:ℝ))^2 ≤
        526592*θ*(n:ℝ)*ChenPowerEdgeNormalization.singularWeight n := by
  obtain ⟨T₀,hT⟩ := ChenPowerEdgeAffine.uniform_affine_upper
  filter_upwards [eventually_ge_atTop (max 512 ((T₀+4)^2)),strip_budget θ hθ ht]
    with n hn hmass
  intro he
  let z := n.sqrt
  let S := ChenPowerEdgeNormalization.singularWeight n
  have hS : 0 ≤ S := by
    apply Finset.prod_nonneg
    intro p hp
    have h2 : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
    positivity
  have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hNlog := log_pos hnR
  have hz : T₀+4 ≤ z := Nat.le_sqrt'.mpr (by omega)
  have bound (r : ℕ) (hr : r∈strip n θ) :
      ((ChenPowerEdgeAffine.primeForms n r (n/r+1)).card:ℝ)*(log (n:ℝ))^2 ≤
      (131648*(n:ℝ)*S)*(1/(r:ℝ)) := by
    obtain ⟨hrp,hno⟩ := mem_sdiff.mp hr
    obtain ⟨hp,hrz⟩ := mem_primesUpTo.mp hrp
    have hlow : (n:ℝ)^(1/2-θ:ℝ) < (r:ℝ) := (Nat.floor_lt (rpow_nonneg (Nat.cast_nonneg n) _)).mp
      (by by_contra! hh; exact hno (mem_primesUpTo.mpr ⟨hp,hh⟩))
    have hc : (n:ℝ)^(1/3:ℝ) < (r:ℝ) :=
      (rpow_le_rpow_of_exponent_le hnR.le (by linarith : (1/3:ℝ) ≤ 1/2-θ)).trans_lt hlow
    have hcube : ((n:ℝ)^(1/3:ℝ))^(3:ℕ) = (n:ℝ) := by
      rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n)]; norm_num
    have h3 := pow_lt_pow_left₀ hc (rpow_nonneg (Nat.cast_nonneg n) _) (by decide : (3:ℕ)≠0)
    rw [hcube] at h3
    have hcN : n < r^3 := by exact_mod_cast h3
    have hr8 : 8 ≤ r := by
      by_contra! hh
      have h := Nat.pow_le_pow_left (show r≤7 by omega) 3
      omega
    let T := n/r+1
    have hpos : 0<r := hp.pos
    have hr0 : (0:ℝ)<r := by exact_mod_cast hpos
    have hT2 : T ≤ 2*r^2 := by
      have hdiv : n/r < r^2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by nlinarith only [hcN])
      dsimp [T]
      omega
    have hzr : z*r ≤ n := (Nat.mul_le_mul_left z hrz).trans (by simpa [sq] using Nat.sqrt_le' n)
    have hzT : z≤T := (Nat.le_div_iff_mul_le hpos).mpr hzr |>.trans (Nat.le_succ _)
    have hu := hT T n r (by omega) (by omega) he hp hr8 hT2
    let L : ℝ := (ChenPowerEdgeAffine.primeForms n r T).card
    change L*(log (T:ℝ))^2 ≤ 4114*(T:ℝ)*S at hu
    have hL : 0≤L := Nat.cast_nonneg _
    have hrt : T*r ≤ 2*n := by
      have hrn := hrz.trans (Nat.sqrt_le_self n)
      dsimp [T]; rw [Nat.add_mul,one_mul]
      have hh := Nat.div_mul_le_self n r
      omega
    have hminT : 1<T := by omega
    have htlog := log_pos (by exact_mod_cast hminT : (1:ℝ)<T)
    have hbound : n ≤ T^4 := by
      have h0 : z+1 ≤ T^2 := by
        have hk := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
        nlinarith
      exact (Nat.lt_succ_sqrt' n).le.trans ((Nat.pow_le_pow_left h0 2).trans_eq (by ring))
    have hlg := log_le_log (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n)
      (show (n:ℝ) ≤ (T:ℝ)^4 by exact_mod_cast hbound)
    rw [log_pow] at hlg
    norm_num only [Nat.cast_ofNat] at hlg
    have hs := pow_le_pow_left₀ hNlog.le hlg 2
    have h1 : L*(log (n:ℝ))^2 ≤ 16*4114*(T:ℝ)*S := by
      calc
        _ ≤ L*(4*log (T:ℝ))^2 := mul_le_mul_of_nonneg_left hs hL
        _ = 16*(L*(log (T:ℝ))^2) := by ring
        _ ≤ 16*(4114*(T:ℝ)*S) := mul_le_mul_of_nonneg_left hu (by norm_num)
        _ = _ := by ring
    have htr : (T:ℝ)*(r:ℝ)≤2*(n:ℝ) := by exact_mod_cast hrt
    change L*(log (n:ℝ))^2 ≤ _
    rw [mul_one_div]
    apply (le_div_iff₀ hr0).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h1 hr0.le,mul_le_mul_of_nonneg_right htr (show 0≤16*4114*S by positivity)]
  have hcount : ((powerBand n θ).card:ℝ) ≤
      ∑ r ∈ strip n θ, ((ChenPowerEdgeAffine.primeForms n r (n/r+1)).card:ℝ) := by exact_mod_cast cap_sum n θ
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (sq_nonneg (log (n:ℝ)))
    _ = ∑ r ∈ strip n θ, ((ChenPowerEdgeAffine.primeForms n r (n/r+1)).card:ℝ)*(log (n:ℝ))^2 := sum_mul ..
    _ ≤ ∑ r ∈ strip n θ, (131648*(n:ℝ)*S)*(1/(r:ℝ)) := sum_le_sum bound
    _ = (131648*(n:ℝ)*S)*(∑ r ∈ strip n θ, 1/(r:ℝ)) := (mul_sum ..).symm
    _ ≤ (131648*(n:ℝ)*S)*(4*θ) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

theorem negligible_power_edge (ε : ℝ) (he : 0<ε) :
    ∃ θ : ℝ, 0<θ ∧ θ≤1/6 ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ((powerBand n θ).card:ℝ) ≤ ε*ChenPowerEdgeNormalization.V n := by
  obtain ⟨c,hc,hscale⟩ := ChenPowerEdgeNormalization.singular_floor
  let θ := min (1/6:ℝ) (ε*c/526592)
  have ht : 0<θ := lt_min (by norm_num) (by positivity)
  have hcap : θ ≤ 1/6 := min_le_left _ _
  have hconst : 526592*θ ≤ ε*c := by have h := min_le_right (1/6:ℝ) (ε*c/526592); dsimp [θ]; linarith
  refine ⟨θ,ht,hcap,?_⟩
  filter_upwards [quantitative_power_band θ ht hcap,eventually_ge_atTop (36:ℕ)] with n hn h36
  intro heven
  have hlow := hscale n h36 heven
  have hn0 : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  have hS : 0 ≤ ChenPowerEdgeNormalization.singularWeight n := by
    apply Finset.prod_nonneg
    intro p hp
    have h2 : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
    positivity
  apply le_of_mul_le_mul_right (a := (log (n:ℝ))^2) _ (sq_pos_of_pos hn0)
  calc _ ≤ _ := hn heven
       _ ≤ (ε*c)*(n:ℝ)*ChenPowerEdgeNormalization.singularWeight n := mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg _)) hS
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlow he.le]


end
end ChenPowerEdgeEstimate

theorem Conjectures.Cuts.Task7066f27af7057fad46122e3a : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℝ := fun (x2 : ℕ) => (↑(x1 x2).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x3 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x3 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x3 : ℝ)); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ x5 ≤ (1 / 6 : ℝ) ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, Even x7 → (↑{x10 ∈ x1 x7 | Nat.Prime x10.minFac ∧ Nat.Prime (x10 / x10.minFac) ∧ Nat.Prime (x7 - x10) ∧ (↑x7 : ℝ) ^ ((1 / 2 : ℝ) - x5) < (↑x10.minFac : ℝ)}.card : ℝ) ≤ x3 * x2 x7) := by
  intro I V ε he
  obtain ⟨θ,hθ,ht,hbound⟩ := ChenPowerEdgeEstimate.negligible_power_edge ε he
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hbound
  exact ⟨θ,hθ,ht,T,fun n hn hnEven => hT n hn hnEven⟩
