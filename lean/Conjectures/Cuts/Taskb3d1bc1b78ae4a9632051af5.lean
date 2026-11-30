import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch

section HighLabelCutPart1
open Finset

namespace FareyPureCofactor

/-- The left products in the equation p q + r s = n with fixed p and r. -/
def productLane (n lo hi p r : ℕ) : Finset ℕ :=
  (Icc lo hi).filter fun m => p ∣ m ∧ r ∣ n - m

/-- The cofactor sum indexed by the prime divisors in the chosen finite range. -/
def cofactorSum (shortPrimes : Finset ℕ) (weight : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ shortPrimes, if p ∣ m then weight p (m / p) else 0

theorem cofactorConvolution (n lo hi : ℕ) (leftPrimes rightPrimes : Finset ℕ)
    (leftWeight rightWeight : ℕ → ℕ → ℝ) :
    (∑ m ∈ Icc lo hi,
        cofactorSum leftPrimes leftWeight m * cofactorSum rightPrimes rightWeight (n-m)) =
      ∑ p ∈ leftPrimes, ∑ r ∈ rightPrimes, ∑ m ∈ productLane n lo hi p r,
        leftWeight p (m/p) * rightWeight r ((n-m)/r) := by
  calc
    _ = ∑ m ∈ Icc lo hi, ∑ p ∈ leftPrimes, ∑ r ∈ rightPrimes,
        (if p ∣ m then leftWeight p (m/p) else 0) *
          (if r ∣ n-m then rightWeight r ((n-m)/r) else 0) := by
      refine sum_congr rfl fun m _ => ?_
      unfold cofactorSum
      rw [sum_mul]
      refine sum_congr rfl fun _ _ => ?_
      rw [mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [productLane, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hp : p ∣ m <;> by_cases hr : r ∣ n-m <;> simp [hp, hr]

theorem lane_iff_cofactors {n lo hi p r m : ℕ} (hhi : hi ≤ n) :
    m ∈ productLane n lo hi p r ↔
      ∃ q s : ℕ, lo ≤ p*q ∧ p*q ≤ hi ∧ p*q + r*s = n ∧ m = p*q := by
  constructor
  · intro hm
    obtain ⟨hmI, hpm, hrm⟩ := mem_filter.mp hm
    obtain ⟨hlo, hmh⟩ := mem_Icc.mp hmI
    have hl : p * (m / p) = m := by
      rw [mul_comm, Nat.div_mul_cancel hpm]
    have hh : r * ((n-m) / r) = n-m := by
      rw [mul_comm, Nat.div_mul_cancel hrm]
    exact ⟨m/p, (n-m)/r, by simpa only [hl], by simpa only [hl], by
      rw [hl, hh]
      omega, hl.symm⟩
  · rintro ⟨q, s, hlo, hqh, heq, rfl⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hqh⟩, dvd_mul_right _ _, ?_⟩
    exact ⟨s, by omega⟩

theorem lane_modEq {n lo hi p r u v : ℕ} (hhi : hi ≤ n)
    (hu : u ∈ productLane n lo hi p r) (hv : v ∈ productLane n lo hi p r) :
    u ≡ v [MOD Nat.lcm p r] := by
  obtain ⟨huI, hpu, hru⟩ := mem_filter.mp hu
  obtain ⟨hvI, hpv, hrv⟩ := mem_filter.mp hv
  have hun := (mem_Icc.mp huI).2.trans hhi
  have hvn := (mem_Icc.mp hvI).2.trans hhi
  apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
  refine ⟨hpu.modEq_zero_nat.trans hpv.zero_modEq_nat, ?_⟩
  apply Nat.ModEq.add_right_cancel (hru.modEq_zero_nat.trans hrv.zero_modEq_nat)
  rw [Nat.add_sub_of_le hun, Nat.add_sub_of_le hvn]

theorem card_lane_le {n lo hi p r : ℕ} (hhi : hi ≤ n) :
    (productLane n lo hi p r).card ≤ (hi-lo)/Nat.lcm p r + 1 := by
  let rank (m : ℕ) := (m-lo)/Nat.lcm p r
  have hrange : ∀ m ∈ productLane n lo hi p r, rank m ∈ range ((hi-lo)/Nat.lcm p r+1) := by
    intro m hm
    apply mem_range.mpr
    have h : rank m ≤ (hi-lo)/Nat.lcm p r :=
      Nat.div_le_div_right (Nat.sub_le_sub_right (mem_Icc.mp (mem_filter.mp hm).1).2 lo)
    exact Nat.lt_succ_of_le h
  rw [← card_range ((hi-lo)/Nat.lcm p r+1)]
  apply Finset.card_le_card_of_injOn rank hrange
  intro u hu v hv hdiv
  have hlu := (mem_Icc.mp (mem_filter.mp hu).1).1
  have hlv := (mem_Icc.mp (mem_filter.mp hv).1).1
  have hmod : u-lo ≡ v-lo [MOD Nat.lcm p r] := by
    apply Nat.ModEq.add_right_cancel' lo
    simpa only [Nat.sub_add_cancel hlu, Nat.sub_add_cancel hlv] using lane_modEq hhi hu hv
  have hrem : (u-lo) % Nat.lcm p r = (v-lo) % Nat.lcm p r := hmod
  change (u-lo)/Nat.lcm p r = (v-lo)/Nat.lcm p r at hdiv
  have heq : u-lo = v-lo := by
    calc
      u-lo = (u-lo) % Nat.lcm p r + Nat.lcm p r * ((u-lo)/Nat.lcm p r) :=
        (Nat.mod_add_div _ _).symm
      _ = (v-lo) % Nat.lcm p r + Nat.lcm p r * ((v-lo)/Nat.lcm p r) := by rw [hrem, hdiv]
      _ = v-lo := Nat.mod_add_div _ _
  omega

theorem card_diagonal_lane_le (n lo hi p : ℕ) (hhi : hi ≤ n) :
    (productLane n lo hi p p).card ≤ n/p + 1 := by
  apply (card_lane_le hhi).trans
  rw [Nat.lcm_self]
  exact Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le _ _).trans hhi))

theorem diagonal_lane_forces_dvd {n lo hi p m : ℕ} (hhi : hi ≤ n)
    (hm : m ∈ productLane n lo hi p p) : p ∣ n := by
  obtain ⟨hmI, hpm, hpv⟩ := mem_filter.mp hm
  have hmn := (mem_Icc.mp hmI).2.trans hhi
  simpa only [Nat.add_sub_of_le hmn] using dvd_add hpm hpv

/-- The difference of the large cofactors cuts out a single interval of left products. -/
theorem cofactorDifference {n m p q r s : ℕ} (hm : m = p*q) (hn : p*q + r*s = n) :
    ((p : ℤ) + r) * m - (p : ℤ) * n = (p : ℤ)*r*((q : ℤ)-s) := by
  subst m
  subst n
  push_cast
  ring

theorem cofactorModuli {p r d e : ℕ} (hd : 0 < d) (hpr : p.Coprime r)
    (hpe : p.Coprime e) (hrd : r.Coprime d) :
    Nat.gcd (p*d) (r*e) = Nat.gcd d e ∧ Nat.lcm (p*d) (r*e) = p*r*Nat.lcm d e := by
  have hg : Nat.gcd (p*d) (r*e) = Nat.gcd d e := by
    rw [Nat.Coprime.gcd_mul_left_cancel d ((Nat.coprime_mul_iff_right).2 ⟨hpr, hpe⟩),
      Nat.Coprime.gcd_mul_left_cancel_right e hrd]
  refine ⟨hg, Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left e hd) ?_⟩
  calc
    Nat.gcd d e * Nat.lcm (p*d) (r*e) = (p*d)*(r*e) := by rw [← hg, Nat.gcd_mul_lcm]
    _ = p*r*(Nat.gcd d e * Nat.lcm d e) := by rw [Nat.gcd_mul_lcm]; ring
    _ = Nat.gcd d e * (p*r*Nat.lcm d e) := by ring

theorem prime_cofactor_minFac {m p cap : ℕ} (hp : p.Prime) (hpc : p ≤ cap)
    (hd : p ∣ m) (hq : (m/p).Prime) (hbig : cap*cap < m) :
    m.minFac = p := by
  have hprod : (m/p)*p = m := Nat.div_mul_cancel hd
  have hqlarge : p < m/p := by
    by_contra! hqsmall
    have hle : m ≤ cap*cap := hprod ▸ Nat.mul_le_mul (hqsmall.trans hpc) hpc
    exact (not_le_of_gt hbig) hle
  have hm2 : 4 ≤ m := hprod ▸ Nat.mul_le_mul hq.two_le hp.two_le
  have hmin := Nat.minFac_prime (show m ≠ 1 by omega)
  have hdiv : m.minFac ∣ (m/p)*p := hprod.symm ▸ Nat.minFac_dvd m
  rcases hmin.dvd_mul.mp hdiv with h | h
  · have hminq := ((Nat.dvd_prime hq).mp h).resolve_left hmin.ne_one
    exact ((not_le_of_gt hqlarge) (hminq ▸ Nat.minFac_le_of_dvd hp.two_le hd)).elim
  · exact ((Nat.dvd_prime hp).mp h).resolve_left hmin.ne_one

def primesBetween (cutoff cap : ℕ) : Finset ℕ := (Ioc cutoff cap).filter Nat.Prime

abbrev truncatedSemiprime (cutoff cap m : ℕ) : Prop :=
  cutoff < m.minFac ∧ m.minFac ≤ cap ∧ m.minFac.Prime ∧ (m/m.minFac).Prime

theorem cofactorSum_prime_eq {cutoff cap m : ℕ} (hbig : cap*cap < m) :
    cofactorSum (primesBetween cutoff cap) (fun _ q => if q.Prime then 1 else 0) m =
      if truncatedSemiprime cutoff cap m then 1 else 0 := by
  have hclassification {p : ℕ} (hp : p ∈ primesBetween cutoff cap) (hdiv : p ∣ m)
      (hq : (m/p).Prime) : m.minFac = p :=
    prime_cofactor_minFac (mem_filter.mp hp).2 (mem_Ioc.mp (mem_filter.mp hp).1).2 hdiv hq hbig
  by_cases hm : truncatedSemiprime cutoff cap m
  · rw [ite_eq_left hm]
    obtain ⟨hlo, hhi, hprime, hq⟩ := hm
    have hmem : m.minFac ∈ primesBetween cutoff cap :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, hprime⟩
    unfold cofactorSum
    rw [sum_eq_single_of_mem m.minFac hmem]
    · simp [Nat.minFac_dvd, hq]
    · intro p hp hne
      by_cases hdiv : p ∣ m
      · by_cases hqp : (m/p).Prime
        · exact (hne (hclassification hp hdiv hqp).symm).elim
        · simp [hdiv, hqp]
      · simp [hdiv]
  · rw [ite_eq_right hm]
    unfold cofactorSum
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨bounds, hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp bounds
    by_cases hdiv : p ∣ m
    · by_cases hq : (m/p).Prime
      · have hmin := hclassification hp hdiv hq
        have hyes : truncatedSemiprime cutoff cap m := by
          unfold truncatedSemiprime
          rw [hmin]
          exact ⟨hlo, hhi, hprime, hq⟩
        exact (hm hyes).elim
      · simp [hdiv, hq]
    · simp [hdiv]

theorem truncatedPairCount {n lo hi cutoff cap : ℕ} (hcap : cap*cap < lo)
    (reflect : ∀ m ∈ Icc lo hi, n-m ∈ Icc lo hi) :
    (((Icc lo hi).filter fun m =>
        truncatedSemiprime cutoff cap m ∧ truncatedSemiprime cutoff cap (n-m)).card : ℝ) =
      ∑ p ∈ primesBetween cutoff cap, ∑ r ∈ primesBetween cutoff cap,
        ∑ m ∈ productLane n lo hi p r,
          (if (m/p).Prime then 1 else 0) * (if ((n-m)/r).Prime then 1 else 0) := by
  rw [← cofactorConvolution n lo hi (primesBetween cutoff cap) (primesBetween cutoff cap)
    (fun _ q => if q.Prime then 1 else 0) (fun _ s => if s.Prime then 1 else 0)]
  calc
    _ = ∑ _m ∈ (Icc lo hi).filter (fun m => truncatedSemiprime cutoff cap m ∧
        truncatedSemiprime cutoff cap (n-m)), (1 : ℝ) := by simp
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun m hm => ?_
      rw [cofactorSum_prime_eq (hcap.trans_le (mem_Icc.mp hm).1),
        cofactorSum_prime_eq (hcap.trans_le (mem_Icc.mp (reflect m hm)).1)]
      by_cases hleft : truncatedSemiprime cutoff cap m
      · by_cases hright : truncatedSemiprime cutoff cap (n-m)
        · rw [ite_eq_left (And.intro hleft hright), ite_eq_left hleft, ite_eq_left hright, one_mul]
        · rw [ite_eq_right (fun h => hright h.2), ite_eq_left hleft, ite_eq_right hright, mul_zero]
      · rw [ite_eq_right (fun h => hleft h.1), ite_eq_right hleft, zero_mul]

end FareyPureCofactor
end HighLabelCutPart1

section HighLabelCutPart2
open Finset Real
open FareyBrun
open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates

namespace FareyPureEndpoint

noncomputable section
open scoped Classical

/- The cofactor residue counts use the CRT lemmas in the initial sieve module. -/
namespace CofactorRemainder

open Conjectures.Goldbach.FareyFullSieveRemainder_aux

/-- Number of forbidden residues at a prime modulus. -/
def primeRootCount (n r : ℕ) : ℕ := if r ∣ n then 1 else 2

private theorem card_root_prime (r n : ℕ) (hr : r.Prime) :
    (Root r n).card = primeRootCount n r := by
  by_cases h : r ∣ n
  · let _ : Fact (Nat.Prime r) := ⟨hr⟩
    let _ : NeZero r := ⟨hr.ne_zero⟩
    have hn : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).2 h
    have hroot : Root r n = {0} := by
      ext x
      simp [mem_Root, hn, mul_eq_zero]
    simp [hroot, primeRootCount, h]
  · simpa [primeRootCount, h] using card_Root_prime r n hr h

private theorem card_root_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime) :
    (Root (∏ r ∈ s, r) n).card = ∏ r ∈ s, primeRootCount n r := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [prod_empty]
      have hroot : Root 1 n = (univ : Finset (ZMod 1)) := by
        ext x
        simp only [Finset.mem_univ, iff_true, mem_Root]
        rw [Subsingleton.elim x 0, zero_mul]
      simp [hroot]
  | @insert r s hr ih =>
      have hrp := hs r (mem_insert_self r s)
      have hsp : ∀ a ∈ s, Nat.Prime a := fun a ha => hs a (mem_insert_of_mem ha)
      have hpos : 0 < ∏ a ∈ s, a := Finset.prod_pos fun a ha => (hsp a ha).pos
      have hcop : r.Coprime (∏ a ∈ s, a) :=
        Nat.Coprime.prod_right fun a ha =>
          (Nat.coprime_primes hrp (hsp a ha)).2 (fun he => hr (he ▸ ha))
      let _ : NeZero r := ⟨hrp.ne_zero⟩
      let _ : NeZero (∏ a ∈ s, a) := ⟨hpos.ne'⟩
      let _ : NeZero (r * ∏ a ∈ s, a) := ⟨(Nat.mul_pos hrp.pos hpos).ne'⟩
      rw [prod_insert hr, prod_insert hr, card_Root_mul r _ n hcop, card_root_prime r n hrp,
        ih hsp]

theorem card_root_squarefree (d n : ℕ) (hd : Squarefree d) :
    (Root d n).card = ∏ r ∈ d.primeFactors, primeRootCount n r := by
  have h := card_root_product n d.primeFactors fun _ hr => Nat.prime_of_mem_primeFactors hr
  rwa [Nat.prod_primeFactors_of_squarefree hd] at h

/-- Residues of the variable (q) for which ((pq)(n-pq)) vanishes modulo (d). -/
def switchedRoots (d n p : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter fun x => (p : ZMod d) * x ∈ Root d n

theorem card_switchedRoots (d n p : ℕ) [NeZero d] (hp : p.Coprime d) :
    (switchedRoots d n p).card = (Root d n).card := by
  have hunit := ZMod.coe_mul_inv_eq_one p hp
  refine Finset.card_bij' (fun x _ => (p : ZMod d) * x)
    (fun y _ => (p : ZMod d)⁻¹ * y) ?_ ?_ ?_ ?_
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, by rwa [← mul_assoc, hunit, one_mul]⟩
  · intro x _
    rw [← mul_assoc, mul_comm (p : ZMod d)⁻¹ _, hunit, one_mul]
  · intro y _
    rw [← mul_assoc, hunit, one_mul]

/-- The error in counting divisibility of ((pq)(n-pq)) on a cofactor interval
    is at most the number of forbidden residues modulo (d). -/
theorem cofactor_remainder (n p d lo hi : ℕ) (hd : 0 < d)
    (hp : p.Coprime d) (hlh : lo ≤ hi) (hhi : p * hi ≤ n) :
    |(((Icc lo hi).filter fun q => d ∣ (p * q) * (n - p * q)).card : ℝ) -
      ((Root d n).card : ℝ) * ((hi - lo + 1 : ℕ) : ℝ) / (d : ℝ)| ≤
      ((Root d n).card : ℝ) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let roots := switchedRoots d n p
  let interval := Icc lo hi
  let counted := interval.filter fun q => d ∣ (p * q) * (n - p * q)
  let fiber (x : ZMod d) := (interval.filter fun q => q ≡ x.val [MOD d]).card
  have hmem {q : ℕ} (hq : q ∈ interval) : (q : ZMod d) ∈ roots ↔
      d ∣ (p * q) * (n - p * q) := by
    have hprod := (Nat.mul_le_mul_left p (mem_Icc.mp hq).2).trans hhi
    simpa [roots, switchedRoots, Nat.cast_mul] using (mem_Root_iff d n (p * q) hprod)
  have hfiber {x : ZMod d} (hx : x ∈ roots) :
      (counted.filter fun q : ℕ => (q : ZMod d) = x).card = fiber x := by
    congr 1
    ext q
    have hcast : (q : ZMod d) = x ↔ q ≡ x.val [MOD d] := by
      simpa only [ZMod.natCast_zmod_val] using ZMod.natCast_eq_natCast_iff q x.val d
    simp only [counted, mem_filter, hcast]
    constructor
    · rintro ⟨⟨hq, _⟩, hqmod⟩
      exact ⟨hq, hqmod⟩
    · rintro ⟨hq, hqmod⟩
      exact ⟨⟨hq, (hmem hq).mp ((hcast.mpr hqmod).symm ▸ hx)⟩, hqmod⟩
  have hsplit : counted.card = ∑ x ∈ roots, fiber x := by
    rw [Finset.card_eq_sum_card_fiberwise (s := counted) (t := roots)
      (f := fun q : ℕ => (q : ZMod d))
      (fun q hq => (hmem (mem_filter.mp hq).1).2 (mem_filter.mp hq).2)]
    exact Finset.sum_congr rfl fun _ hx => hfiber hx
  have hmain : (∑ _x ∈ roots, ((hi - lo + 1 : ℕ) : ℝ) / (d : ℝ)) =
      (roots.card : ℝ) * (((hi - lo + 1 : ℕ) : ℝ) / (d : ℝ)) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  change |(counted.card : ℝ) - _| ≤ _
  rw [← card_switchedRoots d n p hp, ← show roots.card = (switchedRoots d n p).card from rfl,
    hsplit, Nat.cast_sum, mul_div_assoc, ← hmain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ roots, |(fiber x : ℝ) - ((hi - lo + 1 : ℕ) : ℝ) / (d : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ roots, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
      card_modEq_Icc d x.val lo hi hd hlh
    _ = roots.card := by simp

/-- Squarefree sieve moduli yield a factor of one at (r mid n) and two at all
    other primes dividing the modulus. -/
theorem cofactor_remainder_squarefree (n p d lo hi : ℕ) (hd : Squarefree d)
    (hp : p.Coprime d) (hlh : lo ≤ hi) (hhi : p * hi ≤ n) :
    |(((Icc lo hi).filter fun q => d ∣ (p * q) * (n - p * q)).card : ℝ) -
      ((∏ r ∈ d.primeFactors, primeRootCount n r : ℕ) : ℝ) *
        ((hi - lo + 1 : ℕ) : ℝ) / (d : ℝ)| ≤
      ((∏ r ∈ d.primeFactors, primeRootCount n r : ℕ) : ℝ) := by
  have h := cofactor_remainder n p d lo hi (Nat.pos_of_ne_zero hd.ne_zero) hp hlh hhi
  rwa [card_root_squarefree d n hd] at h

end CofactorRemainder

open CofactorRemainder

def localDensity (n l : ℕ) : ℝ := (primeRootCount n l : ℝ) / l

def oddLocalProduct (n z : ℕ) : ℝ :=
  ∏ l ∈ good 2 z, (1 - localDensity n l)

def siftCofactors (n p lo hi z : ℕ) : Finset ℕ :=
  (Icc lo hi).filter fun q => ∀ l ∈ good 2 z, ¬ l ∣ (p*q)*(n-p*q)

private lemma rootCount_le (n l : ℕ) : primeRootCount n l ≤ 2 := by
  unfold primeRootCount
  split_ifs <;> omega

private lemma localDensity_le (n l : ℕ) : localDensity n l ≤ 2/(l:ℝ) := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast rootCount_le n l) (by positivity)

private lemma localDensity_nonneg (n l : ℕ) : 0 ≤ localDensity n l := by
  unfold localDensity
  positivity

private theorem cofactor_intersection (n p lo hi : ℕ) (s : Finset ℕ)
    (hs : ∀ l ∈ s, l.Prime) (hc : ∀ l ∈ s, p.Coprime l)
    (hlh : lo ≤ hi) (hhi : p*hi ≤ n) :
    |intersectionCount (Icc lo hi) (fun l q => l ∣ (p*q)*(n-p*q)) s -
        ((hi-lo+1 : ℕ) : ℝ) * ∏ l ∈ s, localDensity n l| ≤
      ((∏ l ∈ s, l : ℕ) : ℝ) := by
  let d := ∏ l ∈ s, l
  have hdSet : d.primeFactors = s := Nat.primeFactors_prod hs
  have hdSq : Squarefree d := by
    simpa only [hdSet] using Nat.squarefree_prod_primeFactors d
  have hdCop : p.Coprime d := Nat.Coprime.prod_right hc
  have hcrt := cofactor_remainder_squarefree n p d lo hi hdSq hdCop hlh hhi
  rw [hdSet] at hcrt
  have hpred (q : ℕ) : (∀ l ∈ s, l ∣ (p*q)*(n-p*q)) ↔ d ∣ (p*q)*(n-p*q) :=
    ⟨Finset.prod_primes_dvd ((p*q)*(n-p*q)) (fun l hl => (hs l hl).prime),
      fun hd l hl => (Finset.dvd_prod_of_mem (fun t : ℕ => t) hl).trans hd⟩
  have hw : (∏ l ∈ s, localDensity n l) = ((∏ l ∈ s, primeRootCount n l : ℕ) : ℝ)/d := by
    simp only [localDensity, prod_div_distrib, Nat.cast_prod, d]
  unfold intersectionCount
  simp_rw [hpred]
  rw [hw, mul_div_assoc', mul_comm ((hi-lo+1 : ℕ) : ℝ)]
  refine hcrt.trans ?_
  exact_mod_cast Finset.prod_le_prod (fun l hl => (rootCount_le n l).trans (hs l hl).two_le)

set_option maxHeartbeats 1200000 in
theorem cofactor_sieve_upper (n p lo hi z K : ℕ) (hp : p.Prime)
    (hz : 2 ≤ z) (hzp : z < p) (hlh : lo ≤ hi) (hhi : p*hi ≤ n) :
    ((siftCofactors n p lo hi z).card : ℝ) ≤
      ((hi-lo+1 : ℕ) : ℝ) * (oddLocalProduct n z * Real.exp (tiltError K)) +
      ((z^(8*(K+2)) : ℕ) : ℝ)^2 := by
  let P := fun j : Fin (blockCount z) => blocks 2 z j.val
  let r := fun j : Fin (blockCount z) => rank K j.val
  let W := z^(8*(K+2))
  let w := localDensity n
  let hit := fun l q : ℕ => l ∣ (p*q)*(n-p*q)
  let bit (q l : ℕ) : ℝ := @ite ℝ (hit l q) (Classical.propDecidable (hit l q)) 1 0
  have hdisj : Pairwise (fun j k => Disjoint (P j) (P k)) := block_disjoint 2 z hz
  have hcover : univ.biUnion P = good 2 z := block_cover 2 z hz
  have hP (j : Fin (blockCount z)) : P j ⊆ good 2 z := fun _ hl => (mem_filter.mp hl).1
  have hs (j : Fin (blockCount z)) (l : ℕ) (hl : l ∈ P j) : l.Prime :=
    blocks_prime 2 z j.val l hl
  have hlt (j : Fin (blockCount z)) (l : ℕ) (hl : l ∈ P j) : z ≥ l :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hP j hl)).1).1).2
  have hw (j : Fin (blockCount z)) (l : ℕ) (hl : l ∈ P j) : 0 ≤ w l ∧ w l < 1 := by
    have h3 := good_odd (n := 2) (by decide : Even (2 : ℕ)) (hP j hl)
    have hlR : (2 : ℝ) < l := by exact_mod_cast (show 2 < l by omega)
    exact ⟨localDensity_nonneg n l, (localDensity_le n l).trans_lt
      ((div_lt_one (by positivity)).mpr hlR)⟩
  have htail := rank_tail K P w
    (fun j => (Finset.sum_le_sum (fun l _ => localDensity_le n l)).trans (block_mass 2 z j.val hz))
    (fun j l hl => (hw j l hl).1)
    (fun j => (block_euler 2 z j.val (by decide : Even (2 : ℕ)) hz).trans
      (Finset.prod_le_prod₀ (fun l hl => by
        have h3 := good_odd (n := 2) (by decide : Even (2 : ℕ)) (hP j hl)
        have h2 : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h2))
        (fun l _ => sub_le_sub_left (localDensity_le n l) 1)))
  have hbound (f : Fin (blockCount z) → Finset ℕ) (hf : f ∈ choices P (fun j => 2*r j)) :
      selectedProduct f ≤ W := by
    have h := rank_support K P hdisj (by exact_mod_cast (show 1 ≤ z by omega))
      (fun j l hl => (mem_filter.mp hl).2.2) (fun j => 2*r j) (fun j => Nat.le_succ _) hf
    exact_mod_cast h
  have hround (f : Fin (blockCount z) → Finset ℕ) (hf : f ∈ choices P (fun j => 2*r j)) :
      |intersectionCount (Icc lo hi) hit (selected f) -
         ((hi-lo+1 : ℕ) : ℝ) * ∏ j, ∏ l ∈ f j, w l| ≤ (W:ℝ) := by
    have hpr := selected_primes hs hf
    have hcop (l : ℕ) (hl : l ∈ selected f) : p.Coprime l := by
      obtain ⟨j, _, hlj⟩ := mem_biUnion.mp hl
      exact (Nat.coprime_primes hp (hpr l hl)).mpr
        (ne_of_gt ((hlt j l ((mem_choices.mp hf j).1 hlj)).trans_lt hzp))
    have hprod : (∏ l ∈ selected f, w l) = ∏ j, ∏ l ∈ f j, w l := by
      apply prod_biUnion
      intro j _ k _ hjk
      exact (hdisj hjk).mono (mem_choices.mp hf j).1 (mem_choices.mp hf k).1
    rw [←hprod]
    exact (cofactor_intersection n p lo hi (selected f) hpr hcop hlh hhi).trans
      (by exact_mod_cast hbound f hf)
  have hmodel : |(∑ q ∈ Icc lo hi, FareyBrun.box P (bit q) (fun j => 2*r j)) -
      ((hi-lo+1 : ℕ) : ℝ) * FareyBrun.box P w (fun j => 2*r j)| ≤
      (choices P (fun j => 2*r j)).card * (W:ℝ) :=
    box_mean (Icc lo hi) P hit (fun j => 2*r j) w ((hi-lo+1 : ℕ) : ℝ) (W:ℝ) hround
  have hchoices : ((choices P (fun j => 2*r j)).card:ℝ) ≤ W := by
    exact_mod_cast choices_card_le_of_product_le P hs hdisj (fun j => 2*r j) W hbound
  have hfilter : siftCofactors n p lo hi z =
      (Icc lo hi).filter (fun q => ∀ j l, l ∈ P j → ¬ hit l q) := by
    ext q
    simp only [siftCofactors, mem_filter, ← hcover, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hi, h⟩
      exact ⟨hi, fun j l hl => h l ⟨j, hl⟩⟩
    · rintro ⟨hi, h⟩
      exact ⟨hi, fun l ⟨j, hl⟩ => h j l hl⟩
  have hcount : ((siftCofactors n p lo hi z).card:ℝ) ≤
      ∑ q ∈ Icc lo hi, FareyBrun.box P (bit q) (fun j => 2*r j) := by
    rw [hfilter, card_filter]
    push_cast
    refine sum_le_sum fun q _ => ?_
    have h := sift_indicator_le_weight P (fun l => hit l q) r
    by_cases hh : ∀ j l, l ∈ P j → ¬ hit l q
    · simpa only [ite_eq_left hh, FareyBrun.box, bit] using h
    · simpa only [ite_eq_right hh, FareyBrun.box, bit] using h
  have hprod := product_truncation_upper P w hw r
  have hprod_nn : 0 ≤ ∏ j, ∏ l ∈ P j, (1-w l) :=
    prod_nonneg (fun j _ => prod_nonneg fun l hl => sub_nonneg.mpr (hw j l hl).2.le)
  have hupper : box P w (fun j => 2*r j) ≤
      oddLocalProduct n z * Real.exp (tiltError K) := by
    have hfactor : (∏ j, ∏ l ∈ P j, (1-w l)) = oddLocalProduct n z := by
      unfold oddLocalProduct
      rw [← hcover, prod_biUnion]
      exact hdisj.set_pairwise _
    rw [← hfactor]
    exact hprod.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail) hprod_nn)
  have hmain := mul_le_mul_of_nonneg_left hupper (show 0 ≤ ((hi-lo+1 : ℕ):ℝ) by positivity)
  have herr := (abs_le.mp hmodel).2.trans (mul_le_mul_of_nonneg_right hchoices (by positivity))
  change _ ≤ _ + (W:ℝ)^2
  refine hcount.trans ((sub_le_iff_le_add.mp herr).trans ?_)
  simpa only [add_comm, pow_two] using add_le_add_right hmain ((W:ℝ)*W)

abbrev semiprimeAbove (cutoff m : ℕ) : Prop :=
  cutoff < m.minFac ∧ m.minFac.Prime ∧ (m / m.minFac).Prime

def bothSemiprimes (n cutoff : ℕ) : Finset ℕ :=
  (window n).filter fun m => semiprimeAbove cutoff m ∧ semiprimeAbove cutoff (n-m)

def endpointPairs (n cutoff cap : ℕ) : Finset ℕ :=
  (bothSemiprimes n cutoff).filter fun m => cap < m.minFac ∨ cap < (n-m).minFac

def endpointPrimes (n cutoff cap : ℕ) : Finset ℕ :=
  (Ioc (max cutoff cap) n.sqrt).filter Nat.Prime

private lemma mem_window_reflect {n m : ℕ} (hm : m ∈ window n) : n-m ∈ window n := by
  obtain ⟨hl, hh⟩ := mem_Icc.mp hm
  have hl' := (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 3)).mp hl
  have hh' := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp hh
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · exact (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 3)).mpr (by omega)
  · exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by omega)

private lemma mem_window_le {n m : ℕ} (hm : m ∈ window n) : m ≤ n := by
  have h : m ≤ 2*n/3 := (mem_Icc.mp hm).2
  omega

theorem endpoint_card_le_lanes (n cutoff cap z : ℕ) (hz : z ≤ cutoff) :
    (endpointPairs n cutoff cap).card ≤ 2 *
      ∑ p ∈ endpointPrimes n cutoff cap, (siftCofactors n p 0 (n/p) z).card := by
  let left := (bothSemiprimes n cutoff).filter fun m => cap < m.minFac
  let right := (bothSemiprimes n cutoff).filter fun m => cap < (n-m).minFac
  have hcover : endpointPairs n cutoff cap = left ∪ right := by
    ext m
    simp [endpointPairs, left, right]
    tauto
  have hright : right.card ≤ left.card := by
    refine Finset.card_le_card_of_injOn (fun m => n-m) (fun m hm => ?_) ?_
    · obtain ⟨hboth, hcap⟩ := mem_filter.mp hm
      obtain ⟨hmI, hmA, hmB⟩ := mem_filter.mp hboth
      have hreflect := Nat.sub_sub_self (mem_window_le hmI)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_window_reflect hmI, hmB, by rwa [hreflect]⟩, hcap⟩
    · intro u hu v hv heq
      have hu' := mem_window_le (mem_filter.mp (mem_filter.mp hu).1).1
      have hv' := mem_window_le (mem_filter.mp (mem_filter.mp hv).1).1
      change n-u = n-v at heq
      omega
  let candidates := (endpointPrimes n cutoff cap).sigma fun p => siftCofactors n p 0 (n/p) z
  have hleft : left.card ≤ candidates.card := by
    refine (card_le_card (s := left) (t := candidates.image fun x => x.1*x.2) ?_).trans card_image_le
    intro m hm
    obtain ⟨hboth, hcap⟩ := mem_filter.mp hm
    obtain ⟨hmI, hmA, hmB⟩ := mem_filter.mp hboth
    let p := m.minFac
    let q := m/p
    have hp : p.Prime := hmA.2.1
    have hq : q.Prime := hmA.2.2
    have hprod : p*q = m := by
      rw [mul_comm]
      exact Nat.div_mul_cancel (Nat.minFac_dvd m)
    have hqdvd : q ∣ m := ⟨p, by simpa [mul_comm] using hprod.symm⟩
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqdvd
    have hpsq : p ≤ n.sqrt := by
      apply Nat.le_sqrt.mpr
      calc
        p*p ≤ p*q := Nat.mul_le_mul_left _ hpq
        _ = m := hprod
        _ ≤ n := mem_window_le hmI
    have hpBand : p ∈ endpointPrimes n cutoff cap := by
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨max_lt_iff.mpr ⟨hmA.1, hcap⟩, hpsq⟩, hp⟩
    have hqSift : q ∈ siftCofactors n p 0 (n/p) z := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
      · apply (Nat.le_div_iff_mul_le hp.pos).mpr
        rw [mul_comm, hprod]
        exact mem_window_le hmI
      · intro l hl hdiv
        rw [hprod] at hdiv
        obtain ⟨hl', _⟩ := mem_filter.mp hl
        obtain ⟨hlI, hlp⟩ := mem_filter.mp hl'
        have hlz := (mem_Icc.mp hlI).2.trans hz
        rcases hlp.dvd_mul.mp hdiv with h | h
        · exact (not_le_of_gt (hlz.trans_lt hmA.1)) (Nat.minFac_le_of_dvd hlp.two_le h)
        · exact (not_le_of_gt (hlz.trans_lt hmB.1)) (Nat.minFac_le_of_dvd hlp.two_le h)
    exact mem_image.mpr ⟨⟨p,q⟩, mem_sigma.mpr ⟨hpBand, hqSift⟩, hprod⟩
  rw [hcover, two_mul]
  have hc : candidates.card = ∑ p ∈ endpointPrimes n cutoff cap,
      (siftCofactors n p 0 (n/p) z).card := card_sigma ..
  exact (card_union_le left right).trans (Nat.add_le_add (hleft.trans_eq hc) (hright.trans (hleft.trans_eq hc)))

set_option maxHeartbeats 1200000 in
theorem endpointPairs_upper (n cutoff cap z : ℕ) (hz : 2 ≤ z) (hzcut : z ≤ cutoff) :
    ((endpointPairs n cutoff cap).card : ℝ) ≤
      4*(n:ℝ)*oddLocalProduct n z * Real.exp (tiltError 0) *
        (∑ p ∈ endpointPrimes n cutoff cap, 1/(p:ℝ)) +
      2*(n.sqrt:ℝ)*((z^16 : ℕ) : ℝ)^2 := by
  let S := endpointPrimes n cutoff cap
  let V := oddLocalProduct n z * Real.exp (tiltError 0)
  let W : ℝ := ((z^16 : ℕ) : ℝ)^2
  have hV : 0 ≤ V := by
    unfold V oddLocalProduct
    apply mul_nonneg _ (Real.exp_pos _).le
    apply prod_nonneg
    intro l hl
    have hl2 := (mem_filter.mp (mem_filter.mp hl).1).2.two_le
    exact sub_nonneg.mpr ((localDensity_le n l).trans
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hl2)))
  have hc (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≤ n ∧ z < p := by
    obtain ⟨hi, hp⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
    exact ⟨hp, hhi.trans (Nat.sqrt_le_self _), hzcut.trans_lt ((le_max_left _ _).trans_lt hlo)⟩
  have hone (p : ℕ) (hp : p ∈ S) : (((n/p+1 : ℕ) : ℝ)) ≤ 2*((n:ℝ)/p) := by
    have ⟨hprime, hpn, _⟩ := hc p hp
    have hpc : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hnat : ((n/p:ℕ):ℝ) ≤ (n:ℝ)/p := by
      apply (le_div_iff₀ hpc).mpr
      exact_mod_cast Nat.div_mul_le_self n p
    have hratio : (1:ℝ) ≤ (n:ℝ)/p := by
      apply (le_div_iff₀ hpc).mpr
      simpa only [one_mul] using (show (p:ℝ) ≤ n by exact_mod_cast hpn)
    push_cast
    linarith
  have hsum : (∑ p ∈ S, ((siftCofactors n p 0 (n/p) z).card:ℝ)) ≤
      2*(n:ℝ)*V * (∑ p ∈ S, 1/(p:ℝ)) + (S.card:ℝ)*W := by
    calc
      _ ≤ ∑ p ∈ S, (2*((n:ℝ)/p)*V + W) := by
        refine sum_le_sum fun p hp => ?_
        have ⟨hprime, _, hzp⟩ := hc p hp
        have hu := cofactor_sieve_upper n p 0 (n/p) z 0 hprime hz hzp (Nat.zero_le _)
          (by rw [mul_comm]; exact Nat.div_mul_le_self n p)
        simp only [Nat.sub_zero] at hu
        change _ ≤ ((n/p+1 : ℕ):ℝ)*V + W at hu
        refine hu.trans ?_
        simpa only [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_right (hone p hp) hV) W
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
        congr 1
        apply sum_congr rfl
        intro p _
        ring
  have hcard : (S.card : ℝ) ≤ n.sqrt := by
    exact_mod_cast (show S.card ≤ n.sqrt from by
      have hs : S ⊆ Icc 1 n.sqrt := by
        intro p hp
        obtain ⟨hi, hprime⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨hprime.pos, (mem_Ioc.mp hi).2⟩
      have := card_le_card hs
      simpa using this)
  have hw : 0 ≤ W := by positivity
  have ht := mul_le_mul_of_nonneg_right hcard hw
  have he : ((endpointPairs n cutoff cap).card:ℝ) ≤
      2 * ∑ p ∈ S, ((siftCofactors n p 0 (n/p) z).card:ℝ) := by
    exact_mod_cast endpoint_card_le_lanes n cutoff cap z hzcut
  have hfinal := he.trans (mul_le_mul_of_nonneg_left (hsum.trans (add_le_add_right ht _))
    (by norm_num : (0:ℝ) ≤ 2))
  calc
    _ ≤ 2 * (2*(n:ℝ)*V * (∑ p ∈ S, 1/(p:ℝ)) + (n.sqrt:ℝ)*W) := hfinal
    _ = _ := by unfold S V W; ring

private theorem terminal_volume_as_product {n : ℕ} (hn : 0 < n) :
    mainTerm n n.sqrt = ((window n).card:ℝ) *
      ∏ l ∈ n.primeFactors ∪ good n n.sqrt, (1 - localDensity n l) := by
  have hdisj : Disjoint n.primeFactors (good n n.sqrt) := Finset.disjoint_left.mpr
    fun l hl hgood => (mem_filter.mp hgood).2 (Nat.dvd_of_mem_primeFactors hl)
  rw [prod_union hdisj]
  have hT : (∏ l ∈ n.primeFactors, (1-localDensity n l)) =
      ∏ l ∈ n.primeFactors, (1-(l:ℝ)⁻¹) := by
    refine prod_congr rfl fun l hl => ?_
    simp [localDensity, primeRootCount, Nat.dvd_of_mem_primeFactors hl, one_div]
  have hU : (∏ l ∈ good n n.sqrt, (1-localDensity n l)) =
      ∏ l ∈ good n n.sqrt, (1-2/(l:ℝ)) := by
    refine prod_congr rfl fun l hl => ?_
    simp [localDensity, primeRootCount, (mem_filter.mp hl).2]
  have htot : (n.totient:ℝ) =
      (n:ℝ) * ∏ l ∈ n.primeFactors, (1-(l:ℝ)⁻¹) := by
    have h := congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using h
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [hT, hU, mainTerm, scale, htot]
  field_simp [hn']

theorem cofactorDensity_le_terminal (n U : ℕ) (hn : 64 ≤ n) (he : Even n)
    (hU : 2 ≤ U) (hz : 2 ≤ cut n U) :
    (n:ℝ) * oddLocalProduct n (cut n U) ≤
      8 * Real.exp (12*(U:ℝ)) * mainTerm n n.sqrt := by
  let T := n.primeFactors ∪ good n n.sqrt
  let small := insert 2 (good 2 (cut n U))
  let f := fun l : ℕ => 1 - localDensity n l
  have htwo : 2 ∣ n := even_iff_two_dvd.mp he
  have hsmall (l : ℕ) (hl : l.Prime) (hb : l ≤ cut n U) : l ∈ small := by
    by_cases h : l = 2
    · subst l
      exact mem_insert_self _ _
    · have hnd : ¬ l ∣ 2 := by
        intro hd
        exact h (le_antisymm (Nat.le_of_dvd (by decide) hd) hl.two_le)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hl.two_le, hb⟩, hl⟩, hnd⟩)
  have hsub : small ⊆ T := by
    intro l hl
    rcases mem_insert.mp hl with hl | hl
    · rcases hl with rfl
      exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, by omega⟩)
    · obtain ⟨hl', _⟩ := mem_filter.mp hl
      obtain ⟨hlI, hlp⟩ := mem_filter.mp hl'
      by_cases hld : l ∣ n
      · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hlp, hld, by omega⟩)
      · have hly := (mem_Icc.mp hlI).2.trans (cut_le_sqrt n U (by omega) hU)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hlp.two_le, hly⟩, hlp⟩, hld⟩)
  have htprime (l : ℕ) (hl : l ∈ T) : l.Prime ∧ l ≤ n := by
    rcases mem_union.mp hl with hl | hl
    · exact ⟨Nat.prime_of_mem_primeFactors hl, Nat.le_of_dvd (by omega)
        (Nat.dvd_of_mem_primeFactors hl)⟩
    · obtain ⟨hl', _⟩ := mem_filter.mp hl
      obtain ⟨hlI, hlp⟩ := mem_filter.mp hl'
      exact ⟨hlp, (mem_Icc.mp hlI).2.trans (Nat.sqrt_le_self n)⟩
  have hbig (l : ℕ) (hl : l ∈ T \ small) : cut n U < l :=
    lt_of_not_ge fun hb => (mem_sdiff.mp hl).2 (hsmall l (htprime l (mem_sdiff.mp hl).1).1 hb)
  have hnR : (0:ℝ) < n := by positivity
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hUR : (0:ℝ) < U := by positivity
  have htail := log_tail_budget (by omega : 0<n) (T \ small) (Real.log n/U) (fun l hl => by
    obtain ⟨hlprime, hln⟩ := htprime l (mem_sdiff.mp hl).1
    refine ⟨hlprime, hln, ?_⟩
    have hpow : (n:ℝ)^(1/(U:ℝ)) < (l:ℝ) := (Nat.floor_lt (by positivity)).mp (hbig l hl)
    have hlogl := Real.log_le_log (Real.rpow_pos_of_pos hnR _) hpow.le
    rw [Real.log_rpow hnR] at hlogl
    simpa [div_eq_mul_inv, mul_comm] using hlogl)
  have hmass : (∑ l ∈ T \ small, 2/(l:ℝ)) ≤ 4*(U:ℝ) := by
    apply (mul_le_mul_iff_left₀ (div_pos hlog hUR)).mp
    calc
      _ ≤ 4 * Real.log n := by simpa only [mul_comm (Real.log n/(U:ℝ))] using htail
      _ = (4*(U:ℝ)) * (Real.log n/(U:ℝ)) := by field_simp [hUR.ne']
  have h3 (l : ℕ) (hl : l ∈ T \ small) : 3 ≤ l := hz.trans_lt (hbig l hl)
  have htailProd : Real.exp (-12*(U:ℝ)) ≤ ∏ l ∈ T \ small, f l := by
    calc
      _ ≤ Real.exp (-3*(∑ l ∈ T \ small, 2/(l:ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ ∏ l ∈ T \ small, (1-2/(l:ℝ)) := euler_density_lower _ h3
      _ ≤ _ := by
        apply prod_le_prod₀
        · intro l hl
          have h2 : (2:ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by have := h3 l hl; omega)
          exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h2)
        · exact fun l _ => sub_le_sub_left (localDensity_le n l) 1
  have hodd : 0 ≤ oddLocalProduct n (cut n U) := by
    apply prod_nonneg
    intro l hl
    have hlp := (mem_filter.mp (mem_filter.mp hl).1).2
    have hl2 : (2:ℝ) ≤ l := by exact_mod_cast hlp.two_le
    exact sub_nonneg.mpr ((localDensity_le n l).trans ((div_le_one (by positivity)).mpr hl2))
  have hbase : (∏ l ∈ small, f l) = (1/2:ℝ) * oddLocalProduct n (cut n U) := by
    have h2 : 2 ∉ good 2 (cut n U) := fun h => (mem_filter.mp h).2 (dvd_refl _)
    norm_num [small, prod_insert h2, f, localDensity, primeRootCount, htwo, oddLocalProduct]
  have hlocal : Real.exp (-12*(U:ℝ)) * ((1/2:ℝ)*oddLocalProduct n (cut n U)) ≤ ∏ l ∈ T, f l := by
    rw [← prod_sdiff hsub, hbase]
    exact mul_le_mul_of_nonneg_right htailProd (by positivity)
  have hcard : (n:ℝ) ≤ 4*((window n).card:ℝ) := by
    exact_mod_cast (show n ≤ 4*(window n).card from by
      simp only [window, Nat.card_Icc]
      omega)
  have hVol : (n:ℝ) * (Real.exp (-12*(U:ℝ))/8) * oddLocalProduct n (cut n U) ≤ mainTerm n n.sqrt := by
    calc
      _ = ((n:ℝ)/4) * (Real.exp (-12*(U:ℝ)) * ((1/2:ℝ)*oddLocalProduct n (cut n U))) := by ring
      _ ≤ ((window n).card:ℝ) * (∏ l ∈ T, f l) := by
        exact mul_le_mul (by linarith) hlocal (by positivity) (by positivity)
      _ = _ := (terminal_volume_as_product (by omega)).symm
  calc
    _ = ((n:ℝ) * (Real.exp (-12*(U:ℝ))/8) * oddLocalProduct n (cut n U)) *
          (8*Real.exp (12*(U:ℝ))) := by
      rw [show -12*(U:ℝ) = -(12*(U:ℝ)) by ring, Real.exp_neg]
      field_simp [Real.exp_ne_zero]
    _ ≤ mainTerm n n.sqrt * (8*Real.exp (12*(U:ℝ))) :=
      mul_le_mul_of_nonneg_right hVol (by positivity)
    _ = _ := by ring

theorem endpoint_volume_upper (n cutoff cap U : ℕ) (hn : 64 ≤ n) (he : Even n)
    (hU : 2 ≤ U) (hz : 2 ≤ cut n U) (hzcut : cut n U ≤ cutoff) :
    ((endpointPairs n cutoff cap).card : ℝ) ≤
      (32 * Real.exp (12*(U:ℝ)+tiltError 0)) * mainTerm n n.sqrt *
        (∑ p ∈ endpointPrimes n cutoff cap, 1/(p:ℝ)) +
      2*(n.sqrt:ℝ)*((cut n U ^ 16 : ℕ) : ℝ)^2 := by
  have hnorm := cofactorDensity_le_terminal n U hn he hU hz
  have hsum : 0 ≤ ∑ p ∈ endpointPrimes n cutoff cap, 1/(p:ℝ) :=
    sum_nonneg (fun _ _ => by positivity)
  have hfactor : 0 ≤ 4*Real.exp (tiltError 0) *
      (∑ p ∈ endpointPrimes n cutoff cap, 1/(p:ℝ)) := by positivity
  have hmain := mul_le_mul_of_nonneg_right hnorm hfactor
  apply (endpointPairs_upper n cutoff cap (cut n U) hz hzcut).trans
  apply add_le_add_left
  rw [Real.exp_add]
  convert hmain using 1 <;> ring

end

end FareyPureEndpoint
end HighLabelCutPart2

section HighLabelCutPart3
open Finset FareyBrun FareyPureEndpoint FareyPureEndpoint.CofactorRemainder
open FareyPureCofactor ErdosStraus.BrunHooley ErdosStraus.RoughEstimates
open Conjectures.Goldbach.FareyFullSieveRemainder_aux

namespace FareyPureAffineSieve

noncomputable section
open scoped Classical

/-- Forbidden classes of an affine progression at a positive modulus. -/
def affineRoots (n a b d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter fun x => (a : ZMod d) + (b : ZMod d) * x ∈ Root d n

theorem card_affineRoots (n a b d : ℕ) [NeZero d] (hb : b.Coprime d) :
    (affineRoots n a b d).card = (Root d n).card := by
  have hunit := ZMod.coe_mul_inv_eq_one b hb
  have hinv : (b : ZMod d)⁻¹ * (b : ZMod d) = 1 := by rw [mul_comm, hunit]
  refine Finset.card_bij' (fun x _ => (a : ZMod d) + (b : ZMod d) * x)
    (fun y _ => (b : ZMod d)⁻¹ * (y - (a : ZMod d))) ?_ ?_ ?_ ?_
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, by simpa [← mul_assoc, hunit] using hy⟩
  · intro x _
    rw [add_comm (a : ZMod d), add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
  · intro y _
    rw [← mul_assoc, hunit, one_mul, add_sub_cancel]

/-- On an affine progression, the CRT counting error is at most one per forbidden class. -/
theorem affine_remainder (n a b d lo hi : ℕ) (hd : 0 < d) (hb : b.Coprime d)
    (hlh : lo ≤ hi) (hhi : a + b*hi ≤ n) :
    |(((Icc lo hi).filter fun t => d ∣ (a+b*t)*(n-(a+b*t))).card : ℝ) -
      ((Root d n).card : ℝ) * ((hi-lo+1 : ℕ) : ℝ) / (d : ℝ)| ≤
      ((Root d n).card : ℝ) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let roots := affineRoots n a b d
  let interval := Icc lo hi
  let counted := interval.filter fun t => d ∣ (a+b*t)*(n-(a+b*t))
  let fiber (x : ZMod d) := (interval.filter fun t => t ≡ x.val [MOD d]).card
  have hmem {t : ℕ} (ht : t ∈ interval) : (t : ZMod d) ∈ roots ↔
      d ∣ (a+b*t)*(n-(a+b*t)) := by
    have hm := (Nat.add_le_add_left (Nat.mul_le_mul_left b (mem_Icc.mp ht).2) a).trans hhi
    simpa [roots, affineRoots, Nat.cast_add, Nat.cast_mul] using (mem_Root_iff d n (a+b*t) hm)
  have hfiber {x : ZMod d} (hx : x ∈ roots) :
      (counted.filter fun t : ℕ => (t : ZMod d) = x).card = fiber x := by
    congr 1
    ext t
    have hcast : (t : ZMod d) = x ↔ t ≡ x.val [MOD d] := by
      simpa only [ZMod.natCast_zmod_val] using ZMod.natCast_eq_natCast_iff t x.val d
    simp only [counted, mem_filter, hcast]
    constructor
    · rintro ⟨⟨ht, _⟩, htmod⟩
      exact ⟨ht, htmod⟩
    · rintro ⟨ht, htmod⟩
      exact ⟨⟨ht, (hmem ht).mp ((hcast.mpr htmod).symm ▸ hx)⟩, htmod⟩
  have hsplit : counted.card = ∑ x ∈ roots, fiber x := by
    rw [Finset.card_eq_sum_card_fiberwise (s := counted) (t := roots)
      (f := fun t : ℕ => (t : ZMod d))
      (fun t ht => (hmem (mem_filter.mp ht).1).2 (mem_filter.mp ht).2)]
    exact Finset.sum_congr rfl fun _ hx => hfiber hx
  have hmain : (∑ _x ∈ roots, ((hi-lo+1 : ℕ) : ℝ) / (d : ℝ)) =
      (roots.card : ℝ) * (((hi-lo+1 : ℕ) : ℝ) / (d : ℝ)) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  change |(counted.card : ℝ) - _| ≤ _
  rw [← card_affineRoots n a b d hb, ← show roots.card = (affineRoots n a b d).card from rfl,
    hsplit, Nat.cast_sum, mul_div_assoc, ← hmain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ roots, |(fiber x : ℝ) - ((hi-lo+1 : ℕ) : ℝ) / (d : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ roots, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
      card_modEq_Icc d x.val lo hi hd hlh
    _ = roots.card := by simp

private lemma density_le (n l : ℕ) : localDensity n l ≤ 2/(l:ℝ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold primeRootCount
  split_ifs <;> norm_num

private lemma density_nonneg (n l : ℕ) : 0 ≤ localDensity n l := by
  unfold localDensity
  positivity

theorem affine_intersection (n a b lo hi : ℕ) (s : Finset ℕ)
    (hs : ∀ l ∈ s, l.Prime) (hc : ∀ l ∈ s, b.Coprime l)
    (hlh : lo ≤ hi) (hhi : a+b*hi ≤ n) :
    |intersectionCount (Icc lo hi) (fun l t => l ∣ (a+b*t)*(n-(a+b*t))) s -
        ((hi-lo+1 : ℕ) : ℝ) * ∏ l ∈ s, localDensity n l| ≤
      ((∏ l ∈ s, l : ℕ) : ℝ) := by
  let d := ∏ l ∈ s, l
  have hdSet : d.primeFactors = s := Nat.primeFactors_prod hs
  have hdSq : Squarefree d := by
    simpa only [hdSet] using Nat.squarefree_prod_primeFactors d
  have hcrt := affine_remainder n a b d lo hi (Nat.pos_of_ne_zero hdSq.ne_zero)
    (Nat.Coprime.prod_right hc) hlh hhi
  rw [card_root_squarefree d n hdSq, hdSet] at hcrt
  have hpred (t : ℕ) : (∀ l ∈ s, l ∣ (a+b*t)*(n-(a+b*t))) ↔ d ∣ (a+b*t)*(n-(a+b*t)) :=
    ⟨Finset.prod_primes_dvd ((a+b*t)*(n-(a+b*t))) (fun l hl => (hs l hl).prime),
      fun hd l hl => (Finset.dvd_prod_of_mem (fun u : ℕ => u) hl).trans hd⟩
  have hw : (∏ l ∈ s, localDensity n l) = ((∏ l ∈ s, primeRootCount n l : ℕ) : ℝ)/d := by
    simp only [localDensity, prod_div_distrib, Nat.cast_prod, d]
  unfold intersectionCount
  simp_rw [hpred]
  rw [hw, mul_div_assoc', mul_comm ((hi-lo+1 : ℕ) : ℝ)]
  refine hcrt.trans ?_
  exact_mod_cast Finset.prod_le_prod fun l hl =>
    le_trans (show primeRootCount n l ≤ 2 by unfold primeRootCount; split_ifs <;> omega)
      (hs l hl).two_le

def siftAffine (n a b lo hi z : ℕ) : Finset ℕ :=
  (Icc lo hi).filter fun t => ∀ l ∈ good 2 z, ¬ l ∣ (a+b*t)*(n-(a+b*t))

set_option maxHeartbeats 1200000 in
theorem affine_sieve_upper (n a b lo hi z K : ℕ) (hz : 2 ≤ z)
    (hcop : ∀ l ∈ good 2 z, b.Coprime l) (hlh : lo ≤ hi) (hhi : a+b*hi ≤ n) :
    ((siftAffine n a b lo hi z).card : ℝ) ≤
      ((hi-lo+1 : ℕ) : ℝ) * (oddLocalProduct n z * Real.exp (tiltError K)) +
      ((z^(8*(K+2)) : ℕ) : ℝ)^2 := by
  let P := fun j : Fin (blockCount z) => blocks 2 z j.val
  let r := fun j : Fin (blockCount z) => rank K j.val
  let W := z^(8*(K+2))
  let w := localDensity n
  let hit := fun l t : ℕ => l ∣ (a+b*t)*(n-(a+b*t))
  let bit (t l : ℕ) : ℝ := @ite ℝ (hit l t) (Classical.propDecidable (hit l t)) 1 0
  have hdisj : Pairwise (fun j k => Disjoint (P j) (P k)) := block_disjoint 2 z hz
  have hcover : univ.biUnion P = good 2 z := block_cover 2 z hz
  have hP (j : Fin (blockCount z)) : P j ⊆ good 2 z := fun _ hl => (mem_filter.mp hl).1
  have hs (j : Fin (blockCount z)) (l : ℕ) (hl : l ∈ P j) : l.Prime :=
    blocks_prime 2 z j.val l hl
  have hw (j : Fin (blockCount z)) (l : ℕ) (hl : l ∈ P j) : 0 ≤ w l ∧ w l < 1 := by
    have h3 := good_odd (n := 2) (by decide : Even (2 : ℕ)) (hP j hl)
    have hlR : (2 : ℝ) < l := by exact_mod_cast (show 2 < l by omega)
    exact ⟨density_nonneg n l, (density_le n l).trans_lt ((div_lt_one (by positivity)).mpr hlR)⟩
  have htail := rank_tail K P w
    (fun j => (Finset.sum_le_sum (fun l _ => density_le n l)).trans (block_mass 2 z j.val hz))
    (fun j l hl => (hw j l hl).1)
    (fun j => (block_euler 2 z j.val (by decide : Even (2 : ℕ)) hz).trans
      (Finset.prod_le_prod₀ (fun l hl => by
        have h3 := good_odd (n := 2) (by decide : Even (2 : ℕ)) (hP j hl)
        have h2 : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h2))
        (fun l _ => sub_le_sub_left (density_le n l) 1)))
  have hbound (f : Fin (blockCount z) → Finset ℕ) (hf : f ∈ choices P (fun j => 2*r j)) :
      selectedProduct f ≤ W := by
    have h := rank_support K P hdisj (by exact_mod_cast (show 1 ≤ z by omega))
      (fun j l hl => (mem_filter.mp hl).2.2) (fun j => 2*r j) (fun j => Nat.le_succ _) hf
    exact_mod_cast h
  have hround (f : Fin (blockCount z) → Finset ℕ) (hf : f ∈ choices P (fun j => 2*r j)) :
      |intersectionCount (Icc lo hi) hit (selected f) -
         ((hi-lo+1 : ℕ) : ℝ) * ∏ j, ∏ l ∈ f j, w l| ≤ (W:ℝ) := by
    have hpr := selected_primes hs hf
    have hc (l : ℕ) (hl : l ∈ selected f) : b.Coprime l := by
      obtain ⟨j, _, hlj⟩ := mem_biUnion.mp hl
      exact hcop l (hP j ((mem_choices.mp hf j).1 hlj))
    have hprod : (∏ l ∈ selected f, w l) = ∏ j, ∏ l ∈ f j, w l := by
      apply prod_biUnion
      intro j _ k _ hjk
      exact (hdisj hjk).mono (mem_choices.mp hf j).1 (mem_choices.mp hf k).1
    rw [←hprod]
    exact (affine_intersection n a b lo hi (selected f) hpr hc hlh hhi).trans
      (by exact_mod_cast hbound f hf)
  have hmodel : |(∑ t ∈ Icc lo hi, FareyBrun.box P (bit t) (fun j => 2*r j)) -
      ((hi-lo+1 : ℕ) : ℝ) * FareyBrun.box P w (fun j => 2*r j)| ≤
      (choices P (fun j => 2*r j)).card * (W:ℝ) :=
    box_mean (Icc lo hi) P hit (fun j => 2*r j) w ((hi-lo+1 : ℕ) : ℝ) (W:ℝ) hround
  have hchoices : ((choices P (fun j => 2*r j)).card:ℝ) ≤ W := by
    exact_mod_cast choices_card_le_of_product_le P hs hdisj (fun j => 2*r j) W hbound
  have hfilter : siftAffine n a b lo hi z =
      (Icc lo hi).filter (fun t => ∀ j l, l ∈ P j → ¬ hit l t) := by
    ext t
    simp only [siftAffine, mem_filter, ← hcover, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hi, h⟩
      exact ⟨hi, fun j l hl => h l ⟨j, hl⟩⟩
    · rintro ⟨hi, h⟩
      exact ⟨hi, fun l ⟨j, hl⟩ => h j l hl⟩
  have hcount : ((siftAffine n a b lo hi z).card:ℝ) ≤
      ∑ t ∈ Icc lo hi, FareyBrun.box P (bit t) (fun j => 2*r j) := by
    rw [hfilter, card_filter]
    push_cast
    refine sum_le_sum fun t _ => ?_
    have h := sift_indicator_le_weight P (fun l => hit l t) r
    by_cases hh : ∀ j l, l ∈ P j → ¬ hit l t
    · simpa only [ite_eq_left hh, FareyBrun.box, bit] using h
    · simpa only [ite_eq_right hh, FareyBrun.box, bit] using h
  have hprod := product_truncation_upper P w hw r
  have hprod_nn : 0 ≤ ∏ j, ∏ l ∈ P j, (1-w l) :=
    prod_nonneg (fun j _ => prod_nonneg fun l hl => sub_nonneg.mpr (hw j l hl).2.le)
  have hupper : box P w (fun j => 2*r j) ≤ oddLocalProduct n z * Real.exp (tiltError K) := by
    have hfactor : (∏ j, ∏ l ∈ P j, (1-w l)) = oddLocalProduct n z := by
      unfold oddLocalProduct
      rw [← hcover, prod_biUnion]
      exact hdisj.set_pairwise _
    rw [← hfactor]
    exact hprod.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail) hprod_nn)
  have hmain := mul_le_mul_of_nonneg_left hupper (show 0 ≤ ((hi-lo+1 : ℕ):ℝ) by positivity)
  have herr := (abs_le.mp hmodel).2.trans (mul_le_mul_of_nonneg_right hchoices (by positivity))
  change _ ≤ _ + (W:ℝ)^2
  refine hcount.trans ((sub_le_iff_le_add.mp herr).trans ?_)
  simpa only [add_comm, pow_two] using add_le_add_right hmain ((W:ℝ)*W)

end

end FareyPureAffineSieve
end HighLabelCutPart3

section HighLabelCutPart4
open Finset FareyBrun FareyPureEndpoint FareyPureEndpoint.CofactorRemainder
open FareyPureCofactor FareyPureAffineSieve ErdosStraus.BrunHooley

namespace FareyPureBilinearLane

noncomputable section
open scoped Classical

/-- Left products in a fixed pair of congruence classes that survive the odd-prime sieve. -/
def siftedProductLane (n lo hi p r z : ℕ) : Finset ℕ :=
  (productLane n lo hi p r).filter fun m => ∀ l ∈ good 2 z, ¬ l ∣ m*(n-m)

private theorem oddLocalProduct_nonneg (n z : ℕ) : 0 ≤ oddLocalProduct n z := by
  unfold oddLocalProduct
  apply prod_nonneg
  intro l hl
  have h3 := good_odd (n := 2) (by decide : Even (2 : ℕ)) hl
  have hroot : primeRootCount n l ≤ l := by
    unfold primeRootCount
    split_ifs <;> omega
  have hlpos : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  apply sub_nonneg.mpr
  exact (div_le_one hlpos).mpr (by exact_mod_cast hroot)

/-- Two unequal small prime factors determine one congruence class for the left product. -/
theorem siftedProductLane_card_le (n lo hi p r z K : ℕ) (hhi : hi ≤ n)
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hpr : p*r ≤ n)
    (hz : 2 ≤ z) (hzp : z < p) (hzr : z < r) :
    ((siftedProductLane n lo hi p r z).card : ℝ) ≤
      ((n/(p*r)+1 : ℕ) : ℝ) * (oddLocalProduct n z * Real.exp (tiltError K)) +
      ((z^(8*(K+2)) : ℕ) : ℝ)^2 := by
  let b := p*r
  have hcop : p.Coprime r := (Nat.coprime_primes hp hr).mpr hne
  let a := (Nat.chineseRemainder hcop 0 n : ℕ)
  have ha : a < b := Nat.chineseRemainder_lt_mul hcop 0 n hp.ne_zero hr.ne_zero
  have han : a ≤ n := ha.le.trans hpr
  let height := (n-a)/b
  have hheight : a+b*height ≤ n := by
    calc
      a+b*height ≤ a+(n-a) := Nat.add_le_add_left (Nat.mul_div_le (n-a) b) a
      _ = n := Nat.add_sub_of_le han
  have hlocal (l : ℕ) (hl : l ∈ good 2 z) : b.Coprime l := by
    obtain ⟨hl', _⟩ := mem_filter.mp hl
    obtain ⟨hlI, hlprime⟩ := mem_filter.mp hl'
    have hlz := (mem_Icc.mp hlI).2
    exact ((Nat.coprime_primes hp hlprime).mpr (ne_of_gt (hlz.trans_lt hzp))).mul_left
      ((Nat.coprime_primes hr hlprime).mpr (ne_of_gt (hlz.trans_lt hzr)))
  let S := siftedProductLane n lo hi p r z
  have hreconstruct (m : ℕ) (hm : m ∈ S) : m = a+b*(m/b) := by
    obtain ⟨hlane, _⟩ := mem_filter.mp hm
    obtain ⟨hmI, hpm, hrm⟩ := mem_filter.mp hlane
    have hmn := (mem_Icc.mp hmI).2.trans hhi
    have hmr : m ≡ n [MOD r] := by
      simpa only [Nat.sub_add_cancel hmn, zero_add] using (hrm.modEq_zero_nat.add_right m).symm
    have hmcong : m ≡ a [MOD b] :=
      Nat.chineseRemainder_modEq_unique hcop hpm.modEq_zero_nat hmr
    have hmod : Nat.mod m b = a :=
      (show Nat.mod m b = Nat.mod a b from hmcong).trans (Nat.mod_eq_of_lt ha)
    calc
      m = Nat.mod m b + b * (m / b) := (Nat.mod_add_div m b).symm
      _ = _ := by rw [hmod]
  have hmap (m : ℕ) (hm : m ∈ S) : m/b ∈ siftAffine n a b 0 height z := by
    obtain ⟨hlane, hsf⟩ := mem_filter.mp hm
    have hmn := (mem_Icc.mp (mem_filter.mp hlane).1).2.trans hhi
    have hb : 0 < b := Nat.mul_pos hp.pos hr.pos
    have hrepr := hreconstruct m hm
    have hbound := (Nat.le_div_iff_mul_le hb).mpr (show m/b*b ≤ n-a by
      rw [Nat.mul_comm]
      omega)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hbound⟩, by simpa only [← hrepr] using hsf⟩
  have hinj (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ S) (heq : u/b = v/b) : u = v := by
    rw [hreconstruct u hu, hreconstruct v hv, heq]
  have hc : S.card ≤ (siftAffine n a b 0 height z).card :=
    card_le_card_of_injOn (fun m => m/b) hmap hinj
  have hlength : ((height-0+1 : ℕ) : ℝ) ≤ ((n/(p*r)+1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le n a)))
  have hdensity : 0 ≤ oddLocalProduct n z * Real.exp (tiltError K) :=
    mul_nonneg (oddLocalProduct_nonneg n z) (Real.exp_nonneg _)
  exact (by exact_mod_cast hc : (S.card:ℝ) ≤ _).trans
    ((affine_sieve_upper n a b 0 height z K hz hlocal (Nat.zero_le _) hheight).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hlength hdensity) _))

def semiprimeProductLane (n lo hi p r cutoff : ℕ) : Finset ℕ :=
  (productLane n lo hi p r).filter fun m =>
    semiprimeAbove cutoff m ∧ semiprimeAbove cutoff (n-m)

theorem semiprimeProductLane_subset_sifted (n lo hi p r cutoff z : ℕ) (hz : z ≤ cutoff) :
    semiprimeProductLane n lo hi p r cutoff ⊆ siftedProductLane n lo hi p r z := by
  intro m hm
  obtain ⟨hlane, hleft, hright⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨hlane, fun l hl hdvd => ?_⟩
  obtain ⟨hl', _⟩ := mem_filter.mp hl
  obtain ⟨hlI, hprime⟩ := mem_filter.mp hl'
  have hlcut := (mem_Icc.mp hlI).2.trans hz
  rcases hprime.dvd_mul.mp hdvd with h | h
  · exact (not_le_of_gt (hlcut.trans_lt hleft.1)) (Nat.minFac_le_of_dvd hprime.two_le h)
  · exact (not_le_of_gt (hlcut.trans_lt hright.1)) (Nat.minFac_le_of_dvd hprime.two_le h)

theorem semiprimeProductLane_volume_upper (n lo hi p r cutoff U : ℕ)
    (hn : 64 ≤ n) (he : Even n) (hhi : hi ≤ n)
    (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (hpr : p*r ≤ n)
    (hU : 2 ≤ U) (hz : 2 ≤ cut n U) (hzcut : cut n U ≤ cutoff)
    (hcutp : cutoff < p) (hcutr : cutoff < r) :
    ((semiprimeProductLane n lo hi p r cutoff).card : ℝ) ≤
      (16 * Real.exp (12*(U:ℝ)+tiltError 0)) * mainTerm n n.sqrt / ((p:ℝ)*r) +
        ((cut n U ^ 16 : ℕ) : ℝ)^2 := by
  have hcard : ((semiprimeProductLane n lo hi p r cutoff).card : ℝ) ≤
      ((siftedProductLane n lo hi p r (cut n U)).card : ℝ) := by
    exact_mod_cast card_le_card (semiprimeProductLane_subset_sifted n lo hi p r cutoff (cut n U) hzcut)
  have hsieve := siftedProductLane_card_le n lo hi p r (cut n U) 0 hhi hp hr hne hpr hz
    (hzcut.trans_lt hcutp) (hzcut.trans_lt hcutr)
  have hprpos : 0 < (p:ℝ)*r :=
    mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hr.pos)
  have hsize : (p:ℝ)*r ≤ n := by exact_mod_cast hpr
  have hmul : ((n/(p*r) : ℕ) : ℝ)*((p:ℝ)*r) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (p*r)
  have hlen : ((n/(p*r)+1 : ℕ) : ℝ) ≤ 2*(n:ℝ)/((p:ℝ)*r) := by
    rw [Nat.cast_add, Nat.cast_one]
    apply (le_div_iff₀ hprpos).mpr
    linarith only [hmul, hsize, add_mul ((n/(p*r):ℕ):ℝ) 1 ((p:ℝ)*r)]
  have hsignal : 0 ≤ oddLocalProduct n (cut n U) * Real.exp (tiltError 0) :=
    mul_nonneg (oddLocalProduct_nonneg n (cut n U)) (Real.exp_nonneg _)
  have hmain : ((n/(p*r)+1 : ℕ) : ℝ) * (oddLocalProduct n (cut n U) * Real.exp (tiltError 0)) ≤
      (16 * Real.exp (12*(U:ℝ)+tiltError 0)) * mainTerm n n.sqrt / ((p:ℝ)*r) := by
    apply (mul_le_mul_of_nonneg_right hlen hsignal).trans
    have hnorm := cofactorDensity_le_terminal n U hn he hU hz
    have hnorm' := mul_le_mul_of_nonneg_right hnorm
      (show 0 ≤ 2*Real.exp (tiltError 0)/((p:ℝ)*r) by positivity)
    rw [Real.exp_add]
    convert hnorm' using 1 <;> ring
  have hpow : 8*(0+2 : ℕ) = 16 := by decide
  rw [hpow] at hsieve
  exact hcard.trans (hsieve.trans (add_le_add_left hmain _))

end

end FareyPureBilinearLane
end HighLabelCutPart4

section HighLabelCutPart5
open Finset Filter Real ErdosStraus.PrimeEstimates.Mertens
open scoped Topology

namespace FareyPurePrimeBand

noncomputable section

def primeBandMass (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, 1/(p:ℝ)

private theorem primeBandMass_eq {a b : ℕ} (hab : a ≤ b) :
    primeBandMass a b = primeReciprocalSum b - primeReciprocalSum a := by
  have hsub : primesUpTo a ⊆ primesUpTo b := fun p hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hp).1, (mem_primesUpTo.mp hp).2.trans hab⟩
  have hset : (Ioc a b).filter Nat.Prime = primesUpTo b \ primesUpTo a := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
    constructor
    · rintro ⟨⟨hla, hub⟩, hp⟩
      exact ⟨⟨hp, hub⟩, fun h => (not_le_of_gt hla) h.2⟩
    · rintro ⟨⟨hp, hub⟩, h⟩
      exact ⟨⟨lt_of_not_ge (fun ha => h ⟨hp, ha⟩), hub⟩, hp⟩
  unfold primeBandMass primeReciprocalSum
  rw [hset]
  exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)

theorem primeBandMass_bound :
    ∃ C > (0:ℝ), ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      primeBandMass ⌊a⌋₊ ⌊b⌋₊ ≤ log (log b/log a) + C/log a + C/log b := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  refine ⟨C, hC, fun a b ha hab => ?_⟩
  have hb := ha.trans hab
  have hla : 0 < log a := log_pos (by linarith)
  have hlb : 0 < log b := log_pos (by linarith)
  have h1 := (abs_le.mp (hM a ha)).1
  have h2 := (abs_le.mp (hM b hb)).2
  rw [primeBandMass_eq (Nat.floor_mono hab), log_div hlb.ne' hla.ne']
  linarith only [h1, h2]

theorem primeBandMass_tendsto_zero (a b : ℕ → ℝ)
    (hdom : ∀ᶠ n in atTop, 2 ≤ a n ∧ a n ≤ b n)
    (ha : Tendsto (fun n => log (a n)) atTop atTop)
    (hb : Tendsto (fun n => log (b n)) atTop atTop)
    (hq : Tendsto (fun n => log (b n)/log (a n)) atTop (𝓝 1)) :
    Tendsto (fun n => primeBandMass ⌊a n⌋₊ ⌊b n⌋₊) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := primeBandMass_bound
  have hlog := (continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp hq
  have hsum := (hlog.add (tendsto_const_nhds.div_atTop ha : Tendsto
    (fun n => C/log (a n)) atTop (𝓝 0))).add
      (tendsto_const_nhds.div_atTop hb : Tendsto (fun n => C/log (b n)) atTop (𝓝 0))
  have hup : Tendsto (fun n => log (log (b n)/log (a n)) + C/log (a n) + C/log (b n))
      atTop (𝓝 0) := by simpa [Function.comp_def, log_one] using hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Eventually.of_forall fun n => sum_nonneg fun _ _ => by positivity
  · filter_upwards [hdom] with n hn
    exact hbound _ _ hn.1 hn.2

def cofactorCapReal (n : ℕ) : ℝ :=
  exp (log (n:ℝ)/2 - 2*(log (n:ℝ))^(2/3:ℝ))

def cofactorCap (n : ℕ) : ℕ := ⌊cofactorCapReal n⌋₊

private theorem logNatAtTop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem capLogFraction :
    Tendsto (fun n => log (cofactorCapReal n)/log (n:ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have ht := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp logNatAtTop
  have h : Tendsto (fun n : ℕ => (1/2:ℝ) - 2*(log (n:ℝ))^(-(1/3):ℝ))
      atTop (𝓝 (1/2:ℝ)) := by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [cofactorCapReal, log_exp]
  have hp := rpow_sub_one hlog.ne' (2/3:ℝ)
  rw [show (2/3:ℝ)-1 = -(1/3) by norm_num] at hp
  rw [hp]
  field_simp [hlog.ne']

private theorem capLogAtTop : Tendsto (fun n => log (cofactorCapReal n)) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have hfrac := capLogFraction.eventually (eventually_ge_nhds
    (show (1/4:ℝ) < 1/2 by norm_num))
  have hL := tendsto_atTop.mp logNatAtTop (4*B)
  filter_upwards [hfrac, hL, eventually_ge_atTop 2] with n hfrac hL hn
  have hlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hh := (le_div_iff₀ hlog).mp hfrac
  linarith

theorem cofactorCap_le_sqrt (n : ℕ) (hn : 1 ≤ n) : cofactorCap n ≤ n.sqrt := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have hpow : 0 ≤ (log (n:ℝ))^(2/3:ℝ) := rpow_nonneg hlog _
  have hcap : cofactorCapReal n ≤ GoldbachLateDensity.high n := by
    rw [cofactorCapReal, GoldbachLateDensity.high, rpow_def_of_pos hnR]
    exact exp_le_exp.mpr (by linarith)
  have hfloor : ⌊GoldbachLateDensity.high n⌋₊ = n.sqrt := by
    rw [GoldbachLateDensity.high, ←sqrt_eq_rpow, nat_floor_real_sqrt_eq_nat_sqrt]
  exact (Nat.floor_mono hcap).trans_eq hfloor

theorem cofactorCapBand_tendsto_zero :
    Tendsto (fun n => primeBandMass (cofactorCap n) n.sqrt) atTop (𝓝 0) := by
  have hh : ∀ᶠ n in atTop, log (GoldbachLateDensity.high n) = (1/2:ℝ)*log (n:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact log_rpow (by exact_mod_cast (show 0 < n by omega)) _
  have hhigh : Tendsto (fun n => log (GoldbachLateDensity.high n)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [hh, tendsto_atTop.mp logNatAtTop (2*B)] with n hh hL
    linarith
  have hratio0 := (show Tendsto (fun _ : ℕ => (1/2:ℝ)) atTop (𝓝 (1/2:ℝ)) from
    tendsto_const_nhds).div capLogFraction (by norm_num : (1/2:ℝ) ≠ 0)
  have hratio : Tendsto (fun n => log (GoldbachLateDensity.high n)/log (cofactorCapReal n))
      atTop (𝓝 1) := by
    have h : Tendsto (fun n => (1/2:ℝ)/(log (cofactorCapReal n)/log (n:ℝ))) atTop (𝓝 1) := by
      change Tendsto (fun n : ℕ => (1/2:ℝ)/(log (cofactorCapReal n)/log (n:ℝ)))
        atTop (𝓝 ((1/2:ℝ)/(1/2))) at hratio0
      simpa only [div_self (by norm_num : (1/2:ℝ) ≠ 0)] using hratio0
    apply h.congr'
    filter_upwards [hh, eventually_ge_atTop 2, tendsto_atTop.mp capLogAtTop 1] with n hh hn hc
    have hL : (log (n:ℝ)) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    have hcap : log (cofactorCapReal n) ≠ 0 := by linarith
    rw [hh]
    field_simp
  have hdom : ∀ᶠ n in atTop, 2 ≤ cofactorCapReal n ∧
      cofactorCapReal n ≤ GoldbachLateDensity.high n := by
    filter_upwards [eventually_ge_atTop 2, tendsto_atTop.mp capLogAtTop (log 2)] with n hn hlog
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    constructor
    · have h := exp_le_exp.mpr hlog
      rwa [exp_log (by norm_num : (0:ℝ)<2), exp_log (by unfold cofactorCapReal; positivity)] at h
    · rw [cofactorCapReal, GoldbachLateDensity.high, rpow_def_of_pos hnR]
      have hpow : 0 ≤ (log (n:ℝ))^(2/3:ℝ) := rpow_nonneg
        (log_nonneg (by exact_mod_cast (show 1≤n by omega))) _
      exact exp_le_exp.mpr (by linarith)
  have h := primeBandMass_tendsto_zero _ _ hdom capLogAtTop hhigh hratio
  have hfloor (n : ℕ) : ⌊GoldbachLateDensity.high n⌋₊ = n.sqrt := by
    rw [GoldbachLateDensity.high, ←sqrt_eq_rpow, nat_floor_real_sqrt_eq_nat_sqrt]
  simpa only [cofactorCap, hfloor] using h

end

end FareyPurePrimeBand
end HighLabelCutPart5

section HighLabelCutPart6
open Filter Finset Real
open FareyBrun FareyPureEndpoint FareyPurePrimeBand
open scoped Topology

namespace FareyPureEndpointLimit

noncomputable section

def cubeCut (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊

private theorem rounding_bound (n : ℕ) (hn : 0 < n) :
    2*(n.sqrt:ℝ)*((cut n 256 ^ 16 : ℕ):ℝ)^2 ≤ 2*(n:ℝ)^(5/8:ℝ) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hz : (cut n 256 : ℝ) ≤ (n:ℝ)^(1/256:ℝ) :=
    Nat.floor_le (rpow_nonneg hnR.le _)
  have hw : ((cut n 256 ^ 16 : ℕ):ℝ)^2 ≤ (n:ℝ)^(1/8:ℝ) := by
    calc
      _ = ((cut n 256:ℕ):ℝ)^32 := by push_cast; ring
      _ ≤ ((n:ℝ)^(1/256:ℝ))^32 := pow_le_pow_left₀ (by positivity) hz 32
      _ = _ := by rw [← rpow_natCast, ← rpow_mul hnR.le]; norm_num
  have hs : (n.sqrt:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow, ← nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.floor_le (sqrt_nonneg _)
  calc
    _ ≤ 2 * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/8:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hw
        (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← rpow_add hnR]; norm_num

set_option maxHeartbeats 1200000 in
theorem endpoint_negligible (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 64 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
      ((endpointPairs n (cubeCut n) (cofactorCap n)).card:ℝ) ≤
        ε * mainTerm n n.sqrt := by
  obtain ⟨c, hc, hfloor⟩ := terminal_floor_power
  let B : ℝ := 32 * exp (12*((256:ℕ):ℝ)+tiltError 0)
  have hB : 0 ≤ B := by unfold B; positivity
  have hlim : Tendsto (fun n => B * primeBandMass (cofactorCap n) n.sqrt) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul cofactorCapBand_tendsto_zero
  have hsmall := hlim.eventually (eventually_le_nhds (show (0:ℝ) < ε/2 by positivity))
  have hdecay : Tendsto (fun n : ℕ => (2/c)*(n:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2/c:ℝ))).mul
      ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hround := hdecay.eventually (eventually_le_nhds (show (0:ℝ) < ε/2 by positivity))
  have hnat : Tendsto (fun n => cut n 256) atTop atTop := by
    exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (show (0:ℝ)<1/256 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hlarge := tendsto_atTop.mp hnat 2
  have heventual : ∀ᶠ n : ℕ in atTop, 64 ≤ n ∧ (Even n →
      ((endpointPairs n (cubeCut n) (cofactorCap n)).card:ℝ) ≤ ε * mainTerm n n.sqrt) := by
    filter_upwards [eventually_ge_atTop 64, hlarge, hsmall, hround] with n hn hz hsmall hround
    refine ⟨hn, fun he => ?_⟩
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hzcut : cut n 256 ≤ cubeCut n := by
      apply Nat.floor_mono
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
    have hmass : (∑ p ∈ endpointPrimes n (cubeCut n) (cofactorCap n), 1/(p:ℝ)) ≤
        primeBandMass (cofactorCap n) n.sqrt := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hi, hp⟩ := mem_filter.mp hp
        obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(le_max_right _ _).trans_lt hlo, hhi⟩, hp⟩
      · intro p _ _
        positivity
    have hconst : B * (∑ p ∈ endpointPrimes n (cubeCut n) (cofactorCap n), 1/(p:ℝ)) ≤ ε/2 :=
      (mul_le_mul_of_nonneg_left hmass hB).trans hsmall
    have hrem : 2*(n:ℝ)^(5/8:ℝ) ≤ (ε/2)*mainTerm n n.sqrt := by
      calc
        _ = ((2/c)*(n:ℝ)^(-(1/4):ℝ)) * (c*(n:ℝ)^(7/8:ℝ)) := by
          rw [show ((2/c)*(n:ℝ)^(-(1/4):ℝ))*(c*(n:ℝ)^(7/8:ℝ)) =
              ((2/c)*c)*((n:ℝ)^(-(1/4):ℝ)*(n:ℝ)^(7/8:ℝ)) by ring,
            div_mul_cancel₀ _ hc.ne', ← rpow_add hnR]
          norm_num
        _ ≤ (ε/2)*(c*(n:ℝ)^(7/8:ℝ)) := mul_le_mul_of_nonneg_right hround (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor n hn he) (by positivity)
    have hupper := endpoint_volume_upper n (cubeCut n) (cofactorCap n) 256 hn he
      (by decide) hz hzcut
    calc
      _ ≤ (B * (∑ p ∈ endpointPrimes n (cubeCut n) (cofactorCap n), 1/(p:ℝ))) *
          mainTerm n n.sqrt + 2*(n.sqrt:ℝ)*((cut n 256 ^ 16 : ℕ):ℝ)^2 := by
        convert hupper using 1
        unfold B
        ring
      _ ≤ (ε/2)*mainTerm n n.sqrt + (ε/2)*mainTerm n n.sqrt := by
        exact add_le_add (mul_le_mul_of_nonneg_right hconst (mainTerm_nonneg _ _))
          ((rounding_bound n (by omega)).trans hrem)
      _ = _ := by ring
  obtain ⟨N,hN⟩ := eventually_atTop.mp heventual
  exact ⟨max N 64, le_max_right .., fun n hn he => (hN n ((le_max_left ..).trans hn)).2 he⟩

end

end FareyPureEndpointLimit
end HighLabelCutPart6

section HighLabelCutPart7
open Filter Finset Real FareyPurePrimeBand
open scoped Topology

namespace FareyPureFixedPowerBand

noncomputable section

def powerCap (n : ℕ) (δ : ℝ) : ℕ := ⌊(n:ℝ)^(1/2-δ)⌋₊

theorem exists_power_cut_band_le (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/10 ∧ ∀ᶠ n : ℕ in atTop,
      primeBandMass (powerCap n δ) n.sqrt ≤ ε := by
  let δ : ℝ := min (1/20) (ε/16)
  let α : ℝ := 1/2 - δ
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδsmall : δ ≤ (1/20:ℝ) := min_le_left _ _
  have hδε : δ ≤ ε/16 := min_le_right _ _
  have hα : 0 < α := by dsimp [α]; linarith
  have hαle : α ≤ 1/2 := by dsimp [α]; linarith
  have hratio : log ((1/2:ℝ)/α) ≤ ε/4 := by
    calc
      _ ≤ (1/2:ℝ)/α - 1 := log_le_sub_one_of_pos (div_pos (by norm_num) hα)
      _ = δ/α := by
        field_simp [hα.ne']
        dsimp [α]
        ring
      _ ≤ 4*δ := (div_le_iff₀ hα).mpr (by
        have hαmin : (1/4:ℝ) ≤ α := by dsimp [α]; linarith
        nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hαmin)])
      _ ≤ _ := by linarith
  refine ⟨δ,hδ,by linarith,?_⟩
  obtain ⟨C, _, hC⟩ := primeBandMass_bound
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp hcast
  have herror : Tendsto (fun n : ℕ => (C/α+2*C)/log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have herr := herror.eventually (eventually_le_nhds (show (0:ℝ) < ε/2 by positivity))
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^α) atTop atTop := (tendsto_rpow_atTop hα).comp hcast
  filter_upwards [eventually_ge_atTop 2, tendsto_atTop.mp hpow 2, herr] with n hn hlow herr
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hLn : log (n:ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1<n by omega))).ne'
  have hbound := hC _ _ hlow (rpow_le_rpow_of_exponent_le hn1 hαle)
  rw [show ⌊(n:ℝ)^(1/2:ℝ)⌋₊ = n.sqrt by rw [←sqrt_eq_rpow, nat_floor_real_sqrt_eq_nat_sqrt]] at hbound
  simp only [log_rpow hnR] at hbound
  have hq : (1/2:ℝ)*log (n:ℝ)/(α*log (n:ℝ)) = (1/2:ℝ)/α := by
    field_simp [hLn,hα.ne']
  rw [hq] at hbound
  have herrors : C/(α*log (n:ℝ)) + C/((1/2:ℝ)*log (n:ℝ)) =
      (C/α+2*C)/log (n:ℝ) := by field_simp [hLn,hα.ne']
  rw [add_assoc, herrors] at hbound
  change primeBandMass ⌊(n:ℝ)^α⌋₊ n.sqrt ≤ ε
  linarith only [hbound,herr,hratio,hε]

end

end FareyPureFixedPowerBand
end HighLabelCutPart7

section HighLabelCutPart8
open Filter Finset Real
open FareyBrun FareyPureEndpoint FareyPureEndpointLimit FareyPurePrimeBand FareyPureFixedPowerBand
open scoped Topology

namespace FareyPureFixedPowerEndpoint

noncomputable section

private theorem cofactor_remainder_bound (n : ℕ) (hn : 0 < n) :
    2*(n.sqrt:ℝ)*((cut n 256 ^ 16 : ℕ):ℝ)^2 ≤ 2*(n:ℝ)^(5/8:ℝ) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hz : (cut n 256 : ℝ) ≤ (n:ℝ)^(1/256:ℝ) :=
    Nat.floor_le (rpow_nonneg hnR.le _)
  have hw : ((cut n 256 ^ 16 : ℕ):ℝ)^2 ≤ (n:ℝ)^(1/8:ℝ) := by
    calc
      _ = ((cut n 256:ℕ):ℝ)^32 := by push_cast; ring
      _ ≤ ((n:ℝ)^(1/256:ℝ))^32 := pow_le_pow_left₀ (by positivity) hz 32
      _ = _ := by rw [← rpow_natCast, ← rpow_mul hnR.le]; norm_num
  have hs : (n.sqrt:ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow, ← nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.floor_le (sqrt_nonneg _)
  calc
    _ ≤ 2 * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/8:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hw
        (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← rpow_add hnR]; norm_num

set_option maxHeartbeats 1200000 in
theorem fixed_power_endpoint_negligible (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/10 ∧ ∃ N : ℕ, 64 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
      ((endpointPairs n (cubeCut n) (powerCap n δ)).card:ℝ) ≤
        ε * mainTerm n n.sqrt := by
  obtain ⟨c, hc, hfloor⟩ := terminal_floor_power
  let B : ℝ := 32 * exp (12*((256:ℕ):ℝ)+tiltError 0)
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨δ,hδ,hδsmall,hsmall⟩ := exists_power_cut_band_le (ε/(2*B)) (by positivity)
  have hdecay : Tendsto (fun n : ℕ => (2/c)*(n:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2/c:ℝ))).mul
      ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hround := hdecay.eventually (eventually_le_nhds (show (0:ℝ) < ε/2 by positivity))
  have hnat : Tendsto (fun n => cut n 256) atTop atTop := by
    exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (show (0:ℝ)<1/256 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hlarge := tendsto_atTop.mp hnat 2
  have heventual : ∀ᶠ n : ℕ in atTop, 64 ≤ n ∧ (Even n →
      ((endpointPairs n (cubeCut n) (powerCap n δ)).card:ℝ) ≤ ε * mainTerm n n.sqrt) := by
    filter_upwards [eventually_ge_atTop 64, hlarge, hsmall, hround] with n hn hz hsmall hround
    refine ⟨hn, fun he => ?_⟩
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hzcut : cut n 256 ≤ cubeCut n := by
      apply Nat.floor_mono
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
    have hmass : (∑ p ∈ endpointPrimes n (cubeCut n) (powerCap n δ), 1/(p:ℝ)) ≤
        primeBandMass (powerCap n δ) n.sqrt := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hi, hp⟩ := mem_filter.mp hp
        obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(le_max_right _ _).trans_lt hlo, hhi⟩, hp⟩
      · intro p _ _
        positivity
    have hconst : B * (∑ p ∈ endpointPrimes n (cubeCut n) (powerCap n δ), 1/(p:ℝ)) ≤ ε/2 := by
      calc
        _ ≤ B*(ε/(2*B)) := mul_le_mul_of_nonneg_left (hmass.trans hsmall) hB.le
        _ = _ := by field_simp [hB.ne']
    have hrem : 2*(n:ℝ)^(5/8:ℝ) ≤ (ε/2)*mainTerm n n.sqrt := by
      calc
        _ = ((2/c)*(n:ℝ)^(-(1/4):ℝ)) * (c*(n:ℝ)^(7/8:ℝ)) := by
          rw [show ((2/c)*(n:ℝ)^(-(1/4):ℝ))*(c*(n:ℝ)^(7/8:ℝ)) =
              ((2/c)*c)*((n:ℝ)^(-(1/4):ℝ)*(n:ℝ)^(7/8:ℝ)) by ring,
            div_mul_cancel₀ _ hc.ne', ← rpow_add hnR]
          norm_num
        _ ≤ (ε/2)*(c*(n:ℝ)^(7/8:ℝ)) := mul_le_mul_of_nonneg_right hround (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor n hn he) (by positivity)
    have hupper := endpoint_volume_upper n (cubeCut n) (powerCap n δ) 256 hn he
      (by decide) hz hzcut
    calc
      _ ≤ (B * (∑ p ∈ endpointPrimes n (cubeCut n) (powerCap n δ), 1/(p:ℝ))) *
          mainTerm n n.sqrt + 2*(n.sqrt:ℝ)*((cut n 256 ^ 16 : ℕ):ℝ)^2 := by
        convert hupper using 1
        unfold B
        ring
      _ ≤ (ε/2)*mainTerm n n.sqrt + (ε/2)*mainTerm n n.sqrt := by
        exact add_le_add (mul_le_mul_of_nonneg_right hconst (mainTerm_nonneg _ _))
          ((cofactor_remainder_bound n (by omega)).trans hrem)
      _ = _ := by ring
  obtain ⟨N,hN⟩ := eventually_atTop.mp heventual
  exact ⟨δ,hδ,hδsmall,max N 64,le_max_right ..,
    fun n hn he => (hN n ((le_max_left ..).trans hn)).2 he⟩

end

end FareyPureFixedPowerEndpoint
end HighLabelCutPart8

section HighLabelCutPart9
open Filter Finset Real FareyBrun FareyPureEndpointLimit FareyPurePrimeBand
open FareyPureCofactor
open scoped Topology

namespace FareyPurePrimeProximity

noncomputable section
open scoped Classical

theorem uniform_multiplicative_prime_band :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) (η : ℝ), 2 ≤ n → 2 ≤ p → cubeCut n < p →
      0 ≤ η → primeBandMass p ⌊(p:ℝ)*(n:ℝ)^η⌋₊ ≤ 3*η + 6*C/log (n:ℝ) := by
  obtain ⟨C, hC, hM⟩ := primeBandMass_bound
  refine ⟨C, hC, fun n p η hn hp hcube hη => ?_⟩
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hnR : (0:ℝ) < n := by linarith
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpR : (0:ℝ) < p := by linarith
  have hLn : 0 < log (n:ℝ) := log_pos hn1
  have hLp : 0 < log (p:ℝ) := log_pos (by linarith)
  have hsize : (n:ℝ)^(1/3:ℝ) < (p:ℝ) :=
    (Nat.floor_lt (rpow_nonneg hnR.le _)).1 hcube
  have hlogp : (1/3:ℝ)*log (n:ℝ) ≤ log (p:ℝ) := by
    have h := log_le_log (rpow_pos_of_pos hnR _) hsize.le
    rwa [log_rpow hnR] at h
  have horder : (p:ℝ) ≤ (p:ℝ)*(n:ℝ)^η := by
    simpa using mul_le_mul_of_nonneg_left (one_le_rpow hn1.le hη) hpR.le
  have hlogb : log ((p:ℝ)*(n:ℝ)^η) = log (p:ℝ) + η*log (n:ℝ) := by
    rw [log_mul hpR.ne' (rpow_pos_of_pos hnR _).ne', log_rpow hnR]
  have hratio_pos : 0 < (log (p:ℝ) + η*log (n:ℝ))/log (p:ℝ) := by positivity
  have hratio : log ((log (p:ℝ) + η*log (n:ℝ))/log (p:ℝ)) ≤ 3*η := by
    calc
      _ ≤ (log (p:ℝ) + η*log (n:ℝ))/log (p:ℝ) - 1 := log_le_sub_one_of_pos hratio_pos
      _ = η * (log (n:ℝ)/log (p:ℝ)) := by field_simp [hLp.ne']; ring
      _ ≤ η * 3 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hLp).mpr (by linarith)) hη
      _ = _ := by ring
  have hlogpart (y : ℝ) (hy : log (p:ℝ) ≤ y) : C/y ≤ 3*C/log (n:ℝ) := by
    have ht : 0 < (1/3:ℝ)*log (n:ℝ) := by positivity
    calc
      _ ≤ C/((1/3:ℝ)*log (n:ℝ)) :=
        div_le_div_of_nonneg_left hC.le ht (hlogp.trans hy)
      _ = _ := by ring
  have hbound := hM (p:ℝ) ((p:ℝ)*(n:ℝ)^η) hp2 horder
  rw [Nat.floor_natCast, hlogb] at hbound
  have hfirst := hlogpart (log (p:ℝ)) le_rfl
  have hsecond := hlogpart (log (p:ℝ) + η*log (n:ℝ))
    (le_add_of_nonneg_right (mul_nonneg hη hLn.le))
  calc
    _ ≤ log ((log (p:ℝ)+η*log (n:ℝ))/log (p:ℝ)) +
        C/log (p:ℝ) + C/(log (p:ℝ)+η*log (n:ℝ)) := hbound
    _ ≤ 3*η+(3*C/log (n:ℝ)+3*C/log (n:ℝ)) := by
      linarith only [hratio,hfirst,hsecond]
    _ = _ := by ring

theorem eventually_cube_to_sqrt_primeBandMass_le_one :
    ∀ᶠ n : ℕ in atTop, primeBandMass (cubeCut n) n.sqrt ≤ 1 := by
  obtain ⟨C, _, hC⟩ := primeBandMass_bound
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp hcast
  have herror : Tendsto (fun n : ℕ => (5*C)/log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have herr := herror.eventually (eventually_le_nhds (show (0:ℝ) < 1/2 by norm_num))
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hcast
  filter_upwards [eventually_ge_atTop 2, tendsto_atTop.mp hpow 2, herr] with n hn hlow herr
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hnR : (0:ℝ) < n := by linarith
  have hLn : 0 < log (n:ℝ) := log_pos hn1
  have hbound := hC _ _ hlow (rpow_le_rpow_of_exponent_le hn1.le (by norm_num : (1/3:ℝ) ≤ 1/2))
  rw [show ⌊(n:ℝ)^(1/2:ℝ)⌋₊ = n.sqrt by rw [←sqrt_eq_rpow, nat_floor_real_sqrt_eq_nat_sqrt]] at hbound
  simp only [log_rpow hnR] at hbound
  have hq : (1/2:ℝ)*log (n:ℝ)/((1/3:ℝ)*log (n:ℝ)) = (3/2:ℝ) := by
    field_simp [hLn.ne']
  rw [hq] at hbound
  have herrors : C/((1/3:ℝ)*log (n:ℝ)) + C/((1/2:ℝ)*log (n:ℝ)) =
      (5*C)/log (n:ℝ) := by ring
  rw [add_assoc, herrors] at hbound
  change primeBandMass ⌊(n:ℝ)^(1/3:ℝ)⌋₊ n.sqrt ≤ 1
  have hlogRatio := log_le_sub_one_of_pos (show (0:ℝ)<3/2 by norm_num)
  linarith only [hbound,herr,hlogRatio]

def orderedPrimeLanes (n cutoff cap : ℕ) (η : ℝ) : Finset (ℕ × ℕ) :=
  ((primesBetween cutoff cap) ×ˢ (primesBetween cutoff cap)).filter fun pr =>
    pr.1 < pr.2 ∧ (pr.2:ℝ) ≤ (pr.1:ℝ)*(n:ℝ)^η

def orderedLaneMass (n cutoff cap : ℕ) (η : ℝ) : ℝ :=
  ∑ pr ∈ orderedPrimeLanes n cutoff cap η, 1/((pr.1:ℝ)*(pr.2:ℝ))

theorem orderedLaneMass_le (n cutoff cap : ℕ) (η : ℝ) :
    orderedLaneMass n cutoff cap η ≤
      ∑ p ∈ primesBetween cutoff cap, (1/(p:ℝ))*primeBandMass p ⌊(p:ℝ)*(n:ℝ)^η⌋₊ := by
  rw [orderedLaneMass, orderedPrimeLanes, sum_filter, sum_product]
  apply sum_le_sum
  intro p _
  rw [← sum_filter]
  have hsub : ((primesBetween cutoff cap).filter fun r =>
      p < r ∧ (r:ℝ) ≤ (p:ℝ)*(n:ℝ)^η) ⊆
      (Ioc p ⌊(p:ℝ)*(n:ℝ)^η⌋₊).filter Nat.Prime := by
    intro r hr
    obtain ⟨hval, hlt, hle⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, Nat.le_floor hle⟩, (mem_filter.mp hval).2⟩
  calc
    _ = (1/(p:ℝ)) * ∑ r ∈ (primesBetween cutoff cap).filter (fun r =>
        p < r ∧ (r:ℝ) ≤ (p:ℝ)*(n:ℝ)^η), 1/(r:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity) (by positivity)

theorem eventually_orderedLaneMass_le (η : ℝ) (hη : 0 ≤ η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ cap : ℕ, cap ≤ n.sqrt →
      orderedLaneMass n (cubeCut n) cap η ≤ 3*η+ε := by
  obtain ⟨C, _, hC⟩ := uniform_multiplicative_prime_band
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have herror : Tendsto (fun n : ℕ => (6*C)/log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have herr := herror.eventually (eventually_le_nhds hε)
  filter_upwards [eventually_ge_atTop 2, eventually_cube_to_sqrt_primeBandMass_le_one, herr] with n hn houter herr
  intro cap hcap
  have hsub : primesBetween (cubeCut n) cap ⊆ (Ioc (cubeCut n) n.sqrt).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpI,hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi.trans hcap⟩,hprime⟩
  have hsum : (∑ p ∈ primesBetween (cubeCut n) cap, 1/(p:ℝ)) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans houter
  refine (orderedLaneMass_le n (cubeCut n) cap η).trans ?_
  calc
    _ ≤ ∑ p ∈ primesBetween (cubeCut n) cap, (1/(p:ℝ))*(3*η+ε) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpI,hprime⟩ := mem_filter.mp hp
      have hlo := (mem_Ioc.mp hpI).1
      exact mul_le_mul_of_nonneg_left
        ((hC n p η hn hprime.two_le hlo hη).trans (add_le_add_right herr _)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      simpa using mul_le_mul_of_nonneg_right hsum (show 0 ≤ 3*η+ε by positivity)

end

end FareyPurePrimeProximity
end HighLabelCutPart9

section HighLabelCutPart10
open Finset

namespace FareyLateReduction

noncomputable section

def middleInterval (n : ℕ) : Finset ℕ := Icc ((n+2)/3) ((2*n)/3)

def cubeCutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊

def sieveVolume (n z : ℕ) : ℝ :=
  ((middleInterval n).card : ℝ) * (n.totient : ℝ) / n *
    ∏ p ∈ ((Icc 2 z).filter Nat.Prime).filter (fun p => ¬ p ∣ n), (1 - 2/(p : ℝ))

def lateHits (n : ℕ) : Finset ℕ :=
  (middleInterval n).filter (fun u => u.Coprime n ∧ cubeCutoff n < (u*(n-u)).minFac ∧
    (u*(n-u)).minFac ≤ n.sqrt)

def firstFactors (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun p => p.Prime ∧ n < p^3 ∧ p^2 ≤ n)

def secondFactors (n p : ℕ) : Finset ℕ :=
  (Icc p n).filter (fun q => q.Prime ∧ p*q ∈ middleInterval n ∧ (p*q).Coprime n ∧
    p ≤ (n-p*q).minFac)

theorem cubeCutoff_lt (n p : ℕ) : cubeCutoff n < p ↔ n < p^3 := by
  rw [cubeCutoff, Nat.floor_lt (by positivity)]
  have hpow : (((n : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ)) = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))]
    norm_num
  calc
    (n : ℝ) ^ (1/3 : ℝ) < (p : ℝ) ↔
        ((n : ℝ) ^ (1/3 : ℝ)) ^ (3 : ℕ) < (p : ℝ) ^ (3 : ℕ) :=
      (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).symm
    _ ↔ n < p^3 := by rw [hpow]; norm_cast

private theorem exists_mark {n u b : ℕ} (hn : 0 < n) (hu : u.Coprime n) (hb : b < n) :
    ((range n).filter (fun a => (a*u) % n = b)).Nonempty := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let a : ZMod n := (b : ZMod n) * (u : ZMod n)⁻¹
  have hamul : a * (u : ZMod n) = (b : ZMod n) := by
    calc
      a * (u : ZMod n) = (b : ZMod n) * ((u : ZMod n) * (u : ZMod n)⁻¹) := by
        dsimp [a]
        ring
      _ = (b : ZMod n) := by rw [ZMod.coe_mul_inv_eq_one u hu, mul_one]
  refine ⟨a.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt a), ?_⟩⟩
  calc
    (a.val*u) % n = (((a.val*u : ℕ) : ZMod n)).val := (ZMod.val_natCast n (a.val*u)).symm
    _ = (a * (u : ZMod n)).val := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    _ = b := by rw [hamul, ZMod.val_natCast_of_lt hb]

/-- With all inverse labels admitted, each of the two switched counts is the same. -/
theorem card_late_hits (n : ℕ) (hn : 64 ≤ n) :
    (lateHits n).card = 2 * (∑ p ∈ firstFactors n, (secondFactors n p).card) := by
  let mark := fun (u b : ℕ) => ((range n).filter (fun a => (a*u) % n = b)).Nonempty
  let markedHits := (middleInterval n).filter (fun u => u.Coprime n ∧ mark u 1 ∧
    n < ((u*(n-u)).minFac)^3 ∧ ((u*(n-u)).minFac)^2 ≤ n)
  let markedFactors := fun p b => (Icc p n).filter (fun q => q.Prime ∧ p*q ∈ middleInterval n ∧
    (p*q).Coprime n ∧ p ≤ (n-p*q).minFac ∧ mark (p*q) b)
  have hhit : markedHits = lateHits n := by
    ext u
    simp only [markedHits, lateHits, mem_filter, cubeCutoff_lt, Nat.le_sqrt, pow_two]
    constructor
    · rintro ⟨hmem, hcop, _, hmin, hmax⟩
      exact ⟨hmem, hcop, hmin, hmax⟩
    · rintro ⟨hmem, hcop, hmin, hmax⟩
      exact ⟨hmem, hcop, exists_mark (by omega) hcop (by omega), hmin, hmax⟩
  have hfactor (p b : ℕ) (hb : b < n) : markedFactors p b = secondFactors n p := by
    ext q
    simp only [markedFactors, secondFactors, mem_filter]
    constructor
    · rintro ⟨hmem, hp, hi, hc, hr, _⟩
      exact ⟨hmem, hp, hi, hc, hr⟩
    · rintro ⟨hmem, hp, hi, hc, hr⟩
      exact ⟨hmem, hp, hi, hc, hr, exists_mark (by omega) hc hb⟩
  have hswitch : markedHits.card = ∑ p ∈ firstFactors n,
      ((markedFactors p 1).card + (markedFactors p (n-1)).card) := by
    exact Conjectures.Goldbach.FareyLateFirstHitFactorSwitch n (range n) hn
  calc
    (lateHits n).card = ∑ p ∈ firstFactors n,
        ((markedFactors p 1).card + (markedFactors p (n-1)).card) := hhit ▸ hswitch
    _ = ∑ p ∈ firstFactors n, ((secondFactors n p).card + (secondFactors n p).card) := by
      apply sum_congr rfl
      intro p _
      rw [hfactor p 1 (by omega), hfactor p (n-1) (by omega)]
    _ = 2 * (∑ p ∈ firstFactors n, (secondFactors n p).card) := by
      rw [sum_add_distrib, two_mul]

private theorem sieveVolume_pos {n : ℕ} (hn : 64 ≤ n) (he : Even n) (z : ℕ) :
    0 < sieveVolume n z := by
  have hP : (Icc 2 z).filter Nat.Prime = ErdosStraus.PrimeEstimates.Mertens.primesUpTo z := by
    ext p
    simp only [mem_filter, mem_Icc, ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.two_le, h.2⟩, h.1⟩⟩
  unfold sieveVolume
  rw [hP]
  exact GoldbachLateDensity.vol_pos n z hn he

/-- A uniform strict margin in the switched sum suffices for the published budget. -/
theorem from_aggregate_upper (c : ℝ) (hc : c < 7/4) (M : ℕ)
    (hupper : ∀ n : ℕ, M ≤ n → Even n →
      2 * (∑ p ∈ firstFactors n, ((secondFactors n p).card : ℝ)) ≤ c * sieveVolume n n.sqrt) :
    let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let Z₂ := Nat.sqrt; ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n → let L := ((I n).filter (fun u => u.Coprime n ∧ Z₁ n < (u*(n-u)).minFac ∧ (u*(n-u)).minFac ≤ Z₂ n)).card; (L:ℝ) ≤ V n (Z₁ n) - V n (Z₂ n) + V n (Z₂ n)/2 := by
  change ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → Even n →
    ((lateHits n).card : ℝ) ≤ sieveVolume n (cubeCutoff n) - sieveVolume n n.sqrt + sieveVolume n n.sqrt/2
  obtain ⟨N, hN, hratio⟩ := Conjectures.Goldbach.FareyCubeSqrtDensityRatio (7/4-c) (sub_pos.2 hc)
  refine ⟨max N M, hN.trans (le_max_left ..), ?_⟩
  intro n hn he
  have hNn : N ≤ n := (le_max_left ..).trans hn
  have hMn : M ≤ n := (le_max_right ..).trans hn
  have h64 : 64 ≤ n := hN.trans hNn
  have hpos : 0 < sieveVolume n n.sqrt := sieveVolume_pos h64 he _
  have hratio' : |sieveVolume n (cubeCutoff n) / sieveVolume n n.sqrt - 9/4| ≤ 7/4-c := hratio n hNn he
  have hlo : c + 1/2 ≤ sieveVolume n (cubeCutoff n) / sieveVolume n n.sqrt := by
    linarith only [(abs_le.mp hratio').1]
  have hmult := (le_div_iff₀ hpos).1 hlo
  have hlate : ((lateHits n).card : ℝ) = 2 * (∑ p ∈ firstFactors n, ((secondFactors n p).card : ℝ)) := by
    exact_mod_cast card_late_hits n h64
  rw [hlate]
  exact (hupper n hMn he).trans (by linarith only [hmult])

end

end FareyLateReduction
end HighLabelCutPart10

section HighLabelCutPart11
open Finset Real
open ErdosStraus.PrimeEstimates.Mertens

namespace FareyLateVolumeLower

private theorem log_two_root_factor {p : ℕ} (hp : 3 ≤ p) :
    -(2 / (p : ℝ)) - 12 / (p : ℝ)^2 ≤ Real.log (1 - 2 / (p : ℝ)) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let t : ℝ := 2 / p
  have ht : 0 ≤ t := by positivity
  have htmax : t ≤ 2 / 3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
  have htpos : 0 < 1 - t := by linarith
  have hinv : (1 - t)⁻¹ ≤ 1 + t + 3 * t^2 := by
    rw [inv_le_iff_one_le_mul₀ htpos]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 2 - 3 * t by linarith)]
  have hlow := Real.one_sub_inv_le_log_of_pos htpos
  have hpoly : -t - 3 * t^2 ≤ Real.log (1-t) := by linarith
  calc
    _ = -t - 3 * t^2 := by dsimp [t]; ring
    _ ≤ _ := hpoly

private noncomputable def oddPrimeProduct (n : ℕ) : ℝ :=
  ∏ p ∈ (primesUpTo n).filter (fun p => 3 ≤ p), (1 - 2 / (p : ℝ))

private theorem odd_prime_product_lower :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 3 ≤ n →
      c / (Real.log n)^2 ≤ oddPrimeProduct n := by
  obtain ⟨C, hC, hMertens⟩ := mertensSecond
  let K : ℝ := ∑' p : ℕ, 1 / (p : ℝ)^2
  let A : ℝ := -2 * (mertensSecondConstant + C / Real.log 3) - 12 * K
  refine ⟨Real.exp A, Real.exp_pos _, fun n hn => ?_⟩
  let s := (primesUpTo n).filter (fun p => 3 ≤ p)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_cmp : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hlog : 0 < Real.log n := hlog3.trans_le hlog_cmp
  have hreciprocal : (∑ p ∈ s, 1 / (p : ℝ)) ≤
      Real.log (Real.log n) + mertensSecondConstant + C / Real.log 3 := by
    have hsubset : s ⊆ primesUpTo n := filter_subset _ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun (p : ℕ) _ _ => show 0 ≤ 1 / (p : ℝ) by positivity)
    have h := hMertens (n : ℝ) (by linarith)
    rw [Nat.floor_natCast] at h
    have hCdiv := div_le_div_of_nonneg_left hC.le hlog3 hlog_cmp
    unfold primeReciprocalSum at h
    linarith [le_trans (le_abs_self _) h]
  have hsum_square : (∑ p ∈ s, 1 / (p : ℝ)^2) ≤ K := by
    exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum _
      (fun _ _ => by positivity)
  have hpos : ∀ p ∈ s, 0 < 1 - 2 / (p : ℝ) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
    exact sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))
  have hprod : 0 < oddPrimeProduct n := Finset.prod_pos hpos
  have hbound : A - 2 * Real.log (Real.log n) ≤ Real.log (oddPrimeProduct n) := by
    change _ ≤ Real.log (∏ p ∈ s, (1 - 2 / (p : ℝ)))
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    calc
      _ ≤ -2 * (∑ p ∈ s, 1 / (p : ℝ)) - 12 * (∑ p ∈ s, 1 / (p : ℝ)^2) := by
        dsimp [A]
        linarith
      _ = ∑ p ∈ s, (-(2 / (p : ℝ)) - 12 / (p : ℝ)^2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun _ hp => log_two_root_factor (mem_filter.mp hp).2
  have h := Real.exp_le_exp.mpr hbound
  rw [Real.exp_log hprod, Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hlog,
    ← pow_two] at h
  exact h

private theorem volume_ge_product {n z : ℕ} (hn : 64 ≤ n) (he : Even n) (hz : z ≤ n) :
    ((FareyLateReduction.middleInterval n).card : ℝ) * ((1 / 2 : ℝ) * oddPrimeProduct n) ≤
      FareyLateReduction.sieveVolume n z := by
  let P := primesUpTo n
  let T := n.primeFactors
  let U := ((Icc 2 z).filter Nat.Prime).filter fun p => ¬p ∣ n
  let f : ℕ → ℝ := fun p => if p ∣ n then 1 - 1/(p:ℝ) else 1 - 2/(p:ℝ)
  let g : ℕ → ℝ := fun p => if p = 2 then 1/2 else 1 - 2/(p:ℝ)
  have h2 : 2 ∣ n := even_iff_two_dvd.mp he
  have hT : T ⊆ P := fun p hp => mem_primesUpTo.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hU : U ⊆ P := fun p hp => mem_primesUpTo.mpr
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, ((mem_Icc.mp (mem_filter.mp
      (mem_filter.mp hp).1).1).2).trans hz⟩
  have hdisj : Disjoint T U := Finset.disjoint_left.mpr
    fun _ ht hu => (mem_filter.mp hu).2 (Nat.dvd_of_mem_primeFactors ht)
  have hTprod : (∏ p ∈ T, f p) = ∏ p ∈ T, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    simp [f, Nat.dvd_of_mem_primeFactors hp, one_div]
  have hUprod : (∏ p ∈ U, f p) = ∏ p ∈ U, (1 - 2 / (p : ℝ)) := by
    exact Finset.prod_congr rfl fun p hp => by simp [f, (mem_filter.mp hp).2]
  have hbase : (∏ p ∈ P, g p) = (1/2:ℝ) * oddPrimeProduct n := by
    have htwo : 2 ∈ P := mem_primesUpTo.mpr ⟨Nat.prime_two, by omega⟩
    have hrest : P.erase 2 = P.filter (fun p => 3 ≤ p) := by
      ext p
      simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨hne, hp⟩
        have hp2 := (mem_primesUpTo.mp hp).1.two_le
        exact ⟨hp, by omega⟩
      · rintro ⟨hp, hp3⟩
        exact ⟨by omega, hp⟩
    have hg : g 2 = (1/2 : ℝ) := by simp [g]
    rw [← Finset.mul_prod_erase P g htwo, hrest, hg]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by simp [g, (show p ≠ 2 by
      have := (mem_filter.mp hp).2
      omega)]
  have hf {p : ℕ} (hp : p ∈ P) : 0 ≤ g p ∧ g p ≤ f p ∧ f p ≤ 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesUpTo.mp hp).1.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    by_cases h : p = 2
    · subst p
      norm_num [g, f, h2]
    · have hdiv : 2 / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr hp2
      have hinv : (0 : ℝ) ≤ 1 / p := by positivity
      have hge : (1 : ℝ) / p ≤ 2 / p := div_le_div_of_nonneg_right (by norm_num) hp0.le
      rw [show g p = 1 - 2 / (p : ℝ) by simp [g, h]]
      by_cases hdvd : p ∣ n
      · rw [show f p = 1 - 1 / (p : ℝ) by simp [f, hdvd]]
        exact ⟨sub_nonneg.mpr hdiv, sub_le_sub_left hge _, sub_le_self _ hinv⟩
      · rw [show f p = 1 - 2 / (p : ℝ) by simp [f, hdvd]]
        exact ⟨sub_nonneg.mpr hdiv, le_rfl, sub_le_self _ (by positivity)⟩
  have hprod : (1 / 2 : ℝ) * oddPrimeProduct n ≤ (∏ p ∈ T ∪ U, f p) := by
    rw [← hbase]
    calc
      _ ≤ ∏ p ∈ P, f p := Finset.prod_le_prod₀ (fun p hp => (hf hp).1) fun p hp => (hf hp).2.1
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_le_one₀ (union_subset hT hU)
        · exact fun p hp => (hf hp).1.trans (hf hp).2.1
        · exact fun p hp _ => (hf hp).2.2
  rw [Finset.prod_union hdisj, hTprod, hUprod] at hprod
  have htot : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ T, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using h
  unfold FareyLateReduction.sieveVolume
  rw [htot]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  calc
    _ ≤ ((FareyLateReduction.middleInterval n).card : ℝ) *
        ((∏ p ∈ T, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ U, (1 - 2 / (p : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = _ := by
      change _ = _ * (_ * _) / _ * (∏ p ∈ U, _)
      field_simp

theorem sieveVolume_lower :
    ∃ c > (0 : ℝ), ∀ n z : ℕ, 64 ≤ n → Even n → z ≤ n →
      c * (n : ℝ) / (Real.log n)^2 ≤ FareyLateReduction.sieveVolume n z := by
  obtain ⟨c, hc, hlower⟩ := odd_prime_product_lower
  refine ⟨c/8, by positivity, fun n z hn he hz => ?_⟩
  have hsize : (n : ℝ)/4 ≤ (FareyLateReduction.middleInterval n).card := by
    rw [FareyLateReduction.middleInterval, Nat.card_Icc]
    have hm : n ≤ 4 * (2*n/3 + 1 - (n+2)/3) := by omega
    have h := (show (n : ℝ) ≤ 4 * ((2*n/3 + 1 - (n+2)/3 : ℕ) : ℝ) by exact_mod_cast hm)
    linarith
  have h := hlower n (by omega)
  have hn0 : 0 ≤ (n : ℝ) / 4 := by positivity
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  calc
    _ = ((n : ℝ)/4) * ((1/2:ℝ) * (c/(Real.log n)^2)) := by ring
    _ ≤ ((FareyLateReduction.middleInterval n).card : ℝ) * ((1/2:ℝ) * oddPrimeProduct n) := by
      refine mul_le_mul hsize (mul_le_mul_of_nonneg_left h (by norm_num)) ?_ (Nat.cast_nonneg _)
      positivity
    _ ≤ _ := volume_ge_product hn he hz

end FareyLateVolumeLower
end HighLabelCutPart11

section HighLabelCutPart12
open Finset FareyBrun FareyPureEndpoint FareyPureEndpointLimit
open FareyPureCofactor FareyPureBilinearLane FareyPurePrimeProximity

namespace FareyPureProximityCount

noncomputable section
open scoped Classical

def orderedClosePairs (n cap : ℕ) (η : ℝ) : Finset ℕ :=
  (bothSemiprimes n (cubeCut n)).filter fun m =>
    m.minFac ≤ cap ∧ (n-m).minFac ≤ cap ∧ m.minFac < (n-m).minFac ∧
      ((n-m).minFac:ℝ) ≤ (m.minFac:ℝ)*(n:ℝ)^η

def equalLeastPrimePairs (n : ℕ) : Finset ℕ :=
  (bothSemiprimes n (cubeCut n)).filter fun m => m.minFac = (n-m).minFac

def closePairs (n cap : ℕ) (η : ℝ) : Finset ℕ :=
  (bothSemiprimes n (cubeCut n)).filter fun m =>
    m.minFac ≤ cap ∧ (n-m).minFac ≤ cap ∧
      ((n-m).minFac:ℝ) ≤ (m.minFac:ℝ)*(n:ℝ)^η ∧
      (m.minFac:ℝ) ≤ ((n-m).minFac:ℝ)*(n:ℝ)^η

def laneVolumeCoefficient (U : ℕ) : ℝ := 16 * Real.exp (12*(U:ℝ)+tiltError 0)

theorem orderedPrimeLanes_card_le (n cutoff cap : ℕ) (η : ℝ) :
    (orderedPrimeLanes n cutoff cap η).card ≤ cap*cap := by
  have hsub : primesBetween cutoff cap ⊆ Icc 1 cap := by
    intro p hp
    obtain ⟨hI,hprime⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans hprime.two_le, (mem_Ioc.mp hI).2⟩
  have hc : (primesBetween cutoff cap).card ≤ cap := by
    simpa [Nat.card_Icc] using card_le_card hsub
  exact (card_filter_le _ _).trans (by rw [card_product]; exact Nat.mul_le_mul hc hc)

theorem orderedClosePairs_volume_upper (n cap U : ℕ) (η : ℝ)
    (hn : 64 ≤ n) (he : Even n) (hcap : cap*cap ≤ n)
    (hU : 2 ≤ U) (hz : 2 ≤ cut n U) (hzcut : cut n U ≤ cubeCut n) :
    ((orderedClosePairs n cap η).card : ℝ) ≤
      laneVolumeCoefficient U * mainTerm n n.sqrt * orderedLaneMass n (cubeCut n) cap η +
      ((cap*cap : ℕ) : ℝ)*((cut n U ^ 16 : ℕ) : ℝ)^2 := by
  let T := orderedPrimeLanes n (cubeCut n) cap η
  let lanes := fun pr : ℕ × ℕ => semiprimeProductLane n ((n+2)/3) (2*n/3) pr.1 pr.2 (cubeCut n)
  have hsub : orderedClosePairs n cap η ⊆ T.biUnion lanes := by
    intro m hm
    obtain ⟨hboth,hpCap,hrCap,hlt,hratio⟩ := mem_filter.mp hm
    obtain ⟨hwindow,hp,hr⟩ := mem_filter.mp hboth
    have hpMem : m.minFac ∈ primesBetween (cubeCut n) cap :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.1,hpCap⟩,hp.2.1⟩
    have hrMem : (n-m).minFac ∈ primesBetween (cubeCut n) cap :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr.1,hrCap⟩,hr.2.1⟩
    apply mem_biUnion.mpr
    refine ⟨(m.minFac,(n-m).minFac), mem_filter.mpr ⟨mem_product.mpr ⟨hpMem,hrMem⟩,hlt,hratio⟩, ?_⟩
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨hwindow,Nat.minFac_dvd m,Nat.minFac_dvd (n-m)⟩,hp,hr⟩
  have hcard : ((orderedClosePairs n cap η).card : ℝ) ≤ ∑ pr ∈ T, ((lanes pr).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  let E := ((cut n U ^ 16 : ℕ) : ℝ)^2
  have hsum :
      (∑ pr ∈ T, ((lanes pr).card:ℝ)) ≤ ∑ pr ∈ T,
        (laneVolumeCoefficient U * mainTerm n n.sqrt * (1/((pr.1:ℝ)*pr.2)) + E) := by
    apply sum_le_sum
    intro pr hpr
    obtain ⟨hprod,hlt,_⟩ := mem_filter.mp hpr
    obtain ⟨hp,hr⟩ := mem_product.mp hprod
    obtain ⟨hpI,hpPrime⟩ := mem_filter.mp hp
    obtain ⟨hrI,hrPrime⟩ := mem_filter.mp hr
    obtain ⟨hpLo,hpHi⟩ := mem_Ioc.mp hpI
    obtain ⟨hrLo,hrHi⟩ := mem_Ioc.mp hrI
    have h := semiprimeProductLane_volume_upper n ((n+2)/3) (2*n/3) pr.1 pr.2 (cubeCut n) U
      hn he (by omega) hpPrime hrPrime (ne_of_lt hlt)
      ((Nat.mul_le_mul hpHi hrHi).trans hcap) hU hz hzcut hpLo hrLo
    simpa only [lanes, E, laneVolumeCoefficient, mul_one_div] using h
  have hcount : (T.card:ℝ) ≤ ((cap*cap : ℕ) : ℝ) := by
    exact_mod_cast orderedPrimeLanes_card_le n (cubeCut n) cap η
  refine hcard.trans (hsum.trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) _

private theorem window_reflect {n m : ℕ} (hm : m ∈ window n) : n-m ∈ window n := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hm
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem window_le {n m : ℕ} (hm : m ∈ window n) : m ≤ n := by
  have ht : m ≤ 2*n/3 := (mem_Icc.mp hm).2
  omega

theorem closePairs_card_le (n cap : ℕ) (η : ℝ) :
    (closePairs n cap η).card ≤ 2*(orderedClosePairs n cap η).card +
      (equalLeastPrimePairs n).card := by
  let reverseOrder := (closePairs n cap η).filter fun m => (n-m).minFac < m.minFac
  have hcover : closePairs n cap η ⊆ (orderedClosePairs n cap η ∪ reverseOrder) ∪ equalLeastPrimePairs n := by
    intro m hm
    obtain ⟨hboth,hmCap,hrCap,hratio,_⟩ := mem_filter.mp hm
    rcases lt_trichotomy m.minFac (n-m).minFac with hlt | heq | hgt
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hboth,hmCap,hrCap,hlt,hratio⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hboth,heq⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,hgt⟩))
  have hreflect : reverseOrder.card ≤ (orderedClosePairs n cap η).card := by
    apply card_le_card_of_injOn (fun m : ℕ => n-m)
    · intro m hm
      obtain ⟨hclose,hgt⟩ := mem_filter.mp hm
      obtain ⟨hboth,hmCap,hrCap,_,hratio⟩ := mem_filter.mp hclose
      obtain ⟨hwindow,hp,hr⟩ := mem_filter.mp hboth
      have hback : n-(n-m)=m := by have := window_le hwindow; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨window_reflect hwindow,hr,hback.symm ▸ hp⟩,
        hrCap,hback.symm ▸ hmCap,hback.symm ▸ hgt,hback.symm ▸ hratio⟩
    · intro a ha b hb hab
      have han := window_le (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
      have hbn := window_le (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
      change n-a = n-b at hab
      omega
  have hu := card_union_le (orderedClosePairs n cap η ∪ reverseOrder) (equalLeastPrimePairs n)
  have hv := card_union_le (orderedClosePairs n cap η) reverseOrder
  have hw := card_le_card hcover
  omega

private theorem largePrimeFactors_card_le_two (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.filter fun p => cubeCut n < p).card ≤ 2 := by
  let T := n.primeFactors.filter fun p => cubeCut n < p
  by_contra! h
  change 2 < T.card at h
  obtain ⟨s,hs,hsCard⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
  have hl : (cubeCut n+1)^3 ≤ ∏ p ∈ s, p := by
    calc
      _ = ∏ _p ∈ s, (cubeCut n+1) := by rw [prod_const, hsCard]
      _ ≤ _ := Finset.prod_le_prod fun p hp => (mem_filter.mp (hs hp)).2
  have hdvd : (∏ p ∈ s, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p : ℕ => p)
      (fun _ hp => (mem_filter.mp (hs hp)).1)).trans
      (Nat.prod_primeFactors_dvd n)
  have hc : n < (cubeCut n+1)^3 :=
    (FareyLateReduction.cubeCutoff_lt n _).mp (by change cubeCut n < cubeCut n+1; omega)
  exact (not_lt_of_ge (hl.trans (Nat.le_of_dvd hn hdvd))) hc

theorem equalLeastPrimePairs_card_le (n : ℕ) (hn : 0 < n) :
    (equalLeastPrimePairs n).card ≤ 2*(n/(cubeCut n+1)+1) := by
  let T := n.primeFactors.filter fun p => cubeCut n < p
  let lanes := fun p : ℕ => productLane n ((n+2)/3) (2*n/3) p p
  have hsub : equalLeastPrimePairs n ⊆ T.biUnion lanes := by
    intro m hm
    obtain ⟨hboth,heq⟩ := mem_filter.mp hm
    obtain ⟨hwindow,hleft,hright⟩ := mem_filter.mp hboth
    have hlane : m ∈ lanes m.minFac :=
      mem_filter.mpr ⟨hwindow,Nat.minFac_dvd m,heq.symm ▸ Nat.minFac_dvd (n-m)⟩
    have hdvd := diagonal_lane_forces_dvd (by omega : 2*n/3 ≤ n) hlane
    have hprime := Nat.mem_primeFactors.mpr ⟨hleft.2.1,hdvd,hn.ne'⟩
    exact mem_biUnion.mpr ⟨m.minFac,mem_filter.mpr ⟨hprime,hleft.1⟩,hlane⟩
  calc
    _ ≤ ∑ p ∈ T, (lanes p).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ T, (n/(cubeCut n+1)+1) := by
      refine sum_le_sum fun p hp => (card_diagonal_lane_le n ((n+2)/3) (2*n/3) p (by omega)).trans ?_
      exact Nat.succ_le_succ (Nat.div_le_div_left (mem_filter.mp hp).2 (by omega))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (largePrimeFactors_card_le_two n hn)

end

end FareyPureProximityCount
end HighLabelCutPart12

section HighLabelCutPart13
open Filter Finset Real FareyBrun FareyPureEndpoint FareyPureEndpointLimit
open FareyPureFixedPowerEndpoint FareyPureFixedPowerBand FareyPurePrimeProximity
open FareyPureProximityCount
open scoped Topology

namespace FareyPurePowerSeparation

noncomputable section
open scoped Classical

private theorem powerCap_le_sqrt (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hn : 1 ≤ n) :
    powerCap n δ ≤ n.sqrt := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [powerCap, ←nat_floor_real_sqrt_eq_nat_sqrt, sqrt_eq_rpow]
  exact Nat.floor_mono (rpow_le_rpow_of_exponent_le hnR (by linarith))

private theorem close_sieve_remainder (n U : ℕ) (δ : ℝ) (hn : 1 ≤ n)
    (hUδ : 32/(U:ℝ) ≤ δ) :
    ((powerCap n δ*powerCap n δ : ℕ) : ℝ)*((cut n U ^ 16 : ℕ):ℝ)^2 ≤
      (n:ℝ)^(1-δ) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0:ℝ) < n := by linarith
  have hcap : (powerCap n δ:ℝ) ≤ (n:ℝ)^(1/2-δ) := Nat.floor_le (rpow_nonneg hnR.le _)
  have hcap2 : ((powerCap n δ*powerCap n δ : ℕ) : ℝ) ≤ (n:ℝ)^(1-2*δ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (n:ℝ)^(1/2-δ)*(n:ℝ)^(1/2-δ) := mul_le_mul hcap hcap (by positivity) (by positivity)
      _ = _ := by rw [←rpow_add hnR]; congr 1; ring
  have hz : (cut n U:ℝ) ≤ (n:ℝ)^(1/(U:ℝ)) := Nat.floor_le (rpow_nonneg hnR.le _)
  have hz32 : ((cut n U ^ 16 : ℕ):ℝ)^2 ≤ (n:ℝ)^(32/(U:ℝ)) := by
    calc
      _ = ((cut n U : ℕ):ℝ)^32 := by push_cast; ring
      _ ≤ ((n:ℝ)^(1/(U:ℝ)))^32 := pow_le_pow_left₀ (by positivity) hz 32
      _ = _ := by rw [←rpow_natCast, ←rpow_mul hnR.le]; push_cast; congr 1; ring
  calc
    _ ≤ (n:ℝ)^(1-2*δ)*(n:ℝ)^(32/(U:ℝ)) := mul_le_mul hcap2 hz32 (by positivity) (by positivity)
    _ = (n:ℝ)^(1-2*δ+32/(U:ℝ)) := by rw [rpow_add hnR]
    _ ≤ _ := rpow_le_rpow_of_exponent_le hn1 (by linarith)

private theorem equalLeastPrimePairs_power_upper (n : ℕ) (δ : ℝ)
    (hn : 1 ≤ n) (hδ : δ < 1/10) :
    ((equalLeastPrimePairs n).card:ℝ) ≤ 4*(n:ℝ)^(1-δ) := by
  have hn0 : 0 < n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0:ℝ) < n := by linarith
  have hroot : (n:ℝ)^(1/3:ℝ) ≤ ((cubeCut n+1 : ℕ):ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hpos : (0:ℝ) < ((cubeCut n+1 : ℕ):ℝ) := by positivity
  have hmul : ((n/(cubeCut n+1):ℕ):ℝ)*((cubeCut n+1 : ℕ):ℝ) ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (cubeCut n+1)
  have hquo : ((n/(cubeCut n+1):ℕ):ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by
    calc
      _ ≤ (n:ℝ)/((cubeCut n+1:ℕ):ℝ) := (le_div_iff₀ hpos).mpr hmul
      _ ≤ (n:ℝ)/(n:ℝ)^(1/3:ℝ) :=
        div_le_div_of_nonneg_left hnR.le (rpow_pos_of_pos hnR _) hroot
      _ = _ := by nth_rw 1 [←rpow_one (n:ℝ)]; rw [←rpow_sub hnR]; norm_num
  have hpow : (n:ℝ)^(2/3:ℝ) ≤ (n:ℝ)^(1-δ) :=
    rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hone : 1 ≤ (n:ℝ)^(1-δ) := one_le_rpow hn1 (by linarith)
  have hcard := (show ((equalLeastPrimePairs n).card:ℝ) ≤
      ((2*(n/(cubeCut n+1)+1):ℕ):ℝ) by exact_mod_cast equalLeastPrimePairs_card_le n hn0)
  push_cast [Nat.cast_add, Nat.cast_mul] at hcard
  linarith only [hcard,hquo,hpow,hone]

private theorem eventually_power_loss_le (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → 6*(n:ℝ)^(1-δ) ≤ ε*mainTerm n n.sqrt := by
  obtain ⟨c,hc,hfloor⟩ := FareyLateVolumeLower.sieveVolume_lower
  have ht : Tendsto (fun x : ℝ => log x / x^(δ/2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity : 0 < δ/2)).tendsto_div_nhds_zero
  have htNat := ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hratio : Tendsto (fun n : ℕ => (log (n:ℝ)/(n:ℝ)^(δ/2))^2) atTop (𝓝 0) := by
    simpa using htNat.pow 2
  have hsmall := hratio.eventually (eventually_le_nhds (show 0 < ε*c/6 by positivity))
  filter_upwards [eventually_ge_atTop 64,hsmall] with n hn hsmall
  intro he
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
  have hpow2 : ((n:ℝ)^(δ/2))^2 = (n:ℝ)^δ := by
    rw [←rpow_natCast, ←rpow_mul hnR.le]
    push_cast
    congr 1
    ring
  have hrewrite : (log (n:ℝ)/(n:ℝ)^(δ/2))^2 = (log (n:ℝ))^2/(n:ℝ)^δ := by
    rw [div_pow, hpow2]
  rw [hrewrite] at hsmall
  have hx := (div_le_iff₀ (rpow_pos_of_pos hnR δ)).mp hsmall
  have hpow : (n:ℝ)^δ*(n:ℝ)^(1-δ) = n := by
    rw [←rpow_add hnR, show δ+(1-δ) = 1 by ring, rpow_one]
  have hb : 6*(n:ℝ)^(1-δ) * (log (n:ℝ))^2 ≤ ε*(c*(n:ℝ)) := by
    calc
      _ = (6*(log (n:ℝ))^2)*(n:ℝ)^(1-δ) := by ring
      _ ≤ (ε*c*(n:ℝ)^δ)*(n:ℝ)^(1-δ) := mul_le_mul_of_nonneg_right (by linarith only [hx]) (by positivity)
      _ = _ := by rw [mul_assoc, hpow]; ring
  have hscale : (c*(n:ℝ))/(log (n:ℝ))^2 ≤ mainTerm n n.sqrt :=
    hfloor n n.sqrt hn he (Nat.sqrt_le_self n)
  calc
    _ ≤ ε*(c*(n:ℝ)/(log (n:ℝ))^2) := by
      rw [←mul_div_assoc]
      exact (le_div_iff₀ (sq_pos_of_pos hlog)).mpr hb
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale hε.le

def insufficientlySeparatedPairs (n cap : ℕ) (η : ℝ) : Finset ℕ :=
  (bothSemiprimes n (cubeCut n)).filter fun m =>
    cap < m.minFac ∨ cap < (n-m).minFac ∨
      ((n-m).minFac:ℝ) ≤ (m.minFac:ℝ)*(n:ℝ)^η ∧
      (m.minFac:ℝ) ≤ ((n-m).minFac:ℝ)*(n:ℝ)^η

set_option maxHeartbeats 1200000 in
/-- A fixed power separation of the smaller factors costs an arbitrarily small
proportion of the terminal sieve volume. -/
theorem power_separation_loss (ε : ℝ) (hε : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ δ < 1/10 ∧ 0 < η ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ((insufficientlySeparatedPairs n (powerCap n δ) η).card:ℝ) ≤
        ε*mainTerm n n.sqrt := by
  obtain ⟨δ,hδ,hδsmall,N,_,hendpoint⟩ := fixed_power_endpoint_negligible (ε/2) (by positivity)
  obtain ⟨U0,hU0⟩ := exists_nat_gt (32/δ)
  let U := max 2 U0
  have hU : 2 ≤ U := le_max_left _ _
  have hUpos : (0:ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hUδ : 32/(U:ℝ) ≤ δ := by
    have hUcmp : (U0:ℝ) ≤ U := by exact_mod_cast (le_max_right 2 U0)
    have h := (div_lt_iff₀ hδ).mp (hU0.trans_le hUcmp)
    exact (div_le_iff₀ hUpos).mpr (by linarith)
  let M := laneVolumeCoefficient U
  have hM : 0 < M := by unfold M laneVolumeCoefficient; positivity
  let η := ε/(48*M)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨δ,η,hδ,hδsmall,hη,?_⟩
  have hmass := eventually_orderedLaneMass_le η hη.le (3*η) (by positivity)
  have herr := eventually_power_loss_le δ (ε/4) hδ (by positivity)
  have hcut : Tendsto (fun n : ℕ => cut n U) atTop atTop := by
    exact tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (show 0 < 1/(U:ℝ) by positivity)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [eventually_ge_atTop 64,eventually_ge_atTop N,hmass,herr,tendsto_atTop.mp hcut 2]
    with n hn hnN hmass herr hz
  intro he
  let cap := powerCap n δ
  have hn1 : 1 ≤ n := by omega
  have hcap : cap ≤ n.sqrt := powerCap_le_sqrt n δ hδ.le hn1
  have hcap2 : cap*cap ≤ n := (Nat.mul_le_mul hcap hcap).trans (Nat.sqrt_le n)
  have hzcut : cut n U ≤ cubeCut n := by
    have hU32 : 3 ≤ U := by
      have hUcmp : (U0:ℝ) ≤ U := by exact_mod_cast (le_max_right 2 U0)
      have h := (div_lt_iff₀ hδ).mp (hU0.trans_le hUcmp)
      by_contra! hlt
      have hUle : (U:ℝ) ≤ 3 := by exact_mod_cast (show U ≤ 3 by omega)
      nlinarith [mul_le_mul_of_nonneg_left hUle hδ.le]
    apply Nat.floor_mono
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hU32)
  have hround := close_sieve_remainder n U δ hn1 hUδ
  have hdiag := equalLeastPrimePairs_power_upper n δ hn1 hδsmall
  have hvolume : 0 ≤ mainTerm n n.sqrt := mainTerm_nonneg _ _
  have hordered := orderedClosePairs_volume_upper n cap U η hn he hcap2 hU hz hzcut
  have hmain := mul_le_mul_of_nonneg_left (hmass cap hcap) (mul_nonneg hM.le hvolume)
  have hcoeff : M * mainTerm n n.sqrt * (3*η+3*η) = (ε/8)*mainTerm n n.sqrt := by
    unfold η
    field_simp [hM.ne']
    ring
  rw [hcoeff] at hmain
  have hpair := (show ((closePairs n cap η).card:ℝ) ≤
    2*((orderedClosePairs n cap η).card:ℝ) + ((equalLeastPrimePairs n).card:ℝ) by
      exact_mod_cast closePairs_card_le n cap η)
  have hclose : ((closePairs n cap η).card:ℝ) ≤ (ε/2)*mainTerm n n.sqrt := by
    change ((orderedClosePairs n cap η).card:ℝ) ≤
      M*mainTerm n n.sqrt*orderedLaneMass n (cubeCut n) cap η +
      ((cap*cap:ℕ):ℝ)*((cut n U^16:ℕ):ℝ)^2 at hordered
    change ((cap*cap:ℕ):ℝ)*((cut n U^16:ℕ):ℝ)^2 ≤ (n:ℝ)^(1-δ) at hround
    have he := herr he
    linarith only [hpair,hordered,hmain,hround,hdiag,he]
  have hsub : insufficientlySeparatedPairs n cap η ⊆ endpointPairs n (cubeCut n) cap ∪ closePairs n cap η := by
    intro m hm
    obtain ⟨hboth, hpm | hrm | hratio⟩ := mem_filter.mp hm
    · exact mem_union_left _ (mem_filter.mpr ⟨hboth,Or.inl hpm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hboth,Or.inr hrm⟩)
    · by_cases hd : cap < m.minFac ∨ cap < (n-m).minFac
      · exact mem_union_left _ (mem_filter.mpr ⟨hboth,hd⟩)
      · obtain ⟨hp,hr⟩ := not_or.mp hd
        exact mem_union_right _ (mem_filter.mpr ⟨hboth,le_of_not_gt hp,le_of_not_gt hr,hratio⟩)
  have hc : ((insufficientlySeparatedPairs n cap η).card:ℝ) ≤
      ((endpointPairs n (cubeCut n) cap).card:ℝ) + ((closePairs n cap η).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  exact hc.trans (by linarith only [hendpoint n hnN he,hclose])

end

end FareyPurePowerSeparation
end HighLabelCutPart13

noncomputable section
theorem Conjectures.Cuts.Taskb3d1bc1b78ae4a9632051af5 : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℝ → ℝ → Finset ℕ := fun (x6 : ℕ) (x7 x8 : ℝ) => {x9 ∈ x3 x6 | x5 x6 x7 < x9.minFac ∨ x5 x6 x7 < (x6 - x9).minFac ∨ (↑(x6 - x9).minFac : ℝ) ≤ (↑x9.minFac : ℝ) * (↑x6 : ℝ) ^ x8 ∧ (↑x9.minFac : ℝ) ≤ (↑(x6 - x9).minFac : ℝ) * (↑x6 : ℝ) ^ x8}; ∃ (x7 : ℝ) (x8 : ℝ), (0 : ℝ) < x7 ∧ x7 < (1 / 10 : ℝ) ∧ (0 : ℝ) < x8 ∧ ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → (↑(x6 x10 x7 x8).card : ℝ) ≤ (1 / 1000 : ℝ) * x4 x10) := by
  dsimp only
  obtain ⟨δ, η, hδ, hδ', hη, hn⟩ :=
    FareyPurePowerSeparation.power_separation_loss (1 / 1000) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hn
  refine ⟨δ, η, hδ, hδ', hη, N, fun n hn he => ?_⟩
  convert hN n hn he using 1 <;>
    simp only [FareyPurePowerSeparation.insufficientlySeparatedPairs,
      FareyPureEndpoint.bothSemiprimes, FareyPureEndpoint.semiprimeAbove,
      FareyPureEndpointLimit.cubeCut, FareyPureFixedPowerBand.powerCap,
      FareyBrun.mainTerm, FareyBrun.scale, FareyBrun.good, FareyBrun.primes, FareyBrun.window]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  congr
end
