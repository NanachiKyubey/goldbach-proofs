import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

namespace Task5921Aux

section
open Finset Goldbach.OrderTail Goldbach.BinarySieve

/-- Romanov-type mean value of the local factor over exponent gaps divisible by `K`. Adapted from
the unrestricted mean in `Conjectures.Goldbach.BinaryShiftShortMixedEnergy`. -/
theorem meanK : ∃ C : ℝ, 0 < C ∧ ∀ K L : ℕ, 2 ≤ K →
    (∑ h ∈ (Icc 1 L).filter (fun h => K ∣ h), Goldbach.ShortShift.A h) ≤
      C * (Real.log (2 * (K : ℝ)) / K) * L := by
  classical
  obtain ⟨Kc, hKc, hcomp⟩ := compare
  obtain ⟨Cg, hCg, hgen⟩ := generic
  obtain ⟨Ae, hAe, heul⟩ := euler_bound
  refine ⟨Kc * (Ae + Cg), by positivity, ?_⟩
  intro K L hK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let S := (Icc 1 (2 ^ L)).filter (fun d => Squarefree d ∧ 0 < ord d)
  let v (d h : ℕ) : ℝ := if ord d ∣ h then 1 / (d : ℝ) else 0
  have hr (h : ℕ) (hh : h ∈ Icc 1 L) :
      (∏ p ∈ primes h, (1 + 1 / (p : ℝ))) ≤ ∑ d ∈ S, v d h := by
    rw [prod_one_add]
    let f := fun (a : Finset ℕ) => ∏ p ∈ a, p
    have hprime (a : Finset ℕ) (ha : a ∈ (primes h).powerset) (p : ℕ) (hp : p ∈ a) : p.Prime :=
      Nat.prime_of_mem_primeFactors (mem_filter.mp ((mem_powerset.mp ha) hp)).1
    have hf (a : Finset ℕ) (ha : a ∈ (primes h).powerset) : (f a).primeFactors = a :=
      Nat.primeFactors_prod (hprime a ha)
    have hm : 0 < (2 ^ h - 1 : ℕ) := by
      have hpos : 0 < h := (mem_Icc.mp hh).1
      have hh' : 1 < (2 : ℕ) ^ h := Nat.one_lt_pow hpos.ne' (by decide)
      omega
    have facts (a : Finset ℕ) (ha : a ∈ (primes h).powerset) : f a ∈ S ∧ ord (f a) ∣ h := by
      have hsq : Squarefree (f a) := by
        have hf' : ∏ p ∈ (f a).primeFactors, p = f a := by rw [hf a ha]
        simpa only [hf'] using Nat.squarefree_prod_primeFactors (f a)
      have hdvd : f a ∣ 2 ^ h - 1 := by
        calc f a ∣ ∏ p ∈ (2 ^ h - 1 : ℕ).primeFactors, p :=
               prod_dvd_prod_of_subset a _ _
                (fun _ hp => (mem_filter.mp ((mem_powerset.mp ha) hp)).1)
             _ ∣ _ := Nat.prod_primeFactors_dvd _
      have hmod : 1 ≡ 2 ^ h [MOD f a] :=
        (Nat.modEq_iff_dvd' (by have := Nat.two_pow_pos h; omega)).mpr hdvd
      have hpow : (2 : ZMod (f a)) ^ h = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
      have hord : ord (f a) ∣ h := orderOf_dvd_of_pow_eq_one hpow
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩, hsq, ?_⟩, hord⟩
      · exact (Nat.le_of_dvd hm hdvd).trans
          ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hh).2))
      · by_contra! hz
        have := (show ord (f a) = 0 by omega) ▸ hord
        simp at this
        have hpos := (mem_Icc.mp hh).1
        omega
    apply sum_le_sum_of_injOn f
    · intro a ha b hb hab
      exact (hf a ha).symm.trans ((congrArg Nat.primeFactors hab).trans (hf b hb))
    · intro d hd
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
      exact (facts a ha).1
    · intro a ha
      have he : ((f a : ℕ) : ℝ) = ∏ p ∈ a, (p : ℝ) := by simp [f]
      simp only [v, ite_eq_left (facts a ha).2, he, one_div, prod_inv_distrib, le_refl]
    · intro d _ _
      dsimp only [v]
      split <;> positivity
  let u (d : ℕ) : ℝ := 1 / ((d : ℝ) * (max K (ord d) : ℕ))
  have col (d : ℕ) (hd : d ∈ S) :
      (∑ h ∈ (Icc 1 L).filter (fun h => K ∣ h), v d h) ≤ (L : ℝ) * u d := by
    obtain ⟨hd1, _, hord⟩ := mem_filter.mp hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd1).1
    have e1 : (∑ h ∈ (Icc 1 L).filter (fun h => K ∣ h), v d h) =
        (((Icc 1 L).filter (fun h => Nat.lcm K (ord d) ∣ h)).card : ℝ) * (1 / (d : ℝ)) := by
      simp only [v, ← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
      congr 3
      ext h
      simp only [mem_filter, Nat.lcm_dvd_iff]
    rw [e1, multiples]
    have hlcm : max K (ord d) ≤ Nat.lcm K (ord d) := max_le
      (Nat.le_of_dvd (Nat.lcm_pos (by omega) hord) (Nat.dvd_lcm_left _ _))
      (Nat.le_of_dvd (Nat.lcm_pos (by omega) hord) (Nat.dvd_lcm_right _ _))
    have hmax : (0 : ℝ) < ((max K (ord d) : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < K) (le_max_left _ _)
    have h2 : ((L / Nat.lcm K (ord d) : ℕ) : ℝ) ≤ (L : ℝ) / ((max K (ord d) : ℕ) : ℝ) :=
      Nat.cast_div_le.trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg L) hmax (by exact_mod_cast hlcm))
    calc _ ≤ ((L : ℝ) / ((max K (ord d) : ℕ) : ℝ)) * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by simp only [u]; field_simp
  have hu : (∑ d ∈ S, u d) ≤ (Ae + Cg) * (Real.log (2 * (K : ℝ)) / K) := by
    rw [← sum_filter_add_sum_filter_not S (fun d => ord d ≤ K)]
    have low : (∑ d ∈ S.filter (fun d => ord d ≤ K), u d) ≤ Ae * Real.log (2 * (K : ℝ)) / K := by
      have h1 := reciprocal_divisors (S.filter (fun d => ord d ≤ K)) (common K) (common_pos _)
        (fun d hd => by
          obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
          obtain ⟨_, hsq, ho⟩ := mem_filter.mp hd1
          exact ⟨hsq, dvd_common ho hd2⟩)
      have h2 := h1.trans (heul K hK)
      calc _ ≤ ∑ d ∈ S.filter (fun d => ord d ≤ K), (1 / (d : ℝ)) / K := by
            apply sum_le_sum
            intro d hd
            have hm : max K (ord d) = K := max_eq_left (mem_filter.mp hd).2
            simp only [u, hm]
            rw [div_div]
        _ ≤ _ := by rw [← sum_div]; exact div_le_div_of_nonneg_right h2 hK0.le
    have high : (∑ d ∈ S.filter (fun d => ¬ ord d ≤ K), u d) ≤ Cg * Real.log (2 * (K : ℝ)) / K := by
      refine le_trans (le_of_eq (sum_congr rfl fun d hd => ?_))
        (hgen K (S.filter (fun d => ¬ ord d ≤ K)) hK (fun d hd => ?_))
      · have hm : max K (ord d) = ord d :=
          max_eq_right (by have := (mem_filter.mp hd).2; omega)
        simp only [u, hm]
      · obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
        exact ⟨(mem_filter.mp hd1).2.1, by omega⟩
    calc _ ≤ _ := add_le_add low high
      _ = _ := by ring
  have hm : (∑ h ∈ (Icc 1 L).filter (fun h => K ∣ h), ∏ p ∈ primes h, (1 + 1 / (p : ℝ))) ≤
      (L : ℝ) * ((Ae + Cg) * (Real.log (2 * (K : ℝ)) / K)) := by
    calc _ ≤ ∑ h ∈ (Icc 1 L).filter (fun h => K ∣ h), ∑ d ∈ S, v d h :=
          sum_le_sum fun h hh => hr h (mem_filter.mp hh).1
      _ = ∑ d ∈ S, ∑ h ∈ (Icc 1 L).filter (fun h => K ∣ h), v d h := sum_comm
      _ ≤ ∑ d ∈ S, (L : ℝ) * u d := sum_le_sum col
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
  calc _ ≤ ∑ h ∈ (Icc 1 L).filter (fun h => K ∣ h), Kc * ∏ p ∈ primes h, (1 + 1 / (p : ℝ)) :=
        sum_le_sum fun h _ => hcomp h
    _ ≤ Kc * ((L : ℝ) * ((Ae + Cg) * (Real.log (2 * (K : ℝ)) / K))) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hm hKc.le
    _ = _ := by ring
end

section
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337 Finset Filter
open Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg

noncomputable section

/-- Two-residue sieve along a progression `b + Q m`. -/
def apSieve (d b Q T P : ℕ) (he : 2 ∣ d) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (range T) (fun m => (b + Q * m) * (b + Q * m - d)) P hP
    (goldbachSieveDensity d) (goldbachSieveDensity_isMultiplicative d)
    (fun p hp _ => goldbachSieveDensity_prime_pos d p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one d p hp (fun _ => he))

theorem ap_remainder (d b Q T P j : ℕ) (he : 2 ∣ d) (hP : Squarefree P) [NeZero j]
    (hbd : d ≤ b) (hQ : Q.Coprime j) :
    |(apSieve d b Q T P he hP).rem j| ≤ goldbachSieveRootCount d j := by
  classical
  let pr : ZMod j → Prop := fun y =>
    ((b : ZMod j) + Q * y) * ((d : ZMod j) - (b + Q * y)) = 0
  have hf : (range T).filter (fun m => j ∣ (b + Q * m) * (b + Q * m - d)) =
      (Ico 0 (0 + T)).filter (fun m : ℕ => pr (m : ZMod j)) := by
    rw [zero_add, ← range_eq_Ico]
    apply filter_congr
    intro m _
    have hd : d ≤ b + Q * m := hbd.trans (Nat.le_add_right _ _)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hd]
    simp only [pr, Nat.cast_add, Nat.cast_mul]
    constructor <;> intro h <;> linear_combination -h
  have hu : IsUnit (Q : ZMod j) := (ZMod.isUnit_iff_coprime Q j).mpr hQ
  have hcard : (univ.filter pr).card =
      (univ.filter (fun x : ZMod j => x * ((d : ZMod j) - x) = 0)).card := by
    refine Finset.card_bij (fun y _ => (b : ZMod j) + Q * y) ?_ ?_ ?_
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    · intro y _ z _ h
      exact hu.mul_left_cancel (add_left_cancel h)
    · intro x hx
      obtain ⟨w, hw⟩ := hu
      refine ⟨(↑w⁻¹ : ZMod j) * (x - b), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have : (b : ZMod j) + Q * ((↑w⁻¹ : ZMod j) * (x - b)) = x := by
          rw [← hw, ← mul_assoc, Units.mul_inv]; ring
        simp only [pr, this]
        exact (mem_filter.mp hx).2
      · rw [← hw, ← mul_assoc, Units.mul_inv]; ring
  unfold apSieve
  rw [PrimePairSieve.imageSieve_rem, hf, card_range]
  have h := zmod_predicate_Ico_discrepancy j pr 0 T
  rw [hcard, ← goldbachSieveRootCount_eq_filter_card] at h
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using h

theorem ap_sifted (d b Q T P z : ℕ) (he : 2 ∣ d) (hP : Squarefree P) (hz : 1 ≤ z)
    (hbd : d ≤ b) (hQ : Q.Coprime P) :
    (((range T).filter (fun m => P.Coprime ((b + Q * m) * (b + Q * m - d)))).card : ℝ) ≤
      (T : ℝ) / GoldbachSelberg.denominator d P z + (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 := by
  let s := apSieve d b Q T P he hP
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator d P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro l hl
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have h := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro a ha c hc
    change a ∈ P.divisors at ha
    change c ∈ P.divisors at hc
    let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    let : NeZero c := ⟨(Nat.pos_of_mem_divisors hc).ne'⟩
    let : NeZero (a.lcm c) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne c)⟩
    have ha' := goldbachSieveRootCount_le_two_pow d a
      (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
    have hc' := goldbachSieveRootCount_le_two_pow d c
      (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hc))
    have hl : a.lcm c ∣ P :=
      Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hc)
    calc
      _ ≤ (goldbachSieveRootCount d (a.lcm c) : ℝ) :=
        ap_remainder d b Q T P _ he hP hbd (hQ.coprime_dvd_right hl)
      _ ≤ _ := by
        exact_mod_cast (goldbachSieveRootCount_lcm_le d a c).trans (Nat.mul_le_mul ha' hc'))
  rw [hnorm] at h
  have hs : s.siftedSum = _ := PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  rw [hs] at h
  have hm : s.totalMass = T := by change ((range T).card : ℝ) = T; simp
  rwa [hm] at h

/-- Removing the primes of `R` from the sieve costs at most the Euler factor at `R`. -/
theorem denominator_split (d P R z : ℕ) (he : 2 ∣ d) (hP : Squarefree P) (hR : R ∣ P)
    (hRd : ∀ p, p.Prime → p ∣ R → p ∣ d) :
    GoldbachSelberg.denominator d P z ≤
      (∏ p ∈ R.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * GoldbachSelberg.denominator d (P / R) z := by
  let s := GoldbachSelberg.sieve d P he hP
  have hsp : s.prodPrimes = P := rfl
  have hR' : R ∣ s.prodPrimes := hR
  have hPR : Squarefree (P / R) := hP.squarefree_of_dvd (Nat.div_dvd_of_dvd hR)
  have hd1 := SelbergOptimal.normalizer_decompose s z hR'
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator d P z :=
    GoldbachSelberg.normalizer_eq_denominator d P z he hP
  rw [hnorm] at hd1
  have hpos : ∀ l, l ∣ P → 0 < s.selbergTerms l := fun l hl => s.selbergTerms_pos hl
  have hden : GoldbachSelberg.denominator d (P / R) z =
      ∑ t ∈ (P / R).divisors, if t ≤ z then s.selbergTerms t else 0 := by
    unfold GoldbachSelberg.denominator
    apply sum_congr rfl
    intro t _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hfac : (∑ e ∈ R.divisors, s.selbergTerms e) =
      ∏ p ∈ R.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [SelbergOptimal.sum_selbergTerms_divisors s hR', BoundingSieve.selbergTerms_apply]
    have hnu : s.nu R ≠ 0 := s.nu_ne_zero hR'
    rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ hnu]
    apply prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := hRd p hpp (Nat.dvd_of_mem_primeFactors hp)
    have : s.nu p = (p : ℝ)⁻¹ := by
      change goldbachSieveDensity d p = _
      rw [goldbachSieveDensity_prime d p hpp, ite_eq_left hpd, one_div]
    rw [this]
  rw [hd1, hden, ← hfac, sum_mul]
  apply sum_le_sum
  intro e hee
  have he0 : 0 < e := Nat.pos_of_mem_divisors hee
  have heP : e ∣ P := (Nat.dvd_of_mem_divisors hee).trans hR
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have htP : t ∣ P := (Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hR)
  by_cases h1 : e * t ≤ z
  · have h2 : t ≤ z := (Nat.le_mul_of_pos_left t he0).trans h1
    rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h1]
    apply mul_nonneg (hpos e heP).le
    split_ifs
    · exact (hpos t htP).le
    · exact le_rfl

theorem ap_raw (d b Q T y P : ℕ) (hQ : 0 < Q) (hbd : d ≤ b) (hP : P ∣ primorial y) :
    (((range T).filter (fun m => Nat.Prime (b + Q * m) ∧ Nat.Prime (b + Q * m - d))).card : ℝ) ≤
    (((range T).filter (fun m => P.Coprime ((b + Q * m) * (b + Q * m - d)))).card : ℝ) + y := by
  let S := (range T).filter (fun m => Nat.Prime (b + Q * m) ∧ Nat.Prime (b + Q * m - d))
  have split := card_filter_add_card_filter_not (fun m => b + Q * m - d ≤ y) (s := S)
  have small : (S.filter (fun m => b + Q * m - d ≤ y)).card ≤ y := by
    have h := card_le_card_of_injOn (s := S.filter (fun m => b + Q * m - d ≤ y)) (t := Icc 1 y)
      (fun m => b + Q * m - d) (by
        intro m hm
        exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).2.2.one_le, (mem_filter.mp hm).2⟩)
      (by
        intro m _ u _ h
        change b + Q * m - d = b + Q * u - d at h
        have : Q * m = Q * u := by omega
        exact Nat.eq_of_mul_eq_mul_left hQ this)
    simpa using h
  have big : S.filter (fun m => ¬ b + Q * m - d ≤ y) ⊆
      (range T).filter (fun m => P.Coprime ((b + Q * m) * (b + Q * m - d))) := by
    intro m hm
    obtain ⟨hm, hy⟩ := mem_filter.mp hm
    obtain ⟨hmem, h₁, h₂⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hmem, Nat.Coprime.coprime_dvd_left hP ?_⟩
    exact (h₁.coprime_iff_not_dvd.mpr
      (fun hd => by have := h₁.dvd_primorial_iff.mp hd; omega)).symm.mul_right
      (h₂.coprime_iff_not_dvd.mpr (fun hd => hy (h₂.dvd_primorial_iff.mp hd))).symm
  exact_mod_cast (show S.card ≤
      ((range T).filter (fun m => P.Coprime ((b + Q * m) * (b + Q * m - d)))).card + y by
    have hb := card_le_card big
    omega)

/-- The part of the primorial supported on primes dividing `Q`. -/
def pPart (y Q : ℕ) : ℕ := ∏ p ∈ y.primesLE.filter (fun p => p ∣ Q), p

theorem pairsAP : ∃ N : ℕ, ∀ T ≥ N, ∀ Q d b : ℕ, 0 < Q → 0 < d → 2 ∣ d → d ≤ b →
    (∀ p, p.Prime → p ∣ Q → p ∣ d) →
    (((range T).filter (fun m => Nat.Prime (b + Q * m) ∧ Nat.Prime (b + Q * m - d))).card : ℝ)
      * (Real.log T) ^ 2 ≤ 4114 * (T : ℝ) * ((Q : ℝ) / Q.totient) * singular d := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp scales
  refine ⟨max N 2, ?_⟩
  intro T hT Q d b hQ hd he hbd hQd
  have h2 : 2 ≤ T := (le_max_right ..).trans hT
  obtain ⟨y, hy, hlog, herr⟩ := hN T ((le_max_left ..).trans hT)
  set R := pPart y Q with hRdef
  have hprim : ∀ p ∈ y.primesLE.filter (fun p => p ∣ Q), p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hRf : R.primeFactors = y.primesLE.filter (fun p => p ∣ Q) := Nat.primeFactors_prod hprim
  have hRP : R ∣ primorial y := by
    rw [hRdef, pPart, ← Nat.prod_primeFactors_of_squarefree (squarefree_primorial y),
      primeFactors_primorial]
    exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hsqP : Squarefree (primorial y / R) :=
    (squarefree_primorial y).squarefree_of_dvd (Nat.div_dvd_of_dvd hRP)
  have hcop : Q.Coprime (primorial y / R) := by
    rw [Nat.coprime_comm]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpQ hpP => ?_)
    have hpy : p ∣ primorial y := hpP.trans (Nat.div_dvd_of_dvd hRP)
    have hpR : p ∣ R := by
      refine Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨?_, hpQ⟩)
      have := hp.dvd_primorial_iff.mp hpy
      exact Nat.mem_primesLE.mpr ⟨this, hp⟩
    have hsq := squarefree_primorial y
    have : p * p ∣ primorial y := by
      conv_rhs => rw [← Nat.mul_div_cancel' hRP]
      exact mul_dvd_mul hpR hpP
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
  have hz : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  let D := GoldbachSelberg.denominator d (primorial y) (y ^ 8)
  let D' := GoldbachSelberg.denominator d (primorial y / R) (y ^ 8)
  have hD' : 0 < D' := GoldbachSelberg.denominator_pos d _ he hsqP hz
  have hR0 : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hprim p hp).ne_zero
  have hRQ : ∀ p ∈ R.primeFactors, p ∈ Q.primeFactors := fun p hp => by
    rw [hRf] at hp
    exact Nat.mem_primeFactors.mpr ⟨hprim p hp, (mem_filter.mp hp).2, hQ.ne'⟩
  have hsplit : D ≤ (∏ p ∈ R.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * D' :=
    denominator_split d (primorial y) R (y ^ 8) he (squarefree_primorial y) hRP
      (fun p hp hpR => hQd p hp (Nat.dvd_of_mem_primeFactors
        (hRQ p (Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0⟩))))
  have hfpos : ∀ p : ℕ, p.Prime → 0 < 1 - (p : ℝ)⁻¹ := fun p hp => by
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    linarith
  have heuler : (∏ p ∈ R.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ≤ (Q : ℝ) / Q.totient := by
    have h1 : (∏ p ∈ R.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) ≤
        ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
      apply Finset.prod_le_prod_of_subset_of_one_le₀ hRQ
      · intro p hp
        exact (inv_pos.mpr (hfpos p (Nat.prime_of_mem_primeFactors hp))).le
      · intro p hp _
        have h0 := hfpos p (Nat.prime_of_mem_primeFactors hp)
        rw [one_le_inv₀ h0]
        have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
        linarith
    refine h1.trans (le_of_eq ?_)
    have h2 := Nat.totient_eq_mul_prod_factors Q
    have h3 : (Q.totient : ℝ) = Q * ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have h4 := congrArg (Rat.cast : ℚ → ℝ) h2
      push_cast at h4
      exact h4
    have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    rw [prod_inv_distrib, h3, div_mul_eq_div_div, div_self hQr, one_div]
  set G : ℝ := (Q : ℝ) / Q.totient with hG
  have hG1 : 1 ≤ G := by
    rw [hG, one_le_div (by exact_mod_cast Nat.totient_pos.mpr hQ)]
    exact_mod_cast Nat.totient_le Q
  have hDG : D ≤ G * D' := hsplit.trans (mul_le_mul_of_nonneg_right heuler hD'.le)
  have hsing := singular_one_le d
  have hL : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hDen : (Real.log T) ^ 2 ≤ 4096 * singular d * D := by
    have hsq := pow_le_pow_left₀ hL.le hlog 2
    have hEu := euler_mass d y he hd
    have hcut := retained d y he hy
    change _ ≤ 2 * singular d * mass d y at hEu
    change mass d y ≤ 2 * D at hcut
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := singular d) (by linarith)]
  have hDen' : (Real.log T) ^ 2 ≤ 4096 * singular d * (G * D') :=
    hDen.trans (mul_le_mul_of_nonneg_left hDG (by linarith))
  have hmain : ((T : ℝ) / D') * (Real.log T) ^ 2 ≤ 4096 * (T : ℝ) * G * singular d := by
    calc _ ≤ ((T : ℝ) / D') * (4096 * singular d * (G * D')) :=
          mul_le_mul_of_nonneg_left hDen' (by positivity)
         _ = _ := by field_simp
  have hs := ap_sifted d b Q T (primorial y / R) (y ^ 8) he hsqP hz hbd hcop
  have hr := (ap_raw d b Q T y (primorial y / R) hQ hbd (Nat.div_dvd_of_dvd hRP)).trans
    (add_le_add_left hs (y : ℝ))
  have hK := mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.log T))
  have hGs : 1 ≤ G * singular d := one_le_mul_of_one_le_of_one_le hG1 hsing
  have hhs := mul_le_mul_of_nonneg_left hGs (Nat.cast_nonneg (α := ℝ) T)
  nlinarith only [hmain, hK, herr, hhs,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (sq_nonneg (Real.log T))]

end
end

section
open Finset Filter Topology

/-- Primes in a progression in a proportional window. -/
theorem primes_window (Q : ℕ) (hQ : 0 < Q) (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) :
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ r < Q, r.Coprime Q →
      k * Y / (4 * Q.totient * Real.log Y) ≤
        (((Ioc Y ⌊(1 + k) * (Y : ℝ)⌋₊).filter (fun p => p.Prime ∧ p ≡ r [MOD Q])).card : ℝ) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have hφ : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have single : ∀ r : ℕ, r.Coprime Q → ∀ᶠ Y : ℕ in atTop,
      k * Y / (4 * Q.totient * Real.log Y) ≤
        (((Ioc Y ⌊(1 + k) * (Y : ℝ)⌋₊).filter (fun p => p.Prime ∧ p ≡ r [MOD Q])).card : ℝ) := by
    intro r hr
    set S : ℝ → ℝ := fun x => ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ r [MOD Q], Real.log p with hS
    have hlim : Tendsto (fun x : ℝ => S x / x) atTop (𝓝 ((Q.totient : ℝ)⁻¹)) :=
      Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hr
    have h1 : Tendsto (fun x : ℝ => S ((1 + k) * x) / ((1 + k) * x)) atTop
        (𝓝 ((Q.totient : ℝ)⁻¹)) :=
      hlim.comp (tendsto_id.const_mul_atTop (by linarith))
    have h2 : Tendsto (fun x : ℝ => (1 + k) * (S ((1 + k) * x) / ((1 + k) * x)) - S x / x) atTop
        (𝓝 ((1 + k) * (Q.totient : ℝ)⁻¹ - (Q.totient : ℝ)⁻¹)) := (h1.const_mul _).sub hlim
    have hlt : k / 2 * (Q.totient : ℝ)⁻¹ < (1 + k) * (Q.totient : ℝ)⁻¹ - (Q.totient : ℝ)⁻¹ := by
      have : 0 < (Q.totient : ℝ)⁻¹ := by positivity
      nlinarith
    have hev := (h2.eventually (lt_mem_nhds hlt)).natCast_atTop
    filter_upwards [hev, eventually_ge_atTop 3] with Y hY hY3
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hY3' : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
    set Z := ⌊(1 + k) * (Y : ℝ)⌋₊ with hZ
    have hYZ : Y ≤ Z := Nat.le_floor (by nlinarith)
    have hdiff : S ((1 + k) * Y) - S Y =
        ∑ p ∈ Ioc Y Z with p.Prime ∧ p ≡ r [MOD Q], Real.log p := by
      simp only [hS, Nat.floor_natCast]
      rw [sum_filter, sum_filter, sum_filter]
      have hcons := Finset.sum_Ioc_consecutive
        (fun p : ℕ => if p.Prime ∧ p ≡ r [MOD Q] then Real.log p else 0) (Nat.zero_le Y) hYZ
      linarith
    have hbig : k / 2 * (Q.totient : ℝ)⁻¹ * Y < S ((1 + k) * Y) - S Y := by
      have e1 : (1 + k) * (S ((1 + k) * Y) / ((1 + k) * Y)) - S Y / Y =
          (S ((1 + k) * Y) - S Y) / Y := by
        have : (1 + k) ≠ 0 := by linarith
        field_simp
      rw [e1, lt_div_iff₀ hY0] at hY
      exact hY
    have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
    have hup : (∑ p ∈ Ioc Y Z with p.Prime ∧ p ≡ r [MOD Q], Real.log p) ≤
        (((Ioc Y Z).filter (fun p => p.Prime ∧ p ≡ r [MOD Q])).card : ℝ) * (2 * Real.log Y) := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      obtain ⟨hp1, hp2, _⟩ := mem_filter.mp hp
      have hpZ : (p : ℝ) ≤ (1 + k) * Y := by
        have : (p : ℝ) ≤ Z := by exact_mod_cast (mem_Ioc.mp hp1).2
        exact this.trans (Nat.floor_le (by positivity))
      calc Real.log p ≤ Real.log ((Y : ℝ) ^ 2) := by
            apply Real.log_le_log (by exact_mod_cast hp2.pos)
            nlinarith
        _ = 2 * Real.log Y := by rw [Real.log_pow]; norm_num
    rw [← hdiff] at hup
    rw [div_le_iff₀ (by positivity)]
    have h3 : k / 2 * Y ≤ (((Ioc Y Z).filter (fun p => p.Prime ∧ p ≡ r [MOD Q])).card : ℝ) *
        (2 * Real.log Y) * Q.totient := by
      have h4 := (hbig.trans_le hup).le
      have h5 := mul_le_mul_of_nonneg_right h4 hφ.le
      have h6 : k / 2 * (Q.totient : ℝ)⁻¹ * Y * Q.totient = k / 2 * Y := by
        field_simp
      rw [h6] at h5
      exact h5
    linarith
  have hall : ∀ᶠ Y : ℕ in atTop, ∀ r ∈ range Q, r.Coprime Q →
      k * Y / (4 * Q.totient * Real.log Y) ≤
        (((Ioc Y ⌊(1 + k) * (Y : ℝ)⌋₊).filter (fun p => p.Prime ∧ p ≡ r [MOD Q])).card : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro r _
    by_cases hr : r.Coprime Q
    · filter_upwards [single r hr] with Y hY _ using hY
    · exact Eventually.of_forall fun Y h => absurd h hr
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hall
  exact ⟨Y₀, fun Y hY r hr hc => hY₀ Y hY r (mem_range.mpr hr) hc⟩

/-- Primes have density zero. -/
theorem primes_sparse (ε : ℝ) (hε : 0 < ε) : ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
    (((range (2 * Y)).filter Nat.Prime).card : ℝ) ≤ ε * Y := by
  have h0 : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / x) atTop (𝓝 0) := by
    have h := Nat.isEquivalent_primeCounting
    have h1 : (fun x : ℝ => x / Real.log x) =o[atTop] (fun x : ℝ => x) := by
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [eventually_gt_atTop 0] with x hx h0
        exact absurd h0 hx.ne')]
      have : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
        Real.tendsto_log_atTop.inv_tendsto_atTop
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      field_simp
    exact (h.isBigO.trans_isLittleO h1).tendsto_div_nhds_zero
  have h1 : ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) / x < ε / 2 :=
    h0.eventually (gt_mem_nhds (by linarith))
  have h2 : Tendsto (fun Y : ℕ => 2 * (Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ((h2.eventually h1).and (eventually_ge_atTop 1))
  refine ⟨Y₀, fun Y hY => ?_⟩
  obtain ⟨h3, hY1⟩ := hY₀ Y hY
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY1
  rw [div_lt_iff₀ (by linarith)] at h3
  have h4 : ⌊2 * (Y : ℝ)⌋₊ = 2 * Y := by
    have : (2 * (Y : ℝ)) = ((2 * Y : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  rw [h4] at h3
  have h5 : ((range (2 * Y)).filter Nat.Prime).card ≤ Nat.primeCounting (2 * Y) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    exact card_le_card (filter_subset_filter _ (range_mono (by omega)))
  have h6 : (((range (2 * Y)).filter Nat.Prime).card : ℝ) ≤ Nat.primeCounting (2 * Y) := by
    exact_mod_cast h5
  linarith
end

section

open Finset Filter

/-- Classes killed by the Fermat factors: a prime value forces a bounded remainder. -/
theorem killed (J e n : ℕ) (he : ¬ 2 ^ J ∣ e + 1)
    (hn : 2 ^ 2 ^ J - 1 ∣ 2 * n + 1) (hen : 2 ^ e ≤ n) (hp : (n - 2 ^ e).Prime) :
    n - 2 ^ e ≤ 2 ^ 2 ^ J - 1 := by
  obtain ⟨j, o, ho, heq⟩ := Nat.exists_eq_two_pow_mul_odd (n := e + 1) (by omega)
  have hjJ : j < J := by
    by_contra hc
    exact he (heq ▸ ((pow_dvd_pow 2 (not_lt.mp hc)).mul_right o))
  set F := 2 ^ 2 ^ j + 1 with hF
  have h1 : F ∣ 2 ^ (e + 1) + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ j) 1 ho
    rw [one_pow, ← pow_mul, ← heq] at this
    exact this
  have hM0 : 0 < 2 ^ 2 ^ J - 1 := by
    have : 1 < 2 ^ 2 ^ J := Nat.one_lt_pow (by positivity) (by norm_num)
    omega
  have h2 : F ∣ 2 ^ 2 ^ J - 1 := by
    have hx : 2 ^ 2 ^ (j + 1) - 1 ∣ 2 ^ 2 ^ J - 1 := by
      have := Nat.sub_dvd_pow_sub_pow (2 ^ 2 ^ (j + 1)) 1 (2 ^ (J - (j + 1)))
      rw [one_pow, ← pow_mul, ← pow_add, show j + 1 + (J - (j + 1)) = J by omega] at this
      exact this
    refine dvd_trans ⟨2 ^ 2 ^ j - 1, ?_⟩ hx
    have h3 : 2 ^ 2 ^ (j + 1) = 2 ^ 2 ^ j * 2 ^ 2 ^ j := by rw [← pow_add, pow_succ]; ring_nf
    have h4 : 1 ≤ 2 ^ 2 ^ j := Nat.one_le_two_pow
    rw [h3, hF]
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h4
    rw [hx]
    have : (1 + x) * (1 + x) = 1 + (2 * x + x * x) := by ring
    rw [this, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring
  have h5 : F ∣ 2 * (n - 2 ^ e) := by
    have := (Nat.dvd_sub (h2.trans hn) h1)
    have e1 : 2 * n + 1 - (2 ^ (e + 1) + 1) = 2 * (n - 2 ^ e) := by rw [pow_succ]; omega
    rwa [e1] at this
  have hFodd : Nat.Coprime F 2 := by
    rw [Nat.coprime_two_right]
    refine Even.add_one ?_
    exact (Nat.even_pow.mpr ⟨even_two, by positivity⟩)
  have h6 : F ∣ n - 2 ^ e := hFodd.dvd_of_dvd_mul_left h5
  have hF1 : F ≠ 1 := by
    have : 0 < 2 ^ 2 ^ j := by positivity
    omega
  rw [← (hp.eq_one_or_self_of_dvd F h6).resolve_left hF1]
  exact Nat.le_of_dvd hM0 h2

/-- The modulus divides power differences along admissible exponents. -/
theorem mod_dvd (K e : ℕ) (h : K ∣ e) : 2 ^ K - 1 ∣ 2 ^ e - 1 := by
  obtain ⟨t, rfl⟩ := h
  have := Nat.sub_dvd_pow_sub_pow (2 ^ K) 1 t
  rwa [one_pow, ← pow_mul] at this

theorem unit_class (K e x : ℕ) (hK : 2 ≤ K) (he : 1 ≤ e) (hKe : K ∣ e + 1)
    (hx : x + 2 ^ e ≡ 2 ^ (K - 1) - 1 [MOD 2 * (2 ^ K - 1)]) :
    x.Coprime (2 * (2 ^ K - 1)) := by
  set M := 2 ^ K - 1 with hM
  have hpw : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ', show K - 1 + 1 = K by omega]
  have hge : 2 ≤ 2 ^ (K - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2a : 2 * (2 ^ (K - 1) - 1) + 1 = M := by omega
  have heven : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have heven' : 2 ∣ 2 ^ (K - 1) := dvd_pow_self 2 (by omega)
  refine Nat.coprime_of_dvd fun p hp hpx hpQ => ?_
  rcases (Nat.Prime.dvd_mul hp).mp hpQ with h | h
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst hp2
    have h1 : x + 2 ^ e ≡ 2 ^ (K - 1) - 1 [MOD 2] := hx.of_dvd (Dvd.intro _ rfl)
    have h2 : 2 ∣ x + 2 ^ e := dvd_add hpx heven
    have h3 : 2 ∣ 2 ^ (K - 1) - 1 := (h1.dvd_iff (dvd_refl 2)).mp h2
    omega
  · have h1 : x + 2 ^ e ≡ 2 ^ (K - 1) - 1 [MOD M] := hx.of_dvd (Dvd.intro_left _ rfl)
    have h2 : 2 * (x + 2 ^ e) + 1 ≡ 2 * (2 ^ (K - 1) - 1) + 1 [MOD M] :=
      (h1.mul_left 2).add_right 1
    rw [h2a] at h2
    have h3 : M ∣ 2 * (x + 2 ^ e) + 1 := (h2.dvd_iff (dvd_refl M)).mpr (dvd_refl M)
    have h4 : M ∣ 2 ^ (e + 1) - 1 := mod_dvd K (e + 1) hKe
    have h5 : M ∣ 2 * x + 2 := by
      have := Nat.dvd_sub h3 h4
      have e1 : 2 * (x + 2 ^ e) + 1 - (2 ^ (e + 1) - 1) = 2 * x + 2 := by
        have : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
        rw [pow_succ] at *
        omega
      rwa [e1] at this
    have h6 : p ∣ 2 * x + 2 := h.trans h5
    have h7 : p ∣ 2 := (Nat.dvd_add_right (hpx.mul_left 2)).mp h6
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h7
    subst hp2
    omega

theorem hit_bound : ∃ N : ℕ, ∀ K e f Y h : ℕ, 2 ≤ K → 1 ≤ e → e < f → K ∣ e + 1 → K ∣ f + 1 →
    2 ^ f + 2 * (2 ^ K - 1) ≤ Y → N ≤ h / (2 * (2 ^ K - 1)) →
    (((Ico Y (Y + h)).filter (fun n => n ≡ 2 ^ (K - 1) - 1 [MOD 2 * (2 ^ K - 1)] ∧
      (n - 2 ^ e).Prime ∧ (n - 2 ^ f).Prime)).card : ℝ) *
      (Real.log ((h / (2 * (2 ^ K - 1)) + 2 : ℕ) : ℝ)) ^ 2 ≤
    4114 * ((h / (2 * (2 ^ K - 1)) + 2 : ℕ) : ℝ) *
      (((2 * (2 ^ K - 1) : ℕ) : ℝ) / (2 * (2 ^ K - 1)).totient) *
      Goldbach.ShortShift.A (f - e) := by
  obtain ⟨N, hN⟩ := pairsAP
  refine ⟨N, ?_⟩
  intro K e f Y h hK he hef hKe hKf hY hNh
  set Q := 2 * (2 ^ K - 1) with hQdef
  set a := 2 ^ (K - 1) - 1 with ha
  set T := h / Q + 2 with hT
  have hpw : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ', show K - 1 + 1 = K by omega]
  have hge : 2 ≤ 2 ^ (K - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ0 : 0 < Q := by omega
  have haQ : a ≤ Q := by omega
  have haY : a ≤ Y := haQ.trans ((Nat.le_add_left _ _).trans hY)
  set k0 := (Y - a) / Q with hk0
  have hdm := Nat.div_add_mod (Y - a) Q
  have hml := Nat.mod_lt (Y - a) hQ0
  have hlow : 2 ^ f ≤ a + Q * k0 := by
    rw [← hk0] at hdm
    omega
  have hpef : 2 ^ e < 2 ^ f := Nat.pow_lt_pow_right (by norm_num) hef
  set d := 2 ^ f - 2 ^ e with hd
  set b := a + Q * k0 - 2 ^ e with hb
  have hd0 : 0 < d := by omega
  have hbd : d ≤ b := by omega
  have hgap : K ∣ f - e := by
    have := Nat.dvd_sub hKf hKe
    rwa [show f + 1 - (e + 1) = f - e by omega] at this
  have hdf : d = 2 ^ e * (2 ^ (f - e) - 1) := by
    rw [hd, Nat.mul_sub, Nat.mul_one, ← pow_add, show e + (f - e) = f by omega]
  have h2d : 2 ∣ d := hdf ▸ ((dvd_pow_self 2 (by omega : e ≠ 0)).mul_right _)
  have hQd : ∀ p, p.Prime → p ∣ Q → p ∣ d := by
    intro p hp hpQ
    rcases (Nat.Prime.dvd_mul hp).mp hpQ with h1 | h1
    · exact h1.trans h2d
    · rw [hdf]
      exact (h1.trans (mod_dvd K (f - e) hgap)).mul_left _
  have key := hN T (by omega) Q d b hQ0 hd0 h2d hbd hQd
  have hgapA : Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.singular d =
      Goldbach.ShortShift.A (f - e) := Goldbach.ShortShift.gap e f he hef
  rw [hgapA] at key
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) key
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun n => (n - a) / Q - k0) ?_ ?_)
  all_goals
    have hk : ∀ n, Y ≤ n → n ≡ a [MOD Q] → ∃ m, n = a + Q * (k0 + m) := by
      intro n hn hna
      have hdv : Q ∣ n - a := (Nat.modEq_iff_dvd' (haY.trans hn)).mp hna.symm
      obtain ⟨k, hk⟩ := hdv
      have hk0k : k0 ≤ k := by
        rw [hk0]
        calc (Y - a) / Q ≤ (n - a) / Q := Nat.div_le_div_right (by omega)
          _ = k := by rw [hk, Nat.mul_div_cancel_left _ hQ0]
      refine ⟨k - k0, ?_⟩
      rw [show k0 + (k - k0) = k by omega]
      have han : a ≤ n := haY.trans hn
      rw [← hk, Nat.add_sub_cancel' han]
    have hinv : ∀ m, (a + Q * (k0 + m) - a) / Q - k0 = m := by
      intro m
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hQ0, Nat.add_sub_cancel_left]
  · intro n hn
    obtain ⟨hn1, hna, hpe, hpf⟩ := mem_filter.mp (mem_coe.mp hn)
    obtain ⟨hnl, hnu⟩ := mem_Ico.mp hn1
    obtain ⟨m, rfl⟩ := hk n hnl hna
    refine mem_coe.mpr (mem_filter.mpr ?_)
    simp only [hinv]
    have hring : Q * (k0 + m) = Q * k0 + Q * m := by ring
    have hbm : b + Q * m = a + Q * (k0 + m) - 2 ^ e := by omega
    refine ⟨mem_range.mpr ?_, by rw [hbm]; exact hpe, ?_⟩
    · have h1 : Q * m < h + Q := by
        rw [← hk0] at hdm
        omega
      have h2 := Nat.div_add_mod h Q
      have h3 := Nat.mod_lt h hQ0
      have h4 : Q * m < Q * T := by
        have : Q * T = Q * (h / Q) + 2 * Q := by rw [hT]; ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h4
    · rw [hbm, show a + Q * (k0 + m) - 2 ^ e - d = a + Q * (k0 + m) - 2 ^ f by omega]
      exact hpf
  · intro n hn n' hn' hnn
    obtain ⟨hn1, hna, _⟩ := mem_filter.mp (mem_coe.mp hn)
    obtain ⟨hn1', hna', _⟩ := mem_filter.mp (mem_coe.mp hn')
    obtain ⟨m, rfl⟩ := hk n (mem_Ico.mp hn1).1 hna
    obtain ⟨m', rfl⟩ := hk n' (mem_Ico.mp hn1').1 hna'
    simp only [hinv] at hnn
    rw [hnn]

/-- Sum of the local factors over increasing pairs of admissible exponents. -/
theorem pair_mass (K L : ℕ) (F : ℕ → ℝ) (hF : ∀ h, 0 ≤ F h) (I : Finset ℕ)
    (hI : ∀ e ∈ I, 1 ≤ e ∧ e ≤ L ∧ K ∣ e + 1) :
    (∑ u ∈ Goldbach.ShortComb.increasing I, F (u.2 - u.1)) ≤
      (I.card : ℝ) * ∑ h ∈ (Icc 1 L).filter (fun h => K ∣ h), F h := by
  calc _ ≤ ∑ v ∈ I ×ˢ (Icc 1 L).filter (fun h => K ∣ h), F v.2 := by
        apply sum_le_sum_of_injOn (fun u : ℕ × ℕ => (u.1, u.2 - u.1))
        · intro u hu v hv he
          have ha := congrArg Prod.fst he
          have hb := congrArg Prod.snd he
          change u.1 = v.1 at ha
          change u.2 - u.1 = v.2 - v.1 at hb
          have h₁ := (mem_filter.mp hu).2
          have h₂ := (mem_filter.mp hv).2
          exact Prod.ext ha (by omega)
        · intro v hv
          obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
          obtain ⟨hm, hl⟩ := mem_filter.mp hu
          obtain ⟨ha, hb⟩ := mem_product.mp hm
          refine mem_product.mpr ⟨ha, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt hl,
            (Nat.sub_le ..).trans (hI _ hb).2.1⟩, ?_⟩⟩
          have := Nat.dvd_sub (hI _ hb).2.2 (hI _ ha).2.2
          rwa [show u.2 + 1 - (u.1 + 1) = u.2 - u.1 by omega] at this
        · intro _ _; exact le_rfl
        · intro _ _ _; apply hF
    _ = _ := by rw [sum_product]; simp

/-- First moment minus twice the number of coincidences bounds the uniqueness count. -/
theorem unique_lower (W I : Finset ℕ) (p : ℕ → ℕ → Prop) [∀ m, DecidablePred (p m)] :
    (∑ e ∈ I, (W.filter (fun m => p m e)).card) ≤
      (W.filter (fun m => (I.filter (p m)).card = 1)).card +
        2 * ∑ u ∈ Goldbach.ShortComb.increasing I,
          (W.filter (fun m => p m u.1 ∧ p m u.2)).card := by
  classical
  let b := fun u : ℕ × ℕ => fun m => if p m u.1 ∧ p m u.2 then 1 else 0
  have pt (m : ℕ) : (I.filter (p m)).card ≤
      (if (I.filter (p m)).card = 1 then 1 else 0) +
        2 * ∑ u ∈ Goldbach.ShortComb.increasing I, b u m := by
    let s := I.filter (p m)
    have he : (Goldbach.ShortComb.increasing I).filter (fun u => p m u.1 ∧ p m u.2) =
        Goldbach.ShortComb.increasing s := by
      ext u; simp [Goldbach.ShortComb.increasing, s]; tauto
    have hh : (∑ u ∈ Goldbach.ShortComb.increasing I, b u m) = s.card.choose 2 := by
      simp only [b, ← sum_filter, sum_const, smul_eq_mul, mul_one, he]
      exact card_product_filter_lt
    rw [hh]
    change s.card ≤ (if s.card = 1 then 1 else 0) + 2 * s.card.choose 2
    have hmul : s.card.choose 2 * 2 = s.card * (s.card - 1) := by
      have hn := Nat.descFactorial_eq_factorial_mul_choose s.card 2
      simpa [Nat.descFactorial_succ, Nat.factorial_succ, mul_comm, mul_left_comm] using hn.symm
    rcases Nat.lt_or_ge s.card 2 with hz | hz
    · have : s.card = 0 ∨ s.card = 1 := by omega
      rcases this with h | h <;> simp [h]
    · have : s.card ≤ s.card * (s.card - 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  calc (∑ e ∈ I, (W.filter (fun m => p m e)).card)
      = ∑ m ∈ W, (I.filter (p m)).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ m ∈ W, ((if (I.filter (p m)).card = 1 then 1 else 0) +
        2 * ∑ u ∈ Goldbach.ShortComb.increasing I, b u m) := sum_le_sum fun m _ => pt m
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_comm (s := W)]
        simp only [b, card_filter]

end

section

open Finset Filter Topology

theorem choose_scale (C η : ℝ) (hC : 0 < C) (hη : 0 < η) : ∃ J : ℕ, 1 ≤ J ∧
    C * (Real.log (2 * ((2 ^ J : ℕ) : ℝ)) / ((2 ^ J : ℕ) : ℝ)) ≤ η := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h1 : Tendsto (fun J : ℕ => 2 * (2 : ℝ) ^ J) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
  have h2 := (h0.comp h1).eventually (gt_mem_nhds (show (0 : ℝ) < η / (2 * C) by positivity))
  obtain ⟨J, hJ, hJ1⟩ := (h2.and (eventually_ge_atTop 1)).exists
  refine ⟨J, hJ1, ?_⟩
  simp only [Function.comp] at hJ
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  rw [div_lt_iff₀ (by positivity)] at hJ
  push_cast
  rw [← mul_div_assoc, div_le_iff₀ hp]
  have : η / (2 * C) * (2 * 2 ^ J) = η * 2 ^ J / C := by field_simp
  rw [this, lt_div_iff₀ hC] at hJ
  linarith

set_option maxHeartbeats 4000000 in
theorem core (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ Y h : ℕ, T ≤ Y → κ * Y ≤ h → h ≤ Y →
      c * Y ≤ (((Ico Y (Y + h)).filter (fun n => Odd n ∧
        ((Icc 1 (Nat.log 2 n)).filter (fun e => (n - 2 ^ e).Prime)).card = 1)).card : ℝ) := by
  classical
  obtain ⟨C, hC, hmean⟩ := meanK
  obtain ⟨J, hJ1, hJ⟩ := choose_scale C (κ / (16 * 131648)) hC (by positivity)
  set K := 2 ^ J with hKdef
  have hK2 : 2 ≤ K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ1
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  set Q := 2 * (2 ^ K - 1) with hQdef
  set a := 2 ^ (K - 1) - 1 with ha
  have hpw : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ', show K - 1 + 1 = K by omega]
  have hge : 2 ≤ 2 ^ (K - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ0 : 0 < Q := by omega
  have h2aM : 2 * a + 1 = 2 ^ K - 1 := by omega
  have haodd : Odd a := by
    have : Even (2 ^ (K - 1)) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact Nat.Even.sub_odd (by omega) this odd_one
  set φ : ℝ := (Q.totient : ℝ) with hφdef
  have hφ : 0 < φ := by rw [hφdef]; exact_mod_cast Nat.totient_pos.mpr hQ0
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  obtain ⟨N, hN⟩ := hit_bound
  obtain ⟨Y1, hY1⟩ := primes_window Q hQ0 (κ / 2) (by linarith) (by linarith)
  obtain ⟨Y2, hY2⟩ := primes_sparse (κ ^ 2 / (2304 * K * φ)) (by positivity)
  set S : ℝ := (Q + 4 + 6 * (Q + 1) * (256 * K * φ) + (N + 1) * Q) / κ + Real.exp (4 * K) with hS
  refine ⟨κ / (128 * K * φ), by positivity, max (max Y1 Y2) (⌈S ^ 2⌉₊ + 1), ?_⟩
  intro Y h hTY hh hhY
  have hYY1 : Y1 ≤ Y := (le_max_left _ _).trans ((le_max_left _ _).trans hTY)
  have hYY2 : Y2 ≤ Y := (le_max_right _ _).trans ((le_max_left _ _).trans hTY)
  have hYS : S ^ 2 ≤ Y := by
    have h1 : ⌈S ^ 2⌉₊ ≤ Y := by have := (le_max_right _ _).trans hTY; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hS1 : 1 ≤ S := by
    have h1 : 1 ≤ Real.exp (4 * K) := Real.one_le_exp (by positivity)
    have h2 : 0 ≤ (Q + 4 + 6 * (Q + 1) * (256 * K * φ) + (N + 1) * Q) / κ := by positivity
    rw [hS]; linarith
  set r : ℝ := Real.sqrt Y with hr
  have hYr : r * r = Y := Real.mul_self_sqrt (Nat.cast_nonneg Y)
  have hSr : S ≤ r := Real.le_sqrt_of_sq_le hYS
  have hr1 : 1 ≤ r := hS1.trans hSr
  have hr0 : 0 < r := by linarith
  have hκr : Q + 4 + 6 * (Q + 1) * (256 * K * φ) + (N + 1) * Q ≤ κ * r := by
    have h1 : (Q + 4 + 6 * (Q + 1) * (256 * K * φ) + (N + 1) * Q) / κ ≤ r := by
      have := Real.exp_pos (4 * (K : ℝ))
      rw [hS] at hSr; linarith
    rw [div_le_iff₀ hκ] at h1
    linarith
  have hpos1 : 0 ≤ 6 * ((Q : ℝ) + 1) * (256 * K * φ) := by positivity
  have hpos2 : 0 ≤ ((N : ℝ) + 1) * Q := by positivity
  have hκQ : (Q : ℝ) ≤ κ * r := by linarith
  have hκ4 : 4 ≤ κ * r := by linarith
  have hκB : 6 * ((Q : ℝ) + 1) * (256 * K * φ) ≤ κ * r := by linarith
  have hκN : ((N : ℝ) + 1) * Q ≤ κ * r := by linarith
  have hκrr : κ * r ≤ r := by nlinarith
  have hr4 : 4 ≤ r := hκ4.trans hκrr
  have hrY : 4 * r ≤ Y := by rw [← hYr]; nlinarith
  have hY0 : (0 : ℝ) < Y := by linarith
  set ℓ : ℝ := Real.log Y with hℓ
  have hlogr : Real.log r = ℓ / 2 := by rw [hr, Real.log_sqrt (Nat.cast_nonneg Y)]
  have hℓK : 4 * K ≤ ℓ := by
    have h1 : Real.exp (4 * K) ≤ Y := by
      have h2 : 0 ≤ (Q + 4 + 6 * (Q + 1) * (256 * K * φ) + (N + 1) * Q) / κ := by positivity
      have h3 : Real.exp (4 * K) ≤ r := by rw [hS] at hSr; linarith
      linarith
    rw [hℓ, Real.le_log_iff_exp_le hY0]
    exact h1
  have hℓ0 : 0 < ℓ := by linarith
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  -- the cut-off exponent
  set g := ⌊κ * (Y : ℝ) / 4⌋₊ with hg
  have hrg : r ≤ κ * Y / 4 := by rw [← hYr]; nlinarith
  have hg1 : 1 ≤ g := Nat.le_floor (by push_cast; linarith)
  have hgle : (g : ℝ) ≤ κ * Y / 4 := Nat.floor_le (by positivity)
  have hglt : κ * Y / 4 < g + 1 := Nat.lt_floor_add_one _
  set L0 := Nat.log 2 g with hL0
  have hpL0 : 2 ^ L0 ≤ g := Nat.pow_log_le_self 2 (by omega)
  have hpL0r : (2 : ℝ) ^ L0 ≤ κ * Y / 4 := by
    refine le_trans ?_ hgle
    exact_mod_cast hpL0
  have hpL1 : κ * Y / 4 < (2 : ℝ) ^ (L0 + 1) := by
    have h1 : g + 1 ≤ 2 ^ (L0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) g
    have h2 : ((g : ℝ) + 1) ≤ (2 : ℝ) ^ (L0 + 1) := by exact_mod_cast h1
    linarith
  have hκY : κ * Y ≤ Y := by nlinarith
  have hL0up : (L0 : ℝ) ≤ 2 * ℓ := by
    have h1 : (2 : ℝ) ^ L0 ≤ Y := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : (0 : ℝ) ≤ L0 := Nat.cast_nonneg _
    nlinarith
  have hL0lo : ℓ / 2 ≤ L0 + 1 := by
    have h1 : r ≤ (2 : ℝ) ^ (L0 + 1) := by linarith
    have h2 := Real.log_le_log hr0 h1
    rw [Real.log_pow, hlogr] at h2
    push_cast at h2
    have h3 : (0 : ℝ) ≤ L0 + 1 := by positivity
    nlinarith
  set I := (Icc 1 L0).filter (fun e => K ∣ e + 1) with hI
  have hImem : ∀ e ∈ I, 1 ≤ e ∧ e ≤ L0 ∧ K ∣ e + 1 := fun e he => by
    obtain ⟨h1, h2⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp h1).1, (mem_Icc.mp h1).2, h2⟩
  have hIcard : ℓ / (4 * K) ≤ I.card := by
    have h1 : (L0 + 1) / K ≤ I.card := by
      rw [← Goldbach.BinarySieve.multiples (L0 + 1) K]
      refine card_le_card_of_injOn (fun x => x - 1) ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp (mem_coe.mp hx)
        obtain ⟨hx3, hx4⟩ := mem_Icc.mp hx1
        have hKx : K ≤ x := Nat.le_of_dvd (by omega) hx2
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by simp only; omega, by simp only; omega⟩, ?_⟩)
        simp only
        rwa [show x - 1 + 1 = x by omega]
      · intro x hx x' hx' hxx
        have h3 := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hx)).1).1
        have h4 := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hx')).1).1
        simp only at hxx
        omega
    have h2 : L0 + 1 < K * ((L0 + 1) / K + 1) := Nat.lt_mul_div_succ _ (by omega)
    have h3 : L0 + 1 ≤ K * (I.card + 1) := h2.le.trans (Nat.mul_le_mul_left _ (by omega))
    have h4 : (L0 : ℝ) + 1 ≤ K * ((I.card : ℝ) + 1) := by exact_mod_cast h3
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set Wa := (Ico Y (Y + h)).filter (fun n => n ≡ a [MOD Q]) with hWa
  -- first moment
  have hfirst : ∀ e ∈ I, κ * Y / (8 * φ * ℓ) ≤
      ((Wa.filter (fun n => (n - 2 ^ e).Prime)).card : ℝ) := by
    intro e he
    obtain ⟨he1, he2, he3⟩ := hImem e he
    obtain ⟨r0, hr0Q, hr0x⟩ : ∃ r0, r0 < Q ∧ r0 ≡ a + (Q - 1) * 2 ^ e [MOD Q] :=
      ⟨_, Nat.mod_lt _ hQ0, Nat.mod_modEq _ _⟩
    have hshift : r0 + 2 ^ e ≡ a [MOD Q] := by
      have h1 : r0 + 2 ^ e ≡ a + (Q - 1) * 2 ^ e + 2 ^ e [MOD Q] := hr0x.add_right _
      have h2 : a + (Q - 1) * 2 ^ e + 2 ^ e = a + Q * 2 ^ e := by
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hQ0
        rw [hq, Nat.add_sub_cancel_left]; ring
      rw [h2] at h1
      have h3 : a + Q * 2 ^ e ≡ a + 0 [MOD Q] :=
        Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right _ _))
      exact h1.trans h3
    have hcop : r0.Coprime Q := unit_class K e r0 hK2 he1 he3 hshift
    have hw := hY1 Y hYY1 r0 hr0Q hcop
    have heq : κ / 2 * Y / (4 * Q.totient * Real.log Y) = κ * Y / (8 * φ * ℓ) := by
      rw [hφdef, hℓ]; ring
    rw [heq] at hw
    refine hw.trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun p => p + 2 ^ e) ?_ ?_))
    · intro p hp
      obtain ⟨hp1, hpp, hpm⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hp2, hp3⟩ := mem_Ioc.mp hp1
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩)
      · exact hp2.le.trans (Nat.le_add_right _ _)
      · have h1 : (p : ℝ) ≤ (1 + κ / 2) * Y := by
          have : (p : ℝ) ≤ ⌊(1 + κ / 2) * (Y : ℝ)⌋₊ := by exact_mod_cast hp3
          exact this.trans (Nat.floor_le (by positivity))
        have h2 : (2 : ℝ) ^ e ≤ κ * Y / 4 :=
          (pow_le_pow_right₀ (by norm_num) he2).trans hpL0r
        have h3 : 0 < κ * Y := by positivity
        have h4 : ((p + 2 ^ e : ℕ) : ℝ) < ((Y + h : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast h4
      · exact (hpm.add_right _).trans hshift
      · simp only [Nat.add_sub_cancel]; exact hpp
    · intro p _ p' _ hpp
      simp only at hpp
      omega
  -- second moment
  have hQY : 4 * (Q : ℝ) ≤ Y := by linarith
  have hhr : r ≤ h / Q := by
    rw [le_div_iff₀ hQr]
    have h1 : r * Q ≤ r * (κ * r) := mul_le_mul_of_nonneg_left hκQ hr0.le
    have h2 : r * (κ * r) = κ * Y := by rw [← hYr]; ring
    linarith
  set T' : ℕ := h / Q + 2 with hT'
  have hT'lo : r ≤ T' := by
    have h1 : h < Q * (h / Q + 1) := Nat.lt_mul_div_succ _ hQ0
    have h2 : (h : ℝ) ≤ Q * ((h / Q : ℕ) + 1) := by exact_mod_cast h1.le
    have h3 : (h : ℝ) / Q ≤ ((h / Q : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hQr]; linarith
    rw [hT']; push_cast
    push_cast at h3
    linarith
  have hT'hi : (T' : ℝ) ≤ 2 * Y / Q := by
    have h1 : ((h / Q : ℕ) : ℝ) ≤ h / Q := Nat.cast_div_le
    have h2 : (h : ℝ) / Q ≤ Y / Q := div_le_div_of_nonneg_right (by exact_mod_cast hhY) hQr.le
    have h3 : 2 ≤ (Y : ℝ) / Q := by rw [le_div_iff₀ hQr]; linarith
    have h4 : 2 * (Y : ℝ) / Q = Y / Q + Y / Q := by ring
    rw [h4, hT']; push_cast
    push_cast at h1
    linarith
  have hlogT : ℓ / 2 ≤ Real.log T' := by
    rw [← hlogr]; exact Real.log_le_log hr0 hT'lo
  have hAnn : ∀ x, 0 ≤ Goldbach.ShortShift.A x := by
    intro x
    apply prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    have : 0 < (p : ℝ) - 2 := by linarith
    positivity
  have hsecond : ∀ u ∈ Goldbach.ShortComb.increasing I,
      ((Wa.filter (fun n => (n - 2 ^ u.1).Prime ∧ (n - 2 ^ u.2).Prime)).card : ℝ) ≤
        32912 * Y / (φ * ℓ ^ 2) * Goldbach.ShortShift.A (u.2 - u.1) := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
    obtain ⟨he, hf⟩ := mem_product.mp hu1
    obtain ⟨he1, he2, he3⟩ := hImem _ he
    obtain ⟨hf1, hf2, hf3⟩ := hImem _ hf
    have hcond1 : 2 ^ u.2 + 2 * (2 ^ K - 1) ≤ Y := by
      have h1 : (2 : ℝ) ^ u.2 ≤ κ * Y / 4 :=
        (pow_le_pow_right₀ (by norm_num) hf2).trans hpL0r
      have h2 : ((2 ^ u.2 + Q : ℕ) : ℝ) ≤ (Y : ℝ) := by
        push_cast; linarith
      exact_mod_cast h2
    have hcond2 : N ≤ h / (2 * (2 ^ K - 1)) := by
      change N ≤ h / Q
      rw [Nat.le_div_iff_mul_le hQ0]
      have h1 : ((N * Q : ℕ) : ℝ) ≤ (h : ℝ) := by
        push_cast
        have h2 : κ * r ≤ κ * Y := mul_le_mul_of_nonneg_left (by linarith) hκ.le
        nlinarith
      exact_mod_cast h1
    have key := hN K u.1 u.2 Y h hK2 he1 hu2 he3 hf3 hcond1 hcond2
    change _ * (Real.log (T' : ℝ)) ^ 2 ≤ 4114 * (T' : ℝ) * ((Q : ℝ) / Q.totient) * _ at key
    have hset : Wa.filter (fun n => (n - 2 ^ u.1).Prime ∧ (n - 2 ^ u.2).Prime) =
        (Ico Y (Y + h)).filter (fun n => n ≡ 2 ^ (K - 1) - 1 [MOD 2 * (2 ^ K - 1)] ∧
          (n - 2 ^ u.1).Prime ∧ (n - 2 ^ u.2).Prime) := by
      rw [hWa, filter_filter]
    rw [hset]
    set c0 : ℝ := (((Ico Y (Y + h)).filter (fun n => n ≡ 2 ^ (K - 1) - 1 [MOD 2 * (2 ^ K - 1)] ∧
          (n - 2 ^ u.1).Prime ∧ (n - 2 ^ u.2).Prime)).card : ℝ) with hc0
    have hc0n : 0 ≤ c0 := Nat.cast_nonneg _
    have hA := hAnn (u.2 - u.1)
    have h1 : c0 * (ℓ / 2) ^ 2 ≤ c0 * (Real.log (T' : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlogT 2) hc0n
    have h2 : 4114 * (T' : ℝ) * ((Q : ℝ) / Q.totient) * Goldbach.ShortShift.A (u.2 - u.1) ≤
        4114 * (2 * Y / Q) * ((Q : ℝ) / Q.totient) * Goldbach.ShortShift.A (u.2 - u.1) := by
      gcongr
    have h3 : 4114 * (2 * (Y : ℝ) / Q) * ((Q : ℝ) / Q.totient) = 8228 * Y / φ := by
      rw [hφdef]; field_simp; ring
    rw [h3] at h2
    have h4 := h1.trans (key.trans h2)
    have h5 : 32912 * Y / (φ * ℓ ^ 2) * Goldbach.ShortShift.A (u.2 - u.1) =
        (8228 * Y / φ * Goldbach.ShortShift.A (u.2 - u.1)) / (ℓ / 2) ^ 2 := by
      field_simp; ring
    rw [h5, le_div_iff₀ (by positivity)]
    exact h4
  have hsumA : (∑ u ∈ Goldbach.ShortComb.increasing I, Goldbach.ShortShift.A (u.2 - u.1)) ≤
      (I.card : ℝ) * (κ / (16 * 131648) * (2 * ℓ)) := by
    refine (pair_mass K L0 _ hAnn I hImem).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine (hmean K L0 hK2).trans ?_
    exact mul_le_mul hJ hL0up (Nat.cast_nonneg _) (by positivity)
  have hul := unique_lower Wa I (fun n e => (n - 2 ^ e).Prime)
  set A1 := (Wa.filter (fun n => (I.filter (fun e => (n - 2 ^ e).Prime)).card = 1)).card with hA1
  have hulr : (∑ e ∈ I, ((Wa.filter (fun n => (n - 2 ^ e).Prime)).card : ℝ)) ≤
      A1 + 2 * ∑ u ∈ Goldbach.ShortComb.increasing I,
        ((Wa.filter (fun n => (n - 2 ^ u.1).Prime ∧ (n - 2 ^ u.2).Prime)).card : ℝ) := by
    exact_mod_cast hul
  have hlow : (I.card : ℝ) * (κ * Y / (8 * φ * ℓ)) ≤
      ∑ e ∈ I, ((Wa.filter (fun n => (n - 2 ^ e).Prime)).card : ℝ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hfirst
  have hhigh : (∑ u ∈ Goldbach.ShortComb.increasing I,
        ((Wa.filter (fun n => (n - 2 ^ u.1).Prime ∧ (n - 2 ^ u.2).Prime)).card : ℝ)) ≤
      (I.card : ℝ) * (κ * Y / (32 * φ * ℓ)) := by
    calc _ ≤ ∑ u ∈ Goldbach.ShortComb.increasing I,
          32912 * Y / (φ * ℓ ^ 2) * Goldbach.ShortShift.A (u.2 - u.1) := sum_le_sum hsecond
      _ ≤ 32912 * Y / (φ * ℓ ^ 2) * ((I.card : ℝ) * (κ / (16 * 131648) * (2 * ℓ))) := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsumA (by positivity)
      _ = _ := by field_simp; ring
  have hA1low : κ * Y / (64 * K * φ) ≤ A1 := by
    have h1 : (I.card : ℝ) * (κ * Y / (16 * φ * ℓ)) ≤ A1 := by
      have e1 : (I.card : ℝ) * (κ * Y / (8 * φ * ℓ)) =
          2 * ((I.card : ℝ) * (κ * Y / (16 * φ * ℓ))) := by ring
      have e2 : (I.card : ℝ) * (κ * Y / (32 * φ * ℓ)) =
          (1 / 2) * ((I.card : ℝ) * (κ * Y / (16 * φ * ℓ))) := by ring
      rw [e1] at hlow
      rw [e2] at hhigh
      linarith
    have h2 : ℓ / (4 * K) * (κ * Y / (16 * φ * ℓ)) ≤ (I.card : ℝ) * (κ * Y / (16 * φ * ℓ)) :=
      mul_le_mul_of_nonneg_right hIcard (by positivity)
    have h3 : ℓ / (4 * K) * (κ * Y / (16 * φ * ℓ)) = κ * Y / (64 * K * φ) := by
      field_simp; ring
    linarith
  -- the exceptional targets
  set Lm := Nat.log 2 (2 * Y) with hLm
  have hYn : 0 < Y := by exact_mod_cast hY0
  have hpLm : (2 : ℝ) ^ Lm ≤ 2 * Y := by
    have : 2 ^ Lm ≤ 2 * Y := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast this
  set B1 := (Icc 1 Lm ×ˢ range (Q + 1)).image (fun x : ℕ × ℕ => x.2 + 2 ^ x.1) with hB1
  set B2 := (Ioc L0 Lm ×ˢ (range (2 * Y)).filter Nat.Prime).image
    (fun x : ℕ × ℕ => x.2 + 2 ^ x.1) with hB2
  set G := (Ico Y (Y + h)).filter (fun n => Odd n ∧
        ((Icc 1 (Nat.log 2 n)).filter (fun e => (n - 2 ^ e).Prime)).card = 1) with hG
  have hcover : Wa.filter (fun n => (I.filter (fun e => (n - 2 ^ e).Prime)).card = 1) ⊆
      G ∪ (B1 ∪ B2) := by
    intro n hn
    obtain ⟨hn1, hnR⟩ := mem_filter.mp hn
    obtain ⟨hnI, hna⟩ := mem_filter.mp hn1
    obtain ⟨hnl, hnu⟩ := mem_Ico.mp hnI
    by_cases hb1 : n ∈ B1
    · exact mem_union_right _ (mem_union_left _ hb1)
    by_cases hb2 : n ∈ B2
    · exact mem_union_right _ (mem_union_right _ hb2)
    refine mem_union_left _ (mem_filter.mpr ⟨hnI, ?_, ?_⟩)
    · have h1 : n ≡ a [MOD 2] := hna.of_dvd (Dvd.intro _ rfl)
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2
      have h3 : 2 ∣ a := (h1.dvd_iff (dvd_refl 2)).mp h2
      exact (Nat.not_even_iff_odd.mpr haodd) (even_iff_two_dvd.mpr h3)
    · refine Eq.trans ?_ hnR
      congr 1
      have hn0 : n ≠ 0 := by omega
      ext e
      simp only [mem_filter, mem_Icc, hI]
      constructor
      · rintro ⟨⟨he1, he2⟩, hp⟩
        have hen : 2 ^ e ≤ n := Nat.pow_le_of_le_log hn0 he2
        have heLm : e ≤ Lm := he2.trans (Nat.log_mono_right (by omega))
        have heL0 : e ≤ L0 := by
          by_contra hc
          apply hb2
          refine mem_image.mpr ⟨(e, n - 2 ^ e), mem_product.mpr ⟨mem_Ioc.mpr ⟨by simp only; omega, heLm⟩,
            mem_filter.mpr ⟨mem_range.mpr ?_, hp⟩⟩, ?_⟩
          · have : 0 < 2 ^ e := by positivity
            simp only; omega
          · simp only; omega
        refine ⟨⟨⟨he1, heL0⟩, ?_⟩, hp⟩
        by_contra hc
        apply hb1
        have hM : 2 ^ 2 ^ J - 1 ∣ 2 * n + 1 := by
          have h1 : n ≡ a [MOD 2 ^ K - 1] := hna.of_dvd (Dvd.intro_left _ rfl)
          have h2 : 2 * n + 1 ≡ 2 * a + 1 [MOD 2 ^ K - 1] := (h1.mul_left 2).add_right 1
          rw [h2aM] at h2
          exact (h2.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
        have hle := killed J e n hc hM hen hp
        refine mem_image.mpr ⟨(e, n - 2 ^ e), mem_product.mpr ⟨mem_Icc.mpr ⟨he1, heLm⟩,
          mem_range.mpr ?_⟩, ?_⟩
        · have hKK : 2 ^ 2 ^ J - 1 ≤ Q := by rw [hQdef, ← hKdef]; omega
          simp only; omega
        · simp only; omega
      · rintro ⟨⟨⟨he1, he2⟩, _⟩, hp⟩
        refine ⟨⟨he1, ?_⟩, hp⟩
        refine Nat.le_log_of_pow_le (by norm_num) ?_
        have h1 : (2 : ℝ) ^ e ≤ Y := by
          have := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he2).trans hpL0r
          linarith
        have h2 : 2 ^ e ≤ Y := by exact_mod_cast h1
        omega
  have hB1card : (B1.card : ℝ) ≤ κ * Y / (256 * K * φ) := by
    have h1 : B1.card ≤ Lm * (Q + 1) := by
      refine card_image_le.trans ?_
      rw [card_product, Nat.card_Icc, card_range]
      simp
    have h2 : (B1.card : ℝ) ≤ Lm * ((Q : ℝ) + 1) := by exact_mod_cast h1
    have h3 : (Lm : ℝ) ≤ 6 * r := by
      have h4 := Real.log_le_log (by positivity) hpLm
      rw [Real.log_pow, Real.log_mul (by norm_num) hY0.ne', ← hYr,
        Real.log_mul hr0.ne' hr0.ne'] at h4
      have h5 := Real.log_le_sub_one_of_pos hr0
      have h6 : (0 : ℝ) ≤ Lm := Nat.cast_nonneg _
      nlinarith
    have h7 : (Lm : ℝ) * ((Q : ℝ) + 1) ≤ 6 * r * (Q + 1) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have h8 : 6 * r * ((Q : ℝ) + 1) * (256 * K * φ) ≤ κ * Y := by
      have h9 := mul_le_mul_of_nonneg_left hκB hr0.le
      have h10 : r * (κ * r) = κ * Y := by rw [← hYr]; ring
      rw [h10] at h9
      linarith
    have h11 := mul_le_mul_of_nonneg_right (h2.trans h7)
      (show (0 : ℝ) ≤ 256 * K * φ by positivity)
    linarith
  have hB2card : (B2.card : ℝ) ≤ κ * Y / (256 * K * φ) := by
    have h1 : B2.card ≤ (Lm - L0) * ((range (2 * Y)).filter Nat.Prime).card := by
      refine card_image_le.trans ?_
      rw [card_product, Nat.card_Ioc]
    have h2 : (B2.card : ℝ) ≤ ((Lm - L0 : ℕ) : ℝ) *
        (((range (2 * Y)).filter Nat.Prime).card : ℝ) := by exact_mod_cast h1
    have h3 : ((Lm - L0 : ℕ) : ℝ) ≤ 9 / κ := by
      rcases Nat.lt_or_ge L0 Lm with hlt | hge'
      · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
        have e1 : Lm - L0 = t + 1 := by omega
        have e2 : (2 : ℝ) ^ Lm = 2 ^ (L0 + 1) * 2 ^ t := by rw [← pow_add]; congr 1; omega
        rw [e2] at hpLm
        have h4 : κ * Y / 4 * 2 ^ t ≤ 2 * Y :=
          (mul_le_mul_of_nonneg_right hpL1.le (by positivity)).trans hpLm
        have h5 : κ * 2 ^ t ≤ 8 := by
          have : (κ * 2 ^ t) * Y ≤ 8 * Y := by linarith
          exact le_of_mul_le_mul_right this hY0
        have h6 : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
        rw [e1, le_div_iff₀ hκ]
        push_cast
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hge']
        simp only [Nat.cast_zero]
        positivity
    have h7 := hY2 Y hYY2
    have h8 := mul_le_mul h3 h7 (Nat.cast_nonneg _) (by positivity)
    have h9 : 9 / κ * (κ ^ 2 / (2304 * K * φ) * Y) = κ * Y / (256 * K * φ) := by
      field_simp; ring
    rw [h9] at h8
    exact h2.trans h8
  have hfinal : (A1 : ℝ) ≤ G.card + (B1.card + B2.card) := by
    have h1 : A1 ≤ G.card + (B1.card + B2.card) :=
      (card_le_card hcover).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
    exact_mod_cast h1
  have e1 : κ / (128 * K * φ) * Y = κ * Y / (64 * K * φ) - 2 * (κ * Y / (256 * K * φ)) := by
    field_simp; ring
  rw [e1]
  linarith

end

end Task5921Aux

theorem Conjectures.Cuts.Task5921bbd0398b3a5d8a3ff7fb : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → x3 ≤ (2 : ℕ) * x4 → x1 * ↑x4 ≤ ↑{x9 ∈ Finset.Ico (x3 + (3 : ℕ) * x4 / (4 : ℕ)) (x3 + x4) | Odd x9 ∧ {x10 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x9) | Nat.Prime (x9 - (2 : ℕ) ^ x10)}.card = (1 : ℕ)}.card) := by
  obtain ⟨c, hc, T, h⟩ := Task5921Aux.core (1 / 11) (by norm_num) (by norm_num)
  refine ⟨c, hc, T, fun X H hT _ hHX hXH => ?_⟩
  have h1 : T ≤ X + 3 * H / 4 := hT.trans (Nat.le_add_right _ _)
  have hlen : X + 3 * H / 4 + (H - 3 * H / 4) = X + H := by omega
  have hk := h (X + 3 * H / 4) (H - 3 * H / 4) h1 (by
      have e : X + 3 * H / 4 ≤ 11 * (H - 3 * H / 4) := by omega
      have e' : ((X + 3 * H / 4 : ℕ) : ℝ) ≤ 11 * ((H - 3 * H / 4 : ℕ) : ℝ) := by exact_mod_cast e
      linarith) (by omega)
  rw [hlen] at hk
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hk
  have : H ≤ X + 3 * H / 4 := by omega
  exact_mod_cast this
