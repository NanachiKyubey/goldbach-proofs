import Mathlib
import Conjectures.Goldbach.BinaryShiftThirteen

/-
A prime plus a positive power of two, counted in the classes modulo 105.
The powers have period 12. Eight distinct rows describe the admissible
exponents and their pair counts. The fixed-modulus prime number theorem
gives the first moment. A uniform upper sieve and a finite bound on the
order series give the second moment. The resulting rational lower density
exceeds one tenth after removing even sums and the right endpoint.

The sieve and order estimates extend BinaryShiftThirteen. Portions of
that module were adapted from work by Nous Research under Apache 2.0.
The counting argument adapts work of Tejasvi Singh Tomar under Apache 2.0.
-/

section
/-
The arithmetic progression version of the prime-sequence Rosser sieve.
The sieve formulas follow `Conjectures.Goldbach.BinaryShiftThirteen`, in
particular the unrestricted estimates in its `Goldbach.eW` namespace.
-/

namespace RomanovAP

open Finset Filter
open scoped BigOperators Topology

/-- Combining an imposed prime residue with the residue from a sieve divisor. -/
theorem crt_class {l d k t : ℕ} (hl : 0 < l) (hd : 0 < d)
    (hld : l.Coprime d) (hk : k.Coprime l) (ht : t.Coprime d) :
    ∃ r < l * d, r.Coprime (l * d) ∧ ∀ p : ℕ,
      (p % l = k % l ∧ p % d = t % d) ↔ p % (l * d) = r := by
  let r := Nat.chineseRemainder hld k t
  have hr : (r : ℕ) < l * d := Nat.chineseRemainder_lt_mul hld _ _ hl.ne' hd.ne'
  have hrl : (r : ℕ).Coprime l := r.2.1.gcd_eq.trans hk
  have hrd : (r : ℕ).Coprime d := r.2.2.gcd_eq.trans ht
  refine ⟨r, hr, hrl.mul_right hrd, fun p => ?_⟩
  rw [← Nat.mod_eq_of_lt hr]
  change (p ≡ k [MOD l] ∧ p ≡ t [MOD d]) ↔ p ≡ (r : ℕ) [MOD l * d]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hld]
  exact and_congr ⟨fun h => h.trans r.2.1.symm, fun h => h.trans r.2.1⟩
    ⟨fun h => h.trans r.2.2.symm, fun h => h.trans r.2.2⟩

/-- The Tomar endpoint convention for positive shifts is bounded by the
shifted-prime count, including the endpoint `p = N`. -/
theorem positive_pairs_subset (N l k : ℕ) (h : ℤ) (hh : 0 < h) :
    ((range (N + 1)).filter fun p => p.Prime ∧ p % l = k % l ∧
      0 ≤ (p : ℤ) + h ∧ ((p : ℤ) + h).toNat ≤ N ∧ ((p : ℤ) + h).toNat.Prime) ⊆
    N.primesLE.filter fun p => p % l = k % l ∧ (p + h.natAbs).Prime := by
  intro p hp
  obtain ⟨hpN, hp, hr, _, _, hs⟩ := mem_filter.mp hp
  simp only [mem_range] at hpN
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hr, ?_⟩
  have hnat : ((p : ℤ) + h).toNat = p + h.natAbs := by omega
  rwa [hnat] at hs

/-- Moving from the divisor `d` to the modulus `l*d` costs no multiplicity. -/
theorem sum_fixed_multiple_le (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d)
    {l D B : ℕ} (hl : 0 < l) (hB : l * D ≤ B) :
    (∑ d ∈ Icc 1 D, f (l * d)) ≤ ∑ q ∈ Icc 1 B, f q := by
  have hi : ∀ a ∈ Icc 1 D, ∀ b ∈ Icc 1 D, l * a = l * b → a = b :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hl h
  rw [← Finset.sum_image hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => hf q)
  rintro q hq
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
  exact mem_Icc.mpr ⟨Nat.mul_pos hl (mem_Icc.mp hd).1,
    (Nat.mul_le_mul_left _ (mem_Icc.mp hd).2).trans hB⟩

/-- A fixed progression modulus is absorbed by an arbitrarily small increase
in the power in the Bombieri--Vinogradov cutoff. -/
theorem fixed_multiple_floor (l : ℕ) {σ τ : ℝ} (hστ : σ < τ) :
    ∀ᶠ N : ℕ in atTop, l * ⌊(N : ℝ) ^ σ⌋₊ ≤ ⌊(N : ℝ) ^ τ⌋₊ := by
  have hscale := ((tendsto_rpow_atTop (sub_pos.mpr hστ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (l : ℝ)
  filter_upwards [hscale, eventually_ge_atTop (1 : ℕ)] with N hscale hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  change (l : ℝ) ≤ (N : ℝ) ^ (τ - σ) at hscale
  apply (Nat.le_floor_iff (Real.rpow_nonneg hn.le _)).mpr
  rw [Nat.cast_mul]
  calc (l : ℝ) * (⌊(N : ℝ) ^ σ⌋₊ : ℝ)
      ≤ (N : ℝ) ^ (τ - σ) * (N : ℝ) ^ σ :=
        mul_le_mul hscale (Nat.floor_le (Real.rpow_nonneg hn.le _)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn, sub_add_cancel]

/-- A finite, rational upper bound for the twin-prime product. -/
theorem twin_product_199 :
    (∏ p ∈ (range 200).filter (fun p => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ) - 1)^2)) ≤ 661 / 1000 := by
  have hq : (∏ p ∈ (range 200).filter (fun p => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℚ) - 1)^2)) ≤ 661 / 1000 := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hc
  exact hc

open Goldbach.eW GoldbachRoughFifth OAI.LargePrimeGaps
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open Binary13.Products

theorem twin_constant_le : dO ≤ 661 / 1000 :=
  (aSY 199).trans twin_product_199

/-- The second prime is sieved on the sequence of primes in class `k mod l`.
All local factors above prime divisors of `l*h` are omitted by `nV`. -/
noncomputable def classSieve (N h z l k : ℕ) : BoundingSieve :=
  { qE N (l * h) z with
    support := (N.primesLE.filter (fun p => p % l = k % l)).image (· + h)
    weights m := Real.log ((m - h : ℕ) : ℝ)
    weights_nonneg m := Real.log_natCast_nonneg (m - h)
    totalMass := (N : ℝ) / l.totient }

private theorem class_multSum {N h z l k d r : ℕ} (hd : 0 < d)
    (hr : r < l * d)
    (hcrt : ∀ p : ℕ, (p % l = k % l ∧ p % d = oC h d % d) ↔ p % (l * d) = r) :
    (classSieve N h z l k).multSum d = bvAPMass bvPrimeWeight 0 N (l * d) r := by
  change (∑ m ∈ (N.primesLE.filter (fun p => p % l = k % l)).image (· + h),
    if d ∣ m then Real.log ((m - h : ℕ) : ℝ) else 0) = _
  rw [Finset.sum_image (fun _ _ _ _ he => Nat.add_right_cancel he), Finset.sum_filter]
  have primeSet : N.primesLE = (Ioc 0 N).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
    exact ⟨fun hp => ⟨⟨hp.2.pos, hp.1⟩, hp.2⟩, fun hp => ⟨hp.1.2, hp.2⟩⟩
  rw [primeSet, Finset.sum_filter]
  unfold bvAPMass bvPrimeWeight
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro p hp
  have hres : oC h d % d = oC h d := Nat.mod_mod _ _
  have hc : (p % l = k % l ∧ d ∣ p + h) ↔ p % (l * d) = r := by
    simpa only [aPc p h hd, hres] using hcrt p
  simp only [Nat.add_sub_cancel, Nat.mod_eq_of_lt hr]
  by_cases hpr : p.Prime <;> by_cases hmod : p % l = k % l <;> by_cases hdv : d ∣ p + h <;>
    simp_all

/-- The discrepancy is the single worst reduced-class error at the precise
product modulus `l*d`, with the usual prime-power correction. -/
theorem class_remainder (N h z l k : ℕ) {d : ℕ} (hd : 0 < d) (hl : 0 < l)
    (hk : k.Coprime l) (hdP : d ∣ nV (l * h) z) :
    |(classSieve N h z l k).rem d| ≤ (endpointError N (l * d) : ℝ) +
      (Chebyshev.psi N - Chebyshev.theta N) := by
  have hco : (l * h).Coprime d := (aIz (l * h) z).symm.coprime_dvd_right hdP
  have hld := hco.coprime_dvd_left (dvd_mul_right l h)
  have hhd := hco.coprime_dvd_left (dvd_mul_left h l)
  obtain ⟨r, hr, hrc, hcrt⟩ := crt_class hl hd hld hk (aMn hd hhd)
  have gap := bvAPMass_primePower_gap (x := 0) (y := N) (N := N) le_rfl (l * d) r
  have hae := endpointClassError_le N hr hrc
  have hae : |bvAPMass ArithmeticFunction.vonMangoldt 0 N (l * d) r -
      (N : ℝ) / (l * d).totient| ≤ (endpointError N (l * d) : ℝ) := by
    simpa only [bvAPMass, residuePrefix, residueSlice, Nat.mod_eq_of_lt hr] using hae
  rw [BoundingSieve.rem, class_multSum hd hr hcrt]
  change |bvAPMass bvPrimeWeight 0 N (l * d) r - (d.totient : ℝ)⁻¹ * ((N : ℝ) / l.totient)| ≤ _
  have hm : (d.totient : ℝ)⁻¹ * ((N : ℝ) / l.totient) = (N : ℝ) / (l * d).totient := by
    rw [Nat.totient_mul hld, Nat.cast_mul, div_mul_eq_div_div]
    ring
  rw [hm]
  calc
    _ ≤ |bvAPMass bvPrimeWeight 0 N (l * d) r - bvAPMass ArithmeticFunction.vonMangoldt 0 N (l * d) r| +
          |bvAPMass ArithmeticFunction.vonMangoldt 0 N (l * d) r - (N : ℝ) / (l * d).totient| :=
      abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_sub_comm (bvAPMass bvPrimeWeight 0 N (l * d) r), abs_of_nonneg gap.1]
      linarith only [gap.2, hae]

private theorem class_error_sum (N h z l k D : ℕ) (hl : 0 < l) (hk : k.Coprime l) :
    upperErrSum (classSieve N h z l k) (D + 1) (upperRosserWeight (nV (l * h) z) (D + 1)) ≤
    (∑ d ∈ Icc 1 D, (endpointError N (l * d) : ℝ)) +
      (D : ℝ) * (Chebyshev.psi N - Chebyshev.theta N) := by
  let S := classSieve N h z l k
  let F := (nV (l * h) z).divisors.filter (fun d => d < D + 1)
  have hsub : F ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨hdP, hdD⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, by omega⟩
  change (∑ d ∈ F, |upperRosserWeight (nV (l * h) z) (D + 1) d| * |S.rem d|) ≤ _
  calc
    _ ≤ ∑ d ∈ F, ((endpointError N (l * d) : ℝ) + (Chebyshev.psi N - Chebyshev.theta N)) := by
      apply sum_le_sum
      intro d hd
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_upperRosserWeight_le_one _ _ _)).trans
        (class_remainder N h z l k (mem_Icc.mp (hsub hd)).1 hl hk
          (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))
    _ ≤ ∑ d ∈ Icc 1 D, ((endpointError N (l * d) : ℝ) + (Chebyshev.psi N - Chebyshev.theta N)) := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by
        exact add_nonneg (endpointError N _).coe_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _)))
    _ = _ := by simp [Finset.sum_add_distrib, Nat.card_Icc, mul_sub]

/-- The exponent loss for the fixed modulus in the BV cutoff can be made
arbitrarily small, uniformly in the shift and the reduced residue. -/
theorem class_bv (l : ℕ) (hl : 0 < l) {σ A : ℝ} (hσ : σ < 1 / 2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ h z k : ℕ, k.Coprime l →
      upperErrSum (classSieve N h z l k) (⌊(N : ℝ)^σ⌋₊ + 1)
        (upperRosserWeight (nV (l * h) z) (⌊(N : ℝ)^σ⌋₊ + 1)) ≤ C * N / (Real.log N)^A := by
  obtain ⟨τ, hστ, hτ⟩ := exists_between hσ
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf τ A hτ hA
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV
  refine ⟨M + 1, by linarith, ?_⟩
  filter_upwards [hev, agA σ A 1 hσ zero_lt_one, fixed_multiple_floor l hστ,
    eventually_ge_atTop (2 : ℕ)] with N hN hgap hcut htwo
  intro h z k hk
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : 1 < (N : ℝ))
  have hg := hgap ⌊(N : ℝ)^σ⌋₊ (Nat.floor_le (Real.rpow_nonneg hn.le _))
  have hsum := sum_fixed_multiple_le (fun d => (endpointError N d : ℝ))
    (fun d => (endpointError N d).coe_nonneg) hl hcut
  have hb := class_error_sum N h z l k ⌊(N : ℝ)^σ⌋₊ hl hk
  have hr : (Real.log N)^(-A) = 1 / (Real.log N)^A := by rw [Real.rpow_neg hlog.le, one_div]
  rw [hr] at hN
  calc
    _ ≤ M * N * (1 / (Real.log N)^A) + 1 * N / (Real.log N)^A :=
      hb.trans (add_le_add (hsum.trans hN) hg)
    _ = _ := by ring

/-- The product and the dimension hypothesis are identical to those of the
unrestricted sieve with auxiliary argument `l*h`. The mass is `N/φ(l)`. -/
theorem class_sifted_bound (l : ℕ) (hl : 0 < l) (σ ρ A : ℝ)
    (hσ0 : 0 < σ) (hσ : σ < 1 / 2) (hρ : 0 < ρ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ h k : ℕ, k.Coprime l →
      (classSieve N h ⌊(N : ℝ)^(2 * σ / 3)⌋₊ l k).siftedSum ≤
        ((N : ℝ) / l.totient) * ((4 / 3 : ℝ) * Real.exp Real.eulerMascheroniConstant + ρ) *
          Iq (l * h) ⌊(N : ℝ)^(2 * σ / 3)⌋₊ + C * N / (Real.log N)^A := by
  obtain ⟨K, hK, hlocal⟩ := aCY
  obtain ⟨z₀, hdensity⟩ := agM.aYc K ρ (by linarith) hρ
  obtain ⟨C, hC, herror⟩ := class_bv l hl hσ hA
  have hz := ((tendsto_rpow_atTop (show 0 < 2 * σ / 3 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max z₀ 2)
  refine ⟨C, hC, ?_⟩
  filter_upwards [herror, hz, eventually_ge_atTop (2 : ℕ)] with N herr hz htwo
  intro h k hk
  let Z : ℝ := (N : ℝ)^(2 * σ / 3)
  let Δ : ℝ := (N : ℝ)^σ
  let S := classSieve N h ⌊Z⌋₊ l k
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn0 : 0 < (N : ℝ) := zero_lt_one.trans hn
  have hZ : 2 ≤ Z := (le_max_right z₀ 2).trans hz
  have hΔ : 0 < Δ := Real.rpow_pos_of_pos hn0 _
  have hZD : Z < Δ := Real.rpow_lt_rpow_of_exponent_lt hn (by linarith)
  have hprimes : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ Z := by
    intro p hp
    change p ∈ (nV (l * h) ⌊Z⌋₊).primeFactors at hp
    rw [JT] at hp
    have hpz : (p : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by
      exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    exact hpz.trans (Nat.floor_le (by positivity : 0 ≤ Z))
  have hratio : (3 / 2 : ℝ) = Real.log Δ / Real.log Z := by
    dsimp only [Δ, Z]
    rw [Real.log_rpow hn0, Real.log_rpow hn0]
    field_simp [ne_of_gt (Real.log_pos hn), hσ0.ne']
  have hmain := hdensity S Z Δ (3 / 2) ((le_max_left z₀ 2).trans hz) hZ hΔ
    (hlocal N (l * h) ⌊Z⌋₊) hprimes hratio le_rfl (by norm_num)
  have hcert : IsUpperRosserCertificate S.prodPrimes (⌊Δ⌋₊ + 1) := by
    apply upperRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero
    · have hf : 1 ≤ ⌊Δ⌋₊ := (Nat.le_floor_iff hΔ.le).mpr (by
        simpa using Real.one_le_rpow hn.le hσ0.le)
      omega
    · intro p hp
      exact Nat.lt_succ_of_le ((Nat.le_floor_iff hΔ.le).mpr ((hprimes p hp).trans hZD.le))
  have hupper := siftedSum_le_mainSum_add_upperErrSum_upperRosser (⌊Δ⌋₊ + 1) hcert
  have hfac : Ck (3 / 2) = (4 / 3 : ℝ) * Real.exp Real.eulerMascheroniConstant := by
    rw [Ck, ite_eq_left (by norm_num)]
    ring
  rw [hfac] at hmain
  have hprod : AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S = Iq (l * h) ⌊Z⌋₊ :=
    aJI N (l * h) ⌊Z⌋₊
  rw [hprod] at hmain
  change S.siftedSum ≤ _
  calc
    _ ≤ S.totalMass * S.mainSum (upperRosserWeight S.prodPrimes (⌊Δ⌋₊ + 1)) +
        upperErrSum S (⌊Δ⌋₊ + 1) (upperRosserWeight S.prodPrimes (⌊Δ⌋₊ + 1)) := hupper
    _ ≤ ((N : ℝ) / l.totient) * (((4 / 3 : ℝ) * Real.exp Real.eulerMascheroniConstant + ρ) *
        Iq (l * h) ⌊Z⌋₊) + C * N / (Real.log N)^A := by
      exact add_le_add (mul_le_mul_of_nonneg_left hmain (by change 0 ≤ (N : ℝ) / l.totient; positivity))
        (herr h ⌊Z⌋₊ k hk)
    _ = _ := by ring

def largeClassPairs (N h b l k : ℕ) : Finset ℕ :=
  (N.primesLE.filter (fun p => p % l = k % l)).filter (fun p => b ≤ p ∧ (p + h).Prime)

theorem class_log_weight (N h b z l k : ℕ) (hb : 1 ≤ b) (hzb : z < b) :
    ((largeClassPairs N h b l k).card : ℝ) * Real.log b ≤ (classSieve N h z l k).siftedSum := by
  let P := N.primesLE.filter (fun p => p % l = k % l)
  have hcop (p : ℕ) (hp : p ∈ largeClassPairs N h b l k) : (nV (l * h) z).Coprime (p + h) := by
    have hmem := mem_filter.mp hp
    apply Nat.Coprime.symm
    apply hmem.2.2.coprime_iff_not_dvd.mpr
    intro hd
    have hf : p + h ∈ (nV (l * h) z).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hmem.2.2, hd, (Uv _ z).ne_zero⟩
    rw [JT] at hf
    have hle := (Nat.mem_primesLE.mp (mem_filter.mp hf).1).1
    omega
  change _ ≤ ∑ m ∈ P.image (· + h),
    if (nV (l * h) z).Coprime m then Real.log ((m - h : ℕ) : ℝ) else 0
  rw [Finset.sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
  simp only [Nat.add_sub_cancel]
  calc
    _ = ∑ p ∈ largeClassPairs N h b l k, Real.log b := by simp
    _ ≤ ∑ p ∈ largeClassPairs N h b l k, Real.log p := by
      exact sum_le_sum fun p hp => Real.log_le_log (by exact_mod_cast hb)
        (by exact_mod_cast (mem_filter.mp hp).2.1)
    _ = ∑ p ∈ largeClassPairs N h b l k, if (nV (l * h) z).Coprime (p + h) then Real.log p else 0 := by
      exact sum_congr rfl fun p hp => (ite_eq_left (hcop p hp)).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p _ _
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl

private theorem rosser_coefficient {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 100) :
    (4 / 3 + t) * 2 * (1 + t) ≤ (8 + 80 * t) * (1 - t) * ((1 - 2 * t) / 3) := by
  have h230 : 230 * t ≤ 42 := by linarith
  nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr h230), pow_nonneg ht.le 3]

private theorem scaled_large_bound {c N φ H C L t : ℝ}
    (hN : 0 ≤ N) (hφ : 0 < φ) (hH : 1 / 2 ≤ H) (hL : 0 < L)
    (ht : 0 < t) (ht' : t ≤ 1 / 100)
    (hC : 4 * C * φ ≤ t * L^2)
    (h : c * ((1 - t) * L) ≤ N / φ * ((4 / 3 + t) * 2 * (1 + t) * H /
      (((1 - 2 * t) / 3) * L)) + C * N / L^3) :
    c * L^2 * φ ≤ (8 + 81 * t) * H * N := by
  have hJ : 0 < 1 - t := by linarith
  have hZ : 0 < (1 - 2 * t) / 3 := by linarith
  have hφL := mul_pos hφ hL
  have hcube : 0 < L ^ 3 := pow_pos hL _
  have hH0 : 0 ≤ H := by linarith
  have hM : N / φ * ((4 / 3 + t) * 2 * (1 + t) * H / (((1 - 2 * t) / 3) * L)) ≤
      (8 + 80 * t) * H * N * (1 - t) / (φ * L) := by
    rw [le_div_iff₀ hφL]
    calc
      _ = ((4 / 3 + t) * 2 * (1 + t)) / ((1 - 2 * t) / 3) * (H * N) := by
        field_simp [hL.ne', hφ.ne', (by linarith : 1 - 2 * t ≠ 0)]
      _ ≤ ((8 + 80 * t) * (1 - t)) * (H * N) := by
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hZ).mpr (rosser_coefficient ht ht'))
          (mul_nonneg hH0 hN)
      _ = _ := by ring
  have hquarter : 1 / 4 ≤ H * (1 - t) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH) hJ.le, ht']
  have herr : C * N / L^3 ≤ t * H * N * (1 - t) / (φ * L) := by
    have hcoef : C * φ ≤ t * H * (1 - t) * L^2 := by
      nlinarith only [hC, mul_nonneg (sub_nonneg.mpr hquarter) (mul_nonneg ht.le (sq_nonneg L))]
    rw [div_le_div_iff₀ hcube hφL]
    nlinarith only [mul_le_mul_of_nonneg_right hcoef (mul_nonneg hN hL.le)]
  have hfinal : c * ((1 - t) * L) ≤ (8 + 81 * t) * H * N * (1 - t) / (φ * L) := by
    exact h.trans ((add_le_add hM herr).trans_eq (by ring))
  replace hfinal := (le_div_iff₀ hφL).mp hfinal
  apply (mul_le_mul_iff_left₀ hJ).mp
  nlinarith only [hfinal]

private theorem small_class_scale {φ t : ℝ} (hφ : 0 < φ) (ht : 0 < t) (ht1 : t < 1) :
    ∀ᶠ N : ℕ in atTop, (⌈(N : ℝ)^(1-t)⌉₊ : ℝ) * (Real.log N)^2 * φ ≤ t / 2 * N := by
  have hscale := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop 2 ht).bound (show 0 < t / (4 * φ) by positivity))
  filter_upwards [hscale, eventually_ge_atTop (2 : ℕ)] with N hscale hN
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hn0 : 0 < (N : ℝ) := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  change ‖(Real.log N)^(2 : ℝ)‖ ≤ t / (4 * φ) * ‖(N : ℝ)^t‖ at hscale
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hn0 _), Real.rpow_two] at hscale
  have hpow : 1 ≤ (N : ℝ)^(1 - t) := Real.one_le_rpow hn.le (by linarith)
  have hceil : (⌈(N : ℝ)^(1-t)⌉₊ : ℝ) ≤ 2 * (N : ℝ)^(1-t) := by
    have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0.le (1 - t))
    linarith only [hc, hpow]
  calc
    _ ≤ (2 * (N : ℝ)^(1-t)) * (t / (4 * φ) * (N : ℝ)^t) * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hceil hscale (sq_nonneg _) (by positivity)) hφ.le
    _ = (t / 2) * ((N : ℝ)^(1-t) * (N : ℝ)^t) := by field_simp; ring
    _ = _ := by rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one]

private theorem class_pairs_split (N h b l k : ℕ) :
    ((N.primesLE.filter (fun p => p % l = k % l ∧ (p + h).Prime)).card : ℝ) ≤
      (largeClassPairs N h b l k).card + b := by
  let P := N.primesLE.filter (fun p => p % l = k % l ∧ (p + h).Prime)
  have hsplit := card_filter_add_card_filter_not (fun p : ℕ => b ≤ p) (s := P)
  have hlarge : P.filter (fun p => b ≤ p) = largeClassPairs N h b l k := by
    ext p
    simp [P, largeClassPairs, and_assoc, and_left_comm, and_comm]
  have hsmall : (P.filter (fun p => ¬ b ≤ p)).card ≤ b := by
    refine (card_le_card (t := range b) ?_).trans_eq (card_range b)
    intro p hp
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  rw [hlarge] at hsplit
  change (P.card : ℝ) ≤ _
  exact_mod_cast (show P.card ≤ (largeClassPairs N h b l k).card + b by omega)

/-- A fixed progression costs exactly `φ(l)`, and omitting its prime divisors
from the sieve contributes the singular factor at `l*h`. -/
theorem class_pairs_scaled (l : ℕ) (hl : 0 < l) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h k : ℕ, 0 < h → k.Coprime l →
      ((N.primesLE.filter (fun p => p % l = k % l ∧ (p + h).Prime)).card : ℝ) *
        (Real.log N)^2 * l.totient ≤ (8 + ε) * (dO * singular (l * h)) * N := by
  let t : ℝ := min (1 / 100) (ε / 100)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t ≤ 1 / 100 := min_le_left _ _
  have hte : t ≤ ε / 100 := min_le_right _ _
  let σ : ℝ := (1 - t) / 2
  let j : ℝ := 1 - t
  let α : ℝ := (1 - 2 * t) / 3
  let β : ℝ := (1 - t) / 3
  let φ : ℝ := l.totient
  have hφ : 0 < φ := by
    change 0 < (l.totient : ℝ)
    exact_mod_cast Nat.totient_pos.mpr hl
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσ' : σ < 1 / 2 := by dsimp [σ]; linarith
  have hα : 0 < α := by dsimp [α]; linarith
  have hαβ : α < β := by dsimp [α, β]; linarith
  have hβj : β < j := by dsimp [β, j]; linarith
  have hj : 0 < j := by dsimp [j]; linarith
  obtain ⟨C, _, hupper⟩ := class_sifted_bound l hl σ t 3 hσ hσ' ht (by norm_num)
  have hexp : 2 * σ / 3 = β := by dsimp [σ, β]; ring
  rw [hexp] at hupper
  have hz : Tendsto (fun N : ℕ => ⌊(N : ℝ)^β⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (hα.trans hαβ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hprod := hz.eventually (awm (ε := t) ht)
  have hlog₂ := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hsmall := small_class_scale hφ ht (show t < 1 by linarith)
  filter_upwards [hupper, hprod, at6 β α hα hαβ, hlog₂.eventually_ge_atTop (4 * C * φ / t),
    hsmall, eventually_ge_atTop (2 : ℕ)] with N hup hv hlogz hcost hsmall htwo
  intro h k hh hk
  let z : ℕ := ⌊(N : ℝ)^β⌋₊
  let b : ℕ := ⌈(N : ℝ)^j⌉₊
  let H : ℝ := dO * singular (l * h)
  let L : ℝ := Real.log N
  let F : ℝ := (4 / 3 : ℝ) * Real.exp Real.eulerMascheroniConstant + t
  have hN : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN
  have hL : 0 < L := Real.log_pos hN
  have hH : 1 / 2 ≤ H := by
    have : (13 / 20 : ℝ) ≤ H := Yb.trans (le_mul_of_one_le_right qQ.le (P7 (l * h)))
    linarith
  have hH0 : 0 < H := by linarith
  have hF : 0 < F := by dsimp [F]; positivity
  have hZ : α * L ≤ Real.log (z : ℝ) := hlogz
  have hZ0 := lt_of_lt_of_le (mul_pos hα hL) hZ
  have hb : 1 ≤ b := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN0 _)
  have hzb : z < b := Nat.floor_lt_ceil_of_lt_of_pos
    (Real.rpow_lt_rpow_of_exponent_lt hN hβj) (Real.rpow_pos_of_pos hN0 _)
  have hjL : j * L ≤ Real.log (b : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hN0 j) (Nat.le_ceil ((N : ℝ)^j))
    rwa [Real.log_rpow hN0] at this
  have hfac : F * Real.exp (-Real.eulerMascheroniConstant) ≤ 4 / 3 + t := by
    have hcancel : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hx : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    dsimp only [F]
    nlinarith only [hcancel, mul_le_mul_of_nonneg_left hx ht.le]
  have hmain : F * Iq (l * h) z ≤ (4 / 3 + t) * 2 * (1 + t) * H / (α * L) := by
    have hlocal := hv (l * h) (Nat.mul_pos hl hh)
    calc
      _ ≤ F * ((1+t) * 2 * H * Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hF.le
        simpa only [H, mul_assoc] using hlocal
      _ = (F * Real.exp (-Real.eulerMascheroniConstant)) * (2 * (1 + t) * H) / Real.log (z : ℝ) := by ring
      _ ≤ (4 / 3 + t) * (2 * (1 + t) * H) / Real.log (z : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) hZ0.le
      _ ≤ (4 / 3 + t) * (2 * (1 + t) * H) / (α * L) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hα hL) hZ
      _ = _ := by ring
  have hcut := hup h k hk
  change (classSieve N h z l k).siftedSum ≤ (N : ℝ) / φ * F * Iq (l * h) z + C * N / L^(3 : ℝ) at hcut
  rw [show L^(3 : ℝ) = L^3 by norm_cast, mul_assoc ((N : ℝ) / φ) F] at hcut
  have hlarge : ((largeClassPairs N h b l k).card : ℝ) * L^2 * φ ≤ (8 + 81 * t) * H * N := by
    apply scaled_large_bound hN0.le hφ hH hL ht ht'
    · change 4 * C * φ / t ≤ L^2 at hcost
      nlinarith only [(div_le_iff₀ ht).mp hcost]
    · calc
        _ ≤ ((largeClassPairs N h b l k).card : ℝ) * Real.log b :=
          mul_le_mul_of_nonneg_left hjL (Nat.cast_nonneg _)
        _ ≤ _ := (class_log_weight N h b z l k hb hzb).trans (hcut.trans
          (add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ (N : ℝ) / φ)) le_rfl))
  have hsmall : (b : ℝ) * L^2 * φ ≤ t * H * N := hsmall.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH ht.le) hN0.le])
  have hcard := class_pairs_split N h b l k
  calc
    _ ≤ (((largeClassPairs N h b l k).card : ℝ) + b) * L^2 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)) hφ.le
    _ ≤ ((8 + 81 * t) * H * N + t * H * N) := by nlinarith only [hlarge, hsmall]
    _ ≤ _ := by
      change _ ≤ (8 + ε) * H * N
      nlinarith only [mul_le_mul_of_nonneg_right (show 82 * t ≤ ε by linarith) (mul_nonneg hH0.le hN0.le)]

/-- Uniform counting estimate with the classical `8+ε` coefficient and the
limiting twin-prime product `dO`. The second prime may exceed `N`. -/
theorem class_pairs_upper (l : ℕ) (hl : 0 < l) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h k : ℕ, 0 < h → k.Coprime l →
      ((N.primesLE.filter (fun p => p % l = k % l ∧ (p + h).Prime)).card : ℝ) ≤
        (8 + ε) * dO * N / ((l.totient : ℝ) * (Real.log N)^2) * singular (l * h) := by
  filter_upwards [class_pairs_scaled l hl ε hε, eventually_ge_atTop (2 : ℕ)] with N hN htwo
  intro h k hh hk
  have hφ : 0 < (l.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : 1 < (N : ℝ))
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hφ (sq_pos_of_pos hlog))]
  nlinarith only [hN h k hh hk]

/-- A rounded rational coefficient for the mod-105 moment certificate.
It follows from 8.01 times the finite upper bound 0.661 for `dO`. -/
theorem class_pairs_rational (l : ℕ) (hl : 0 < l) :
    ∀ᶠ N : ℕ in atTop, ∀ h k : ℕ, 0 < h → k.Coprime l →
      ((N.primesLE.filter (fun p => p % l = k % l ∧ (p + h).Prime)).card : ℝ) ≤
        (53 / 10 : ℝ) * N / ((l.totient : ℝ) * (Real.log N)^2) * singular (l * h) := by
  filter_upwards [class_pairs_upper l hl (1 / 100) (by norm_num)] with N hN
  intro h k hh hk
  apply (hN h k hh hk).trans
  apply mul_le_mul_of_nonneg_right _ (Qy _).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
  linarith only [twin_constant_le]

/-- Upper endpoint and integer-shift spelling used in Tomar's `pairCountMod`. -/
theorem positive_integer_pairs_rational (l : ℕ) (hl : 0 < l) :
    ∀ᶠ N : ℕ in atTop, ∀ (h : ℤ) (k : ℕ), 0 < h → k.Coprime l →
      (((range (N + 1)).filter (fun p => p.Prime ∧ p % l = k % l ∧
        0 ≤ (p : ℤ) + h ∧ ((p : ℤ) + h).toNat ≤ N ∧ ((p : ℤ) + h).toNat.Prime)).card : ℝ) ≤
        (53 / 10 : ℝ) * N / ((l.totient : ℝ) * (Real.log N)^2) * singular (l * h.natAbs) := by
  filter_upwards [class_pairs_rational l hl] with N hN
  intro h k hh hk
  exact (Nat.cast_le.mpr (card_le_card (positive_pairs_subset N l k h hh))).trans
    (hN h.natAbs k (by omega) hk)

end RomanovAP
end

section
/-!
The verified `BinaryShiftThirteen` module computes the contributions from
orders below 200 and bounds the remaining orders by Abel summation.
Here the cutoff is converted into a bound for an arbitrary finite set of
odd squarefree moduli, the form of the input used by Tomar.
-/

namespace RomanovOrder

open Finset Binary13.kD Goldbach.eW

noncomputable def weight (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, 1 / ((p : ℝ) - 2)

theorem weight_one : weight 1 = 1 := by simp [weight]

theorem order_one : orderOf (2 : ZMod 1) = 1 := by
  rw [Subsingleton.elim (2 : ZMod 1) 1, orderOf_one]

theorem order_pos_of_odd {m : ℕ} (hm : Odd m) : 0 < tP m := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have ho : tP m = orderOf (ZMod.unitOfCoprime 2 hc) := by
    rw [tP, ← orderOf_units, ZMod.coe_unitOfCoprime]
    norm_num
  rw [ho]
  exact orderOf_pos _

private theorem modulus_row_le (S : Finset ℕ) (r : ℕ) (hr : 0 < r) :
    (∑ d ∈ S, if tP d = r then qO d else 0) ≤ aD r := by
  classical
  rw [NY, Dt, ← sum_filter, ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨_, he⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨he ▸ aA8 d, (mersenne_pos hr).ne'⟩, he⟩
  · intro d _ _
    exact aiG d

/-- Control of the unweighted finite sum appearing in the exponent-lattice
    counting error. All moduli with order at most L may be included. -/
theorem finite_weight_le_log (S : Finset ℕ) (L : ℕ) (hL : 100 ≤ L)
    (hS : ∀ m ∈ S, Odd m ∧ Squarefree m ∧ orderOf (2 : ZMod m) ≤ L) :
    (∑ m ∈ S, weight m) ≤ (24/5 : ℝ) * Real.log L := by
  classical
  have hm (d : ℕ) (hd : d ∈ S) : tP d ∈ Icc 1 L :=
    mem_Icc.mpr ⟨order_pos_of_odd (hS d hd).1, (hS d hd).2.2⟩
  calc
    _ = ∑ d ∈ S, qO d := by
      exact sum_congr rfl fun d hd => by simp [weight, qO, (hS d hd).2.1]
    _ = ∑ r ∈ Icc 1 L, ∑ d ∈ S, if tP d = r then qO d else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun d hd => by simp [hm d hd]
    _ ≤ ∑ r ∈ Icc 1 L, aD r := sum_le_sum fun r hr => modulus_row_le S r (mem_Icc.mp hr).1
    _ ≤ _ := aAk L hL

/-- A sum over any finite set of moduli is at most the full sum up to the
    largest multiplicative order it contains. -/
theorem finite_sum_le_order_prefix (S : Finset ℕ)
    (hS : ∀ m ∈ S, Odd m ∧ Squarefree m) :
    (∑ m ∈ S, weight m / (orderOf (2 : ZMod m) : ℝ)) ≤ m6 aD (S.sup tP) := by
  classical
  let M := S.sup tP
  have hm (d : ℕ) (hd : d ∈ S) : tP d ∈ Icc 1 M :=
    mem_Icc.mpr ⟨order_pos_of_odd (hS d hd).1, le_sup hd⟩
  calc
    _ = ∑ d ∈ S, qO d / (tP d : ℝ) := by
      exact sum_congr rfl fun d hd => by simp [weight, qO, (hS d hd).2, tP]
    _ = ∑ r ∈ Icc 1 M, (∑ d ∈ S, if tP d = r then qO d else 0) / (r : ℝ) := by
      simp_rw [Finset.sum_div]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      simp [ite_div, hm d hd]
    _ ≤ m6 aD M := by
      rw [aiY]
      exact sum_le_sum fun r hr =>
        div_le_div_of_nonneg_right (modulus_row_le S r (mem_Icc.mp hr).1) (Nat.cast_nonneg _)

/-- Uniform order-series bound, including the modulus 1 with contribution 1. -/
theorem finite_sum_lt_41_over_20 (S : Finset ℕ)
    (hS : ∀ m ∈ S, Odd m ∧ Squarefree m) :
    (∑ m ∈ S, weight m / (orderOf (2 : ZMod m) : ℝ)) < 41 / 20 :=
  (finite_sum_le_order_prefix S hS).trans_lt (avr _)

/-! Below order 600 the certificate records, for each Mersenne number,
its prime factors up to 8192 (with multiplicity) and an upper enclosure
for the Euler product in units of one millionth. The checker proves the
factorization, primality, roughness of the cofactor and the enclosure. -/

private abbrev SmallPrime := {p : ℕ // p.Prime ∧ 2 < p ∧ p ≤ 8192}

private def prime3 : SmallPrime := ⟨3, by norm_num⟩
private def prime5 : SmallPrime := ⟨5, by norm_num⟩
private def prime7 : SmallPrime := ⟨7, by norm_num⟩
private def prime11 : SmallPrime := ⟨11, by norm_num⟩
private def prime13 : SmallPrime := ⟨13, by norm_num⟩
private def prime17 : SmallPrime := ⟨17, by norm_num⟩
private def prime19 : SmallPrime := ⟨19, by norm_num⟩
private def prime23 : SmallPrime := ⟨23, by norm_num⟩
private def prime29 : SmallPrime := ⟨29, by norm_num⟩
private def prime31 : SmallPrime := ⟨31, by norm_num⟩
private def prime37 : SmallPrime := ⟨37, by norm_num⟩
private def prime41 : SmallPrime := ⟨41, by norm_num⟩
private def prime43 : SmallPrime := ⟨43, by norm_num⟩
private def prime47 : SmallPrime := ⟨47, by norm_num⟩
private def prime53 : SmallPrime := ⟨53, by norm_num⟩
private def prime59 : SmallPrime := ⟨59, by norm_num⟩
private def prime61 : SmallPrime := ⟨61, by norm_num⟩
private def prime67 : SmallPrime := ⟨67, by norm_num⟩
private def prime71 : SmallPrime := ⟨71, by norm_num⟩
private def prime73 : SmallPrime := ⟨73, by norm_num⟩
private def prime79 : SmallPrime := ⟨79, by norm_num⟩
private def prime83 : SmallPrime := ⟨83, by norm_num⟩
private def prime89 : SmallPrime := ⟨89, by norm_num⟩
private def prime97 : SmallPrime := ⟨97, by norm_num⟩
private def prime101 : SmallPrime := ⟨101, by norm_num⟩
private def prime103 : SmallPrime := ⟨103, by norm_num⟩
private def prime107 : SmallPrime := ⟨107, by norm_num⟩
private def prime109 : SmallPrime := ⟨109, by norm_num⟩
private def prime113 : SmallPrime := ⟨113, by norm_num⟩
private def prime127 : SmallPrime := ⟨127, by norm_num⟩
private def prime131 : SmallPrime := ⟨131, by norm_num⟩
private def prime137 : SmallPrime := ⟨137, by norm_num⟩
private def prime139 : SmallPrime := ⟨139, by norm_num⟩
private def prime149 : SmallPrime := ⟨149, by norm_num⟩
private def prime151 : SmallPrime := ⟨151, by norm_num⟩
private def prime157 : SmallPrime := ⟨157, by norm_num⟩
private def prime163 : SmallPrime := ⟨163, by norm_num⟩
private def prime167 : SmallPrime := ⟨167, by norm_num⟩
private def prime173 : SmallPrime := ⟨173, by norm_num⟩
private def prime179 : SmallPrime := ⟨179, by norm_num⟩
private def prime181 : SmallPrime := ⟨181, by norm_num⟩
private def prime191 : SmallPrime := ⟨191, by norm_num⟩
private def prime193 : SmallPrime := ⟨193, by norm_num⟩
private def prime197 : SmallPrime := ⟨197, by norm_num⟩
private def prime199 : SmallPrime := ⟨199, by norm_num⟩
private def prime211 : SmallPrime := ⟨211, by norm_num⟩
private def prime223 : SmallPrime := ⟨223, by norm_num⟩
private def prime227 : SmallPrime := ⟨227, by norm_num⟩
private def prime229 : SmallPrime := ⟨229, by norm_num⟩
private def prime233 : SmallPrime := ⟨233, by norm_num⟩
private def prime239 : SmallPrime := ⟨239, by norm_num⟩
private def prime241 : SmallPrime := ⟨241, by norm_num⟩
private def prime251 : SmallPrime := ⟨251, by norm_num⟩
private def prime257 : SmallPrime := ⟨257, by norm_num⟩
private def prime263 : SmallPrime := ⟨263, by norm_num⟩
private def prime269 : SmallPrime := ⟨269, by norm_num⟩
private def prime271 : SmallPrime := ⟨271, by norm_num⟩
private def prime277 : SmallPrime := ⟨277, by norm_num⟩
private def prime281 : SmallPrime := ⟨281, by norm_num⟩
private def prime283 : SmallPrime := ⟨283, by norm_num⟩
private def prime293 : SmallPrime := ⟨293, by norm_num⟩
private def prime307 : SmallPrime := ⟨307, by norm_num⟩
private def prime311 : SmallPrime := ⟨311, by norm_num⟩
private def prime313 : SmallPrime := ⟨313, by norm_num⟩
private def prime317 : SmallPrime := ⟨317, by norm_num⟩
private def prime331 : SmallPrime := ⟨331, by norm_num⟩
private def prime337 : SmallPrime := ⟨337, by norm_num⟩
private def prime347 : SmallPrime := ⟨347, by norm_num⟩
private def prime349 : SmallPrime := ⟨349, by norm_num⟩
private def prime353 : SmallPrime := ⟨353, by norm_num⟩
private def prime359 : SmallPrime := ⟨359, by norm_num⟩
private def prime367 : SmallPrime := ⟨367, by norm_num⟩
private def prime373 : SmallPrime := ⟨373, by norm_num⟩
private def prime379 : SmallPrime := ⟨379, by norm_num⟩
private def prime383 : SmallPrime := ⟨383, by norm_num⟩
private def prime389 : SmallPrime := ⟨389, by norm_num⟩
private def prime397 : SmallPrime := ⟨397, by norm_num⟩
private def prime401 : SmallPrime := ⟨401, by norm_num⟩
private def prime409 : SmallPrime := ⟨409, by norm_num⟩
private def prime419 : SmallPrime := ⟨419, by norm_num⟩
private def prime421 : SmallPrime := ⟨421, by norm_num⟩
private def prime431 : SmallPrime := ⟨431, by norm_num⟩
private def prime433 : SmallPrime := ⟨433, by norm_num⟩
private def prime439 : SmallPrime := ⟨439, by norm_num⟩
private def prime443 : SmallPrime := ⟨443, by norm_num⟩
private def prime449 : SmallPrime := ⟨449, by norm_num⟩
private def prime457 : SmallPrime := ⟨457, by norm_num⟩
private def prime461 : SmallPrime := ⟨461, by norm_num⟩
private def prime463 : SmallPrime := ⟨463, by norm_num⟩
private def prime467 : SmallPrime := ⟨467, by norm_num⟩
private def prime479 : SmallPrime := ⟨479, by norm_num⟩
private def prime487 : SmallPrime := ⟨487, by norm_num⟩
private def prime491 : SmallPrime := ⟨491, by norm_num⟩
private def prime499 : SmallPrime := ⟨499, by norm_num⟩
private def prime503 : SmallPrime := ⟨503, by norm_num⟩
private def prime509 : SmallPrime := ⟨509, by norm_num⟩
private def prime521 : SmallPrime := ⟨521, by norm_num⟩
private def prime523 : SmallPrime := ⟨523, by norm_num⟩
private def prime541 : SmallPrime := ⟨541, by norm_num⟩
private def prime547 : SmallPrime := ⟨547, by norm_num⟩
private def prime557 : SmallPrime := ⟨557, by norm_num⟩
private def prime563 : SmallPrime := ⟨563, by norm_num⟩
private def prime569 : SmallPrime := ⟨569, by norm_num⟩
private def prime571 : SmallPrime := ⟨571, by norm_num⟩
private def prime577 : SmallPrime := ⟨577, by norm_num⟩
private def prime587 : SmallPrime := ⟨587, by norm_num⟩
private def prime593 : SmallPrime := ⟨593, by norm_num⟩
private def prime599 : SmallPrime := ⟨599, by norm_num⟩
private def prime601 : SmallPrime := ⟨601, by norm_num⟩
private def prime607 : SmallPrime := ⟨607, by norm_num⟩
private def prime617 : SmallPrime := ⟨617, by norm_num⟩
private def prime631 : SmallPrime := ⟨631, by norm_num⟩
private def prime641 : SmallPrime := ⟨641, by norm_num⟩
private def prime643 : SmallPrime := ⟨643, by norm_num⟩
private def prime647 : SmallPrime := ⟨647, by norm_num⟩
private def prime673 : SmallPrime := ⟨673, by norm_num⟩
private def prime683 : SmallPrime := ⟨683, by norm_num⟩
private def prime691 : SmallPrime := ⟨691, by norm_num⟩
private def prime719 : SmallPrime := ⟨719, by norm_num⟩
private def prime727 : SmallPrime := ⟨727, by norm_num⟩
private def prime733 : SmallPrime := ⟨733, by norm_num⟩
private def prime739 : SmallPrime := ⟨739, by norm_num⟩
private def prime743 : SmallPrime := ⟨743, by norm_num⟩
private def prime751 : SmallPrime := ⟨751, by norm_num⟩
private def prime761 : SmallPrime := ⟨761, by norm_num⟩
private def prime769 : SmallPrime := ⟨769, by norm_num⟩
private def prime809 : SmallPrime := ⟨809, by norm_num⟩
private def prime811 : SmallPrime := ⟨811, by norm_num⟩
private def prime823 : SmallPrime := ⟨823, by norm_num⟩
private def prime839 : SmallPrime := ⟨839, by norm_num⟩
private def prime857 : SmallPrime := ⟨857, by norm_num⟩
private def prime863 : SmallPrime := ⟨863, by norm_num⟩
private def prime881 : SmallPrime := ⟨881, by norm_num⟩
private def prime887 : SmallPrime := ⟨887, by norm_num⟩
private def prime911 : SmallPrime := ⟨911, by norm_num⟩
private def prime919 : SmallPrime := ⟨919, by norm_num⟩
private def prime929 : SmallPrime := ⟨929, by norm_num⟩
private def prime937 : SmallPrime := ⟨937, by norm_num⟩
private def prime953 : SmallPrime := ⟨953, by norm_num⟩
private def prime967 : SmallPrime := ⟨967, by norm_num⟩
private def prime971 : SmallPrime := ⟨971, by norm_num⟩
private def prime977 : SmallPrime := ⟨977, by norm_num⟩
private def prime983 : SmallPrime := ⟨983, by norm_num⟩
private def prime991 : SmallPrime := ⟨991, by norm_num⟩
private def prime997 : SmallPrime := ⟨997, by norm_num⟩
private def prime1009 : SmallPrime := ⟨1009, by norm_num⟩
private def prime1013 : SmallPrime := ⟨1013, by norm_num⟩
private def prime1021 : SmallPrime := ⟨1021, by norm_num⟩
private def prime1031 : SmallPrime := ⟨1031, by norm_num⟩
private def prime1033 : SmallPrime := ⟨1033, by norm_num⟩
private def prime1039 : SmallPrime := ⟨1039, by norm_num⟩
private def prime1049 : SmallPrime := ⟨1049, by norm_num⟩
private def prime1051 : SmallPrime := ⟨1051, by norm_num⟩
private def prime1063 : SmallPrime := ⟨1063, by norm_num⟩
private def prime1069 : SmallPrime := ⟨1069, by norm_num⟩
private def prime1087 : SmallPrime := ⟨1087, by norm_num⟩
private def prime1093 : SmallPrime := ⟨1093, by norm_num⟩
private def prime1097 : SmallPrime := ⟨1097, by norm_num⟩
private def prime1103 : SmallPrime := ⟨1103, by norm_num⟩
private def prime1129 : SmallPrime := ⟨1129, by norm_num⟩
private def prime1151 : SmallPrime := ⟨1151, by norm_num⟩
private def prime1153 : SmallPrime := ⟨1153, by norm_num⟩
private def prime1163 : SmallPrime := ⟨1163, by norm_num⟩
private def prime1181 : SmallPrime := ⟨1181, by norm_num⟩
private def prime1193 : SmallPrime := ⟨1193, by norm_num⟩
private def prime1201 : SmallPrime := ⟨1201, by norm_num⟩
private def prime1217 : SmallPrime := ⟨1217, by norm_num⟩
private def prime1249 : SmallPrime := ⟨1249, by norm_num⟩
private def prime1289 : SmallPrime := ⟨1289, by norm_num⟩
private def prime1321 : SmallPrime := ⟨1321, by norm_num⟩
private def prime1327 : SmallPrime := ⟨1327, by norm_num⟩
private def prime1399 : SmallPrime := ⟨1399, by norm_num⟩
private def prime1423 : SmallPrime := ⟨1423, by norm_num⟩
private def prime1429 : SmallPrime := ⟨1429, by norm_num⟩
private def prime1433 : SmallPrime := ⟨1433, by norm_num⟩
private def prime1459 : SmallPrime := ⟨1459, by norm_num⟩
private def prime1471 : SmallPrime := ⟨1471, by norm_num⟩
private def prime1481 : SmallPrime := ⟨1481, by norm_num⟩
private def prime1553 : SmallPrime := ⟨1553, by norm_num⟩
private def prime1579 : SmallPrime := ⟨1579, by norm_num⟩
private def prime1597 : SmallPrime := ⟨1597, by norm_num⟩
private def prime1601 : SmallPrime := ⟨1601, by norm_num⟩
private def prime1609 : SmallPrime := ⟨1609, by norm_num⟩
private def prime1613 : SmallPrime := ⟨1613, by norm_num⟩
private def prime1627 : SmallPrime := ⟨1627, by norm_num⟩
private def prime1657 : SmallPrime := ⟨1657, by norm_num⟩
private def prime1699 : SmallPrime := ⟨1699, by norm_num⟩
private def prime1709 : SmallPrime := ⟨1709, by norm_num⟩
private def prime1721 : SmallPrime := ⟨1721, by norm_num⟩
private def prime1723 : SmallPrime := ⟨1723, by norm_num⟩
private def prime1753 : SmallPrime := ⟨1753, by norm_num⟩
private def prime1777 : SmallPrime := ⟨1777, by norm_num⟩
private def prime1789 : SmallPrime := ⟨1789, by norm_num⟩
private def prime1801 : SmallPrime := ⟨1801, by norm_num⟩
private def prime1811 : SmallPrime := ⟨1811, by norm_num⟩
private def prime1831 : SmallPrime := ⟨1831, by norm_num⟩
private def prime1889 : SmallPrime := ⟨1889, by norm_num⟩
private def prime1913 : SmallPrime := ⟨1913, by norm_num⟩
private def prime1999 : SmallPrime := ⟨1999, by norm_num⟩
private def prime2003 : SmallPrime := ⟨2003, by norm_num⟩
private def prime2011 : SmallPrime := ⟨2011, by norm_num⟩
private def prime2017 : SmallPrime := ⟨2017, by norm_num⟩
private def prime2089 : SmallPrime := ⟨2089, by norm_num⟩
private def prime2113 : SmallPrime := ⟨2113, by norm_num⟩
private def prime2129 : SmallPrime := ⟨2129, by norm_num⟩
private def prime2143 : SmallPrime := ⟨2143, by norm_num⟩
private def prime2273 : SmallPrime := ⟨2273, by norm_num⟩
private def prime2281 : SmallPrime := ⟨2281, by norm_num⟩
private def prime2287 : SmallPrime := ⟨2287, by norm_num⟩
private def prime2351 : SmallPrime := ⟨2351, by norm_num⟩
private def prime2381 : SmallPrime := ⟨2381, by norm_num⟩
private def prime2383 : SmallPrime := ⟨2383, by norm_num⟩
private def prime2393 : SmallPrime := ⟨2393, by norm_num⟩
private def prime2411 : SmallPrime := ⟨2411, by norm_num⟩
private def prime2441 : SmallPrime := ⟨2441, by norm_num⟩
private def prime2593 : SmallPrime := ⟨2593, by norm_num⟩
private def prime2657 : SmallPrime := ⟨2657, by norm_num⟩
private def prime2671 : SmallPrime := ⟨2671, by norm_num⟩
private def prime2687 : SmallPrime := ⟨2687, by norm_num⟩
private def prime2689 : SmallPrime := ⟨2689, by norm_num⟩
private def prime2731 : SmallPrime := ⟨2731, by norm_num⟩
private def prime2767 : SmallPrime := ⟨2767, by norm_num⟩
private def prime2791 : SmallPrime := ⟨2791, by norm_num⟩
private def prime2833 : SmallPrime := ⟨2833, by norm_num⟩
private def prime2857 : SmallPrime := ⟨2857, by norm_num⟩
private def prime2953 : SmallPrime := ⟨2953, by norm_num⟩
private def prime2969 : SmallPrime := ⟨2969, by norm_num⟩
private def prime2971 : SmallPrime := ⟨2971, by norm_num⟩
private def prime3061 : SmallPrime := ⟨3061, by norm_num⟩
private def prime3109 : SmallPrime := ⟨3109, by norm_num⟩
private def prime3121 : SmallPrime := ⟨3121, by norm_num⟩
private def prime3191 : SmallPrime := ⟨3191, by norm_num⟩
private def prime3257 : SmallPrime := ⟨3257, by norm_num⟩
private def prime3271 : SmallPrime := ⟨3271, by norm_num⟩
private def prime3331 : SmallPrime := ⟨3331, by norm_num⟩
private def prime3343 : SmallPrime := ⟨3343, by norm_num⟩
private def prime3361 : SmallPrime := ⟨3361, by norm_num⟩
private def prime3389 : SmallPrime := ⟨3389, by norm_num⟩
private def prime3391 : SmallPrime := ⟨3391, by norm_num⟩
private def prime3449 : SmallPrime := ⟨3449, by norm_num⟩
private def prime3457 : SmallPrime := ⟨3457, by norm_num⟩
private def prime3463 : SmallPrime := ⟨3463, by norm_num⟩
private def prime3541 : SmallPrime := ⟨3541, by norm_num⟩
private def prime3739 : SmallPrime := ⟨3739, by norm_num⟩
private def prime3761 : SmallPrime := ⟨3761, by norm_num⟩
private def prime3881 : SmallPrime := ⟨3881, by norm_num⟩
private def prime3943 : SmallPrime := ⟨3943, by norm_num⟩
private def prime4049 : SmallPrime := ⟨4049, by norm_num⟩
private def prime4051 : SmallPrime := ⟨4051, by norm_num⟩
private def prime4057 : SmallPrime := ⟨4057, by norm_num⟩
private def prime4153 : SmallPrime := ⟨4153, by norm_num⟩
private def prime4177 : SmallPrime := ⟨4177, by norm_num⟩
private def prime4201 : SmallPrime := ⟨4201, by norm_num⟩
private def prime4271 : SmallPrime := ⟨4271, by norm_num⟩
private def prime4273 : SmallPrime := ⟨4273, by norm_num⟩
private def prime4297 : SmallPrime := ⟨4297, by norm_num⟩
private def prime4409 : SmallPrime := ⟨4409, by norm_num⟩
private def prime4421 : SmallPrime := ⟨4421, by norm_num⟩
private def prime4481 : SmallPrime := ⟨4481, by norm_num⟩
private def prime4513 : SmallPrime := ⟨4513, by norm_num⟩
private def prime4523 : SmallPrime := ⟨4523, by norm_num⟩
private def prime4643 : SmallPrime := ⟨4643, by norm_num⟩
private def prime4657 : SmallPrime := ⟨4657, by norm_num⟩
private def prime4721 : SmallPrime := ⟨4721, by norm_num⟩
private def prime4733 : SmallPrime := ⟨4733, by norm_num⟩
private def prime4751 : SmallPrime := ⟨4751, by norm_num⟩
private def prime4871 : SmallPrime := ⟨4871, by norm_num⟩
private def prime4999 : SmallPrime := ⟨4999, by norm_num⟩
private def prime5113 : SmallPrime := ⟨5113, by norm_num⟩
private def prime5153 : SmallPrime := ⟨5153, by norm_num⟩
private def prime5209 : SmallPrime := ⟨5209, by norm_num⟩
private def prime5279 : SmallPrime := ⟨5279, by norm_num⟩
private def prime5347 : SmallPrime := ⟨5347, by norm_num⟩
private def prime5419 : SmallPrime := ⟨5419, by norm_num⟩
private def prime5441 : SmallPrime := ⟨5441, by norm_num⟩
private def prime5471 : SmallPrime := ⟨5471, by norm_num⟩
private def prime5569 : SmallPrime := ⟨5569, by norm_num⟩
private def prime5581 : SmallPrime := ⟨5581, by norm_num⟩
private def prime5641 : SmallPrime := ⟨5641, by norm_num⟩
private def prime5669 : SmallPrime := ⟨5669, by norm_num⟩
private def prime5711 : SmallPrime := ⟨5711, by norm_num⟩
private def prime5737 : SmallPrime := ⟨5737, by norm_num⟩
private def prime5821 : SmallPrime := ⟨5821, by norm_num⟩
private def prime5981 : SmallPrime := ⟨5981, by norm_num⟩
private def prime6043 : SmallPrime := ⟨6043, by norm_num⟩
private def prime6337 : SmallPrime := ⟨6337, by norm_num⟩
private def prime6353 : SmallPrime := ⟨6353, by norm_num⟩
private def prime6361 : SmallPrime := ⟨6361, by norm_num⟩
private def prime6529 : SmallPrime := ⟨6529, by norm_num⟩
private def prime6553 : SmallPrime := ⟨6553, by norm_num⟩
private def prime6563 : SmallPrime := ⟨6563, by norm_num⟩
private def prime6679 : SmallPrime := ⟨6679, by norm_num⟩
private def prime6959 : SmallPrime := ⟨6959, by norm_num⟩
private def prime7001 : SmallPrime := ⟨7001, by norm_num⟩
private def prime7057 : SmallPrime := ⟨7057, by norm_num⟩
private def prime7151 : SmallPrime := ⟨7151, by norm_num⟩
private def prime7351 : SmallPrime := ⟨7351, by norm_num⟩
private def prime7393 : SmallPrime := ⟨7393, by norm_num⟩
private def prime7487 : SmallPrime := ⟨7487, by norm_num⟩
private def prime7489 : SmallPrime := ⟨7489, by norm_num⟩
private def prime7753 : SmallPrime := ⟨7753, by norm_num⟩
private def prime8101 : SmallPrime := ⟨8101, by norm_num⟩
private def prime8161 : SmallPrime := ⟨8161, by norm_num⟩
private def prime8191 : SmallPrime := ⟨8191, by norm_num⟩

private def batch0 : List (List SmallPrime × ℕ × ℕ) := [
  ([], 0, 0),
  ([], 1000000, 0),
  ([prime3], 2000000, 0),
  ([prime7], 1200000, 0),
  ([prime3, prime5], 2666667, 0),
  ([prime31], 1034483, 0),
  ([prime3, prime3, prime7], 2400000, 0),
  ([prime127], 1008000, 0),
  ([prime3, prime5, prime17], 2844445, 0),
  ([prime7, prime73], 1216902, 0),
  ([prime3, prime11, prime31], 2298851, 0),
  ([prime23, prime89], 1059661, 0),
  ([prime3, prime3, prime5, prime7, prime13], 3490910, 0),
  ([prime8191], 1000245, 0),
  ([prime3, prime43, prime127], 2065423, 0),
  ([prime7, prime31, prime151], 1249864, 0),
  ([prime3, prime5, prime17, prime257], 2855948, 0),
  ([], 1000123, 47859),
  ([prime3, prime3, prime3, prime7, prime19, prime73], 2577283, 0),
  ([], 1000123, 170021) ]

private def batch1 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime31, prime41], 3144112, 0),
  ([prime7, prime7, prime127, prime337], 1213359, 0),
  ([prime3, prime23, prime89, prime683], 2122693, 0),
  ([prime47], 1022348, 135031),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime241], 3739673, 0),
  ([prime31, prime601, prime1801], 1036913, 0),
  ([prime3, prime2731, prime8191], 2001466, 0),
  ([prime7, prime73], 1217199, 131237),
  ([prime3, prime5, prime29, prime43, prime113, prime127], 2881974, 0),
  ([prime233, prime1103, prime2089], 1005969, 0),
  ([prime3, prime3, prime7, prime11, prime31, prime151, prime331], 2786257, 0),
  ([], 1000245, 1026346619),
  ([prime3, prime5, prime17, prime257], 2856297, 3673),
  ([prime7, prime23, prime89], 1271904, 150273),
  ([prime3], 2000489, 5584721027),
  ([prime31, prime71, prime127], 1058130, 119406),
  ([prime3, prime3, prime3, prime5, prime7, prime13, prime19, prime37, prime73, prime109], 3892394, 0),
  ([prime223], 1004771, 514645583),
  ([prime3], 2000489, 45927186934),
  ([prime7, prime79, prime8191], 1216179, 20356) ]

private def batch2 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime17, prime31, prime41], 3354538, 26762),
  ([], 1000367, 63077063445),
  ([prime3, prime3, prime7, prime7, prime43, prime127, prime337, prime5419], 2486973, 0),
  ([prime431], 1002699, 19540331957),
  ([prime3, prime5, prime23, prime89, prime397, prime683, prime2113], 2839460, 0),
  ([prime7, prime31, prime73, prime151, prime631], 1269793, 9417),
  ([prime3, prime47], 2045194, 292397347205),
  ([prime2351, prime4513], 1001015, 3815867),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime97, prime241, prime257, prime673], 3800440, 0),
  ([prime127], 1008370, 3082546213144),
  ([prime3, prime11, prime31, prime251, prime601, prime1801, prime4051], 2314641, 0),
  ([prime7, prime103, prime2143], 1212892, 66500856),
  ([prime3, prime5, prime53, prime157, prime1613, prime2731, prime8191], 2740871, 0),
  ([prime6361], 1000646, 1204572877598),
  ([prime3, prime3, prime3, prime3, prime7, prime19, prime73], 2578227, 10035729893),
  ([prime23, prime31, prime89, prime881, prime3191], 1098329, 87166),
  ([prime3, prime5, prime17, prime29, prime43, prime113, prime127], 3074857, 10133280),
  ([prime7], 1200587, 2995531402771822),
  ([prime3, prime59, prime233, prime1103, prime2089], 2047734, 2222460),
  ([], 1000489, 90781435454105559) ]

private def batch3 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime3, prime5, prime5, prime7, prime11, prime13, prime31, prime41, prime61, prime151, prime331, prime1321], 4231343, 0),
  ([], 1000489, 36926466204412868),
  ([prime3], 2000977, 130748769779828699),
  ([prime7, prime7, prime73, prime127, prime337], 1230900, 42452537307),
  ([prime3, prime5, prime17, prime257, prime641], 2861465, 367666178208),
  ([prime31, prime8191], 1035241, 87856169835284),
  ([prime3, prime3, prime7, prime23, prime67, prime89, prime683], 2587683, 4335582401),
  ([], 1000611, 118214624520407386781),
  ([prime3, prime5, prime137, prime953], 2690887, 43934510221958),
  ([prime7, prime47], 1227416, 394235188550666547),
  ([prime3, prime11, prime31, prime43, prime71, prime127, prime281], 2418269, 8786389565),
  ([], 1000611, 451572344414977800313),
  ([prime3, prime3, prime3, prime5, prime7, prime13, prime17, prime19, prime37, prime73, prime109, prime241, prime433], 4180463, 28328),
  ([prime439], 1002901, 15495229042218321863),
  ([prime3, prime223, prime1777], 2011409, 3717108504177310),
  ([prime7, prime31, prime151, prime601, prime1801], 1253258, 478091321695),
  ([prime3, prime5, prime229, prime457], 2685940, 9512928904701297),
  ([prime23, prime89, prime127], 1068791, 314893153416834554),
  ([prime3, prime3, prime7, prime79, prime2731, prime8191], 2434139, 180690061010),
  ([prime2687], 1001106, 27498671641412177730) ]

private def batch4 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime17, prime31, prime41, prime257], 3368927, 169416214714079),
  ([prime7, prime73, prime2593], 1218264, 56992404609380246),
  ([prime3, prime83], 2026175, 3520314196239568897250),
  ([prime167], 1006798, 11004048322926252442823),
  ([prime3, prime3, prime5, prime7, prime7, prime13, prime29, prime43, prime113, prime127, prime337, prime1429, prime5419], 3789229, 11745),
  ([prime31], 1035241, 319070368440225089029768),
  ([prime3, prime431], 2006131, 42963998792018807018967),
  ([prime7, prime233, prime1103, prime2089, prime4177], 1208042, 863989338204),
  ([prime3, prime5, prime17, prime23, prime89, prime353, prime397, prime683, prime2113], 3038498, 834538715),
  ([], 1000733, 145135239641179231000986410),
  ([prime3, prime3, prime3, prime7, prime11, prime19, prime31, prime73, prime151, prime331, prime631], 2997925, 280324192),
  ([prime127, prime911, prime8191], 1010095, 2186323794444105954),
  ([prime3, prime5, prime47, prime277, prime1013, prime1657], 2742542, 3838632904229518),
  ([prime7], 1201026, 861586598905723813023116444),
  ([prime3, prime283, prime2351, prime4513], 2010135, 1395359939087065939),
  ([prime31, prime191], 1040846, 2088392990203544550196917),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime97, prime193, prime241, prime257, prime673], 3822204, 345308558343),
  ([], 1000855, 67123932752206582351090635189),
  ([prime3, prime43, prime127], 2066937, 9344372289116763551441924),
  ([prime7, prime23, prime73, prime89, prime199], 1297157, 56148265744461573236) ]

private def batch5 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime5, prime11, prime31, prime41, prime101, prime251, prime601, prime1801, prime4051, prime8101], 3199250, 213713),
  ([], 1000855, 208058963729828564754667679817),
  ([prime3, prime3, prime7, prime103, prime307, prime2143, prime2857, prime6529], 2436151, 45411978971696),
  ([], 1000855, 2921735070038873097132087826851),
  ([prime3, prime5, prime17, prime53, prime157, prime1613, prime2731, prime8191], 2925024, 203817645695635),
  ([prime7, prime7, prime31, prime71, prime127, prime151, prime337], 1283033, 6390829436924232917),
  ([prime3, prime107, prime6361], 2021339, 27243662370828187706679827),
  ([], 1000978, 158319269810926943087309521112212),
  ([prime3, prime3, prime3, prime3, prime5, prime7, prime13, prime19, prime37, prime73, prime109], 3895246, 989411713939172171050),
  ([], 1000978, 209951924317884370754364437970436),
  ([prime3, prime11, prime11, prime23, prime31, prime89, prime683, prime881, prime2971, prime3191], 2446331, 4722552505173),
  ([prime7, prime223], 1206608, 1439782043682933117647850934686),
  ([prime3, prime5, prime17, prime29, prime43, prime113, prime127, prime257, prime5153], 3089022, 132078853926626332),
  ([prime3391], 1001273, 567215300957252204113280462063),
  ([prime3, prime3, prime7, prime571], 2406568, 175794089424336304352121552560),
  ([prime31, prime47], 1058505, 8871474527302594981686385150165),
  ([prime3, prime5, prime59, prime233, prime1103, prime2089], 2731646, 117020484761911016329171),
  ([prime7, prime73, prime79, prime937, prime6553, prime8191], 1235720, 80059195522458085990),
  ([prime3, prime2833], 2002906, 38325787044374468202483506284427),
  ([prime127, prime239], 1013366, 19936528681775098075485449422534) ]

private def batch6 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime3, prime5, prime5, prime7, prime11, prime13, prime17, prime31, prime41, prime61, prime151, prime241, prime331, prime1321], 4535084, 205409345237553),
  ([prime23, prime89, prime727], 1062289, 1101562957295662695257191044871),
  ([prime3], 2002199, 1052149683743785133136747199707178776),
  ([prime7], 1201320, 79299153123481961605410667218603056),
  ([prime3, prime5, prime5581], 2670077, 248827182711174991563359946590641),
  ([prime31, prime601, prime1801], 1037926, 548633296946136821969552007195),
  ([prime3, prime3, prime3, prime7, prime7, prime19, prime43, prime73, prime127, prime337, prime5419], 2672310, 439948896538342265594),
  ([], 1001100, 9349474543578178522962800689185581125),
  ([prime3, prime5, prime17, prime257, prime641], 2863213, 4423203031746763075077701567373),
  ([prime7, prime431], 1204120, 25145256405971127609668911740714008),
  ([prime3, prime11, prime31, prime131, prime2731, prime8191], 2320635, 23735855802231660578103591),
  ([prime263], 1005058, 8750885955731408336114794371458296065),
  ([prime3, prime3, prime5, prime7, prime13, prime23, prime67, prime89, prime397, prime683, prime2113], 3777524, 3578704505737107548097),
  ([prime127], 1009232, 7582505369192002749420577224262741025),
  ([prime3], 2002444, 2898935627985561638902251418611793326065),
  ([prime7, prime31, prime73, prime151, prime271, prime631], 1275603, 63704968870035294602311770210),
  ([prime3, prime5, prime17, prime17, prime137, prime953], 2872032, 59105971657350519039899244238994),
  ([], 1001222, 157500201152435535697932442686667958517597),
  ([prime3, prime3, prime7, prime47, prime139], 2474260, 559687070108988812863238562770692198),
  ([], 1001222, 558841441295981639340649822198903407786930) ]

private def batch7 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime29, prime31, prime41, prime43, prime71, prime113, prime127, prime281], 3462527, 2427839755792413554931270),
  ([prime7, prime2351, prime4513], 1202244, 15120128607795512369836506287859840),
  ([prime3], 2002444, 232373702560326840314331363054209593537084),
  ([prime23, prime89, prime8191], 1061215, 625933375578008759658220551970018542),
  ([prime3, prime3, prime3, prime5, prime7, prime13, prime17, prime19, prime37, prime73, prime97, prime109, prime241, prime257, prime433, prime577, prime673], 4257859, 7102343365352742),
  ([prime31, prime233, prime1103, prime2089], 1041802, 90896310321304341667134294334123),
  ([prime3, prime439, prime1753], 2008417, 26263835405934699320284407774672244598),
  ([prime7, prime7, prime7, prime127, prime337], 1214842, 4350399276280322044785882819833063209),
  ([prime3, prime5, prime149, prime223, prime593, prime1777], 2706674, 646560860957727866073456933892142),
  ([], 1001344, 406077260287163363331292539976181928704108706),
  ([prime3, prime3, prime7, prime11, prime31, prime151, prime251, prime331, prime601, prime1801, prime4051], 2807450, 1197079099680642566253124),
  ([], 1001344, 481372661842699058669344402959743980140099787),
  ([prime3, prime5, prime17, prime229, prime457, prime1217], 2869462, 169216537470434055682457712455254097),
  ([prime7, prime73, prime103, prime919, prime2143], 1232519, 20103657155505541017745539938549229),
  ([prime3, prime23, prime43, prime89, prime127, prime617, prime683], 2198107, 267521694558738500323098241717202),
  ([prime31, prime31, prime311], 1039226, 66757872926361811422268469870844531660103),
  ([prime3, prime3, prime5, prime7, prime13, prime13, prime53, prime79, prime157, prime313, prime1249, prime1613, prime2731, prime3121, prime8191], 3653995, 34440909637535183),
  ([], 1001467, 33151759076780831457051766053805290092868996835),
  ([prime3, prime2687], 2003678, 19596465626629507772134389689640912412754426),
  ([prime7, prime6361, prime6679], 1202129, 1879759002571333099842785905450294930647) ]

private def batch8 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime17, prime31, prime41, prime257], 3371395, 23562071089555034476837498625914573398),
  ([prime47, prime127, prime1289], 1032713, 160252488848759268353869183390006270498322),
  ([prime3, prime3, prime3, prime3, prime3, prime7, prime19, prime73, prime163, prime2593], 2597778, 5658869773495922193725894981866173267),
  ([], 1001467, 9946022665173966226106381171713880543780307559157),
  ([prime3, prime5, prime83], 2703547, 10771177093429180613822347391491932618041499764),
  ([prime7, prime23, prime31, prime89, prime151, prime881, prime3191], 1328136, 191826569888912048811731815514274568),
  ([prime3, prime167, prime499, prime1163, prime2657], 2021626, 46992864689346601722175391045074080884),
  ([], 1001467, 183030585686527907615870429518635450739356271824433),
  ([prime3, prime3, prime5, prime7, prime7, prime13, prime17, prime29, prime43, prime113, prime127, prime241, prime337, prime1429, prime3361, prime5419], 4062939, 11503477658342608000742),
  ([prime4057, prime8191], 1001958, 1495696789179165259832385316923002843350103),
  ([prime3, prime11, prime31], 2302502, 540430732629798621232617472655553720200540545178),
  ([prime7, prime73], 1218835, 5831673169251162438673104740095028447327485974213),
  ([prime3, prime5, prime173, prime431], 2692784, 1665601581907294737904383998324308543093160110),
  ([], 1001589, 1591546350287839202252959720449241262204182625030862),
  ([prime3, prime3, prime7, prime59, prime233, prime1103, prime2089, prime4177], 2460572, 2030044433599959992574400536102893978),
  ([prime31, prime71, prime127, prime601, prime1801], 1061911, 117767044374740562390056963322965632320527),
  ([prime3, prime5, prime17, prime23, prime89, prime257, prime353, prime397, prime683, prime2113], 3053022, 725526833947716904318571349165419),
  ([prime7], 1201906, 5674404104512452348937843843350012624669543507963026),
  ([prime3, prime179], 2014494, 512697697769284379821879925674631588073489158662794),
  ([prime359, prime1433], 1005096, 403832200227358328369352996075005454661600138453) ]

private def batch9 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime3, prime3, prime5, prime5, prime7, prime11, prime13, prime19, prime31, prime37, prime41, prime61, prime73, prime109, prime151, prime181, prime331, prime631, prime1321], 4755946, 264032106616925597953758),
  ([], 1001589, 2407379587996539089797137003239904806656016488034927326),
  ([prime3, prime43, prime127, prime911, prime2731, prime8191], 2071991, 6476809568846404996241320282806375398790),
  ([prime7, prime367], 1205346, 2885935938025123759593934501091643934725156318419751),
  ([prime3, prime5, prime17, prime47, prime277, prime1013, prime1657], 2927879, 2244035043977879065273285934635242680317856),
  ([prime31, prime223], 1040942, 911638553493319106897822422504131966015938130669693),
  ([prime3, prime3, prime7], 2404106, 1440019125517582321887984841075555414674556493481450446),
  ([prime23, prime89], 1061474, 53568208917283584908683178000206021637179519985503264),
  ([prime3, prime5, prime283, prime2351, prime3761, prime4513], 2683184, 1995996807330890620366250600609295338033672),
  ([prime7, prime7, prime73, prime127, prime337], 1232403, 3529966060450088005193471069601315563577319704511),
  ([prime3, prime11, prime31, prime191, prime2281], 2315983, 1505764572071206425417724107779792242254401789171),
  ([prime383], 1004340, 3284552480977070419096423114168141115998910398646490773),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime97, prime193, prime241, prime257, prime641, prime673], 3831458, 43183200157618143882469941038646024468),
  ([], 1001711, 7258156889362325718935679543926207629817477607375964657626),
  ([prime3, prime971, prime1553], 2006782, 1206155236596473739415195976260111846138092697730655),
  ([prime7, prime31, prime79, prime151, prime8191], 1268416, 1014305848959357169697290039971900221249121569833),
  ([prime3, prime5, prime29, prime43, prime113, prime127, prime197], 2901355, 1253397587401567087606646483035537920870786766362),
  ([prime7487], 1001967, 6616279987316436217635038888006273209062248906367457030),
  ([prime3, prime3, prime3, prime7, prime19, prime23, prime67, prime73, prime89, prime199, prime683, prime5347], 2796528, 14543521183828950682165746879359254428541),
  ([], 1001833, 159093184951374484109593836369171586832930153188918100715787) ]

private def batch10 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime5, prime11, prime17, prime31, prime41, prime101, prime251, prime401, prime601, prime1801, prime4051, prime8101], 3424429, 12240125354006567580741593237386),
  ([prime7, prime1609], 1202948, 250730341480161303439006307048015113417016247914157144100),
  ([prime3], 2003666, 1271639290086367644881805983543271863784160192165910160884950),
  ([prime127, prime233, prime1103, prime2089], 1015627, 21784115608324970044596447068353570237463989925853),
  ([prime3, prime3, prime5, prime7, prime13, prime103, prime137, prime307, prime409, prime953, prime2143, prime2857, prime3061, prime6529], 3586947, 2215267881339191515035578340841),
  ([prime31], 1036379, 383133816357424886294247578604459120469484654713220285428065),
  ([prime3], 2003666, 25082755608911231243083450967506503707920600277198971712621259),
  ([prime7, prime47, prime73], 1246224, 6401980326503342732133868580182719879551618869134167632336),
  ([prime3, prime5, prime17, prime53, prime157, prime257, prime1613, prime2731, prime8191], 2939364, 11132699035276288520618642954908983936118405),
  ([prime23, prime89], 1061733, 190834377067961876992637083806418291325441339079892058973575),
  ([prime3, prime3, prime7, prime7, prime11, prime31, prime43, prime71, prime127, prime151, prime211, prime281, prime331, prime337, prime5419], 2957602, 3512850972526599697604115500626851281),
  ([], 1001956, 143848183176917931927633325147297857516286267186706964550599382),
  ([prime3, prime5, prime107, prime6361], 2697752, 390185319026919363602275746097622006405074404990590748211),
  ([prime7], 1202347, 1707648852187204401256604726900068435768613323305452509588261219),
  ([prime3, prime643], 2007037, 1237199011667930153190095797046880279841163674017363775681043),
  ([prime31, prime431, prime1721], 1039526, 581174170448268503659218965310975159788061800808769709153),
  ([prime3, prime3, prime3, prime3, prime5, prime7, prime13, prime17, prime19, prime37, prime73, prime109, prime241, prime433], 4186081, 240179522619734390588497421912552567645526522989),
  ([prime127, prime5209], 1010165, 268507281548072479117752290229970303052091585481588148110644),
  ([prime3], 2003911, 129743164745201274440675245763018080732603890693079959812900541243),
  ([prime7, prime439, prime3943], 1205404, 50150566532890880212904970782998048186258254900792118549239) ]

private def batch11 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime11, prime23, prime31, prime41, prime89, prime397, prime683, prime881, prime2113, prime2971, prime3191], 3358747, 14300448328922780769999851797774716193),
  ([prime1327, prime8191], 1002957, 176441399248460464659747500007984054632964846884715818064416),
  ([prime3, prime3, prime7, prime223, prime1777, prime3331], 2417956, 52320956407922188928776002355291751944284596527297203947),
  ([], 1002078, 31468855952093062050432445984672253931342531465549441326991508361),
  ([prime3, prime5, prime17, prime29, prime43, prime113, prime127, prime257, prime449, prime2689, prime5153], 3100490, 3415739247406669776157136819663135221746686103),
  ([prime7, prime31, prime73, prime151, prime601, prime631, prime1801], 1274796, 16904881703933736516676032744296499311433483836471106),
  ([prime3, prime227, prime3391], 2013657, 32895766742147434842415383283531528180089560311595122808121117),
  ([], 1002078, 93382875793335099193656796029086961093715976479026842288850748357660),
  ([prime3, prime3, prime5, prime7, prime13, prime229, prime457, prime571], 3527483, 724332854259350268766181052805505759585964065127692961306),
  ([], 1002078, 575997248526872791788493293253644074407774912045001908615330464836560),
  ([prime3, prime11, prime31, prime47, prime691], 2358236, 6381568701939867074215164471974912985398107782482166241282977),
  ([prime7, prime7, prime23, prime89, prime127, prime337, prime463], 1291057, 766074621714210182824236169618635155329937654616431532987),
  ([prime3, prime5, prime17, prime59, prime233, prime1103, prime2089], 2916959, 331645190129009442057886675707186730166160902591089991170),
  ([prime1399], 1002795, 431761647693562723287276562142654806580088678075868372818252404685),
  ([prime3, prime3, prime3, prime7, prime19, prime73, prime79, prime937, prime2731, prime6553, prime8191], 2620655, 6737810956651742468136514812425317822013810814443),
  ([prime31, prime2351, prime4513], 1037430, 129703162211862571448635963796519127765874110615293583809214563),
  ([prime3, prime5, prime1181, prime2833, prime3541], 2676501, 327233671321816624689580599578692260345667715001547374100544),
  ([prime7, prime1423, prime2687], 1203935, 4456222652065351590803722796309366530144406076227283391850451904),
  ([prime3, prime43, prime127, prime239], 2078447, 50149558593649604550499483857711162868113612119494336519969443299),
  ([prime479, prime1913, prime5737], 1005002, 121777928188463620527350499829153397974483531571847715029072074) ]

private def batch12 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime3, prime5, prime5, prime7, prime11, prime13, prime17, prime31, prime41, prime61, prime97, prime151, prime241, prime257, prime331, prime673, prime1321], 4612716, 1809315623260358394946541448342717519368212),
  ([], 1002200, 1938785767061369462711247004276887547436895711756992503687937612464578626),
  ([prime3, prime23, prime89, prime683, prime727], 2130037, 347594252938843330607025435038620722921634984350004240366849481),
  ([prime7, prime73, prime487, prime2593], 1222565, 6243307221078070294402105607972115256086769977922099867223962532),
  ([prime3, prime5, prime733, prime1709], 2677757, 15553310874537590628971292834836781512187413293340362349910542008),
  ([prime31, prime71, prime127, prime1471], 1060920, 70985548889395712685155811403517736914588716770223737964815364432),
  ([prime3, prime3, prime7, prime83, prime739], 2438279, 8892462207461252587747222030168050946559963264811516863161499297463),
  ([prime8191], 1002445, 16180215700246783400681291413891396543073571726810177871222544781240735),
  ([prime3, prime5, prime17, prime5581], 2851561, 199434554822793326095503265896561946354585034559610123694510439171988),
  ([prime7, prime167], 1210077, 541279795051092205250370111920541787123621332515381917668523630215349989),
  ([prime3, prime11, prime31, prime251, prime601, prime1801, prime4051], 2319166, 994380177989888884995260502737973190272384210924582164378896),
  ([prime503], 1004323, 2520622377050546150268232331106150838013087072112638368480906187624958957),
  ([prime3, prime3, prime3, prime5, prime7, prime7, prime13, prime19, prime29, prime37, prime43, prime73, prime109, prime113, prime127, prime337, prime1429, prime5419], 4230700, 248597751954004573882033112065358547917324489903),
  ([prime23, prime23, prime47, prime89], 1085725, 5078521190865040212823322944502607501968833991486027279608782260189290),
  ([prime3], 2004645, 145055131247010538333682182002863918459147388614314517843534431545638792445),
  ([prime7, prime31, prime103, prime151, prime2143], 1265606, 7100091921156868027688333307515156337869721667911836780553964536253),
  ([prime3, prime5, prime17, prime257, prime641], 2866710, 1572412790898783058034083807865171239402761928610808174635300960771928),
  ([], 1002323, 168558022625197099773456927329928096177401662847950238384075630224569986259595),
  ([prime3, prime3, prime7, prime431, prime1033], 2413520, 11631469850648794183802344718240018470954874397485755938197628491943805),
  ([prime127, prime223], 1014913, 24516250809279454577149944416234166586530568390461071061492050294214513592) ]

private def batch13 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime31, prime41, prime53, prime131, prime157, prime521, prime1613, prime2731, prime8191], 3268907, 23433253519262750768661995645694441107205962609156664),
  ([prime7, prime73, prime233, prime1103, prime2089, prime4177], 1227152, 3083999549535435741892710678002699201436198825737050450641998909),
  ([prime3, prime263, prime1049], 2014493, 5246235712261415987459569480773874098805582629363920396963324622776173999),
  ([], 1002445, 4863301870628194214907203199755425717517960706432812175606072175528833151982931),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime23, prime67, prime89, prime241, prime353, prime397, prime683, prime2113, prime7393], 4063252, 4760193103809259295204731467816871973865466323793634),
  ([prime31, prime6361], 1037175, 116714136934643249388900956776448745585565303451451942091004934294661630169),
  ([prime3, prime43, prime127, prime4523], 2070678, 243041671722075563902757959399580603510270790971164155699141791755871005),
  ([prime7], 1202934, 23986252918602725374988629016685687185957629259949323477706080118298109300885040),
  ([prime3, prime5, prime269], 2683198, 81620770447484691652960709302604422944123952857921709751437025727967631726852),
  ([], 1002445, 595552264590163070245134962379785900658032157142252945858890474299115638371027421),
  ([prime3, prime3, prime3, prime3, prime7, prime11, prime19, prime31, prime73, prime151, prime271, prime331, prime631, prime811], 3017943, 686385929307881046933463801086385615820319225513390881420482),
  ([], 1002445, 1409320243684418819080559574136571430315645104313358777624540054658344146941923762),
  ([prime3, prime5, prime17, prime17, prime137, prime257, prime953], 2886817, 6814109460420220892880375190485117121014858944290774872255251350426027),
  ([prime7, prime7, prime79, prime127, prime337, prime911, prime8191], 1233628, 10179470465782026268699685430301901825470139821699556603686236530898),
  ([prime3, prime1097], 2006966, 6989254372568638301060168917779288996566502747010609206106003396219466404239573),
  ([prime23, prime31, prime89, prime601, prime881, prime1801, prime3191], 1103061, 97566663445442875981156161495621101631623699665012596783088351473),
  ([prime3, prime3, prime5, prime7, prime13, prime47, prime139, prime277, prime1013, prime1657], 3622629, 5225873170491671974479610214296227618933258861573592150626573530318),
  ([], 1002567, 79109756088572000166286050983823004694840644035487426483333793687089261346692646024),
  ([prime3], 2005134, 26380005943212851740720124377977460891569811441645588166557913231128259496825308728),
  ([prime7, prime73], 1220026, 39416737564712286890042381309173003298540128881462969633617594941453930244772826) ]

private def batch14 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime17, prime29, prime31, prime41, prime43, prime71, prime113, prime127, prime281], 3698325, 229559045675759818034021299560925230496036531139068928177933163754),
  ([], 1002567, 3686708656267268721425408527443280383101827355494044300656129165612354971604563897503),
  ([prime3, prime3, prime7, prime283, prime2351, prime4513], 2416287, 7938337363924012823127871263277364249794310183367657085710799949509181909),
  ([], 1002567, 10216589025208286086642206655768446352365248463412480915846517247986363492350930887728),
  ([prime3, prime5, prime569], 2678227, 2842460565965509090219263881507516402762423603792582066241209657228070501461229361),
  ([prime7, prime31, prime151, prime191], 1259548, 9221920290584361545983908903712447087028054636429820473609666816392826144825045),
  ([prime3, prime23, prime89, prime683, prime2003, prime2731, prime8191], 2130246, 29116994497322147720769780715163372424118240225564120455717138800464),
  ([prime127], 1010711, 1758669622332036191069827433406866272070885613013827007553081406649571659536961104084),
  ([prime3, prime3, prime3, prime5, prime7, prime13, prime17, prime19, prime37, prime73, prime97, prime109, prime193, prime241, prime257, prime433, prime577, prime673, prime1153, prime6337], 4290304, 79305042883366044586791008256373850379101488399975),
  ([], 1002690, 151918886640214214055546204430963200687158134912678152343549754928695496591051850665868),
  ([prime3, prime11, prime31, prime59, prime233, prime1103, prime2089], 2358895, 40128556773120349877260837846563978074972118214937790888185306890560257785),
  ([prime7], 1203228, 558289237812064992675705232237258298632454954533497621189494401189257374154408403789997),
  ([prime3, prime5, prime293, prime439, prime1753], 2690703, 1172802783461220187249238732494931592056581349585886721067579864340074243381836),
  ([], 1002690, 5030577432379112958460940688372032309461283399563368780001173959390223702997631976424954),
  ([prime3, prime3, prime7, prime7, prime7, prime43, prime127, prime337, prime5419], 2492748, 68464061575910603522415985180005672218003275094153613047101903034471829049),
  ([prime31, prime4721], 1037485, 151951951255932794468249459655193734182688741045160621685591448513735789019186077638),
  ([prime3, prime5, prime17, prime149, prime223, prime593, prime1777], 2890998, 2884670813915409386384573661420661726849297614865731297070737021394357915444),
  ([prime7, prime23, prime73, prime89, prime199], 1299534, 695830545122410294486194237349417801652139052141475642242202355768186441100147522),
  ([prime3, prime1193], 2007063, 112807537733863531015267018269247407534020606188704645933965687518944319772168019327778),
  ([prime47, prime599, prime8191], 1026939, 2543237549552197642901354432096148209485151404796089048825060282746835147612305114) ]

private def batch15 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime3, prime5, prime5, prime5, prime7, prime11, prime13, prime31, prime41, prime61, prime101, prime151, prime251, prime331, prime601, prime1201, prime1321, prime1801, prime4051, prime8101], 4315983, 59771360076291131903806271663540324240874897965628),
  ([prime127, prime431], 1013191, 41000929032203522001582102552631774425011622219949466053128954176487501176871246244848),
  ([prime3], 2005624, 5355016299857614071306828219264447002799439417527004019133509190243749096491337587298509),
  ([prime7, prime607], 1205364, 2735224460373586834502595227011906241037668963662483034365786343483534468941720459158433),
  ([prime3, prime5, prime17, prime229, prime257, prime457, prime1217], 2884938, 3657090222967016965635168695356157360605686120225878322667945258418529639354872),
  ([prime31, prime1831, prime2441, prime4271], 1038628, 87469117942768942323458849341530906133955552376499935931843399348783701204171166),
  ([prime3, prime3, prime3, prime7, prime19, prime73, prime103, prime307, prime919, prime2143, prime2857, prime6529], 2623757, 272240501493614812251401232397571050940870609140811872096368170112333),
  ([], 1002812, 168542567460773383300048226430201055144187925538436979113150085632443723840258922390322734433),
  ([prime3, prime5, prime23, prime29, prime43, prime89, prime113, prime127, prime397, prime617, prime683, prime2113], 3080470, 1188853422944123155190767732222797447213217459172355841349763674546485),
  ([prime7], 1203375, 65427245205009935195515218205228055732661473463041224513998208371854802069432041209333580351),
  ([prime3, prime11, prime31, prime31, prime311], 2312775, 196732271330527138364492710493812982937873389813099443372697869430042072794932958697961),
  ([], 1002812, 1784726277274305842640042229726385259166968923858720348091922979341769338016253575061503209610),
  ([prime3, prime3, prime5, prime7, prime13, prime13, prime17, prime53, prime79, prime157, prime241, prime313, prime1249, prime1613, prime2731, prime3121, prime8191], 3919640, 304546988024434697091015536561425047437612292757406339518199),
  ([], 1002935, 3631192836867306933912215454258871292849604289657677956964291985154985972753315785283363929967),
  ([prime3], 2005869, 2691330968904489458018172937197682604169156460316810505061067188842165360792651702596625106339),
  ([prime7, prime7, prime31, prime71, prime73, prime127, prime151, prime337, prime631], 1305720, 1657934589808946329074331034657903557345227224191314772153394330233050460574360),
  ([prime3, prime5, prime317, prime2687], 2683981, 5008790724073248076068333434267543173297501208278929412006778526302074718437805633177947),
  ([], 1002935, 247114064496654400019547336018415522887059465013087852868072303831335028885885056568258972284331),
  ([prime3, prime3, prime7, prime107, prime6043, prime6361, prime6679], 2431115, 274752466535005300746568463445967761535301065141853250525176823893647311700641923),
  ([prime23, prime89, prime233, prime1103, prime2089], 1068852, 208572419627489435346508907974928987883171934284153046327768745203829255707148474073) ]

private def batch16 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime17, prime31, prime41, prime257, prime641], 3381621, 544035882481448786083538880774193554115174785258654061973319653225292232188870960253),
  ([prime7], 1203521, 159353285164483916271313747903396243220278609830847792135869253172226497043008900582882974202465),
  ([prime3, prime43, prime47, prime127, prime1289], 2118903, 5397729977030331457234372289683467838411527841834565297725071944876540283094638537259749),
  ([prime647, prime7753], 1004619, 2880249051336976868474509341742780525184285096786226553603097840217880664894120520748354825),
  ([prime3, prime3, prime3, prime3, prime3, prime5, prime7, prime13, prime19, prime37, prime73, prime109, prime163, prime2593], 3928619, 93614240484904511042829115002460774355519750993698017407110346548016890180762654),
  ([prime31, prime601, prime1801, prime7151, prime8191], 1040228, 3098350052641065261716668447364186093373666978985737974817322975663534397087302707),
  ([prime3], 2006114, 24787368282286682745550390720287160713798037812164591889226705050950999344396013935388945098513787),
  ([prime7], 1203668, 21759269095236949287400537017110806024892987754907108385672156058950342849839591708284049879230464),
  ([prime3, prime5, prime17, prime83], 2888363, 18174810191722368731370342627568241844881710503461033808646088678147668485646082871704850031860),
  ([prime127, prime2351, prime4513], 1011736, 115367616032319427252505053105683605680119843290969873883373242697588127145021641544541368),
  ([prime3, prime3, prime7, prime11, prime11, prime23, prime31, prime67, prime89, prime151, prime331, prime683, prime881, prime2971, prime3191], 3016139, 92482770919041145854189143060924260790747786428865922042596700239678752),
  ([], 1003057, 1095368408806741313984818377878490818137830463492771269171952513688845531314507945788097353279578922),
  ([prime3, prime5, prime167, prime499, prime997, prime1163, prime2657], 2702496, 1420204234062205894664612471069165233660677907770570498065686938802824381197188405535),
  ([prime7, prime73, prime223, prime1999], 1226759, 14758489036361491867283879329724371393816994618066946094652079373868815677266714049679854160),
  ([prime3], 2006114, 2055336616753010066236572094077535985638892614324493445007244085483857404892565483366911190923565314),
  ([prime31], 1037645, 1370203182337207889889423948684906543751624489890298824607768123276157224410804172490986297863856613),
  ([prime3, prime3, prime5, prime7, prime7, prime13, prime17, prime29, prime43, prime97, prime113, prime127, prime241, prime257, prime337, prime673, prime1429, prime2017, prime3361, prime5153, prime5419], 4137361, 26293712015284725989281841317902340318332327587759378746891),
  ([], 1003057, 272694027276831620756109292285027248390781495127973623202877366579740312963797115680553319248722982773),
  ([prime3, prime2731, prime4057, prime8191], 2007834, 1949515837344903266058841519017637857821129144134904436646817157141528863902115232230382225),
  ([prime7, prime3391], 1204171, 31687219040531654720047475185965038963682131759803164726550152359463298721029235118210282939164753) ]

private def batch17 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime31, prime41, prime137, prime953, prime1021, prime4421], 3184265, 162315965851533166900100994363529825343197926305008962451792801875831231418741091629),
  ([prime23, prime89], 1063030, 904864797383379160450473721585437072794519058405998225101155066287561714074970943069922936867697949),
  ([prime3, prime3, prime3, prime7, prime19, prime19, prime73, prime571], 2589704, 274784677089802913523719844284654620937676264075780315812113253550586101771159867446074782845),
  ([prime127], 1011205, 82669385306401179062584523048467227566989316504853473147922069881168696217431995463064631334283010048),
  ([prime3, prime5, prime17, prime173, prime431], 2876865, 564595592534857491429627718623216166639598697965493487758647166797761306076975240451897730795896),
  ([prime7, prime31, prime47, prime151], 1281544, 37501592933524433844186347425135642283035663263956531348617669107098574771809120309845225590101731),
  ([prime3, prime347, prime4153], 2012659, 27337035012704503340427577229810894902540606731852681543813965108512316940185073924138870865151650),
  ([], 1003180, 272227679190832616719120072647892971683843581854746036315877953680244996402502954656690904705140947120278),
  ([prime3, prime3, prime5, prime7, prime13, prime59, prime233, prime349, prime1103, prime2089, prime4177], 3595028, 1435405358970780051374704617111937602291001724688649575353807821349877526102496598115),
  ([], 1003180, 843528025295501709471051813809413972821892137098640448026786830198132599653118160740947445687622088114291),
  ([prime3, prime11, prime31, prime43, prime71, prime127, prime251, prime281, prime601, prime1051, prime1801, prime4051], 2442562, 2238171899822251312246183792413318018674295868431966386902423930654919937143742),
  ([prime7, prime73, prime79, prime937, prime6553, prime8191], 1238439, 1861742725041221270079768368626817945078462509433907861933975086229155821242547475714420256),
  ([prime3, prime5, prime17, prime23, prime89, prime257, prime353, prime397, prime683, prime2113], 3058244, 319320552167552909289761383072714837041349193891000662982224903935213688083826603522324),
  ([], 1003302, 9895898418352657591482985021962333020686863344599890536496587275319783989607098619080459072803662806994875),
  ([prime3, prime3, prime7, prime2833], 2408775, 197461202456040206924654696922821139706695887123548059257761505587454823874941116155590842343811610760),
  ([prime31], 1037899, 2121427932669398819789620966830292159075002870070594874872483570317412402541788983099553914947709331590563),
  ([prime3, prime5, prime179, prime1069], 2693109, 44809454519811861304330540427640218729322288211326358161072872545197211378447484425463817525129682227),
  ([prime7, prime7, prime103, prime127, prime239, prime337, prime2143, prime4999], 1235279, 13575896792529349453541465884226506446281085417195662834717170224239320204906577326175286),
  ([prime3, prime359, prime1433], 2013630, 140700210509524765531280537377392058630546114660834276773477416517473922688944992399562088246185178217),
  ([prime719], 1004701, 1296721060982600250485944833157202284358990779728008281717390631792367651950964609936245471009766299506605) ]

private def batch18 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime3, prime3, prime5, prime5, prime7, prime11, prime13, prime17, prime19, prime31, prime37, prime41, prime61, prime73, prime109, prime151, prime181, prime241, prime331, prime433, prime631, prime1321], 5114789, 261983744675420753964386377381641714465650578750741005332240300396444198),
  ([], 1003302, 2773021453306460429302318596821487688654902111729758629454452879704432860008767871775676889608358385939164658),
  ([prime3, prime1811], 2007713, 1137942569437257058584571864752251641479971893147735367075444218991105748219329799505543506486331640980599),
  ([prime7, prime23, prime89, prime727], 1277551, 1284480327618602066438317421794234261351191845562573444853663183655085289305877506389445386131995317052),
  ([prime3, prime5, prime29, prime43, prime53, prime113, prime127, prime157, prime911, prime1093, prime1093, prime1613, prime2731, prime4733, prime8191], 2976758, 18245425011199176622223253855707172598675694692369545390042735809901512036),
  ([prime31, prime439], 1040401, 181586563067825532966154988506925476337097867070955732289786371772909092082296787563192703693986592842386),
  ([prime3, prime3, prime7, prime367], 2414816, 2424878428789782647997171446487622641958601577963062883364431158189823535017928201369025940444177370168498),
  ([], 1003425, 197980896935911832951518988575773290941523963980150291761266364078276358470773979525988829149609524859148701880),
  ([prime3, prime5, prime17, prime47, prime257, prime277, prime1013, prime1657], 2944389, 362034591387364224992770769664606858636573947501155734458836070031608154802699759321288979723573),
  ([prime7, prime73], 1221069, 119095836493023002623672063619285868355115672102323277227396792243891245526543944513933450175649071782946312),
  ([prime3, prime11, prime31, prime223, prime1481, prime1777], 2320033, 2687763613218620306541544677867427742840904822812953228706333456494277775431207898287570368591858733),
  ([prime127, prime743, prime2969, prime6361], 1013318, 2496440916152940389096045718609363448542196453603861059731629014879048256885508485082091609974301122),
  ([prime3, prime3, prime5, prime7, prime13, prime373, prime5581], 3512934, 647810722589326388491393114287992713473454979123355436788573457297140182799196626145514068470952196060),
  ([], 1003425, 15744442697065770666706418118597752073914784116340600630537775671437018695074511036950000135443551972839955024438),
  ([prime3, prime23, prime89, prime683], 2129701, 1576373379664956302334679484520314850087260933695988358882248818948989785903015333978220401529877935059463),
  ([prime7, prime31, prime151, prime601, prime751, prime1801], 1258460, 1620817720748107921012909436929271586545493697618498797604300342900385759856261965501927451230233082),
  ([prime3, prime5, prime17, prime283, prime2351, prime3761, prime4513], 2866959, 20924508442419270804257930331387399414834591959790760049086805639600013744311075717378599820276870),
  ([prime233, prime1103, prime2089, prime5279, prime8191], 1009605, 2369988991129950496325920474511087605091950532399206156195587240063910939378469979758165739559995),
  ([prime3, prime3, prime3, prime3, prime7, prime7, prime19, prime43, prime73, prime127, prime337, prime379, prime5419], 2685948, 22931157026360616405738268947431039610003040595683221137193984944596716753874050241591970121335),
  ([], 1003547, 111738212334849213677094508754977807334876957390257936197487408034118158896286721880103714052882937475048523650415) ]

private def batch19 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime31, prime41, prime191, prime229, prime457, prime761, prime2281], 3198151, 58633614736072845292127608775156991038568085393009647823815930976668243654979837347626197500876),
  ([prime7, prime2287], 1204783, 159146475485897111131150292925645706124804252127029429096081236947537232928225266656681421962377298800704126925),
  ([prime3, prime383], 2012362, 2677588880331328564425376408417492702504835552900864048536352165742963180065545845741683483616993664148593890956),
  ([], 1003547, 7066646771142233557473732098502282238737540522655013521681701879375873259059907414099698295445958393810001134239927),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime97, prime193, prime241, prime257, prime641, prime673, prime769], 3843485, 163457278912922212548204035343718280122130242341132648889231110322504370043759808866084448587),
  ([prime23, prime31, prime71, prime89, prime127, prime881, prime3191], 1126593, 28634578304768160058895958110657428553539182792979666814271987494972522894621885841790471506993242726),
  ([prime3, prime6563], 2007399, 1948688362378766999991284791538680422663364083375139976728884232315560778225495049789840251129528418169448856296),
  ([prime7, prime73, prime431], 1224064, 372841366880518045923668000142723342451099495750655817423571307435242469625028362060974491563171843649990691701),
  ([prime3, prime5, prime389, prime971, prime1553, prime3881, prime4657, prime5821], 2689273, 299659430969860499581197551598736654859331883539717938229771843194132579044728486045222391211119),
  ([], 1003547, 948482193583460967312750347984637017515514202434869887178407240183259165026948085331170110676335596916516843143992755),
  ([prime3, prime3, prime7, prime11, prime31, prime79, prime131, prime151, prime331, prime2731, prime8191], 2855455, 4809938289601273102458467675155918066563185468980043344799801413012232604211938626431772790496037),
  ([prime47], 1025973, 56326989796486532083742938566995720470038784614136405571138254578209773858338498148964684004295308442966665411458188),
  ([prime3, prime5, prime17, prime29, prime43, prime113, prime127, prime197, prime7057], 3100890, 484171832441015888308814801388337142327108829062841857314685631540132189571896501203389699725688742406),
  ([prime7, prime263], 1209018, 3397517086816844727942528521294497214938633596027957122463010090198373981663823153726455992076950047489423812858361),
  ([prime3, prime7487], 2007607, 1438043168559864242150614182208871352919037748312563577669094288112934634343404400329909163099329966209530189762700),
  ([prime31, prime2687], 1038666, 869805053474290955630611286857285897839333306556318725426868983774122350874589396234476600341809700007971522829974),
  ([prime3, prime3, prime3, prime5, prime7, prime13, prime19, prime23, prime37, prime67, prime73, prime89, prime109, prime199, prime397, prime683, prime2113, prime5347], 4243458, 22821649792721692483359823280131194322278391597260788163424636229828094286317666325772249),
  ([prime2383, prime6353], 1004249, 1141457077461652790261211758496575890653953267641386039283200925721292012520155408444522416682508399335129615946),
  ([prime3], 2007339, 74847730096371350631570097150871457050146844559313500412032086929745340840485455306402051266637978364347569184144870467),
  ([prime7, prime7, prime127, prime337], 1217663, 85600443706724003180980345308465204885824870716976846029164901540711640220373302648906617358428063039829396813715) ]

private def batch20 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime5, prime11, prime17, prime31, prime41, prime101, prime251, prime257, prime401, prime601, prime1601, prime1801, prime4051, prime8101], 3446313, 9649492718356708792884482105310610338177043283970508119864217988024951883186033337838),
  ([], 1003670, 2855750791234187364708911109619812474493597935706120401782537427230376913117395939867338784582547616770823454278151497097),
  ([prime3, prime3, prime7, prime1609, prime2011], 2411505, 45998727574479172703338643489698305140934771285026993973125368734073011225114040482287482790525027502196026291418),
  ([prime8191], 1003915, 1966054399847657546091771654708532795798695313272598766793688456231148820486932218310717478115239472152864348981783681),
  ([prime3, prime5, prime809], 2680095, 2551654826016223273234206484470143329519209535723944992101480838277531754474877076080528937202286616699116824264118181),
  ([prime7, prime31, prime73, prime151, prime271, prime631, prime2593], 1279370, 41363607322814012280127383014668265831394276093171021546170548779547138932058022655708469651835590657707587),
  ([prime3, prime43, prime59, prime127, prime233, prime1103, prime2089], 2121442, 176600329737305304266559934559122266458175010172335831912850102575272590060035567910159335683167290435798528),
  ([prime23, prime89, prime223, prime3257], 1068820, 145106450459662916139834546408391960542950647999976565736692610782577197585632994663307712410306123732088070598801),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime17, prime103, prime137, prime241, prime307, prime409, prime953, prime2143, prime2857, prime3061, prime6529, prime8161], 3850069, 468804759585772486095558524113699099030369707937558526258600294395469869766269719951),
  ([], 1003792, 819434594391568227368412959535473640501254335670366754608248383982256611993724524084648635360094878155431887324517743313644),
  ([prime3, prime11, prime31, prime83], 2336056, 1617399152451806805114310016756182109055268001436097756305489022714941787357593066006038679971583555420104917433431987),
  ([prime7, prime823], 1206018, 141052177382415646972234201743274208904580133689859415094222555038464091996431110532358694559474647231609639088925325898),
  ([prime3, prime5], 2676778, 119980588339952751749958984190897291987949583193596569755528585226115873700744614160532779463009556165800120137358050113979),
  ([prime127], 1011822, 152985096383356439307649439476474707655050602848525968749678760955626032231654803616694562541757604650967451476745774324526),
  ([prime3, prime3, prime3, prime7, prime19, prime47, prime73, prime139], 2663523, 16096394493706181686864470990135804928516226853320817603548051869988609862202538358602054469476248182067504037589043),
  ([prime31, prime167], 1044699, 14113909454555046292559394586681291881947240401065192563453685888826728286363505624890217571839584161366140801289806339945),
  ([prime3, prime5, prime17, prime53, prime157, prime257, prime1613, prime2731, prime8191], 2945110, 5187298076570974617409193747817452556113241678001343399231030027502352848232158677175779184769307387687524),
  ([prime7], 1204697, 6959125314268961380348208694391271802262358572931759588679014831050057631958266375089245336610051751581760516036301682790033),
  ([prime3, prime23, prime89, prime419, prime683], 2135851, 41106554123793787827598472685702129141796224154884605821138857056569537494639012851723898759664694830482092997680534),
  ([prime839], 1005114, 284949040802404644663392450163872688445333284542653157010748262209886624534170774685553816001207915849818625241250190725199) ]

private def batch21 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime3, prime5, prime5, prime7, prime7, prime11, prime13, prime29, prime31, prime41, prime43, prime61, prime71, prime113, prime127, prime151, prime211, prime281, prime331, prime337, prime421, prime1321, prime1429, prime5419], 4722456, 2928382455431326528869712412085730156852194420567663400215674315906398705231383122),
  ([], 1003915, 3078525762294735123225710643573549055924608829331709945285114588924777342697155775324446958946547189968031269855080114472442433),
  ([prime3, prime4643], 2008261, 594719740066442801466686878937954446148833507406392634036181669673644219092864737933009643924723908511763559842774144138706),
  ([prime7, prime73, prime2351, prime4513], 1222456, 1412424776483652047034532135668418716778870850861728674506307748612554333955335616197190878424996667621132680470770684),
  ([prime3, prime5, prime17, prime107, prime6361], 2883228, 106336269521170426794343591917580206402999594911267675981872122153907234861005467581187167953003231369120417812098628750),
  ([prime31, prime601, prime1801], 1040844, 2153222075187577371889470019677555821781699174901110987606306745600228507673082386509304885928189163463173559971790986052),
  ([prime3, prime3, prime7, prime5113], 2409866, 328373566940351053937680640450570111957537552878741472011493599849348791918114380060983819494263189658085203100760724334007),
  ([prime127], 1011946, 2613752098802936571298516881673628949451258723564153440280053869621403855769007078789591053943023702170354554885819211313798534),
  ([prime3, prime5, prime643, prime857], 2684417, 6874531969599082870996734284482950022168343660664931020120838480283221335194746387953221271430204623166250759221667070467),
  ([prime7, prime23, prime79, prime89, prime8191], 1293465, 123248447524430062293240043384465098785130027834006960825782771222263424005082125030341426743637729983919260839096414377),
  ([prime3, prime11, prime31, prime431, prime1721], 2314857, 2560692496331954480252804820999135248241907450792596639369462225654149067601857293043788205091866781387801294472321101308),
  ([prime863, prime3449], 1005495, 771284789976766813890597474678882681831155810021069759437234403230709046487288063455080203077979945071295452949598790402204),
  ([prime3, prime3, prime3, prime3, prime5, prime7, prime13, prime17, prime19, prime37, prime73, prime97, prime109, prime241, prime257, prime433, prime577, prime673], 4269310, 289127485144869991397522786605042901362403634336221957530092584835032035992596121735433356188336495796),
  ([], 1004037, 18719289374664439673392810064521232187218294889745056551277309733691070814357143556313153896714248257197545217271683623269789691117),
  ([prime3, prime43, prime127, prime5209], 2073906, 313015445286163294277916789991437348237966522417557439325025725698935003332112192272611889473315304685892936808153412006113),
  ([prime7, prime31, prime151, prime233, prime1103, prime2089, prime4177], 1262239, 147482771519605406817378895884617895883923801764298060232610979074003310941241537571177548256898306384920415270735),
  ([prime3, prime5, prime5669], 2677904, 1673140432840425930244923126977485747133436209818888609339073712043283224283521184824031100729637149664357762477095216090992068),
  ([prime47], 1026349, 1864007130281778855494946318251168429598503331659301263918661754352061411456692054636997124075947914389060629783191798019419351431),
  ([prime3, prime3, prime7, prime439, prime1753, prime3943], 2417195, 2048316789830893963665193118136778962790138965774787920594550635024250248605103135941357786343974858134071776049723986016),
  ([], 1004037, 384969669696898063197557083508772128420799302386512233603906258751747444478324842389588892920588171187912075848688195763446042066667) ]

private def batch22 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime11, prime17, prime23, prime31, prime41, prime89, prime353, prime397, prime683, prime881, prime2113, prime2971, prime3191], 3600334, 2650152438566574627470636385551151378802404024171771959442462471916062743182457968177974259639902872),
  ([prime7, prime7, prime7, prime73, prime127, prime337], 1235265, 1185297457072444487936990856568423537975610507771808158894352503074000097924302067494913989044454002625566074096373385364827),
  ([prime3, prime443, prime1327, prime2731, prime8191], 2015376, 286905115911394676609450775439985006630101533672667577277088639052812331283314365921107833149338101266137880017081896469),
  ([prime887], 1005294, 14362399465510434630083048690452214215767453378521884338086363250500595262482331179149944427232025302075470342759798628336506047130),
  ([prime3, prime3, prime5, prime7, prime13, prime149, prime223, prime593, prime1777, prime3109, prime3331], 3555456, 20833688829993258907006398631018656002017777329668745248129435985259448430992558775557646757466807370817924720518),
  ([prime31, prime2671], 1039175, 485744674285569394028016738076451439875905312167170225528754774558037344504052839557814046928454131779837154684592092496655610276),
  ([prime3], 2008319, 1171747325547399112873610090986089988906363774631669779977389039269152825678026282366615286967504326431263876052464325851080824419994),
  ([prime7], 1204992, 11347090607972685057575829471690116852472108403556199881505348043798212369198461900327037738738783000201215618728584228849839660590426),
  ([prime3, prime5, prime17, prime29, prime43, prime113, prime127, prime257, prime449, prime641, prime2689, prime5153], 3111793, 50887055608933882354184841951160250506411368946211904161988352992889465052164361184055110788964107688235623364),
  ([], 1004160, 921432686905076170072473303220041692955919007148381135558931779555604251217639218103727002381774729367581079923101999340424906957612950),
  ([prime3, prime3, prime3, prime7, prime11, prime19, prime31, prime73, prime151, prime251, prime331, prime601, prime631, prime1801, prime4051], 3027743, 351502389206925454037228596691234490692950991346920988147558201204909443332418852877943083770277615035871374),
  ([prime23, prime89], 1064069, 1397224403126560612822707953661764869534901104459563810402470316244920274457374302060842441663224241756109285441662425573328883115235),
  ([prime3, prime5, prime227, prime3391], 2690453, 272698904457075757631388096588238712495168654815796944628581467376737965897377279354622879495443195635694894050435884530885380694),
  ([prime7], 1204992, 1595442194428161303859110913369636767265736644473099349671629189110674005628391377893185551857413077776271007474219608598455485043745005),
  ([prime3], 2008319, 4088111103655851634885349763030149109631194328800327712179160064606589590710625951815520429667451785042894147267794855959643908153294334),
  ([prime31, prime71, prime127, prime911, prime8191], 1063700, 581147637395175335447069923635554128663332979726235846733496109521700301762439767881804602295572438743792046677751242492416),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime229, prime241, prime457, prime571, prime1217], 3789820, 135867166632445018527853660426012915833414209078568865016464184599011892832675963855438529242563029133405661656056205694),
  ([], 1004282, 355244928347807180246458276590904285810258047912231679901461533056031189840586531894099602345324447472436064240804666598400053885809414081),
  ([prime3], 2008564, 149045014347063685054844069541865891282822215171628721361089795566833864575726709393830198048063505890047740782291375043401954241821289654),
  ([prime7, prime73, prime103, prime919, prime2143], 1236136, 8804497164152643692443736099913718403273016316966545537421895144908169939231504762297827472471816583913077826957407007606827784) ]

private def batch23 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime31, prime41, prime47, prime277, prime461, prime691, prime1013, prime1657, prime5981], 3256579, 25813938624891951848401548471176821236841514737419603992353855286140196733927405492043871713516498221404981893685),
  ([prime2767], 1004646, 356897892325040480361800445939576854253994945714663325386728498260893318337385410568024267499934373511974975719179691934078768100613581),
  ([prime3, prime3, prime7, prime7, prime23, prime43, prime67, prime89, prime127, prime337, prime463, prime617, prime683, prime5419], 2700529, 11133498129875721664183453475415529456568639482808293074743175115917938860557871524767110963823808210708462084238),
  ([], 1004282, 20022509627951658287072427557232954911570327280932722458893280418390423664298569565901913036769721059274894964546146478152430059617021261942),
  ([prime3, prime5, prime17, prime59, prime233, prime257, prime929, prime1103, prime2089, prime5569], 2938533, 3476142918957400138847325003466527139647086177064577033216145312878047758222966927285670042669164631330474804389755412),
  ([prime7, prime31, prime31, prime151, prime311, prime2791], 1259575, 88760319004150451959563354387943443094863349780835072385549233738317100159679700878917440723018968429598700115665803270733185405),
  ([prime3, prime467, prime1399], 2014325, 51322217847010983403415701627778336988287185188644012730307643751411223149624426131100779042358432385161272695735826078629168889591958),
  ([], 1004282, 121099602532590202581816494085042338810953285346663129186291722546640243331982953170960922905577101339261963272650426745395444942834766817811),
  ([prime3, prime3, prime3, prime5, prime7, prime13, prime13, prime19, prime37, prime53, prime73, prime79, prime109, prime157, prime313, prime937, prime1249, prime1613, prime2731, prime3121, prime6553, prime7489, prime8191], 4090732, 131092597178409606797195272113341346848615108946639113901000502423190967116030628656349423686),
  ([prime127], 1012440, 1078151870150567631469088904079877576401291489699875780798109393277243045511313294237032307419586714193109646813364101334717087064167607024),
  ([prime3, prime11, prime31, prime283, prime2351, prime4513], 2318694, 378204963553760907143056599359676013750532017251851604125361434103048122107051381463881723190516083662205864579041961777784325336),
  ([prime7], 1205286, 519185192090448530062560298559858080661001380153960104018078139286291362560171892149706776244297381075173262866475197551947259801957141826790),
  ([prime3, prime5, prime17, prime1181, prime1889, prime2833, prime3541], 2862731, 1480262573839721296169744633106606333215489249793569166763405405559355133359717035683187374823393126769612542968355518598420710),
  ([prime23, prime89, prime431], 1066809, 7526598060439602360873289982169236241924223337930283019099902660051165249562683583809825695492256865507732777603225845398014806147627798),
  ([prime3, prime3, prime7, prime1423, prime2687], 2413166, 188861094794576799089842273705814121353042368297248034001580036910596919806932808229367663172702918642239805327976601941584102932309099),
  ([prime31, prime191, prime601, prime1801, prime4751], 1047083, 3014623521902091356191064709907010332717309343473190067894972935263165795627476476286755964104426389578735835961040511480395002261),
  ([prime3, prime5, prime29, prime43, prime113, prime127, prime137, prime239, prime953, prime2381], 2932010, 9286764317605682613564507202259577190263964752715224327217488342877712225852758150468840490746450560946508478375111987251976),
  ([prime7, prime73, prime6361, prime6679], 1222637, 11079636193538445037842244217378054831557201829250665330270827511698479181836401082243580920807697863621885632926166658202660113708591),
  ([prime3, prime479, prime1913, prime5737], 2014425, 5834293590720711830427778357499457433666071127208739430544970132976360796899079267104186498167562039304299026502467565473418174465564),
  ([], 1004405, 192502391616179583057775932362108024033639886411100379139725353820046515138926949299102685921975915436221589635418620872940585442842760696474746) ]

private def batch24 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime3, prime5, prime5, prime7, prime11, prime13, prime17, prime31, prime41, prime61, prime97, prime151, prime193, prime241, prime257, prime331, prime673, prime1321], 4647066, 127660208192354536654005942285991658510858388531227896492883641558598234149456055883797722789440894736239215377759),
  ([prime223, prime8191], 1009196, 137959105203880253741274299161852339772944646825227401700441973257232332835254317543336136881451241686302781899267794895628690278762763338),
  ([prime3, prime2411], 2009889, 1367104549012744484587278646661980718403338996784256385464048167368066911942188897983683232409717178862864327832571800619511158797911408541188),
  ([prime7, prime7, prime47, prime127, prime337, prime967, prime1289], 1248046, 30000019852005285468047559349683239417336000305380651758274769377796798516120173294841295499228371248816843670862250692933249831649),
  ([prime3, prime5, prime23, prime89, prime397, prime683, prime727, prime2113, prime3389], 2856045, 983848879520318012981648721690019570454124650445845688239498489270874711076525721565498055876496644661105000321936143629407767),
  ([prime31], 1039166, 2800449152993438828293525249017052058416478088454187623713212886637636772439329554093066434806387297256455097742579473209831947507752908194456530),
  ([prime3, prime3, prime3, prime3, prime3, prime3, prime7, prime19, prime73, prime163, prime487, prime1459, prime2593], 2612883, 25748149798597533763214532312644541569725502112995287013159652175546857511763450972676665679174575125146178682536152258144194171),
  ([prime4871], 1004734, 60269849756700920018758559517143699703841425147878040197499620072001826803980630267828800113149774392255950664126059747724739958853187738676531),
  ([prime3, prime5, prime17, prime733, prime977, prime1709], 2865843, 1135874654193229727748651463908266913339342055307871237122532242827734736313766885816242060887487365418647810263197751627897403843643333),
  ([prime7], 1205433, 45022886090046884376903398827139863425437435294665790912658929798802957637189996881487296935572417954813471248768956410414656735254521715079418014),
  ([prime3, prime11, prime31, prime43, prime71, prime127, prime281, prime491, prime1471], 2434355, 9199860818699265068447698724620029713867409358993562802313528707194599359508015894519819877781892128594816685069666926836323361077),
  ([prime983], 1005552, 2853161210010859833617850928769384325280387646690310493216026316267238097905072582739773863427921095424040088495438892115529116517991408865109126),
  ([prime3, prime3, prime5, prime7, prime13, prime83, prime739, prime2953], 3556027, 16965417527144297234041495296292119876537210625547149479076926487321981070251644147922132855520413061670379260527957753096560461047993678),
  ([prime233, prime1103, prime2089], 1010276, 29678718771845279204382685668530420361692373939410772094495877165270954958895416738285483759643311930119408072053856079111820188466073152476),
  ([prime3, prime2731, prime8191], 2010282, 719105459698185953849227817210450243625789167830433023941460755040174475916364883123071615103727885480557735978594443956873779861106338044922),
  ([prime7, prime23, prime31, prime73, prime89, prime151, prime199, prime631, prime881, prime991, prime3191], 1361517, 20534293890978979250879060714394865272047729063288565538337434269578760525027357671097666268228310855830023015747385998473459),
  ([prime3, prime5, prime17, prime257, prime5581], 2869392, 412935718343281860905718714442512305236309060186137735928962345684445479974548810280684560262303064687467129460549677974921198138957676409515),
  ([prime127, prime6959], 1012833, 91333618846891055889478165943682259800280693966843776100016314861779171799115513791711991440265515925470499002010291121019287310432007263383429),
  ([prime3, prime3, prime7, prime167, prime499, prime1163, prime2657], 2433664, 38534169092752465230645776654300324545571426429973545299996214511535797576646133425679247985505147426123975513872195855678884771527964636),
  ([], 1004650, 622486856834047118981625809594718115848051660781044654955388440982242917161413772592015266089529147090352449200748279583574276962407405861312396848399) ]

private def batch25 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime5, prime5, prime11, prime31, prime41, prime101, prime251, prime601, prime1801, prime4051, prime7001, prime8101], 3211839, 3182491258332607459981039985282584942025552145930378811064713338504937163828117086750162024145096566393256169530385375179),
  ([prime7], 1205580, 864481301820513237816278825853948768552106327540274142795337795606921296907688352875060877593767096828872071122531400489875092220579897173136533786308),
  ([prime3, prime503], 2013311, 5947285148788748467679122669552075330100328900459912832080755128767062696299589842315709788755808053233733768673440565113495077957256596646598364338),
  ([], 1004650, 290234797828417949962925893033308873710054820602104881322151256516244471440295220990859683265605215074037621291451316835139167972537434667632108144773),
  ([prime3, prime3, prime3, prime5, prime7, prime7, prime13, prime17, prime19, prime29, prime37, prime43, prime73, prime109, prime113, prime127, prime241, prime337, prime433, prime1009, prime1429, prime3361, prime5419], 4558568, 257655972308778017973979357537381630163939822876652897573704300404313960600621075399534603799291224434059157699),
  ([prime31], 1039293, 3072454874159687804759515284412113608628093864595393507496972665239464483929771953521407087878531349797185342331665955038543444711057175274378648874103),
  ([prime3, prime23, prime23, prime47, prime89, prime683, prime4049], 2180226, 5003590466807161456839912905295265867069907239936318648279195195030561748461560035664030601622085228926725578206146147955892144569153888906),
  ([prime7, prime79, prime4057, prime8191], 1221837, 6460417636933872130810401374638879215972143017518808929059547567091041023339827531331677009919942660628281320836634280138996656902096492854551),
  ([prime3, prime5, prime509], 2684678, 68962552533394267030508562491092659327684652624169311996813671992006866614641526336686611571957855413541587960175371624835854418867645302693337744742),
  ([], 1004773, 1421691082450000368085169225727033015126728660734527583512476700754673209664112670415015315917060616463392553869032581572985447573331423737773034098708613),
  ([prime3, prime3, prime7, prime11, prime31, prime103, prime151, prime307, prime331, prime2143, prime2857, prime6529], 2838603, 222595824299759326367817486194399435595854523409267422072540078428105759426629986149877679475322200364842537584594246122599364057),
  ([prime127, prime439], 1015129, 118226861665747320027654326127083248456848438289363296899283260395769365641150708747160592389986038360372444652186722883100889522080978887234708354950),
  ([prime3, prime5, prime17, prime257, prime641], 2873718, 155017522190270915960879976966974103823346241277233925791082806696444066978635547906268400912624796593412073554822398175275999131876233890833415127),
  ([prime7, prime73], 1222709, 5738818669255446226998621069871494090410157092036252956931616479751137377319614038405772359889712186229807449660393633027086274550181102145115427126981),
  ([prime3], 2009545, 16150018970373885945927478538443606600131522800243379918449898965526050046547099715614436327387771845034634124599126822933166612914678679483445949589669192),
  ([prime31, prime1031], 1040430, 2191083320951439978164627851275041464852946771843300152245415246236154101882877224285541570350158842065659738875679689098694048753269251222963963431797),
  ([prime3, prime3, prime5, prime7, prime13, prime173, prime431, prime1033], 3539736, 538858898655481148774908555104301382511515810565865817756988836704000640924898153178363861337111043719115481520017313341269270486359598306719086),
  ([prime23, prime89, prime2351, prime4513], 1065408, 10575337805638311619757125723606350996762193113176463027413517360585704544333470092950831976111987644957318012542363931806201992873889948596783067),
  ([prime3, prime43, prime127, prime223, prime1777], 2085591, 98821000058438574134213681938912686579276585273685084080124571884282257752369025905563332311996571379744768232248176788666222746771921729757055990),
  ([prime7, prime1039], 1206890, 67958856061499341507742105606505557249942624297067702087656953568345582607383417953909868944634496446125858199353627314610645869185907443616033913204164) ]

private def batch26 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime17, prime31, prime41, prime53, prime131, prime157, prime521, prime1613, prime2731, prime8191], 3495358, 8475708795482885030225366128947447038217778976475267326857927739124258631355136539035778470860781005180825005530058076618484848851),
  ([], 1004896, 103732651090207670739867280819130153220562199196034427960109155022416167522098791449603378502293192731805720138152339807433232816386742719146138775895000499),
  ([prime3, prime3, prime3, prime7, prime19, prime59, prime73, prime233, prime523, prime1103, prime2089, prime4177], 2655816, 142647969290854338569323282924523455311134861072926004097991944205660876943280418005913998539588539329527329685024939103067148259141593),
  ([], 1004896, 25024095537791743797064716882026245901887338515445213888858500905885111711073690106087213099978798427609877446480364899308193143051965417220517617649351364708),
  ([prime3, prime5, prime263, prime1049], 2692557, 8932452810170637787401459626706923519611019830177361958325149682281201221187596320371771837175536109388738566169021440066064807952334884680804217434552),
  ([prime7, prime7, prime31, prime71, prime127, prime151, prime337, prime601, prime1801, prime4201, prime7351], 1291405, 1221437441846475058265310862594268824533282032274923128572375941810951691966355654522933980246221370310392669616461191906399275322899),
  ([prime3, prime1579], 2011065, 44608843092306396407870123752261886500955296941936395271171533651714615826000492236649628831697214162578464621571236156151896462436441133193018141043062093),
  ([], 1004896, 163902043134521202501324829899824077995218988448761728691966541510013891597431709466967855072453174220103768120100141138833002475375214525970704893349378280335),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime23, prime67, prime89, prime97, prime241, prime257, prime353, prime397, prime673, prime683, prime2113, prime7393], 4138360, 3020410113779367308533206620516530278873217804036600239030314145816000567031499172306496091501479772724782458928103566664027),
  ([prime47], 1027227, 6005017598400375492910737997472161677708750317236673825305347876153892027404428471854498629164043727687607800075440056850426424523467457609060525751357295697),
  ([prime3, prime11, prime31, prime107, prime6361], 2332472, 2263485050741006412411286193768778368671238463606896012996471264811056662148358844417805811159884861364390800994780166832640231664939442812805232226686),
  ([prime7, prime73, prime1063], 1224011, 610279545156263921284479247427654134321914715160109855597069219407491264100930380612277048736000793909023831489677068815984431843075541513105029373254344),
  ([prime3, prime5, prime29, prime43, prime113, prime127, prime229, prime457, prime1597, prime2129, prime4523], 2918365, 30716871877847527383280057586813451907823600240580760961893766673805529750884779506950941779061751196685933306275745804694300886124501009),
  ([prime8191], 1005141, 1803472957512508386841708792391234997143191112053537341714012148242865382967418178969044245298813753084039701725082453958793524657312524300174467998614785923),
  ([prime3, prime3, prime7, prime179, prime3739, prime4273], 2426888, 176480311719101359694678653179682937975098413721291513175674627349686375132473959560672160619490188682573473742306655768281531169719317105391809523472),
  ([prime31], 1039674, 2123289383146262332775653055298052208269273192377357900067419127630661119026980759483616748811933593358007102501987142490427342359100489052538752653037104256075),
  ([prime3, prime5, prime17, prime269], 2869424, 1941482784805507698915951305289008818218514254494665032189079579558384589916858767663699674521264376820457488979697382823011046720078881312058731516563054567),
  ([prime7, prime359, prime1433, prime4297], 1210527, 6056604504114813850404650561523687764739136514738497604353388223244446563992764677284013840650326051365552241394123087245984715864560054719738985020995),
  ([prime3], 2010036, 217290578344461277750941834129539218786063855845275664028007731821396535393283542256181824618875019384792951510296976761857039070986963403024295109729279577250703),
  ([prime23, prime89, prime127], 1073498, 3066008197178608364238039213232800382056206539449929090987831712732033775767215105495365260580732936132515674413694475475505766440296915550058940685750435549) ]

private def batch27 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime3, prime3, prime3, prime5, prime5, prime7, prime11, prime13, prime19, prime31, prime37, prime41, prime61, prime73, prime109, prime151, prime181, prime271, prime331, prime541, prime631, prime811, prime1321], 4804790, 3130062184823957834895958802646545422825084055408720987436229791960349535124097334987014022183772718029689987500362178092052),
  ([], 1005018, 5449106833197976490419741916886196552267078910040584002586155993698442256353671468879905321994904295756609973352397939320391069402995743704751894216661351221073037),
  ([prime3, prime1627], 2011273, 1743557739189222852973004829639383565717044207044233261023085472918901028390665434990090729573059263149721710645356616526646232880689171971682619456750968299363),
  ([prime7, prime1087], 1207133, 2776810112077553362490003753019950353943673167608265960555667663723027392465230097171322398093593844802841000636179127943339053156765264093956265909578476503450),
  ([prime3, prime5, prime17, prime17, prime137, prime257, prime953, prime5441], 2894759, 69431475710613901679170959267003069191863982605509209981399659134904671153683437992700294703256304323339095580198341048404997594533957560885930320868),
  ([prime31, prime3271], 1039992, 1083267727343725782906839917272332341908744882329961650308953827067123005180708351610711860984773113684965684960905118413546408601888333595499429194323598458637),
  ([prime3, prime3, prime7, prime7, prime43, prime79, prime127, prime337, prime547, prime911, prime2731, prime5419, prime8191], 2539969, 36207584725780100905649024638058171503596758554689181123084316292077582050633647741110223073296224177800343847488025200340342557126462226),
  ([prime5471], 1005325, 23188030846258710379844306560123743922491045927245353482041921347381490325727581761098730140738324433284983094078569888176677559764329601607154900064067600802998),
  ([prime3, prime5, prime1097], 2682823, 14982880359157100915844039428590094856224353598292549807068952401842405292396037507309388043783579584253433966515746882864093387410267314910290141741645201545037),
  ([prime7, prime73, prime367], 1226508, 1565950742581756567781165990086254702096691042570193557123000819567221438683791518324972129811386120909534318483348707454883576432088882552540079418860833701623),
  ([prime3, prime11, prime11, prime23, prime31, prime89, prime251, prime601, prime683, prime881, prime1801, prime2971, prime3191, prime4051], 2472473, 23932039265888602943398988580227125950512985400326228515549266585665988893279576569532642567866655831422602913582790865846303382940299),
  ([prime233, prime1103, prime2089, prime4409], 1011123, 3046884474361236226250782374796523060417699958614420570680725600239128242885221059947089260048203742435292176444287234874885571766630783300234131232948338),
  ([prime3, prime3, prime5, prime7, prime13, prime17, prime47, prime139, prime241, prime277, prime1013, prime1657], 3890266, 90704371962121664504044896177630283872556540686939314372158767026637306151775994936650530273619810109419124665536987322217987942868474635934698614),
  ([prime127, prime2687], 1013559, 46286769017105948918219767148786649135687911563406473097460219256522567984947523961274068262646599708568747758021579709412666371697141771568403786403949444724085),
  ([prime3], 2010281, 15646844235854329866777836223642607194270168038961335081434721098575795535759011646673166555570248093685342035909573349117576784632846687143302898943024803023904795237),
  ([prime7, prime31, prime151, prime223], 1261819, 12877586035270425160193857049827128647777778911954066139367000616099598291151398852954042106308196761715914974040438505621688133562842443107183972844252387291737),
  ([prime3, prime5, prime557], 2685204, 22551492693874862482518539332633811817732645158105394357348919962853492515489011525890050251604866505518083999084094577673160775962076195105140205921556379880827817),
  ([prime3343], 1005442, 42461923821004080717293134145740107509444500819006804712694959960043368333753673109016024369465705838364158809177230649745449233051638756056183653570162983415835770),
  ([prime3, prime3, prime3, prime7, prime19, prime73], 2590215, 1229967994347813804362552256890164582542505465937560180386942204301361044273607562531939142135565930676345509680211678085910956570014896484326628640072235761180968),
  ([prime431, prime8191], 1007730, 416390464254165806873337743529139335407703601882758027172923748754997131476089589305100480046532137084566299122849195618886678839021026949266507102165175064306560) ]

private def batch28 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime17, prime29, prime31, prime41, prime43, prime71, prime113, prime127, prime257, prime281, prime4481, prime5153], 3724367, 12682974389225150151646980332181397453408745346930991683507997644225459669036514337887680964272529564351757773427209544745814496755001104661),
  ([prime7, prime23, prime89, prime103, prime2143], 1291545, 1762237181548253824790837504914864298274714206234070589666587710199659015919754359830527373958520824827515173866118488997972451497393366323553664695582647325015),
  ([prime3, prime563], 2014111, 3609132271886711876934420851216544004479406776045873245698673824239094582595787251992387311296430605335305684223906712284567119499497661045382597165544411993738018887),
  ([], 1005264, 29800808671438279829588179699278683211565701899024184187423026523617562018624887472653282511269660619536197632550879788106155811545121482584461142180870835305739226209015),
  ([prime3, prime3, prime5, prime7, prime13, prime283, prime1129, prime2351, prime3761, prime4513, prime5641], 3528743, 176558582508963456426069009417359710119993337335320745783149795267793238198036077430583299801912347332088319697343453393160825788318657558091405549),
  ([prime31, prime3391], 1040235, 659202596704345680734183095782404577749448931331464422916941437229586628765778112469408884137978724956595064471920489439236257161384443354594825329549052243437898028),
  ([prime3, prime1699], 2011712, 27392330157145727907272486698751025222308611176365493266649142960163546707026423383548531053402549617430838442192760077208492591304340734002206995499362327022000459531),
  ([prime7, prime7, prime73, prime127, prime337, prime2593], 1237251, 623292530320127518066496323152764237197165481808710436561804402961907558952796423251820576634985529050547794240506978648649139808130822563487703570901516723279),
  ([prime3, prime5, prime17, prime569, prime2273], 2865720, 1551508654867168393915350777286098577545160283642687567728325917587829126467616420812999586574069921631630360353692884743924475056447697567177443673785866699615472),
  ([], 1005264, 1576103799229564497154694768083012652046634375482641104695361816135209702753874211461398585894533833538404918192979646784743032684773753268651192657130930893301614514001504),
  ([prime3, prime3, prime7, prime11, prime31, prime151, prime191, prime331, prime571, prime2281], 2821238, 11127786772884147684901083989738228440239131383013327129761185312865331575273839171149446056051016972293893743149134199127352122566144826381891266369957609),
  ([prime5711], 1005440, 87790325833926833064494308864034981981765647877788649841112336409245604899117089823907183638949605314489037598799373681030047365670933475733314663446505952764667105398),
  ([prime3, prime5, prime23, prime53, prime89, prime157, prime397, prime683, prime1613, prime2003, prime2113, prime2731, prime8191], 2933149, 1368311539310861917865239043168655112568772529030860491524560094436884840880168193263912128370431699877133192557116120558597240098445163868633),
  ([prime7, prime383], 1209630, 1779279400672732959825049878569501318477680613815500009395943172321515807337302363995384616410159532624577323777770021340267209609049701265869783895331080131440896713154),
  ([prime3, prime43, prime83, prime127, prime1723], 2103149, 25111787779524917328807315295517993174577992200615342250661109064951178099838705975706971493994422662586898039533653104769458993058127646056621414256830569439693253),
  ([prime31, prime47, prime601, prime1151, prime1801], 1066461, 5297036455524482437241717925580997592472583723733945268254662755220590923367360250668089550317456892967947210895621312612268768622426438004832278862374172399506),
  ([prime3, prime3, prime3, prime5, prime7, prime13, prime17, prime19, prime37, prime73, prime97, prime109, prime193, prime241, prime257, prime433, prime577, prime641, prime673, prime1153, prime3457, prime6337], 4309821, 10127233935026898309093257944981663200498324800014006910447765918276604002544930682864787056739253187232537754902906743326211429900),
  ([prime3463], 1005677, 132068962093845606198882001480582773600648606216735595991611850723992714736903924350094806811177179318723866696501866883964115424525239252867752286003967290149126739868297),
  ([prime3], 2010772, 154932304277522528980950495581387313554938076894130453397517807377199983310737789838924046899172194615780556260019958964894773261189283917102780679483613558112000136168820638),
  ([prime7], 1206464, 218274450925873672402218758189092171651248687748222414109845512597411016002372938338245682617612658794123000062443322978615439935399313189368211982131344077041224641186458389) ]

private def batch29 : List (List SmallPrime × ℕ × ℕ) := [
  ([prime3, prime5, prime5, prime11, prime31, prime41, prime59, prime233, prime1103, prime2089], 3234515, 99564058892264668469481456061294183284434342932921755729623205635118574477856444393503872619681938606056729017421998113900421880247777615846059181254382492524),
  ([prime127, prime167], 1019571, 200314897387072745527051731646914685580100930968317780244402067775230483094353326568298031660696693116880652994896951280502201272161950020375472857638818844461698049135627),
  ([prime3, prime3, prime7, prime971, prime1553], 2416974, 88122161458019869115045317595769568726001168780506345470244031302812820902395872130897934598301533247484132364844994680746942754686663109162648133398541002344121600653),
  ([prime23, prime89, prime6361], 1065536, 1114997240055659553385654092120104837913943877735240463641714945158852662397549859625467912749511564349017446060017124869424056331633637384400802600403928058250821810538),
  ([prime3, prime5, prime17, prime293, prime439, prime1753], 2877801, 473601932026441832594741891884273395485811099567656053081674581682606624433850153865812609023038898373925462275421619894919051711139854006881880790633181187732002472),
  ([prime7, prime31, prime73, prime79, prime151, prime631, prime937, prime6553, prime8191], 1294634, 1831468171427962381331213994992162185458644566050527051744069001472447335500534309640094754737762861058933590169567457953450999462433696475878591621697364),
  ([prime3, prime587], 2014455, 14995286323774035571022784176442374045467200926326892052094168914090868648626495464618890868754760059509908052584319280589392941541349214699028964427577134263921130328322231),
  ([], 1005509, 275025139357050807880754408568672936840691887794696026427826231994356596220622337344908010857680181046993169072666175645180258618154717708262910464434424547728349352914298667195),
  ([prime3, prime3, prime5, prime7, prime7, prime7, prime13, prime29, prime43, prime113, prime127, prime197, prime337, prime1429, prime5419], 3826837, 495073823088431072655835914057389458097767457703627511743150151603989086640677506771574740954354569396496253361726086832818746842751532917495520059942852),
  ([], 1005509, 1461258895203435214475572303514933485311623620335229433163190892498354655602799526150327956244456870940312023828160219540713782299984649389644150164640530980469411664197327687827),
  ([prime3, prime11, prime31, prime2833, prime4721], 2312821, 272216148123477398477013227572474088619049907009763628200084135419038479457974673961121488642284658894330581067972409477499664289992529298701184310734653926093547064215),
  ([prime7, prime7487], 1206772, 145366820536047085111250150736704648111743299307560258496011802121958374911187786521416395831603977730720552578749170466050311014521394737285913912357982119289704466510184847),
  ([prime3, prime5, prime17, prime149, prime223, prime257, prime593, prime1777], 2910496, 4352342860426684741054096326406435683842491428796394810496547465880694516614875573547062960847713350026420309146290275084203726323910426302912746091245150196005657),
  ([], 1005509, 7936072916189567065990325054087874852285626488002333997129080797835423616681998099484786009314893176199211699997149288933245479650145525145107461933478387494758668909942113821598),
  ([prime3, prime3, prime3, prime3, prime7, prime19, prime23, prime67, prime73, prime89, prime199, prime683, prime5347], 2806789, 527024752934824131997315382166558906216600299693434324291638976137396974497441026237911962769068459853004999657792767426933357899337581515898397238556811455939),
  ([prime31, prime71, prime127, prime239], 1068187, 1666529951674196236927242439075119746154456765882797139699953641188843176496552568277768899454747046732587021580769878883949710143955334441321826812759670331603655442323197),
  ([prime3, prime5, prime1193, prime1789], 2685110, 1660831307615553150621305956157202335563157505394640324824927398684546659859985490693494456696226877551638315886728022065991523994676276178707127934275846659017769404126110),
  ([prime7], 1206611, 48885970850839835330897303074266547882206389859025542964424146129692907949079959075022259525530281794282740047133692877413606382976709592962356987795114939968770310427275366511847),
  ([prime3, prime47, prime599, prime2393, prime2731, prime8191], 2061270, 155552440608114712670487006283084894290067783214676856498377558690306435687090300359403323751744343287781667768385984654814526324305348916092499875766704818106903437),
  ([], 1005632, 2073013703764205356860232733212049940355373371943285099820116482403792542059661556836322908194085922040305123600487103799769925039678398695494221743664183700232638457477303148236578) ]

private def batches : List (List (List SmallPrime × ℕ × ℕ)) := [
batch0, batch1, batch2, batch3, batch4, batch5, batch6, batch7, batch8, batch9, batch10, batch11, batch12, batch13, batch14, batch15, batch16, batch17, batch18, batch19, batch20, batch21, batch22, batch23, batch24, batch25, batch26, batch27, batch28, batch29 ]

private def orderRow (m : ℕ) : List SmallPrime × ℕ × ℕ := (batches.getD (m / 20) []).getD (m % 20) ([], 0, 0)

private def enclosure (m : ℕ) : ℚ := ((orderRow m).2.1 : ℚ) / 1000000

private def numerator (s : List ℕ) : ℕ := ∏ p ∈ s.toFinset, (p - 1)
private def denominator (s : List ℕ) : ℕ := ∏ p ∈ s.toFinset, (p - 2)

private def primeValues (data : List SmallPrime × ℕ × ℕ) := data.1.map Subtype.val

private theorem values_prime (data : List SmallPrime × ℕ × ℕ) (p : ℕ)
    (hp : p ∈ primeValues data) : p.Prime ∧ 2 < p ∧ p ≤ 8192 := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
  exact a.property

private def rowOK (m : ℕ) (data : List SmallPrime × ℕ × ℕ) : Prop :=
  let l := primeValues data
  let r := (2 ^ m - 1) / l.prod
  0 < r ∧
    l.prod * r = 2 ^ m - 1 ∧ Binary13.IG.c9 * data.2.2 ≡ 1 [MOD r] ∧
    numerator l * 8192 ^ (m / 13) * 1000000 ≤ data.2.1 * (denominator l * 8191 ^ (m / 13))

private instance (m : ℕ) (data : List SmallPrime × ℕ × ℕ) : Decidable (rowOK m data) := by
  unfold rowOK
  infer_instance

private def checkRows : ℕ → List (List SmallPrime × ℕ × ℕ) → Bool
  | _, [] => true
  | m, row :: rest =>
    (decide (m = 0) || decide (rowOK m row)) && checkRows (m + 1) rest

private theorem rows_sound (data : List (List SmallPrime × ℕ × ℕ)) (start j : ℕ)
    (h : checkRows start data = true) (hj : j < data.length) (hm : 0 < start + j) :
    rowOK (start + j) (data.getD j ([], 0, 0)) := by
  induction data generalizing start j with
  | nil => simp at hj
  | cons row rest ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    cases j with
    | zero =>
      have hs : start ≠ 0 := by omega
      simpa [hs] using h.1
    | succ j =>
      have hj' : j < rest.length := by simpa using hj
      simpa [Nat.add_assoc, Nat.add_comm 1] using
        ih (start + 1) j h.2 hj' (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked0 : checkRows 0 batch0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked1 : checkRows 20 batch1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked2 : checkRows 40 batch2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked3 : checkRows 60 batch3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked4 : checkRows 80 batch4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked5 : checkRows 100 batch5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked6 : checkRows 120 batch6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked7 : checkRows 140 batch7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked8 : checkRows 160 batch8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked9 : checkRows 180 batch9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked10 : checkRows 200 batch10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked11 : checkRows 220 batch11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked12 : checkRows 240 batch12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked13 : checkRows 260 batch13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked14 : checkRows 280 batch14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked15 : checkRows 300 batch15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked16 : checkRows 320 batch16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked17 : checkRows 340 batch17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked18 : checkRows 360 batch18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked19 : checkRows 380 batch19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked20 : checkRows 400 batch20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked21 : checkRows 420 batch21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked22 : checkRows 440 batch22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked23 : checkRows 460 batch23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked24 : checkRows 480 batch24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked25 : checkRows 500 batch25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked26 : checkRows 520 batch26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked27 : checkRows 540 batch27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked28 : checkRows 560 batch28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem checked29 : checkRows 580 batch29 = true := by decide +kernel

private theorem checkedBatches (i : Fin 30) : checkRows (i.val * 20) (batches.getD i.val []) = true := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29

private theorem batchLengths : ∀ i : Fin 30, (batches.getD i.val []).length = 20 := by decide +kernel

private theorem rowsOK (m : ℕ) (hm : 0 < m) (hM : m < 600) : rowOK m (orderRow m) := by
  have hq : m / 20 < 30 := by omega
  have len := batchLengths ⟨m / 20, hq⟩
  have good := checkedBatches ⟨m / 20, hq⟩
  change (batches.getD (m / 20) []).length = 20 at len
  change checkRows (m / 20 * 20) (batches.getD (m / 20) []) = true at good
  have hid : m / 20 * 20 + m % 20 = m := by omega
  have h := rows_sound _ _ (m % 20) good (by rw [len]; omega) (by omega)
  simpa only [hid, orderRow] using h

private theorem eulerProduct_le_enclosure (m : ℕ) (hm : 0 < m) (hM : m < 600) :
    aF m ≤ (enclosure m : ℝ) := by
  have hc := rowsOK m hm hM
  obtain ⟨hpos, hfac, hrough, hupper⟩ := hc
  have hp := values_prime (orderRow m)
  have hcpr := (Nat.coprime_of_mul_modEq_one (orderRow m).2.2 hrough).symm
  have h := Binary13.IG.bC m _ (primeValues (orderRow m)) hpos hp hfac (Binary13.IG.bD _ hcpr)
  apply h.trans
  let s := primeValues (orderRow m)
  have hp2 (p : ℕ) (hm : p ∈ s.toFinset) : 2 < p := (hp p (List.mem_toFinset.mp hm)).2.1
  have hcast (k : ℕ) (hk : k ≤ 2) :
      (∏ p ∈ s.toFinset, ((p : ℝ) - k)) = ((∏ p ∈ s.toFinset, (p - k) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hm =>
      (Nat.cast_sub (hk.trans (hp2 p hm).le)).symm
  have hden : 0 < denominator s := Finset.prod_pos fun p hm => Nat.sub_pos_of_lt (hp2 p hm)
  have hcast1 := hcast 1 (by decide)
  have hcast2 := hcast 2 (by decide)
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hcast1 hcast2
  change (∏ p ∈ s.toFinset, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * _ ≤ _
  rw [Finset.prod_div_distrib, hcast1, hcast2, div_pow, div_mul_div_comm]
  change (numerator s : ℝ) * 8192 ^ (m / 13) / ((denominator s : ℝ) * 8191 ^ (m / 13)) ≤ _
  simp only [enclosure, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast hupper

-- Möbius reindexing and executable weights adapted from BinaryShiftThirteen.
private theorem romanovReindex (M : ℕ) (hM : 0 < M) :
    DX M = ∑ d ∈ Finset.Icc 1 (M - 1), aF d *
      (∑ k ∈ Finset.Icc 1 ((M - 1) / d), (ArithmeticFunction.moebius k : ℝ) *
        (1 / ((d * k : ℕ) : ℝ) - 1 / (M : ℝ))) := by
  calc
    DX M = ∑ x ∈ (range M).sigma (fun m => m.divisors),
        (ArithmeticFunction.moebius (x.1 / x.2) : ℝ) * aF x.2 *
          (1 / (x.1 : ℝ) - 1 / (M : ℝ)) := by
      rw [DX, sum_sigma]
      apply sum_congr rfl
      intro m _
      rw [aD, sum_mul]
    _ = ∑ x ∈ (Icc 1 (M - 1)).sigma (fun d => Icc 1 ((M - 1) / d)),
        (ArithmeticFunction.moebius x.2 : ℝ) * aF x.1 *
          (1 / ((x.1 * x.2 : ℕ) : ℝ) - 1 / (M : ℝ)) := by
      refine sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun x => ⟨x.1 * x.2, x.1⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hrange, hdivisor⟩ := mem_sigma.mp hx
        obtain ⟨hdvd, hx0⟩ := Nat.mem_divisors.mp hdivisor
        have hm : x.1 ≤ M - 1 := by have := mem_range.mp hrange; omega
        have hpos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hx0)
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hdvd
        refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, hle.trans hm⟩,
          mem_Icc.mpr ⟨Nat.div_pos hle hpos, (Nat.le_div_iff_mul_le hpos).mpr ?_⟩⟩
        rwa [Nat.div_mul_cancel hdvd]
      · intro x hx
        obtain ⟨hd, hk⟩ := mem_sigma.mp hx
        have hpos : 0 < x.1 := (mem_Icc.mp hd).1
        have hkpos : 0 < x.2 := (mem_Icc.mp hk).1
        have hle := (Nat.le_div_iff_mul_le hpos).mp (mem_Icc.mp hk).2
        have hprod : x.1 * x.2 ≤ M - 1 := by simpa [Nat.mul_comm] using hle
        have hm : x.1 * x.2 < M := by omega
        refine mem_sigma.mpr ⟨mem_range.mpr hm, Nat.mem_divisors.mpr
          ⟨Nat.dvd_mul_right _ _, (Nat.mul_pos hpos hkpos).ne'⟩⟩
      · intro x hx
        have hdvd := (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1
        change (⟨x.2 * (x.1 / x.2), x.2⟩ : Σ _ : ℕ, ℕ) = x
        rw [Nat.mul_div_cancel' hdvd]
      · intro x hx
        have hpos : 0 < x.1 := (mem_Icc.mp (mem_sigma.mp hx).1).1
        change (⟨x.1, x.1 * x.2 / x.1⟩ : Σ _ : ℕ, ℕ) = x
        rw [Nat.mul_div_cancel_left _ hpos]
      · intro x hx
        have hdvd := (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1
        simp only [Nat.mul_div_cancel' hdvd]
    _ = _ := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ac_rfl

private def romanovMobius (k : ℕ) : ℤ :=
  if k = 0 then 0
  else if k.primeFactorsList.Nodup then (-1) ^ k.primeFactorsList.length else 0

private theorem romanovMobius_eq (k : ℕ) : romanovMobius k = ArithmeticFunction.moebius k := by
  by_cases hzero : k = 0
  · subst k
    simp [romanovMobius]
  · have hn := Nat.squarefree_iff_nodup_primeFactorsList hzero
    by_cases h : Squarefree k
    · simp [romanovMobius, hzero, hn.mp h, ArithmeticFunction.moebius_apply_of_squarefree h,
        ArithmeticFunction.cardFactors_apply]
    · have hnd : ¬ k.primeFactorsList.Nodup := fun h' => h (hn.mpr h')
      simp [romanovMobius, hzero, hnd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

private def romanovWeight (M d : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 ((M - 1) / d),
    (romanovMobius k : ℚ) * (1 / ((d * k : ℕ) : ℚ) - 1 / (M : ℚ))

private theorem romanovWeight_cast (M d : ℕ) :
    (romanovWeight M d : ℝ) =
      ∑ k ∈ Finset.Icc 1 ((M - 1) / d),
        (ArithmeticFunction.moebius k : ℝ) * (1 / ((d * k : ℕ) : ℝ) - 1 / (M : ℝ)) := by
  simp only [romanovWeight, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast, Rat.cast_intCast, romanovMobius_eq]

private def upperSum : ℚ :=
  ∑ d ∈ Icc 1 599, enclosure d * romanovWeight 600 d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 96000000 in
private theorem weights_nonneg : ∀ i : Fin 600, 0 ≤ romanovWeight 600 i.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 96000000 in
private theorem upperSum_lt : upperSum < 963/500 := by decide +kernel

private theorem cutoff600 : DX 600 < (963/500 : ℝ) := by
  rw [romanovReindex 600 (by decide)]
  change (∑ d ∈ Icc 1 599, _) < _
  simp_rw [← romanovWeight_cast]
  calc
    _ ≤ (upperSum : ℝ) := by
      simp only [upperSum, Rat.cast_sum, Rat.cast_mul]
      apply sum_le_sum
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
      have hdlt : d < 600 := by omega
      have hw : 0 ≤ ((romanovWeight 600 d : ℚ) : ℝ) := by
        exact_mod_cast weights_nonneg ⟨d, hdlt⟩
      exact mul_le_mul_of_nonneg_right (eulerProduct_le_enclosure d hd1 hdlt) hw
    _ < _ := by
      have h : (upperSum : ℝ) < ((963 / 500 : ℚ) : ℝ) :=
        (Rat.cast_lt (K := ℝ)).mpr upperSum_lt
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h

private theorem log600_le_seven : Real.log 600 ≤ 7 := by
  calc
    Real.log 600 ≤ Real.log ((2 : ℝ) ^ 10) := Real.log_le_log (by norm_num) (by norm_num)
    _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 7 := by linarith [Real.log_two_lt_d9]

private theorem truncation_budget {a b t d x : ℝ}
    (hab : a ≤ b) (hb : b ≤ t + (24/5) * (1+x) / 600)
    (he : t = d) (hd : d < 963/500) (hx : x ≤ 7) : a < 199/100 := by
  linarith only [hab, hb, he, hd, hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem order_prefix_lt_199_over_100 (N : ℕ) : m6 aD N < 199/100 := by
  let K := max 600 N
  have hn : 600 ≤ K := le_max_left _ _
  have hb := agu aD (24/5) (by norm_num) 600 (by decide)
    (fun k hk => JH k (by omega)) K hn
  have hmono := W2 Kt (show N ≤ K from le_max_right _ _)
  exact @truncation_budget (m6 aD N) (m6 aD K) (tj aD 600) (DX 600) (Real.log 600)
    hmono hb (agC 600) cutoff600 log600_le_seven

/-- The numerical order-series bound for the mod-105 density certificate. -/
theorem finite_sum_lt_199_over_100 (S : Finset ℕ)
    (hS : ∀ m ∈ S, Odd m ∧ Squarefree m) :
    (∑ m ∈ S, weight m / (orderOf (2 : ZMod m) : ℝ)) < 199/100 :=
  (finite_sum_le_order_prefix S hS).trans_lt (order_prefix_lt_199_over_100 _)

end RomanovOrder
end

section
open Finset Filter
open scoped Topology

namespace Romanoff

def primeCountMod (N l a : ℕ) : ℕ :=
  ((range (N + 1)).filter fun p => p.Prime ∧ Nat.mod p l = Nat.mod a l).card

def PNTAP (l : ℕ) : Prop :=
  ∀ a : ℕ, Nat.Coprime a l →
    Tendsto (fun N : ℕ => (primeCountMod N l a : ℝ) * Nat.totient l * Real.log N / N)
      atTop (𝓝 1)

theorem fixed_modulus_pnt {l : ℕ} (hl : 0 < l) : PNTAP l := by
  intro a ha
  let : NeZero l := ⟨hl.ne'⟩
  have hcard (N : ℕ) : primeCountMod N l a =
      ((Ioc 0 N).filter fun p => p.Prime ∧ p ≡ a [MOD l]).card := by
    unfold primeCountMod
    apply congrArg Finset.card
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp, hpr, hm⟩
      exact ⟨⟨hpr.pos, by omega⟩, hpr, hm⟩
    · rintro ⟨⟨_, hp⟩, hpr, hm⟩
      exact ⟨by omega, hpr, hm⟩
  have hlim := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hφ : (Nat.totient l : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hl).ne'
  simpa only [Function.comp_def, Nat.floor_natCast, Pi.mul_apply, ← hcard, mul_inv_cancel₀ hφ,
    mul_div_assoc', mul_left_comm, mul_comm, mul_assoc] using hlim.const_mul (Nat.totient l : ℝ)

def IsRomanoff (n : ℕ) : Prop := ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ n = p + 2 ^ a

def positiveWitness (n : ℕ) : Prop :=
  {b ∈ range (n + 1) | 2 ^ (b + 1) ≤ n ∧ Nat.Prime (n - 2 ^ (b + 1))}.Nonempty

instance (n : ℕ) : Decidable (positiveWitness n) := by
  unfold positiveWitness
  infer_instance

theorem positiveWitness_iff (n : ℕ) : positiveWitness n ↔ IsRomanoff n := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨_, hle, hprime⟩ := mem_filter.mp hb
    exact ⟨n - 2 ^ (b + 1), b + 1, hprime, by omega, by omega⟩
  · rintro ⟨p, a, hp, ha, rfl⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have hb := Nat.lt_two_pow_self (n := b + 1)
    exact ⟨b, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by simpa⟩⟩

instance : DecidablePred IsRomanoff :=
  fun n => decidable_of_iff (positiveWitness n) (positiveWitness_iff n)

def count (N : ℕ) : ℕ := ((Icc 1 N).filter IsRomanoff).card

noncomputable def dens (N : ℕ) : ℝ := (count N : ℝ) / N

def LowerDensityGe (c : ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ N in atTop, c - ε ≤ dens N

def oddSupport (N : ℕ) : Finset ℕ := (range N).filter fun n => Odd n ∧ positiveWitness n

theorem count_le_oddSupport (N : ℕ) : count N ≤ (oddSupport N).card + Nat.log 2 N + 1 := by
  let E := (Icc 1 (Nat.log 2 N)).image (fun a : ℕ => 2 + 2 ^ a)
  have hsub : (Icc 1 N).filter IsRomanoff ⊆ (oddSupport N ∪ E) ∪ {N} := by
    intro n hn
    obtain ⟨hnI, hrep⟩ := mem_filter.mp hn
    have hnN := (mem_Icc.mp hnI).2
    rcases eq_or_lt_of_le hnN with rfl | hlt
    · exact mem_union_right _ (mem_singleton_self _)
    apply mem_union_left
    obtain ⟨p, a, hp, ha, heq⟩ := hrep
    rcases hp.eq_two_or_odd' with rfl | hodd
    · apply mem_union_right
      refine mem_image.mpr ⟨a, mem_Icc.mpr ⟨ha, ?_⟩, heq.symm⟩
      exact Nat.le_log_of_pow_le (by decide) (by omega)
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr hlt, ?_, (positiveWitness_iff n).mpr
        ⟨p, a, hp, ha, heq⟩⟩
      rw [heq]
      exact hodd.add_even (even_two.pow_of_ne_zero (by omega))
  have hE : E.card ≤ Nat.log 2 N := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      (card_image_le (f := fun a : ℕ => 2 + 2 ^ a) (s := Icc 1 (Nat.log 2 N)))
  have hu := (card_le_card hsub).trans (card_union_le ..)
  have hinner := card_union_le (oddSupport N) E
  simp only [card_singleton] at hu
  unfold count
  omega

theorem loss_ratio_tendsto :
    Tendsto (fun N : ℕ => ((Nat.log 2 N : ℝ) + 1) / N) atTop (𝓝 0) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcast).div_const
    (Real.log 2)
  have h1 := tendsto_inv_atTop_zero.comp hcast
  have hsum : Tendsto (fun N : ℕ => Real.log N / Real.log 2 / N + (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id, zero_div, zero_add, div_right_comm] using hlog.add h1
  apply squeeze_zero (fun N => by positivity) _ hsum
  intro N
  rw [add_div, one_div]
  apply add_le_add_left
  exact div_le_div_of_nonneg_right
    (by simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb N 2)
    (Nat.cast_nonneg N)

theorem frozen_of_lowerDensity {c : ℝ} (hc : 1 / 10 < c) (h : LowerDensityGe c) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → 4 * x < 10 * (oddSupport (4 * x)).card := by
  let δ := (c - 1 / 10) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨X, hX⟩ := eventually_atTop.mp <|
    (h δ hδ).and ((tendsto_order.mp loss_ratio_tendsto).2 δ hδ)
  refine ⟨max X 1, fun x hx => ?_⟩
  let N := 4 * x
  have hN : X ≤ N := by dsimp [N]; omega
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  obtain ⟨hd, he⟩ := hX N hN
  have hlower := (le_div_iff₀ hn).mp hd
  have hloss := (div_lt_iff₀ hn).mp he
  have hcount : (count N : ℝ) ≤ (oddSupport N).card + (Nat.log 2 N : ℝ) + 1 := by
    exact_mod_cast count_le_oddSupport N
  have hslack : (1 / 10 : ℝ) ≤ c - 2 * δ := by dsimp [δ]; linarith
  have hreal : (N : ℝ) < 10 * (oddSupport N).card := by
    nlinarith only [hlower, hloss, hcount, mul_le_mul_of_nonneg_right hslack hn.le]
  exact_mod_cast hreal

end Romanoff
end

section
/- Portions adapted from Tejasvi Singh Tomar's Romanoff constant kernel certificate,
revision 90ba303783a93e0c6ff813058154bcfba6657e8a, Apache License 2.0.
The fixed residue modulus is 105 and the period is 12. -/

open Finset Filter
open scoped Topology

namespace Romanoff

theorem isRomanoff_iff (n : ℕ) :
    IsRomanoff n ↔ ∃ a ∈ Finset.Icc 1 n, 2 ^ a < n ∧ (n - 2 ^ a).Prime := by
  constructor
  · rintro ⟨p, a, hp, ha, rfl⟩
    have h2 := hp.two_le
    have hlt : a < 2 ^ a := Nat.lt_two_pow_self
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha, by omega⟩, by omega, ?_⟩
    rwa [Nat.add_sub_cancel]
  · rintro ⟨a, ha, hlt, hp⟩
    exact ⟨n - 2 ^ a, a, hp, (Finset.mem_Icc.mp ha).1, by omega⟩

noncomputable def sing (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / (p - 2)

def pairCountMod (N : ℕ) (h : ℤ) (k l : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p₂ => p₂.Prime ∧ p₂ % l = k % l ∧
    0 ≤ (p₂ : ℤ) + h ∧ ((p₂ : ℤ) + h).toNat ≤ N ∧ ((p₂ : ℤ) + h).toNat.Prime).card

noncomputable def fm (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, 1 / ((p : ℝ) - 2)

theorem pintz_pointwise (b j : ℕ) (_hj : 1 ≤ j) :
    (2 * (j : ℝ) + 1) * b - (j : ℝ) * (j + 1) * (if 0 < b then 1 else 0) ≤ (b : ℝ) ^ 2 := by
  split_ifs with hb
  · have h : 0 ≤ ((b : ℝ) - j) * ((b : ℝ) - j - 1) := by
      rcases le_or_gt b j with hbj | hbj
      · have h0 : (b : ℝ) ≤ j := by exact_mod_cast hbj
        have h1 : (b : ℝ) - j ≤ 0 := by linarith
        have h2 : (b : ℝ) - j - 1 ≤ 0 := by linarith
        nlinarith
      · have h1 : (j : ℝ) + 1 ≤ b := by exact_mod_cast hbj
        nlinarith
    nlinarith
  · have : b = 0 := by omega
    subst this
    simp

theorem pintz_sum {ι : Type*} (S : Finset ι) (b : ι → ℕ) (j : ℕ) (hj : 1 ≤ j) :
    (2 * (j : ℝ) + 1) * ∑ i ∈ S, (b i : ℝ) - ∑ i ∈ S, (b i : ℝ) ^ 2 ≤
      (j : ℝ) * (j + 1) * ((S.filter fun i => 0 < b i).card : ℝ) := by
  have h := Finset.sum_le_sum (s := S) (fun i _ => pintz_pointwise (b i) j hj)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hc : ∑ i ∈ S, (if 0 < b i then (1 : ℝ) else 0) = ((S.filter fun i => 0 < b i).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hc] at h
  linarith

def repSet (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun a => 2 ^ a < n ∧ (n - 2 ^ a).Prime

def rep (n : ℕ) : ℕ := (repSet n).card

theorem isRomanoff_iff_rep_pos (n : ℕ) : IsRomanoff n ↔ 0 < rep n := by
  rw [rep, Finset.card_pos, isRomanoff_iff]
  constructor
  · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, mem_filter.mpr ⟨ha, h1, h2⟩⟩
  · rintro ⟨a, ha⟩; exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩

def cls (l N k : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter fun n => n % l = k

theorem count_eq_sum_nat (l N : ℕ) (hl : 0 < l) :
    count N = ∑ k ∈ range l, ((cls l N k).filter fun n => 0 < rep n).card := by
  unfold count cls
  rw [card_eq_sum_card_fiberwise (f := fun n => n % l) (t := range l)
    (fun n _ => mem_range.mpr (Nat.mod_lt _ hl))]
  refine sum_congr rfl fun k _ => ?_
  simp only [filter_filter]
  exact congrArg card (filter_congr fun n _ => by rw [isRomanoff_iff_rep_pos]; tauto)

theorem count_eq_sum (l N : ℕ) (hl : 0 < l) :
    (count N : ℝ) = ∑ k ∈ range l, (((cls l N k).filter fun n => 0 < rep n).card : ℝ) := by
  rw [count_eq_sum_nat l N hl, Nat.cast_sum]

def S1 (l N k : ℕ) : ℕ := ∑ n ∈ cls l N k, rep n

def S2 (l N k : ℕ) : ℕ := ∑ n ∈ cls l N k, rep n ^ 2

def X (l N k a1 a2 : ℕ) : ℕ := ((cls l N k).filter fun n => a1 ∈ repSet n ∧ a2 ∈ repSet n).card

theorem X_comm (l N k a1 a2 : ℕ) : X l N k a1 a2 = X l N k a2 a1 := by
  unfold X; congr 1; ext n; simp only [mem_filter]; tauto

theorem repSet_subset_log (N : ℕ) {n : ℕ} (hn : n ≤ N) : repSet n ⊆ Icc 1 (Nat.log 2 N) := by
  intro a ha
  rw [repSet, mem_filter, mem_Icc] at ha
  refine mem_Icc.mpr ⟨ha.1.1, ?_⟩
  have h1 : 2 ^ a ≤ N := by omega
  exact Nat.le_log_of_pow_le (by norm_num) h1

theorem rep_sq (n L : ℕ) (hL : repSet n ⊆ Icc 1 L) :
    rep n ^ 2 = rep n + ∑ a1 ∈ Icc 1 L, ∑ a2 ∈ (Icc 1 L).erase a1,
      (if a1 ∈ repSet n ∧ a2 ∈ repSet n then 1 else 0) := by
  have h1 : ∀ a1 ∈ Icc 1 L, ∑ a2 ∈ (Icc 1 L).erase a1, (if a1 ∈ repSet n ∧ a2 ∈ repSet n then 1 else 0) =
      if a1 ∈ repSet n then rep n - 1 else 0 := by
    intro a1 _
    split_ifs with ha1
    · rw [sum_boole, rep]
      have : ((Icc 1 L).erase a1).filter (fun a2 => a1 ∈ repSet n ∧ a2 ∈ repSet n) = (repSet n).erase a1 := by
        ext a2
        simp only [mem_filter, mem_erase, ha1, true_and]
        constructor
        · rintro ⟨⟨hne, _⟩, h⟩; exact ⟨hne, h⟩
        · rintro ⟨hne, h⟩; exact ⟨⟨hne, hL h⟩, h⟩
      rw [this, card_erase_of_mem ha1]; simp
    · exact sum_eq_zero fun a2 _ => by simp [ha1]
  rw [sum_congr rfl h1, ← sum_filter, sum_const]
  have : (Icc 1 L).filter (fun a1 => a1 ∈ repSet n) = repSet n := by
    ext a; simp only [mem_filter]; constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨hL h, h⟩
  rw [this, smul_eq_mul, ← rep]
  rcases Nat.eq_zero_or_pos (rep n) with h | h
  · rw [h]; simp
  · have : rep n * (rep n - 1) = rep n ^ 2 - rep n := by
      rw [Nat.mul_sub, mul_one, sq]
    rw [this]; have : rep n ≤ rep n ^ 2 := by nlinarith
    omega

theorem S2_eq (l N k : ℕ) :
    S2 l N k = S1 l N k + ∑ a1 ∈ Icc 1 (Nat.log 2 N), ∑ a2 ∈ (Icc 1 (Nat.log 2 N)).erase a1, X l N k a1 a2 := by
  unfold S2 S1 X
  have hL : ∀ n ∈ cls l N k, repSet n ⊆ Icc 1 (Nat.log 2 N) := fun n hn =>
    repSet_subset_log N (mem_Icc.mp (mem_filter.mp hn).1).2
  rw [sum_congr rfl fun n hn => rep_sq n (Nat.log 2 N) (hL n hn), sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun a1 _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a2 _ => ?_
  rw [sum_boole, Nat.cast_id]

theorem S1_eq (l N k : ℕ) :
    S1 l N k = ∑ a ∈ Icc 1 (Nat.log 2 N), ((cls l N k).filter fun n => a ∈ repSet n).card := by
  unfold S1 rep
  have hL : ∀ n ∈ cls l N k, repSet n ⊆ Icc 1 (Nat.log 2 N) := fun n hn =>
    repSet_subset_log N (mem_Icc.mp (mem_filter.mp hn).1).2
  have : ∀ n ∈ cls l N k, (repSet n).card = ∑ a ∈ Icc 1 (Nat.log 2 N), if a ∈ repSet n then 1 else 0 := by
    intro n hn
    rw [sum_boole, Nat.cast_id]
    congr 1; ext a; simp only [mem_filter]
    exact ⟨fun h => ⟨hL n hn h, h⟩, fun h => h.2⟩
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_boole, Nat.cast_id]

def GoodPrimes (per : ℕ) (ps : List ℕ) : Prop := ∀ p ∈ ps, p.Prime ∧ p ≠ 2 ∧ 2 ^ per % p = 1

def DistinctPrimes (ps : List ℕ) : Prop := ps.Nodup ∧ ∀ p ∈ ps, p.Prime

def Uset (per : ℕ) (ps : List ℕ) (k : ℕ) : Finset ℕ := (range per).filter fun e => ∀ p ∈ ps, 2 ^ e % p ≠ k % p

def nC (per : ℕ) (ps : List ℕ) (k c : ℕ) : ℕ := ((Uset per ps k).filter fun e => (e + c) % per ∈ Uset per ps k).card

theorem two_pow_mod_per {per p : ℕ} (h2 : 2 ^ per % p = 1) (a : ℕ) : 2 ^ a % p = 2 ^ (a % per) % p := by
  have hp1 : p ≠ 1 := by rintro rfl; rw [Nat.mod_one] at h2; exact absurd h2 (by norm_num)
  have h : 2 ^ per ≡ 1 [MOD p] := by unfold Nat.ModEq; rw [h2, Nat.one_mod_eq_one.mpr hp1]
  have := (h.pow (a / per)).mul_right (2 ^ (a % per))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this
  exact this

theorem mem_Uset_mod {per : ℕ} (hper : 0 < per) {ps : List ℕ} (hg : GoodPrimes per ps) (k a : ℕ) :
    a % per ∈ Uset per ps k ↔ ∀ p ∈ ps, 2 ^ a % p ≠ k % p := by
  unfold Uset
  rw [mem_filter, mem_range]
  constructor
  · rintro ⟨_, h⟩ p hp; rw [two_pow_mod_per (hg p hp).2.2 a]; exact h p hp
  · intro h; exact ⟨Nat.mod_lt _ hper, fun p hp => by rw [← two_pow_mod_per (hg p hp).2.2 a]; exact h p hp⟩

theorem prod_pos_of_primes : ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → 0 < ps.prod
  | [], _ => by simp
  | p :: ps, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (h p (by simp)).pos (prod_pos_of_primes ps fun q hq => h q (by simp [hq]))

theorem dvd_prod_of_mem : ∀ {ps : List ℕ} {q : ℕ}, q ∈ ps → q ∣ ps.prod
  | p :: ps, q, h => by
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact dvd_mul_right _ _
    · exact Dvd.dvd.mul_left (dvd_prod_of_mem h) _

noncomputable def singP (ps : List ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (fun p => 2 < p ∧ p ∉ ps), ((p : ℝ) - 1) / (p - 2)

noncomputable def Pl (ps : List ℕ) : ℝ := ∏ p ∈ ps.toFinset, ((p : ℝ) - 1) / (p - 2)

theorem singP_nonneg (ps : List ℕ) (h : ℕ) : 0 ≤ singP ps h := by
  unfold singP
  refine prod_nonneg fun p hp => ?_
  have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  exact div_nonneg (by linarith) (by linarith)

theorem prod_eq_toFinset_prod {ps : List ℕ} (hd : DistinctPrimes ps) : ps.prod = ∏ p ∈ ps.toFinset, p := by
  rw [List.prod_toFinset _ hd.1, List.map_id']

theorem primeFactors_prod_list {ps : List ℕ} (hd : DistinctPrimes ps) : ps.prod.primeFactors = ps.toFinset := by
  rw [prod_eq_toFinset_prod hd]
  exact Nat.primeFactors_prod fun p hp => hd.2 p (List.mem_toFinset.mp hp)

theorem sing_mul {per : ℕ} {ps : List ℕ} (hg : GoodPrimes per ps) (hd : DistinctPrimes ps) {h : ℕ} (hh : h ≠ 0) :
    sing (ps.prod * h) = Pl ps * singP ps h := by
  have hl0 : ps.prod ≠ 0 := (prod_pos_of_primes ps hd.2).ne'
  have hps2 : ∀ p ∈ ps, 2 < p := fun p hp => lt_of_le_of_ne (hd.2 p hp).two_le (fun e => (hg p hp).2.1 e.symm)
  unfold sing Pl singP
  rw [Nat.primeFactors_mul hl0 hh, primeFactors_prod_list hd]
  have hset : (ps.toFinset ∪ h.primeFactors).filter (2 < ·) =
      ps.toFinset ∪ h.primeFactors.filter (fun p => 2 < p ∧ p ∉ ps) := by
    ext p
    simp only [mem_filter, mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨hp | hp, h2⟩
      · exact Or.inl hp
      · by_cases hq : p ∈ ps
        · exact Or.inl hq
        · exact Or.inr ⟨hp, h2, hq⟩
    · rintro (hp | ⟨hp, h2, _⟩)
      · exact ⟨Or.inl hp, hps2 p hp⟩
      · exact ⟨Or.inr hp, h2⟩
  rw [hset, prod_union]
  rw [disjoint_left]
  intro p hp hp'
  exact (mem_filter.mp hp').2.2 (List.mem_toFinset.mp hp)

def resid (l k a : ℕ) : ℕ := (k + l - 2 ^ a % l) % l

theorem card_pairs_le_pairCountMod {S : Finset ℕ} {N a1 a2 kk l : ℕ} (h12 : a1 < a2) (hS : ∀ n ∈ S, n ≤ N)
    (hres : ∀ n ∈ S, a2 ∈ repSet n → (n - 2 ^ a2) % l = kk % l) :
    (S.filter fun n => a1 ∈ repSet n ∧ a2 ∈ repSet n).card ≤
      pairCountMod N ((2 ^ a2 - 2 ^ a1 : ℕ) : ℤ) kk l := by
  unfold pairCountMod
  have hpow : 2 ^ a1 < 2 ^ a2 := Nat.pow_lt_pow_right (by norm_num) h12
  refine card_le_card_of_injOn (fun n => n - 2 ^ a2) ?_ ?_
  · intro n hn
    obtain ⟨hnS, h1, h2⟩ := mem_filter.mp hn
    have hnN := hS n hnS
    rw [repSet, mem_filter] at h1 h2
    have hsum : n - 2 ^ a2 + (2 ^ a2 - 2 ^ a1) = n - 2 ^ a1 := by omega
    have hz : ((n - 2 ^ a2 : ℕ) : ℤ) + ((2 ^ a2 - 2 ^ a1 : ℕ) : ℤ) = ((n - 2 ^ a1 : ℕ) : ℤ) := by
      rw [← hsum]; push_cast; ring
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) hnN)), h2.2.2,
      hres n hnS (by rw [repSet, mem_filter]; exact h2), ?_, ?_, ?_⟩
    · rw [hz]; positivity
    · rw [hz, Int.toNat_natCast]; exact le_trans (Nat.sub_le _ _) hnN
    · rw [hz, Int.toNat_natCast]; exact h1.2.2
  · intro n hn m hm hnm
    have h2n := (mem_filter.mp (mem_filter.mp hn).2.2).2.1
    have h2m := (mem_filter.mp (mem_filter.mp hm).2.2).2.1
    simp only at hnm
    omega

theorem sub_mod_resid {l k n a : ℕ} (hl : 0 < l) (hk : k < l) (hn : n % l = k) (ha : 2 ^ a ≤ n) :
    (n - 2 ^ a) % l = resid l k a % l := by
  unfold resid
  rw [Nat.mod_mod]
  set r := 2 ^ a % l with hr
  have hrl : r < l := Nat.mod_lt _ hl
  have h1 : k + l - r + r ≡ n - 2 ^ a + r [MOD l] := by
    rw [Nat.sub_add_cancel (by omega)]
    have e1 : k + l ≡ k [MOD l] := Nat.add_modEq_right
    have e2 : k ≡ n [MOD l] := by unfold Nat.ModEq; rw [hn, Nat.mod_eq_of_lt hk]
    have e4 : n - 2 ^ a + 2 ^ a ≡ n - 2 ^ a + r [MOD l] := Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
    rw [Nat.sub_add_cancel ha] at e4
    exact e1.trans (e2.trans e4)
  exact (Nat.ModEq.add_right_cancel' r h1).symm

theorem coprime_list_prod {k : ℕ} : ∀ {ps : List ℕ}, (∀ p ∈ ps, p.Prime ∧ ¬ p ∣ k) → Nat.Coprime k ps.prod
  | [], _ => by simp
  | p :: ps, h => by
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right ((Nat.coprime_comm.mp ((h p (by simp)).1.coprime_iff_not_dvd.mpr (h p (by simp)).2)))
      (coprime_list_prod fun q hq => h q (by simp [hq]))

theorem resid_coprime {per : ℕ} (hper : 0 < per) {ps : List ℕ} (hg : GoodPrimes per ps) (hd : DistinctPrimes ps)
    {k a : ℕ} (ha : a % per ∈ Uset per ps k) : Nat.Coprime (resid ps.prod k a) ps.prod := by
  have hl : 0 < ps.prod := prod_pos_of_primes ps hd.2
  rw [mem_Uset_mod hper hg] at ha
  refine coprime_list_prod fun p hp => ⟨hd.2 p hp, fun hdvd => ?_⟩
  have hpl : p ∣ ps.prod := dvd_prod_of_mem hp
  unfold resid at hdvd
  rw [Nat.dvd_mod_iff hpl] at hdvd
  set r := 2 ^ a % ps.prod
  have hrl : r < ps.prod := Nat.mod_lt _ hl
  -- `k + l - r ≡ 0 (mod p)`, so `k ≡ r ≡ 2^a (mod p)`
  have h0 : k + ps.prod - r ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr hdvd
  have h1 : k + ps.prod ≡ r [MOD p] := by
    have := Nat.ModEq.add_right r h0
    rwa [Nat.sub_add_cancel (by omega), zero_add] at this
  have h2 : k ≡ r [MOD p] := by
    have e : k + ps.prod ≡ k [MOD p] := by
      have := Nat.ModEq.add_left k ((Nat.modEq_zero_iff_dvd).mpr hpl)
      rwa [add_zero] at this
    exact e.symm.trans h1
  have h3 : r ≡ 2 ^ a [MOD p] := Nat.mod_mod_of_dvd _ hpl
  exact ha p hp (h2.trans h3).symm

theorem X_le_pairCountMod {l N k a1 a2 : ℕ} (hl : 0 < l) (hk : k < l) (h12 : a1 < a2) :
    X l N k a1 a2 ≤ pairCountMod N ((2 ^ a2 - 2 ^ a1 : ℕ) : ℤ) (resid l k a2) l := by
  unfold X
  refine card_pairs_le_pairCountMod h12 (fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).2) ?_
  intro n hn h2
  have hnk := (mem_filter.mp hn).2
  have hlt := (mem_filter.mp h2).2.1
  exact sub_mod_resid hl hk hnk hlt.le

theorem X_le_length_of_not_mem {per : ℕ} (hper : 0 < per) {ps : List ℕ} (hg : GoodPrimes per ps)
    (hd : DistinctPrimes ps) {N k a1 a2 : ℕ} (ha : a1 % per ∉ Uset per ps k ∨ a2 % per ∉ Uset per ps k) :
    X ps.prod N k a1 a2 ≤ ps.length := by
  have key : ∀ a, a % per ∉ Uset per ps k → ∀ n ∈ cls ps.prod N k, a ∈ repSet n → n - 2 ^ a ∈ ps.toFinset := by
    intro a ha n hn hrep
    rw [mem_Uset_mod hper hg] at ha
    obtain ⟨p, hp, hpe⟩ : ∃ p ∈ ps, 2 ^ a % p = k % p := by
      by_contra hcon; exact ha fun p hp he => hcon ⟨p, hp, he⟩
    have hnk : n % ps.prod = k := (mem_filter.mp hn).2
    obtain ⟨_, hlt, hprime⟩ := mem_filter.mp hrep
    have hnp : n % p = k % p := by rw [← hnk, Nat.mod_mod_of_dvd _ (dvd_prod_of_mem hp)]
    have hdvd : p ∣ n - 2 ^ a := (Nat.modEq_iff_dvd' hlt.le).mp (by unfold Nat.ModEq; rw [hpe, hnp])
    rw [← (Nat.prime_dvd_prime_iff_eq (hd.2 p hp) hprime).mp hdvd]
    exact List.mem_toFinset.mpr hp
  unfold X
  rcases ha with ha | ha
  · refine (card_le_card_of_injOn (fun n => n - 2 ^ a1) (fun n hn => ?_) ?_).trans (List.toFinset_card_le ps)
    · exact key a1 ha n (mem_filter.mp hn).1 (mem_filter.mp hn).2.1
    · intro n hn m hm hnm
      have h1 := (mem_filter.mp (mem_filter.mp hn).2.1).2.1
      have h2 := (mem_filter.mp (mem_filter.mp hm).2.1).2.1
      simp only at hnm; omega
  · refine (card_le_card_of_injOn (fun n => n - 2 ^ a2) (fun n hn => ?_) ?_).trans (List.toFinset_card_le ps)
    · exact key a2 ha n (mem_filter.mp hn).1 (mem_filter.mp hn).2.2
    · intro n hn m hm hnm
      have h1 := (mem_filter.mp (mem_filter.mp hn).2.2).2.1
      have h2 := (mem_filter.mp (mem_filter.mp hm).2.2).2.1
      simp only at hnm; omega

theorem card_mod_eq_ge (M per e : ℕ) (hper : 0 < per) (he : e < per) :
    M / per ≤ ((Icc 1 M).filter (· % per = e)).card := by
  have key : ∀ j < M / per, j * per + (if e = 0 then per else e) ∈ (Icc 1 M).filter (· % per = e) := by
    intro j hj
    have h1 : j * per + per ≤ M := by
      have h2 : (j + 1) * per ≤ M / per * per := Nat.mul_le_mul_right per (by omega)
      have h3 := Nat.div_mul_le_self M per
      rw [add_mul, one_mul] at h2
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · split_ifs with h0
      · omega
      · omega
    · split_ifs with h0
      · omega
      · omega
    · split_ifs with h0
      · rw [h0, add_comm, Nat.add_mul_mod_self_right, Nat.mod_self]
      · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  have := card_le_card_of_injOn (s := range (M / per)) (t := (Icc 1 M).filter (· % per = e))
    (fun j => j * per + if e = 0 then per else e) (fun j hj => key j (mem_range.mp hj)) ?_
  · rwa [card_range] at this
  · intro i _ j _ hij
    simp only at hij
    have : i * per = j * per := by omega
    exact Nat.eq_of_mul_eq_mul_right hper this

theorem card_mod_mem_ge (M per : ℕ) (hper : 0 < per) (U : Finset ℕ) (hU : ∀ e ∈ U, e < per) :
    U.card * (M / per) ≤ ((Icc 1 M).filter (fun a => a % per ∈ U)).card := by
  rw [card_eq_sum_card_fiberwise (s := (Icc 1 M).filter (fun a => a % per ∈ U)) (f := fun a => a % per) (t := U)
    (fun a ha => (mem_filter.mp ha).2)]
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  refine (card_mod_eq_ge M per e hper (hU e he)).trans (card_le_card fun a ha => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1, h2 ▸ he⟩, h2⟩

theorem primeCount_le_rep {l N k a : ℕ} (hl : 0 < l) (hk : k < l) (ha1 : 1 ≤ a) (haN : 2 ^ a ≤ N) :
    primeCountMod (N - 2 ^ a) l (resid l k a) ≤ ((cls l N k).filter fun n => a ∈ repSet n).card := by
  unfold primeCountMod
  refine card_le_card_of_injOn (fun p => p + 2 ^ a) (fun p hp => ?_) (fun p _ q _ h => by simpa using h)
  show p + 2 ^ a ∈ _
  obtain ⟨hpN, hpr, hpres⟩ := mem_filter.mp hp
  have hpN' : p ≤ N - 2 ^ a := Nat.lt_succ_iff.mp (mem_range.mp hpN)
  have hp2 := hpr.two_le
  have hlt : a < 2 ^ a := Nat.lt_two_pow_self
  have hpa : p + 2 ^ a ≤ N := Nat.add_le_of_le_sub haN hpN'
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpa⟩, ?_⟩, ?_⟩
  · -- `p + 2^a ≡ k (mod l)`
    change p % l = (resid l k a) % l at hpres
    unfold resid at hpres
    rw [Nat.mod_mod] at hpres
    set r := 2 ^ a % l
    have hrl : r < l := Nat.mod_lt _ hl
    have e1 : p + 2 ^ a ≡ k + l - r + 2 ^ a [MOD l] := Nat.ModEq.add_right _ hpres
    have e2 : k + l - r + 2 ^ a ≡ k + l - r + r [MOD l] := Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
    have e3 : k + l - r + r ≡ k [MOD l] := by rw [Nat.sub_add_cancel (by omega)]; exact Nat.add_modEq_right
    have := e1.trans (e2.trans e3)
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hk]
  · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, by omega⟩, by omega, ?_⟩
    simpa using hpr

theorem pnt_uniform {l : ℕ} (hl : 0 < l) (hP : PNTAP l) {η : ℝ} (hη : 0 < η) :
    ∃ X0 : ℕ, 2 ≤ X0 ∧ ∀ x ≥ X0, ∀ b < l, Nat.Coprime b l →
      (1 - η) * x / ((Nat.totient l : ℝ) * Real.log x) ≤ primeCountMod x l b := by
  have hev : ∀ᶠ x : ℕ in atTop, ∀ b ∈ (range l).filter (fun b => Nat.Coprime b l),
      1 - η < (primeCountMod x l b : ℝ) * Nat.totient l * Real.log x / x := by
    rw [eventually_all_finset]
    intro b hb
    exact (tendsto_order.mp (hP b (mem_filter.mp hb).2)).1 (1 - η) (by linarith)
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp hev
  refine ⟨max X1 2, le_max_right _ _, fun x hx b hb hcop => ?_⟩
  have h := hX1 x (le_trans (le_max_left _ _) hx) b (mem_filter.mpr ⟨mem_range.mpr hb, hcop⟩)
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast le_trans (le_max_right _ _) hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have htot : (0 : ℝ) < Nat.totient l := by exact_mod_cast Nat.totient_pos.mpr hl
  have hx0 : (0 : ℝ) < x := by linarith
  rw [lt_div_iff₀ hx0] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem sum_two_pow_lt (n : ℕ) : ∑ i ∈ range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

theorem fm_alg {s per ph lN N l2 η Acnt : ℝ} (hs : 1 ≤ s) (hper : 0 < per) (hph : 0 < ph) (hlN : 0 < lN) (hN : 0 ≤ N)
    (hl2 : 0 < l2) (hη1 : η ≤ 1) (hsmall : (2 + 2 * per) * l2 ≤ η * lN)
    (hA : s * ((lN / l2 - 2 - per) / per) ≤ Acnt) :
    (1 - η) * (1 - η) * s * (N / (per * ph * l2)) ≤ (1 - η) / (ph * lN) * (Acnt * N - N) := by
  have h1 : 0 ≤ 1 - η := by linarith
  have key : s * (1 - η) / (per * ph * l2) ≤ (s * ((lN / l2 - 2 - per) / per) - 1) / (ph * lN) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (s * ((lN / l2 - 2 - per) / per) - 1) * (per * ph * l2) = ph * (s * (lN - (2 + per) * l2) - per * l2) := by
      field_simp
      ring
    rw [e]
    have : s * (1 - η) * (ph * lN) ≤ ph * (s * (lN - (2 + per) * l2) - per * l2) := by
      have h2 : per * l2 ≤ s * (per * l2) := le_mul_of_one_le_left (by positivity) hs
      have h3 : s * ((2 + 2 * per) * l2) ≤ s * (η * lN) := mul_le_mul_of_nonneg_left hsmall (by linarith)
      nlinarith
    linarith
  calc (1 - η) * (1 - η) * s * (N / (per * ph * l2)) = (1 - η) * N * (s * (1 - η) / (per * ph * l2)) := by ring
    _ ≤ (1 - η) * N * ((s * ((lN / l2 - 2 - per) / per) - 1) / (ph * lN)) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg h1 hN)
    _ ≤ (1 - η) * N * ((Acnt - 1) / (ph * lN)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg h1 hN)
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (1 - η) / (ph * lN) * (Acnt * N - N) := by ring

theorem log_le_log_two_mul (N : ℕ) (hN : 1 ≤ N) : Real.log N < (Nat.log 2 N + 1) * Real.log 2 := by
  have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : (N : ℝ) < 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast h1
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc Real.log N < Real.log (2 ^ (Nat.log 2 N + 1)) := Real.log_lt_log h0 h2
    _ = (Nat.log 2 N + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring

theorem first_moment {per : ℕ} (hper : 0 < per) {ps : List ℕ} (hg : GoodPrimes per ps) (hd : DistinctPrimes ps)
    (hP : PNTAP ps.prod) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ k < ps.prod, (Uset per ps k).Nonempty →
      (1 - η) * (Uset per ps k).card * ((N : ℝ) / (per * Nat.totient ps.prod * Real.log 2)) ≤ S1 ps.prod N k := by
  set l := ps.prod with hldef
  have hl : 0 < l := prod_pos_of_primes ps hd.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htot : (0 : ℝ) < Nat.totient l := by exact_mod_cast Nat.totient_pos.mpr hl
  have hper' : (0 : ℝ) < per := by exact_mod_cast hper
  by_cases hη1 : 1 ≤ η
  · refine Eventually.of_forall fun N k _ _ => ?_
    have : (1 - η) * (Uset per ps k).card * ((N : ℝ) / (per * Nat.totient l * Real.log 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
        (by positivity)
    exact this.trans (Nat.cast_nonneg _)
  rw [not_le] at hη1
  set η' := η / 2 with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨X0, hX0, hPNT⟩ := pnt_uniform hl hP hη'0
  have hlogev : ∀ᶠ N : ℕ in atTop, (2 + 2 * (per : ℝ)) * Real.log 2 / η' ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlogev, eventually_ge_atTop (2 * X0)] with N hlogN hN k hk hU
  have hN2 : 2 ≤ N := by omega
  set L := Nat.log 2 N with hL
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN2)
  have h2L : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  set U := Uset per ps k
  set A := (Icc 1 (L - 1)).filter (fun a => a % per ∈ U) with hA
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogNpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  -- (1) restrict `S1` to the exponents in `A`
  have hS1 : ∑ a ∈ A, ((cls l N k).filter fun n => a ∈ repSet n).card ≤ S1 l N k := by
    rw [S1_eq]
    exact sum_le_sum_of_subset_of_nonneg (fun a ha => by
      have := mem_Icc.mp (mem_filter.mp ha).1; exact mem_Icc.mpr ⟨this.1, by omega⟩) fun _ _ _ => Nat.zero_le _
  -- (2) each exponent: PNT at `x = N - 2^a ≥ N/2 ≥ X0`
  have hterm : ∀ a ∈ A, (1 - η') * ((N : ℝ) - 2 ^ a) / (Nat.totient l * Real.log N) ≤
      (((cls l N k).filter fun n => a ∈ repSet n).card : ℝ) := by
    intro a ha
    obtain ⟨haI, haU⟩ := mem_filter.mp ha
    obtain ⟨ha1, haL⟩ := mem_Icc.mp haI
    have h2a : 2 * 2 ^ a ≤ N := by
      have : 2 ^ (a + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this; omega
    have hx : X0 ≤ N - 2 ^ a := by omega
    have hpc := hPNT (N - 2 ^ a) hx (resid l k a) (Nat.mod_lt _ hl) (resid_coprime hper hg hd haU)
    have hcount := primeCount_le_rep (l := l) (N := N) hl hk ha1 (by omega)
    have hcast : ((N - 2 ^ a : ℕ) : ℝ) = (N : ℝ) - 2 ^ a := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hpc
    have hxpos : (0 : ℝ) < (N : ℝ) - 2 ^ a := by
      have : ((2 * 2 ^ a : ℕ) : ℝ) ≤ N := by exact_mod_cast h2a
      push_cast at this
      have : (0 : ℝ) < 2 ^ a := by positivity
      linarith
    have hlogx : Real.log ((N : ℝ) - 2 ^ a) ≤ Real.log N := Real.log_le_log hxpos (by
      have : (0 : ℝ) < 2 ^ a := by positivity
      linarith)
    have hlogx0 : 0 < Real.log ((N : ℝ) - 2 ^ a) := by
      have : (2 : ℝ) ≤ (N : ℝ) - 2 ^ a := by
        have : ((X0 : ℕ) : ℝ) ≤ ((N - 2 ^ a : ℕ) : ℝ) := by exact_mod_cast hx
        rw [hcast] at this
        have : (2 : ℝ) ≤ X0 := by exact_mod_cast hX0
        linarith
      exact Real.log_pos (by linarith)
    have hmono : (1 - η') * ((N : ℝ) - 2 ^ a) / (Nat.totient l * Real.log N) ≤
        (1 - η') * ((N : ℝ) - 2 ^ a) / (Nat.totient l * Real.log ((N : ℝ) - 2 ^ a)) := by
      apply div_le_div_of_nonneg_left _ (by positivity) (mul_le_mul_of_nonneg_left hlogx htot.le)
      exact mul_nonneg (by linarith) hxpos.le
    refine hmono.trans (hpc.trans ?_)
    exact_mod_cast hcount
  -- (3) sum over `A`
  have hsum2 : (∑ a ∈ A, (2 : ℝ) ^ a) ≤ N := by
    have h1 : ∑ a ∈ A, 2 ^ a ≤ ∑ a ∈ range L, 2 ^ a :=
      sum_le_sum_of_subset_of_nonneg (fun a ha => by
        have := mem_Icc.mp (mem_filter.mp ha).1; exact mem_range.mpr (by omega)) fun _ _ _ => Nat.zero_le _
    have h2 := sum_two_pow_lt L
    have : ∑ a ∈ A, 2 ^ a ≤ N := by omega
    exact_mod_cast this
  have hchain : (1 - η') / (Nat.totient l * Real.log N) * (A.card * (N : ℝ) - N) ≤ (S1 l N k : ℝ) := by
    calc (1 - η') / (Nat.totient l * Real.log N) * (A.card * (N : ℝ) - N)
        ≤ (1 - η') / (Nat.totient l * Real.log N) * (A.card * (N : ℝ) - ∑ a ∈ A, (2 : ℝ) ^ a) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by positivity))
      _ = ∑ a ∈ A, (1 - η') * ((N : ℝ) - 2 ^ a) / (Nat.totient l * Real.log N) := by
          rw [← sum_div, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ a ∈ A, (((cls l N k).filter fun n => a ∈ repSet n).card : ℝ) := sum_le_sum hterm
      _ ≤ (S1 l N k : ℝ) := by exact_mod_cast hS1
  -- (4) `|A| ≥ |U| ((log N/log 2 - 2 - per)/per)`
  have hUper : ∀ e ∈ U, e < per := fun e he => mem_range.mp (mem_filter.mp he).1
  have hAcard : (U.card : ℝ) * ((Real.log N / Real.log 2 - 2 - per) / per) ≤ A.card := by
    have h1 := card_mod_mem_ge (L - 1) per hper U hUper
    have h2 : ((L - 1 : ℕ) : ℝ) / per - 1 ≤ (((L - 1) / per : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := L - 1) hper
      have h3 : ((L - 1 : ℕ) : ℝ) < (((L - 1) / per : ℕ) : ℝ) * per + per := by exact_mod_cast this
      rw [div_sub_one hper'.ne', div_le_iff₀ hper']
      linarith
    have h4 : (Real.log N / Real.log 2 - 2 - per) / per ≤ ((L - 1 : ℕ) : ℝ) / per - 1 := by
      have hlt := log_le_log_two_mul N (by omega)
      have : Real.log N / Real.log 2 < L + 1 := by rw [div_lt_iff₀ hlog2]; linarith
      rw [Nat.cast_sub hL1, div_sub_one hper'.ne']
      apply div_le_div_of_nonneg_right _ hper'.le
      push_cast; linarith
    have h5 : (U.card : ℝ) * (((L - 1) / per : ℕ) : ℝ) ≤ A.card := by exact_mod_cast h1
    calc (U.card : ℝ) * ((Real.log N / Real.log 2 - 2 - per) / per)
        ≤ (U.card : ℝ) * (((L - 1) / per : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (h4.trans h2) (Nat.cast_nonneg _)
      _ ≤ A.card := h5
  -- (5) the algebra
  have hs1 : (1 : ℝ) ≤ U.card := by exact_mod_cast hU.card_pos
  have hsmall : (2 + 2 * (per : ℝ)) * Real.log 2 ≤ η' * Real.log N := by
    rw [div_le_iff₀ hη'0] at hlogN; linarith
  have halg := fm_alg (s := U.card) (per := per) (ph := Nat.totient l) (lN := Real.log N) (N := N)
    (l2 := Real.log 2) (η := η') (Acnt := A.card) hs1 hper' htot hlogNpos hN0.le hlog2 (by linarith) hsmall hAcard
  have hfin : (1 - η) * U.card * ((N : ℝ) / (per * Nat.totient l * Real.log 2)) ≤
      (1 - η') * (1 - η') * U.card * ((N : ℝ) / (per * Nat.totient l * Real.log 2)) := by
    have hq : (1 - η) ≤ (1 - η') * (1 - η') := by rw [hη']; nlinarith
    have hpos : 0 ≤ (U.card : ℝ) * ((N : ℝ) / (per * Nat.totient l * Real.log 2)) := by positivity
    nlinarith
  exact hfin.trans (halg.trans hchain)

noncomputable def ordm (m : ℕ) : ℕ := orderOf (2 : ZMod m)

noncomputable def tw (c m : ℕ) : ℝ :=
  if Nat.gcd (ordm m) 12 ∣ c then fm m * (Nat.gcd (ordm m) 12 : ℝ) / (ordm m : ℝ) else 0

def R0Upper : Prop := ∀ S : Finset ℕ, (∀ m ∈ S, Odd m ∧ Squarefree m) →
    ∑ m ∈ S, fm m / (ordm m : ℝ) ≤ 199 / 100

def hsh (a1 a2 : ℕ) : ℕ := 2 ^ max a1 a2 - 2 ^ min a1 a2

def SL (l L : ℕ) : Finset ℕ := (range (2 ^ L)).filter fun m => Odd m ∧ Squarefree m ∧ Nat.Coprime m l

noncomputable def EL (l L : ℕ) : ℝ := ∑ m ∈ (SL l L).filter (fun m => ordm m ≤ L), fm m

theorem fm_nonneg (m : ℕ) : 0 ≤ fm m := by
  unfold fm
  refine prod_nonneg fun p hp => one_div_nonneg.mpr ?_
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  linarith

theorem singP_le_sum {ps : List ℕ} (hd : DistinctPrimes ps) {h L : ℕ} (hh : h ≠ 0) (hL : h < 2 ^ L) :
    singP ps h ≤ ∑ m ∈ SL ps.prod L, if m ∣ h then fm m else 0 := by
  set P' := h.primeFactors.filter (fun p => 2 < p ∧ p ∉ ps) with hP'
  have hprime : ∀ p ∈ P', p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have h1 : singP ps h = ∑ T ∈ P'.powerset, ∏ p ∈ T, 1 / ((p : ℝ) - 2) := by
    unfold singP
    rw [← prod_one_add]
    refine prod_congr rfl fun p hp => ?_
    have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
    have hne : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  -- each subset `T` gives the divisor `m_T = ∏_{p ∈ T} p`
  have hfm : ∀ T ∈ P'.powerset, ∏ p ∈ T, 1 / ((p : ℝ) - 2) = fm (∏ p ∈ T, p) := by
    intro T hT
    unfold fm
    rw [Nat.primeFactors_prod fun p hp => hprime p (mem_powerset.mp hT hp)]
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (P'.powerset : Set (Finset ℕ)) := by
    intro T hT T' hT' he
    have e1 := Nat.primeFactors_prod fun p hp => hprime p (mem_powerset.mp hT hp)
    have e2 := Nat.primeFactors_prod fun p hp => hprime p (mem_powerset.mp hT' hp)
    simp only at he
    rw [← e1, ← e2, he]
  have hsub : P'.powerset.image (fun T => ∏ p ∈ T, p) ⊆ (SL ps.prod L).filter (fun m => m ∣ h) := by
    intro m hm
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hm
    have hTP := mem_powerset.mp hT
    have hTpr : ∀ p ∈ T, p.Prime := fun p hp => hprime p (hTP hp)
    have hpf : (∏ p ∈ T, p).primeFactors = T := Nat.primeFactors_prod hTpr
    have hdvd : (∏ p ∈ T, p) ∣ h := prod_primes_dvd h (fun p hp => (hTpr p hp).prime)
      fun p hp => Nat.dvd_of_mem_primeFactors (mem_filter.mp (hTP hp)).1
    have hpos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (hTpr p hp).pos
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hdvd)
      hL), ?_, ?_, ?_⟩, hdvd⟩
    · -- odd: `2` is not a prime factor
      rw [Nat.odd_iff]
      by_contra h2
      have h2' : 2 ∣ ∏ p ∈ T, p := Nat.dvd_of_mod_eq_zero (by omega)
      have : 2 ∈ T := by rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2', hpos.ne'⟩
      exact absurd (mem_filter.mp (hTP this)).2.1 (lt_irrefl 2)
    · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) fun p hp => (hTpr p hp).prime.squarefree
      simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (hTpr p hp) (hTpr q hq)).mpr hpq
    · refine (coprime_list_prod fun q hq => ⟨hd.2 q hq, fun hqd => ?_⟩)
      have : q ∈ T := by rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hd.2 q hq, hqd, hpos.ne'⟩
      exact (mem_filter.mp (hTP this)).2.2 hq
  rw [h1, sum_congr rfl hfm, ← sum_image hinj, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => fm_nonneg m

theorem ordm_pos {m : ℕ} (hm : Odd m) : 0 < ordm m := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have : ordm m = orderOf (ZMod.unitOfCoprime 2 hc) := by
    unfold ordm
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    norm_num
  rw [this]
  exact orderOf_pos _

theorem ordm_dvd_iff (m d : ℕ) : ordm m ∣ d ↔ m ∣ 2 ^ d - 1 := by
  unfold ordm
  rw [orderOf_dvd_iff_pow_eq_one]
  have : (2 : ZMod m) ^ d = ((2 ^ d : ℕ) : ZMod m) := by push_cast; rfl
  rw [this, show (1 : ZMod m) = ((1 : ℕ) : ZMod m) by simp, ZMod.natCast_eq_natCast_iff]
  exact ⟨fun h => (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h.symm,
    fun h => ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr h).symm⟩

theorem hsh_eq (a1 a2 : ℕ) : hsh a1 a2 = 2 ^ min a1 a2 * (2 ^ (max a1 a2 - min a1 a2) - 1) := by
  unfold hsh
  rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' (min_le_max)]

theorem dvd_hsh_iff {m : ℕ} (hm : Odd m) (a1 a2 : ℕ) :
    m ∣ hsh a1 a2 ↔ ordm m ∣ max a1 a2 - min a1 a2 := by
  rw [hsh_eq, ordm_dvd_iff]
  exact Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_right _ (Nat.coprime_comm.mp (Nat.coprime_two_left.mpr hm)))

theorem hsh_pos {a1 a2 : ℕ} (h : a1 ≠ a2) : 0 < hsh a1 a2 := by
  unfold hsh
  have : 2 ^ min a1 a2 < 2 ^ max a1 a2 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem hsh_lt {a1 a2 L : ℕ} (h2 : max a1 a2 ≤ L) : hsh a1 a2 < 2 ^ L := by
  unfold hsh
  have : 2 ^ max a1 a2 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h2
  have : 1 ≤ 2 ^ min a1 a2 := Nat.one_le_two_pow
  have : 0 < 2 ^ L := Nat.two_pow_pos L
  omega

theorem card_le_of_modEq {T : Finset ℕ} {L M : ℕ} (hT : ∀ x ∈ T, x ≤ L)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x % M = y % M) : T.card ≤ L / M + 1 := by
  have := card_le_card_of_injOn (t := range (L / M + 1)) (fun x => x / M)
    (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hT x hx))))
    (fun x hx y hy hxy => by
      simp only at hxy
      rw [← Nat.div_add_mod x M, ← Nat.div_add_mod y M, hxy, hc x hx y hy])
  rwa [card_range] at this

theorem card_le_of_modEq_real {T : Finset ℕ} {L M : ℕ} (hT : ∀ x ∈ T, x ≤ L)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x % M = y % M) : (T.card : ℝ) ≤ (L : ℝ) / M + 1 := by
  have h1 := card_le_of_modEq hT hc
  have h2 : ((L / M : ℕ) : ℝ) ≤ (L : ℝ) / M := Nat.cast_div_le
  calc (T.card : ℝ) ≤ ((L / M + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((L / M : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ (L : ℝ) / M + 1 := by linarith

theorem modEq_of_dvd_dist {o a b : ℕ} (h : o ∣ max a b - min a b) : a ≡ b [MOD o] := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_left hab] at h
    exact (Nat.modEq_iff_dvd' hab).mpr h
  · rw [max_eq_left hab, min_eq_right hab] at h
    exact ((Nat.modEq_iff_dvd' hab).mpr h).symm

theorem modEq_lcm {a b m n : ℕ} (h1 : a ≡ b [MOD m]) (h2 : a ≡ b [MOD n]) : a ≡ b [MOD Nat.lcm m n] := by
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd] at h1 h2 ⊢
  exact Nat.lcm_dvd h1 h2

def A2 (per L r2 o a1 : ℕ) : Finset ℕ :=
  ((Icc 1 L).erase a1).filter fun a2 => a2 % per = r2 ∧ o ∣ max a1 a2 - min a1 a2

theorem card_A2 {per L r1 r2 o a1 : ℕ} (hper : 0 < per) (hr1 : r1 < per) (ho : 0 < o) (ha1 : a1 ∈ Icc 1 L)
    (har1 : a1 % per = r1) :
    ((A2 per L r2 o a1).card : ℝ) ≤
      if Nat.gcd o per ∣ (r2 + per - r1) % per ∧ o ≤ L then
        (L : ℝ) * Nat.gcd o per / (per * o) + 1 else 0 := by
  by_cases hne : (A2 per L r2 o a1).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨hxe, hxr, hxo⟩ := mem_filter.mp hx
    obtain ⟨hxa, hxL⟩ := mem_erase.mp hxe
    have hxL' := mem_Icc.mp hxL
    have ha1' := mem_Icc.mp ha1
    set g := Nat.gcd o per with hg
    -- `g | c`
    have hgc : g ∣ (r2 + per - r1) % per := by
      have e1 : a1 ≡ x [MOD g] := (modEq_of_dvd_dist hxo).of_dvd (Nat.gcd_dvd_left o per)
      have e2 : a1 ≡ r1 [MOD g] := by
        have : a1 ≡ r1 [MOD per] := by unfold Nat.ModEq; rw [har1, Nat.mod_eq_of_lt hr1]
        exact this.of_dvd (Nat.gcd_dvd_right o per)
      have e3 : x ≡ r2 [MOD g] := by
        have hr2 : r2 < per := by rw [← hxr]; exact Nat.mod_lt _ hper
        have : x ≡ r2 [MOD per] := by unfold Nat.ModEq; rw [hxr, Nat.mod_eq_of_lt hr2]
        exact this.of_dvd (Nat.gcd_dvd_right o per)
      have e4 : (r2 + per - r1) % per ≡ r2 + per - r1 [MOD g] := (Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_right o per)
      have e5 : r2 + per - r1 + r1 ≡ 0 + r1 [MOD g] := by
        rw [Nat.sub_add_cancel (by omega), zero_add]
        have e6 : r2 + per ≡ r2 [MOD g] := by
          have := Nat.ModEq.add_left r2 ((Nat.modEq_zero_iff_dvd).mpr (Nat.gcd_dvd_right o per))
          rwa [add_zero] at this
        exact e6.trans (e3.symm.trans (e1.symm.trans e2))
      exact (Nat.modEq_zero_iff_dvd).mp (e4.trans (Nat.ModEq.add_right_cancel' r1 e5))
    -- `o ≤ L`
    have hoL : o ≤ L := by
      have hd0 : 0 < max a1 x - min a1 x := by omega
      have := Nat.le_of_dvd hd0 hxo
      omega
    rw [ite_eq_left ⟨hgc, hoL⟩]
    -- pairwise congruent modulo `lcm(per, o)`
    have hM : 0 < Nat.lcm per o := Nat.lcm_pos hper ho
    have hcard := card_le_of_modEq_real (T := A2 per L r2 o a1) (L := L) (M := Nat.lcm per o)
      (fun y hy => (mem_Icc.mp (mem_erase.mp (mem_filter.mp hy).1).2).2)
      (fun y hy z hz => by
        have hyr := (mem_filter.mp hy).2
        have hzr := (mem_filter.mp hz).2
        have h1 : y ≡ z [MOD per] := by unfold Nat.ModEq; rw [hyr.1, hzr.1]
        have h2 : y ≡ z [MOD o] := (modEq_of_dvd_dist hyr.2).symm.trans (modEq_of_dvd_dist hzr.2)
        exact modEq_lcm h1 h2)
    have hlcm : (Nat.lcm per o : ℝ) = per * o / g := by
      have := Nat.gcd_mul_lcm per o
      have hg0 : (0 : ℝ) < g := by exact_mod_cast Nat.gcd_pos_of_pos_left per ho
      rw [eq_div_iff hg0.ne', hg, Nat.gcd_comm]
      exact_mod_cast (by rw [mul_comm]; exact this)
    rw [hlcm] at hcard
    have hg0 : (0 : ℝ) < g := by exact_mod_cast Nat.gcd_pos_of_pos_left per ho
    have hpo : (0 : ℝ) < per * o := by positivity
    calc ((A2 per L r2 o a1).card : ℝ) ≤ (L : ℝ) / (per * o / g) + 1 := hcard
      _ = (L : ℝ) * g / (per * o) + 1 := by field_simp
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty, Nat.cast_zero]
    split_ifs
    · positivity
    · exact le_refl _

theorem pairs_le {per L r1 r2 o : ℕ} (hper : 0 < per) (hr1 : r1 < per) (ho : 0 < o) :
    ∑ a1 ∈ (Icc 1 L).filter (· % per = r1), ((A2 per L r2 o a1).card : ℝ) ≤
      ((L : ℝ) / per + 1) * (if Nat.gcd o per ∣ (r2 + per - r1) % per ∧ o ≤ L then
        (L : ℝ) * Nat.gcd o per / (per * o) + 1 else 0) := by
  have hB : 0 ≤ (if Nat.gcd o per ∣ (r2 + per - r1) % per ∧ o ≤ L then
      (L : ℝ) * Nat.gcd o per / (per * o) + 1 else 0) := by split_ifs <;> positivity
  have hT1 : (((Icc 1 L).filter (· % per = r1)).card : ℝ) ≤ (L : ℝ) / per + 1 :=
    card_le_of_modEq_real (M := per) (fun x hx => (mem_Icc.mp (mem_filter.mp hx).1).2)
      (fun x hx y hy => by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])
  calc ∑ a1 ∈ (Icc 1 L).filter (· % per = r1), ((A2 per L r2 o a1).card : ℝ)
      ≤ ∑ a1 ∈ (Icc 1 L).filter (· % per = r1), (if Nat.gcd o per ∣ (r2 + per - r1) % per ∧ o ≤ L then
        (L : ℝ) * Nat.gcd o per / (per * o) + 1 else 0) :=
        sum_le_sum fun a1 ha1 => card_A2 hper hr1 ho (mem_filter.mp ha1).1 (mem_filter.mp ha1).2
    _ = (((Icc 1 L).filter (· % per = r1)).card : ℝ) * (if Nat.gcd o per ∣ (r2 + per - r1) % per ∧ o ≤ L then
        (L : ℝ) * Nat.gcd o per / (per * o) + 1 else 0) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((L : ℝ) / per + 1) * _ := mul_le_mul_of_nonneg_right hT1 hB

theorem sing_series_pair {ps : List ℕ} (hd : DistinctPrimes ps) {L r1 r2 : ℕ} (hr1 : r1 < 12) (t : ℝ)
    (hT : ∑ m ∈ (SL ps.prod L).filter (fun m => ordm m ≤ L), tw ((r2 + 12 - r1) % 12) m ≤ t) :
    ∑ a1 ∈ (Icc 1 L).filter (· % 12 = r1), ∑ a2 ∈ ((Icc 1 L).erase a1).filter (· % 12 = r2),
        singP ps (hsh a1 a2) ≤
      ((L : ℝ) / 12 + 1) * ((L : ℝ) / 12) * t + ((L : ℝ) / 12 + 1) * EL ps.prod L := by
  set c := (r2 + 12 - r1) % 12 with hc
  -- expand `S'` and exchange the sums
  have h1 : ∀ a1 ∈ (Icc 1 L).filter (· % 12 = r1), ∀ a2 ∈ ((Icc 1 L).erase a1).filter (· % 12 = r2),
      singP ps (hsh a1 a2) ≤ ∑ m ∈ SL ps.prod L, if m ∣ hsh a1 a2 then fm m else 0 := by
    intro a1 ha1 a2 ha2
    have ha1' := mem_Icc.mp (mem_filter.mp ha1).1
    obtain ⟨hne, ha2L⟩ := mem_erase.mp (mem_filter.mp ha2).1
    have ha2' := mem_Icc.mp ha2L
    exact singP_le_sum hd (hsh_pos (Ne.symm hne)).ne' (hsh_lt (by omega))
  refine (sum_le_sum fun a1 ha1 => sum_le_sum fun a2 ha2 => h1 a1 ha1 a2 ha2).trans ?_
  rw [sum_congr rfl fun a1 _ => sum_comm, sum_comm]
  -- one modulus at a time
  have h2 : ∀ m ∈ SL ps.prod L,
      ∑ a1 ∈ (Icc 1 L).filter (· % 12 = r1), ∑ a2 ∈ ((Icc 1 L).erase a1).filter (· % 12 = r2),
        (if m ∣ hsh a1 a2 then fm m else 0) ≤
      ((L : ℝ) / 12 + 1) * ((L : ℝ) / 12) * (if ordm m ≤ L then tw c m else 0) +
        ((L : ℝ) / 12 + 1) * (if ordm m ≤ L then fm m else 0) := by
    intro m hm
    have hmo : Odd m := (mem_filter.mp hm).2.1
    have ho := ordm_pos hmo
    have e1 : ∀ a1 ∈ (Icc 1 L).filter (· % 12 = r1),
        ∑ a2 ∈ ((Icc 1 L).erase a1).filter (· % 12 = r2), (if m ∣ hsh a1 a2 then fm m else 0) =
          ((A2 12 L r2 (ordm m) a1).card : ℝ) * fm m := by
      intro a1 _
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
      congr 3
      exact filter_congr fun a2 _ => by rw [dvd_hsh_iff hmo]
    rw [sum_congr rfl e1, ← sum_mul]
    have hp := pairs_le (per := 12) (L := L) (r1 := r1) (r2 := r2) (by norm_num) hr1 ho
    have hfm := fm_nonneg m
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    refine (mul_le_mul_of_nonneg_right hp hfm).trans ?_
    have hc' : (r2 + 12 - r1) % 12 = c := rfl
    rw [hc']
    unfold tw
    have ho' : (0 : ℝ) < ordm m := by exact_mod_cast ho
    by_cases hgc : Nat.gcd (ordm m) 12 ∣ c <;> by_cases hoL : ordm m ≤ L
    · rw [ite_eq_left ⟨hgc, hoL⟩, ite_eq_left hoL, ite_eq_left hgc, ite_eq_left hoL]
      apply le_of_eq
      field_simp
      ring
    · rw [ite_eq_right (fun h => hoL h.2), ite_eq_right hoL, ite_eq_right hoL]; simp
    · rw [ite_eq_right (fun h => hgc h.1), ite_eq_left hoL, ite_eq_right hgc, ite_eq_left hoL]
      simp only [mul_zero, zero_mul, zero_add]
      positivity
    · rw [ite_eq_right (fun h => hgc h.1), ite_eq_right hoL, ite_eq_right hoL]; simp
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, ← sum_filter]
  have hS : ∀ m ∈ (SL ps.prod L).filter (fun m => ordm m ≤ L), Odd m ∧ Squarefree m ∧ Nat.Coprime m ps.prod :=
    fun m hm => (mem_filter.mp (mem_filter.mp hm).1).2
  have hcoef : (0 : ℝ) ≤ ((L : ℝ) / 12 + 1) * ((L : ℝ) / 12) := by positivity
  unfold EL
  have := mul_le_mul_of_nonneg_left hT hcoef
  linarith

/-- The cumulative weight of moduli of order at most L is logarithmic. -/
theorem exponent_error_le_log (l L : ℕ) (hL : 100 ≤ L) :
    EL l L ≤ (24 / 5 : ℝ) * Real.log L := by
  let S := (SL l L).filter (fun m => ordm m ≤ L)
  have valid (m : ℕ) (hm : m ∈ S) : Odd m ∧ Squarefree m ∧ orderOf (2 : ZMod m) ≤ L := by
    obtain ⟨hmSL, horder⟩ := mem_filter.mp hm
    obtain ⟨_, hodd, hsq, _⟩ := mem_filter.mp hmSL
    exact ⟨hodd, hsq, horder⟩
  exact RomanovOrder.finite_weight_le_log S L hL valid

theorem exponent_error_small (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, EL l L ≤ δ * L := by
  have hlim : Tendsto (fun L : ℕ => Real.log L / L) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 100,
    (tendsto_order.mp hlim).2 (5 * δ / 24) (by positivity)] with L hL hlog
  have hpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  apply (exponent_error_le_log l L hL).trans
  linarith only [(div_lt_iff₀ hpos).mp hlog]

def ellPrimes : List ℕ := [3, 5, 7]
def ell : ℕ := ellPrimes.prod

theorem distinctPrimes_ell : DistinctPrimes ellPrimes := by
  refine ⟨by decide, fun p hp => ?_⟩
  simp only [ellPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

theorem goodPrimes_ell : GoodPrimes 12 ellPrimes := by
  intro p hp
  simp only [ellPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

def XU (l N k : ℕ) : ℕ := ∑ a1 ∈ Icc 1 (Nat.log 2 N), ∑ a2 ∈ (Icc 1 (Nat.log 2 N)).erase a1, X l N k a1 a2

noncomputable def WU (L k : ℕ) : ℝ :=
  ∑ a1 ∈ Icc 1 L, ∑ a2 ∈ (Icc 1 L).erase a1,
    if a1 % 12 ∈ Uset 12 ellPrimes k ∧ a2 % 12 ∈ Uset 12 ellPrimes k then singP ellPrimes (hsh a1 a2) else 0

theorem regroup (S U : Finset ℕ) (m : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a1 ∈ S, ∑ a2 ∈ S.erase a1, (if a1 % m ∈ U ∧ a2 % m ∈ U then f a1 a2 else 0) =
      ∑ r1 ∈ U, ∑ r2 ∈ U, ∑ a1 ∈ S.filter (· % m = r1), ∑ a2 ∈ (S.erase a1).filter (· % m = r2), f a1 a2 := by
  have h1 : ∀ a1 a2, (if a1 % m ∈ U ∧ a2 % m ∈ U then f a1 a2 else 0) =
      ∑ r1 ∈ U, ∑ r2 ∈ U, if a1 % m = r1 ∧ a2 % m = r2 then f a1 a2 else 0 := by
    intro a1 a2
    have e : ∀ r1, ∑ r2 ∈ U, (if a1 % m = r1 ∧ a2 % m = r2 then f a1 a2 else 0) =
        if a1 % m = r1 then (if a2 % m ∈ U then f a1 a2 else 0) else 0 := by
      intro r1
      by_cases h : a1 % m = r1
      · simp only [h, true_and, ite_true, sum_ite_eq]
      · simp only [h, false_and, ite_false, sum_const_zero]
    rw [sum_congr rfl fun r1 _ => e r1, sum_ite_eq]
    by_cases ha : a1 % m ∈ U <;> by_cases hb : a2 % m ∈ U <;> simp [ha, hb]
  simp only [h1]
  rw [sum_congr rfl fun a1 _ => sum_comm, sum_comm]
  refine sum_congr rfl fun r1 _ => ?_
  rw [sum_congr rfl fun a1 _ => sum_comm, sum_comm]
  refine sum_congr rfl fun r2 _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun a1 _ => ?_
  rw [sum_filter]
  split_ifs with h
  · exact sum_congr rfl fun a2 _ => by simp [h]
  · exact sum_eq_zero fun a2 _ => by simp [h]

namespace M4B
theorem ell_eq : ellPrimes.prod = ell := rfl

theorem ell_pos : 0 < ell := prod_pos_of_primes ellPrimes distinctPrimes_ell.2

theorem shift_lt {N a1 a2 : ℕ} (h12 : a1 < a2) (hL : a2 ≤ Nat.log 2 N) :
    0 < 2 ^ a2 - 2 ^ a1 ∧ 2 ^ a2 - 2 ^ a1 < N := by
  have hpow : 2 ^ a1 < 2 ^ a2 := Nat.pow_lt_pow_right (by norm_num) h12
  have hN : N ≠ 0 := by
    rintro rfl
    rw [Nat.log_zero_right] at hL
    omega
  have h1 : 2 ^ a2 ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by norm_num) hL
  have h2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN
  have h3 : 0 < 2 ^ a1 := Nat.two_pow_pos a1
  omega

theorem hsh_of_lt {a1 a2 : ℕ} (h : a1 < a2) : hsh a1 a2 = 2 ^ a2 - 2 ^ a1 := by
  unfold hsh
  rw [max_eq_right h.le, min_eq_left h.le]

theorem hsh_of_gt {a1 a2 : ℕ} (h : a2 < a1) : hsh a1 a2 = 2 ^ a1 - 2 ^ a2 := by
  unfold hsh
  rw [max_eq_left h.le, min_eq_right h.le]

theorem hsh_comm (a1 a2 : ℕ) : hsh a1 a2 = hsh a2 a1 := by
  unfold hsh
  rw [max_comm, min_comm]

noncomputable def wq (k a1 a2 : ℕ) : ℝ :=
  if a1 % 12 ∈ Uset 12 ellPrimes k ∧ a2 % 12 ∈ Uset 12 ellPrimes k then singP ellPrimes (hsh a1 a2) else 0

theorem wq_comm (k a1 a2 : ℕ) : wq k a1 a2 = wq k a2 a1 := by
  unfold wq
  rw [hsh_comm a1 a2]
  exact if_congr and_comm rfl rfl

theorem WU_eq (L k : ℕ) : WU L k = ∑ a1 ∈ Icc 1 L, ∑ a2 ∈ (Icc 1 L).erase a1, wq k a1 a2 := rfl

theorem XU_eq (N k : ℕ) :
    (XU ell N k : ℝ) = ∑ a1 ∈ Icc 1 (Nat.log 2 N), ∑ a2 ∈ (Icc 1 (Nat.log 2 N)).erase a1, (X ell N k a1 a2 : ℝ) := by
  unfold XU
  simp only [Nat.cast_sum]

theorem X_esp {N k : ℕ} (hk : k < ell) {F : ℝ}
    (hESP : ∀ h : ℤ, 0 < h → h < N → ∀ k : ℕ, Nat.Coprime k ell →
      (pairCountMod N h k ell : ℝ) ≤ F * sing (ell * h.natAbs))
    {a1 a2 : ℕ} (h12 : a1 < a2) (hL : a2 ≤ Nat.log 2 N) (hU : a2 % 12 ∈ Uset 12 ellPrimes k) :
    (X ell N k a1 a2 : ℝ) ≤ F * Pl ellPrimes * singP ellPrimes (2 ^ a2 - 2 ^ a1) := by
  obtain ⟨h0, hlt⟩ := shift_lt h12 hL
  have hcop : Nat.Coprime (resid ell k a2) ell := resid_coprime (by norm_num) goodPrimes_ell distinctPrimes_ell hU
  have h1 : (X ell N k a1 a2 : ℝ) ≤ (pairCountMod N ((2 ^ a2 - 2 ^ a1 : ℕ) : ℤ) (resid ell k a2) ell : ℝ) := by
    exact_mod_cast X_le_pairCountMod ell_pos hk h12
  have h2 := hESP ((2 ^ a2 - 2 ^ a1 : ℕ) : ℤ) (by exact_mod_cast h0) (by exact_mod_cast hlt) (resid ell k a2) hcop
  have h3 : sing (ell * (2 ^ a2 - 2 ^ a1)) = Pl ellPrimes * singP ellPrimes (2 ^ a2 - 2 ^ a1) :=
    sing_mul goodPrimes_ell distinctPrimes_ell h0.ne'
  rw [Int.natAbs_natCast, h3, ← mul_assoc] at h2
  exact h1.trans h2

theorem xu_le {N k : ℕ} (hk : k < ell) {F : ℝ}
    (hESP : ∀ h : ℤ, 0 < h → h < N → ∀ k : ℕ, Nat.Coprime k ell →
      (pairCountMod N h k ell : ℝ) ≤ F * sing (ell * h.natAbs)) :
    (XU ell N k : ℝ) ≤ 3 * (Nat.log 2 N : ℝ) ^ 2 + F * Pl ellPrimes * WU (Nat.log 2 N) k := by
  have hterm : ∀ a1 ∈ Icc 1 (Nat.log 2 N), ∀ a2 ∈ (Icc 1 (Nat.log 2 N)).erase a1,
      (X ell N k a1 a2 : ℝ) ≤
        (if a1 % 12 ∈ Uset 12 ellPrimes k ∧ a2 % 12 ∈ Uset 12 ellPrimes k then (0 : ℝ) else 3) +
          F * Pl ellPrimes * wq k a1 a2 := by
    intro a1 ha1 a2 ha2
    obtain ⟨hne, ha2⟩ := mem_erase.mp ha2
    unfold wq
    split_ifs with hP
    · rw [zero_add]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [X_comm, hsh_of_gt h]
        exact X_esp hk hESP h (mem_Icc.mp ha1).2 hP.1
      · rw [hsh_of_lt h]
        exact X_esp hk hESP h (mem_Icc.mp ha2).2 hP.2
    · rw [mul_zero, add_zero]
      have h9 := X_le_length_of_not_mem (N := N) (by norm_num : 0 < 12) goodPrimes_ell distinctPrimes_ell
        (not_and_or.mp hP)
      rw [ell_eq, show ellPrimes.length = 3 from rfl] at h9
      exact_mod_cast h9
  have hcount : ∑ a1 ∈ Icc 1 (Nat.log 2 N), ∑ a2 ∈ (Icc 1 (Nat.log 2 N)).erase a1,
      (if a1 % 12 ∈ Uset 12 ellPrimes k ∧ a2 % 12 ∈ Uset 12 ellPrimes k then (0 : ℝ) else 3) ≤
        3 * (Nat.log 2 N : ℝ) ^ 2 := by
    calc _ ≤ ∑ _a1 ∈ Icc 1 (Nat.log 2 N), ∑ _a2 ∈ Icc 1 (Nat.log 2 N), (3 : ℝ) := by
          refine sum_le_sum fun a1 _ => ?_
          refine (sum_le_sum fun a2 _ => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by norm_num)
          split_ifs <;> norm_num
      _ = 3 * (Nat.log 2 N : ℝ) ^ 2 := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
  rw [XU_eq, WU_eq, Finset.mul_sum]
  calc ∑ a1 ∈ Icc 1 (Nat.log 2 N), ∑ a2 ∈ (Icc 1 (Nat.log 2 N)).erase a1, (X ell N k a1 a2 : ℝ)
      ≤ ∑ a1 ∈ Icc 1 (Nat.log 2 N), ∑ a2 ∈ (Icc 1 (Nat.log 2 N)).erase a1,
          ((if a1 % 12 ∈ Uset 12 ellPrimes k ∧ a2 % 12 ∈ Uset 12 ellPrimes k then (0 : ℝ) else 3) +
            F * Pl ellPrimes * wq k a1 a2) :=
        sum_le_sum fun a1 ha1 => sum_le_sum fun a2 ha2 => hterm a1 ha1 a2 ha2
    _ = ∑ a1 ∈ Icc 1 (Nat.log 2 N), ∑ a2 ∈ (Icc 1 (Nat.log 2 N)).erase a1,
          (if a1 % 12 ∈ Uset 12 ellPrimes k ∧ a2 % 12 ∈ Uset 12 ellPrimes k then (0 : ℝ) else 3) +
        ∑ a1 ∈ Icc 1 (Nat.log 2 N), F * Pl ellPrimes * ∑ a2 ∈ (Icc 1 (Nat.log 2 N)).erase a1, wq k a1 a2 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum, ← sum_add_distrib]
    _ ≤ _ := add_le_add hcount le_rfl

end M4B
end Romanoff
end

section
open Finset Filter
open scoped Topology

namespace Romanoff

def testModuli : Finset ℕ := [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97].toFinset
def divisors105 : Finset ℕ := [1, 3, 5, 7, 15, 21, 35, 105].toFinset
def groups12 : Finset ℕ := [1, 2, 3, 4, 6, 12].toFinset

def smallOrder (m : ℕ) : ℕ :=
  ((List.range' 1 100).find? (fun a => decide (m ∣ 2 ^ a - 1))).getD 0

def fmRat (m : ℕ) : ℚ := ∏ p ∈ m.primeFactors, 1 / ((p : ℚ) - 2)

def gain (g : ℕ) : ℚ :=
  ∑ d ∈ divisors105, fmRat d * Nat.gcd g (smallOrder d) / smallOrder d

def pairWeight (k g : ℕ) : ℕ := ∑ r ∈ Uset 12 ellPrimes k, ∑ s ∈ Uset 12 ellPrimes k,
    if g ∣ (s + 12 - r) % 12 then g else 0

def rowIndex (i : ℕ) : ℕ :=
  ([0, 1, 1, 2, 1, 3, 2, 4, 1, 5, 3, 6, 2, 4, 4, 7, 1, 3, 5, 3, 3, 2, 6, 1, 2, 1, 4, 2, 4, 6, 7, 3, 1, 2, 3, 3, 5, 6, 3, 5, 3, 4, 2, 6, 6, 0, 1, 3, 2, 3, 1, 5, 4, 1, 2, 3, 4, 5, 6, 4, 7, 3, 3, 2, 1, 1, 2, 6, 3, 2, 3, 6, 5, 4, 6, 0, 3, 3, 5, 1, 3, 5, 4, 3, 2, 1, 6, 2, 6, 4, 0, 3, 1, 5, 3, 1, 2, 4, 3, 5, 1, 4, 5, 4, 4] : List ℕ).getD i 0

def rowSize (i : ℕ) : ℕ :=
  ([12, 4, 9, 6, 3, 6, 2, 8] : List ℕ).getD i 0

def slopeNum (i : ℕ) : ℕ :=
  ([8100, 1715, 4557, 2893, 1266, 2700, 750, 4800] : List ℕ).getD i 0

def capNum (i : ℕ) : ℕ :=
  ([158100, 19030, 89629, 41557, 11191, 40697, 5214, 71692] : List ℕ).getD i 0

def pintzIndex (i : ℕ) : ℕ :=
  ([27, 10, 21, 15, 8, 14, 6, 19] : List ℕ).getD i 0

def firstNum (i : ℕ) : ℕ :=
  ([300508, 100169, 225381, 150254, 75127, 150254, 50084, 200339] : List ℕ).getD i 0

def collisionNum (i : ℕ) : ℕ :=
  ([8106751, 975873, 4595869, 2130955, 573925, 2086859, 267452, 3676141] : List ℕ).getD i 0

def rowWeight (i g : ℕ) : ℕ :=
  (([[0, 144, 144, 144, 144, 0, 144, 0, 0, 0, 0, 0, 144], [0, 16, 32, 24, 32, 0, 48, 0, 0, 0, 0, 0, 48], [0, 81, 90, 81, 108, 0, 90, 0, 0, 0, 0, 0, 108], [0, 36, 72, 36, 72, 0, 72, 0, 0, 0, 0, 0, 72], [0, 9, 18, 9, 36, 0, 18, 0, 0, 0, 0, 0, 36], [0, 36, 40, 54, 48, 0, 60, 0, 0, 0, 0, 0, 72], [0, 4, 8, 6, 16, 0, 12, 0, 0, 0, 0, 0, 24], [0, 64, 64, 96, 64, 0, 96, 0, 0, 0, 0, 0, 96]] : List (List ℕ)).getD i []).getD g 0

def slope (i : ℕ) : ℚ := slopeNum i / 100
def classCap (i : ℕ) : ℚ := capNum i / 1000
def firstCoeff (i : ℕ) : ℚ := firstNum i / 10000000
def collisionCoeff (i : ℕ) : ℚ := collisionNum i / 10000000
def supportCoeff (i : ℕ) : ℚ :=
  let j : ℚ := pintzIndex i
  (2 * j * firstCoeff i - collisionCoeff i) / (j * (j + 1))

theorem divisors105_spec : ∀ d ∈ divisors105,
    d ∣ 105 ∧ Odd d ∧ Squarefree d ∧ smallOrder d ∣ 12 := by decide +kernel

theorem testModuli_spec : ∀ m ∈ testModuli, Odd m ∧ Squarefree m ∧ m.Coprime 105 := by
  decide +kernel

theorem groups12_spec (g : ℕ) (hg : g ∣ 12) : g ∈ groups12 := by
  have he : (12 : ℕ).divisors = groups12 := by decide
  exact he ▸ Nat.mem_divisors.mpr ⟨hg, by decide⟩

set_option maxHeartbeats 1600000 in
theorem small_order_check : ∀ m ∈ testModuli ∪ divisors105,
    0 < smallOrder m ∧ m ∣ 2 ^ smallOrder m - 1 ∧
    ∀ a ∈ Ico 1 (smallOrder m), ¬m ∣ 2 ^ a - 1 := by decide +kernel

theorem smallOrder_eq {m : ℕ} (hm : m ∈ testModuli ∪ divisors105) :
    ordm m = smallOrder m := by
  obtain ⟨hpos, hpow, hmin⟩ := small_order_check m hm
  have hodd : Odd m := (mem_union.mp hm).elim (fun h => (testModuli_spec m h).1)
    (fun h => (divisors105_spec m h).2.1)
  have hle := Nat.le_of_dvd hpos ((ordm_dvd_iff m _).mpr hpow)
  refine le_antisymm hle (le_of_not_gt fun h => ?_)
  exact hmin _ (mem_Ico.mpr ⟨ordm_pos hodd, h⟩) ((ordm_dvd_iff m _).mp dvd_rfl)

theorem fmRat_cast (m : ℕ) : (fmRat m : ℝ) = fm m := by
  simp [fmRat, fm]

theorem rowIndex_lt : ∀ k : Fin 105, rowIndex k < 8 := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem row_geometry : ∀ k : Fin 105,
    (Uset 12 ellPrimes k).card = rowSize (rowIndex k) ∧
    ∀ g ∈ groups12, pairWeight k g = rowWeight (rowIndex k) g := by decide +kernel

def deduction (i m : ℕ) : ℚ :=
  let g := Nat.gcd (smallOrder m) 12
  (slope i * gain g - rowWeight i g) * (fmRat m / smallOrder m)

set_option maxHeartbeats 3200000 in
theorem row_arithmetic : ∀ i : Fin 8,
    (∀ g ∈ groups12, (rowWeight i g : ℚ) ≤ slope i * gain g) ∧
    slope i * (199 / 100) - ∑ m ∈ testModuli, deduction i m ≤ classCap i ∧
    0 < pintzIndex i ∧ 0 < rowSize i ∧
    firstCoeff i ≤ (9999 / 10000 : ℚ) * rowSize i / (12 * 48 * (6932 / 10000)) ∧
    (1 / 100000 : ℚ) + (532 / 100) * (16 / 5) / (48 * (6931 / 10000) ^ 2) *
      (10001 / 10000) * (classCap i / 144 + 12 / 100000000) ≤ collisionCoeff i := by
  decide +kernel

theorem support_total_exact :
    ∑ k ∈ range 105, supportCoeff (rowIndex k) = (10306694143 / 102600000000 : ℚ) := by
  decide +kernel

theorem support_total :
    (1004 / 10000 : ℚ) ≤ ∑ k ∈ range 105, supportCoeff (rowIndex k) := by
  rw [support_total_exact]
  norm_num

end Romanoff
end

section
open Finset Filter
open scoped Topology

namespace Romanoff

noncomputable def orderMass (m : ℕ) : ℝ := fm m / ordm m

theorem orderMass_nonneg (m : ℕ) : 0 ≤ orderMass m :=
  div_nonneg (fm_nonneg _) (Nat.cast_nonneg _)

theorem ordm_mul_of_coprime {m d : ℕ} (hc : m.Coprime d) :
    ordm (m * d) = Nat.lcm (ordm m) (ordm d) := by
  apply Nat.dvd_antisymm
  · rw [ordm_dvd_iff]
    exact hc.mul_dvd_of_dvd_of_dvd
      ((ordm_dvd_iff _ _).mp (Nat.dvd_lcm_left _ _))
      ((ordm_dvd_iff _ _).mp (Nat.dvd_lcm_right _ _))
  · have h := (ordm_dvd_iff (m*d) (ordm (m*d))).mp dvd_rfl
    exact Nat.lcm_dvd ((ordm_dvd_iff _ _).mpr ((dvd_mul_right m d).trans h))
      ((ordm_dvd_iff _ _).mpr ((dvd_mul_left d m).trans h))

theorem gain_decomposition {m : ℕ} (hm : Odd m) (hc : m.Coprime 105) :
    orderMass m * (gain (Nat.gcd (ordm m) 12) : ℝ) =
    ∑ d ∈ divisors105, orderMass (m * d) := by
  simp only [gain, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, fmRat_cast, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdv, hodd, _, hper⟩ := divisors105_spec d hd
  have hcop := Nat.Coprime.of_dvd_right hdv hc
  have ho := smallOrder_eq (mem_union_right testModuli hd)
  rw [← ho] at hper ⊢
  rw [Nat.gcd_assoc, Nat.gcd_eq_right hper]
  have hfm : fm (m*d) = fm m * fm d := by
    unfold fm
    rw [Nat.primeFactors_mul hm.pos.ne' hodd.pos.ne', Finset.prod_union hcop.disjoint_primeFactors]
  have hlcm := Nat.lcm_pos (ordm_pos hm) (ordm_pos hodd)
  have hcross : (Nat.gcd (ordm m) (ordm d) : ℝ) * Nat.lcm (ordm m) (ordm d) =
      (ordm m : ℝ) * ordm d := by exact_mod_cast Nat.gcd_mul_lcm (ordm m) (ordm d)
  have hid : (Nat.gcd (ordm m) (ordm d) : ℝ) / ((ordm m : ℝ) * ordm d) =
      1 / (Nat.lcm (ordm m) (ordm d) : ℝ) := by
    apply (div_eq_div_iff _ _).mpr
    · simpa only [one_mul] using hcross
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr (ordm_pos hm).ne')
        (Nat.cast_ne_zero.mpr (ordm_pos hodd).ne')
    · exact Nat.cast_ne_zero.mpr hlcm.ne'
  unfold orderMass
  rw [hfm, ordm_mul_of_coprime hcop]
  calc _ = (fm m * fm d) * (Nat.gcd (ordm m) (ordm d) / ((ordm m : ℝ) * ordm d)) := by ring
       _ = _ := by rw [hid]; ring

theorem gain_budget (hR : R0Upper) (S : Finset ℕ)
    (hS : ∀ m ∈ S, Odd m ∧ Squarefree m ∧ m.Coprime 105) :
    ∑ m ∈ S, orderMass m * (gain (Nat.gcd (ordm m) 12) : ℝ) ≤ 199 / 100 := by
  let T := S ×ˢ divisors105
  let f := fun b : ℕ × ℕ => b.1 * b.2
  have hf : Set.InjOn f ↑T := by
    rintro ⟨m,d⟩ hmd ⟨n,e⟩ hne he
    obtain ⟨hm, hd⟩ := mem_product.mp hmd
    obtain ⟨hn, he'⟩ := mem_product.mp hne
    change m * d = n * e at he
    have hdg := Nat.gcd_mul_of_coprime_of_dvd (hS m hm).2.2 (divisors105_spec d hd).1
    have heg := Nat.gcd_mul_of_coprime_of_dvd (hS n hn).2.2 (divisors105_spec e he').1
    have hde : d = e := by rwa [← hdg, he]
    subst e
    have hmn := Nat.mul_right_cancel (divisors105_spec d hd).2.1.pos he
    subst n
    rfl
  have hvalid : ∀ z ∈ T.image f, Odd z ∧ Squarefree z := by
    intro z hz
    obtain ⟨⟨m,d⟩, ht, rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hd⟩ := mem_product.mp ht
    obtain ⟨ho, hs, hc⟩ := hS m hm
    obtain ⟨hv, hdo, hds, _⟩ := divisors105_spec d hd
    exact ⟨ho.mul hdo, squarefree_mul_iff.mpr
      ⟨Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.of_dvd_right hv hc), hs, hds⟩⟩
  calc _ = ∑ m ∈ S, ∑ d ∈ divisors105, orderMass (m * d) :=
          sum_congr rfl fun m hm => gain_decomposition (hS m hm).1 (hS m hm).2.2
       _ = ∑ z ∈ T.image f, orderMass z := by
         rw [sum_image hf]
         exact (sum_product S divisors105 (fun p => orderMass (p.1 * p.2))).symm
       _ ≤ _ := hR _ hvalid

theorem class_order_budget (hR : R0Upper) (k : Fin 105) (S : Finset ℕ)
    (hS : ∀ m ∈ S, Odd m ∧ Squarefree m ∧ m.Coprime 105) :
    ∑ m ∈ S, orderMass m * (pairWeight k (Nat.gcd (ordm m) 12) : ℝ) ≤
      (classCap (rowIndex k) : ℝ) := by
  let i : Fin 8 := ⟨rowIndex k, rowIndex_lt k⟩
  let U := S ∪ testModuli
  let g := fun m => Nat.gcd (ordm m) 12
  let main := fun m => orderMass m * (pairWeight k (g m) : ℝ)
  let saving := fun m => orderMass m * ((slope i : ℝ) * (gain (g m) : ℝ) - pairWeight k (g m))
  have hU : ∀ m ∈ U, Odd m ∧ Squarefree m ∧ m.Coprime 105 := fun m hm =>
    (mem_union.mp hm).elim (hS m) (testModuli_spec m)
  have hg (m : ℕ) : g m ∈ groups12 := groups12_spec _ (Nat.gcd_dvd_right _ _)
  have hsave (m : ℕ) : 0 ≤ saving m := by
    apply mul_nonneg (orderMass_nonneg _)
    apply sub_nonneg.mpr
    rw [(row_geometry k).2 _ (hg m)]
    exact_mod_cast (row_arithmetic i).1 _ (hg m)
  have hknown (m : ℕ) (hm : m ∈ testModuli) : saving m = (deduction i m : ℝ) := by
    have ho := smallOrder_eq (mem_union_left divisors105 hm)
    dsimp only [saving, deduction, orderMass]
    rw [(row_geometry k).2 _ (hg m)]
    simp only [g, ho, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_div, fmRat_cast]
    ring
  have hadd : (∑ m ∈ U, main m) + ∑ m ∈ U, saving m =
      (slope i : ℝ) * ∑ m ∈ U, orderMass m * (gain (g m) : ℝ) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun m _ => by dsimp only [main, saving]; ring
  have hfull := gain_budget hR U hU
  have hslope : 0 ≤ (slope i : ℝ) := by unfold slope; positivity
  have hglobal := mul_le_mul_of_nonneg_left hfull hslope
  have hsub : ∑ m ∈ S, main m ≤ ∑ m ∈ U, main m :=
    sum_le_sum_of_subset_of_nonneg (subset_union_left ..)
      fun m _ _ => mul_nonneg (orderMass_nonneg _) (Nat.cast_nonneg _)
  have hbase : ∑ m ∈ testModuli, (deduction i m : ℝ) ≤ ∑ m ∈ U, saving m := by
    rw [← sum_congr rfl hknown]
    exact sum_le_sum_of_subset_of_nonneg (subset_union_right ..) fun m _ _ => hsave m
  have hnum : (slope i : ℝ) * (199 / 100) - ∑ m ∈ testModuli, (deduction i m : ℝ) ≤
      (classCap i : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_sum] using
      (Rat.cast_le (K := ℝ)).mpr (row_arithmetic i).2.1
  change (slope i : ℝ) * ∑ m ∈ U, orderMass m * (gain (g m) : ℝ) ≤ _ at hglobal
  change ∑ m ∈ S, main m ≤ (classCap i : ℝ)
  linarith only [hbase, hsub, hadd, hglobal, hnum]

end Romanoff
end

section
open Finset Filter
open scoped Topology

namespace Romanoff

def ClassOrderCaps : Prop := ∀ (k : Fin 105) (S : Finset ℕ),
    (∀ m ∈ S, Odd m ∧ Squarefree m ∧ m.Coprime 105) →
    ∑ m ∈ S, fm m / ordm m * pairWeight k (Nat.gcd (ordm m) 12) ≤
      (classCap (rowIndex k) : ℝ)

def ClassPairEstimate : Prop := ∀ᶠ N : ℕ in atTop, ∀ h : ℤ, 0 < h → h < N →
    ∀ k : ℕ, k.Coprime ell → (pairCountMod N h k ell : ℝ) ≤
      (532 / 100 : ℝ) * N / ((ell.totient : ℝ) * (Real.log N)^2) * sing (ell * h.natAbs)

theorem weighted_orders (L : ℕ) (k : Fin 105) (hc : ClassOrderCaps) :
    WU L k ≤ ((L : ℝ) / 12 + 1) * (L / 12) * (classCap (rowIndex k) : ℝ) +
      (Uset 12 ellPrimes k).card ^ 2 * (((L : ℝ) / 12 + 1) * EL ell L) := by
  let S := (SL ell L).filter (fun m => ordm m ≤ L)
  let U := Uset 12 ellPrimes k
  let c := fun r s : ℕ => (s + 12 - r) % 12
  let A := ((L : ℝ) / 12 + 1) * (L / 12)
  let B := ((L : ℝ) / 12 + 1) * EL ell L
  have hU {r : ℕ} (hr : r ∈ U) : r < 12 := mem_range.mp (mem_filter.mp hr).1
  have hpair (r : ℕ) (hr : r ∈ U) (s : ℕ) :
      ∑ a ∈ (Icc 1 L).filter (· % 12 = r), ∑ b ∈ ((Icc 1 L).erase a).filter (· % 12 = s),
        singP ellPrimes (hsh a b) ≤ A * (∑ m ∈ S, tw (c r s) m) + B :=
    sing_series_pair distinctPrimes_ell (hU hr) _ le_rfl
  have hcoef : ∑ r ∈ U, ∑ s ∈ U, ∑ m ∈ S, tw (c r s) m =
      ∑ m ∈ S, fm m / ordm m * pairWeight k (Nat.gcd (ordm m) 12) := by
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
    apply sum_congr rfl
    intro m _
    simp only [pairWeight, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    by_cases h : Nat.gcd (ordm m) 12 ∣ c r s
    · change Nat.gcd (ordm m) 12 ∣ (s + 12 - r) % 12 at h
      simp only [tw, c, ite_eq_left h]
      ring
    · change ¬Nat.gcd (ordm m) 12 ∣ (s + 12 - r) % 12 at h
      simp only [tw, c, ite_eq_right h, Nat.cast_zero, mul_zero]
  have hbudget := hc k S fun m hm => (mem_filter.mp (mem_filter.mp hm).1).2
  calc WU L k = _ := regroup (Icc 1 L) U 12 (fun a b => singP ellPrimes (hsh a b))
       _ ≤ ∑ r ∈ U, ∑ s ∈ U, (A * (∑ m ∈ S, tw (c r s) m) + B) :=
         sum_le_sum fun r hr => sum_le_sum fun s _ => hpair r hr s
       _ = A * (∑ r ∈ U, ∑ s ∈ U, ∑ m ∈ S, tw (c r s) m) + (U.card : ℝ)^2 * B := by
         simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
         ring
       _ ≤ _ := by
         rw [hcoef]
         exact add_le_add (mul_le_mul_of_nonneg_left hbudget (by dsimp [A]; positivity)) le_rfl

theorem log_bound {N : ℕ} (hN : 1 ≤ N) : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
  have h2 := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast h2
  calc _ = Real.log ((2 : ℝ) ^ Nat.log 2 N) := (Real.log_pow ..).symm
       _ ≤ _ := Real.log_le_log (by positivity) hpow

theorem order_tail_scale :
    ∀ᶠ N : ℕ in atTop, let L := Nat.log 2 N
      120000 ≤ L ∧ EL ell L ≤ (1 / 100000000 : ℝ) * L ∧
        3 * (L : ℝ)^2 ≤ (1 / 100000 : ℝ) * N := by
  have ht : Tendsto (Nat.log 2) atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (2 ^ b : ℕ)).mono fun _ h => Nat.le_log_of_pow_le (by decide) h
  have hlim : Tendsto (fun N : ℕ => (Real.log N)^2 / N) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 120000, ht.eventually (exponent_error_small ell (1/100000000) (by norm_num)),
    (tendsto_order.mp hlim).2 (1 / 2000000) (by norm_num), eventually_ge_atTop (2 : ℕ)]
    with N hL htail hs hN
  refine ⟨hL, htail, ?_⟩
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog := log_bound (N := N) (by omega)
  have hsmall : (Nat.log 2 N : ℝ) / 2 ≤ Real.log N := by
    nlinarith only [hlog, mul_nonneg (Nat.cast_nonneg (Nat.log 2 N))
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith only [Real.log_two_gt_d9])]
  have hsquare := pow_le_pow_left₀ (by positivity) hsmall 2
  have hnorm := (div_lt_iff₀ hpos).mp hs
  nlinarith only [hsquare, hnorm, hpos]

theorem first_bound :
    ∀ᶠ N : ℕ in atTop, ∀ k : Fin 105,
      (firstCoeff (rowIndex k) : ℝ) * N ≤ S1 ell N k := by
  have h := first_moment (per := 12) (by decide) goodPrimes_ell distinctPrimes_ell
    (fixed_modulus_pnt (by decide : 0 < ell)) (η := 1 / 10000) (by norm_num)
  filter_upwards [h] with N hN
  intro k
  let i : Fin 8 := ⟨rowIndex k, rowIndex_lt k⟩
  have hsize := (row_geometry k).1
  have hrow := row_arithmetic i
  have hne : (Uset 12 ellPrimes k).Nonempty :=
    card_pos.mp (hsize.trans_gt hrow.2.2.2.1)
  have hfirst := hN k k.isLt hne
  rw [hsize, show Nat.totient ellPrimes.prod = 48 by decide] at hfirst
  have hcoeff : (firstCoeff i : ℝ) ≤ (9999 / 10000 : ℝ) * rowSize i /
      (12 * 48 * (6932 / 10000)) := by
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr hrow.2.2.2.2.1
  have hlog : Real.log 2 ≤ 6932 / 10000 := by linarith only [Real.log_two_lt_d9]
  have hpos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  apply le_trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg N))
  apply le_trans _ hfirst
  push_cast
  calc _ = (1 - 1 / 10000 : ℝ) * rowSize i * N / (12 * 48 * (6932 / 10000)) := by ring
       _ ≤ (1 - 1 / 10000 : ℝ) * rowSize i * N / (12 * 48 * Real.log 2) := by
         apply div_le_div_of_nonneg_left (by positivity) (by positivity)
         linarith only [hlog]
       _ = _ := by ring

end Romanoff
end

section
open Finset Filter
open scoped Topology

namespace Romanoff

theorem scaled_WU {L : ℕ} (k : Fin 105) (hL : 120000 ≤ L)
    (hE : EL ell L ≤ (1 / 100000000 : ℝ) * L) (hc : ClassOrderCaps) :
    WU L k ≤ (10001 / 10000 : ℝ) * (L : ℝ)^2 *
      ((classCap (rowIndex k) : ℝ) / 144 + 12 / 100000000) := by
  let s : ℝ := (Uset 12 ellPrimes k).card
  let C : ℝ := classCap (rowIndex k)
  have hC : 0 ≤ C := by dsimp [C, classCap]; positivity
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hE0 : 0 ≤ EL ell L := sum_nonneg fun m _ => fm_nonneg m
  have hs12 : s ≤ 12 := by
    have h := card_le_card (filter_subset (fun e => ∀ p ∈ ellPrimes, 2 ^ e % p ≠ k.val % p) (range 12))
    rw [card_range] at h
    change ((Uset 12 ellPrimes k).card : ℝ) ≤ 12
    exact_mod_cast h
  have hss : s ^ 2 ≤ 144 := by nlinarith only [sq_nonneg s, pow_le_pow_left₀ hs0 hs12 2]
  have hLr : (120000 : ℝ) ≤ L := by exact_mod_cast hL
  have hlin : (L : ℝ) / 12 + 1 ≤ (10001 / 10000 : ℝ) * (L / 12) := by linarith
  calc _ ≤ ((L : ℝ)/12+1) * (L/12) * C + s^2 * (((L : ℝ)/12+1)*EL ell L) :=
            weighted_orders L k hc
       _ = ((L : ℝ)/12+1) * ((L/12)*C + s^2*EL ell L) := by ring
       _ ≤ (10001/10000 * ((L : ℝ)/12)) * ((L/12)*C + 144 * (1/100000000 * L)) := by
         exact mul_le_mul hlin (add_le_add le_rfl (mul_le_mul hss hE hE0 (by norm_num)))
           (by positivity) (by positivity)
       _ = _ := by ring

theorem collision_bound (hc : ClassOrderCaps) (hP : ClassPairEstimate) :
    ∀ᶠ N : ℕ in atTop, ∀ k : Fin 105, (XU ell N k : ℝ) ≤ (collisionCoeff (rowIndex k) : ℝ) * N := by
  have hPl : Pl ellPrimes = 16 / 5 := by norm_num [Pl, ellPrimes, List.toFinset_cons]
  filter_upwards [order_tail_scale, hP, eventually_ge_atTop (2 : ℕ)] with N hscale hp hN
  intro k
  let L := Nat.log 2 N
  let i : Fin 8 := ⟨rowIndex k, rowIndex_lt k⟩
  let B : ℝ := (classCap i : ℝ) / 144 + 12 / 100000000
  have hB : 0 ≤ B := by dsimp [B, classCap]; positivity
  obtain ⟨hL,hE,hs⟩ := hscale
  have hwu := scaled_WU k hL hE hc
  have hx := M4B.xu_le (k := k.val) (show k.val < ell from k.isLt) hp
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hlow : (L : ℝ) * (6931 / 10000) ≤ Real.log N := by
    apply le_trans _ (log_bound (by omega : 1 ≤ N))
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) hL0
  have hrat : (L : ℝ)^2 ≤ (Real.log N)^2 / (6931 / 10000)^2 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hlow 2
  have hcoll : (1/100000 : ℝ) + (532/100) * (16/5) / (48 * (6931/10000)^2) *
      (10001 / 10000) * B ≤ (collisionCoeff i : ℝ) := by
    simpa only [B, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one,
      Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr (row_arithmetic i).2.2.2.2.2
  rw [hPl, show Nat.totient ell = 48 by decide, Nat.cast_ofNat] at hx
  let F := (532 / 100 : ℝ) * N / (48 * (Real.log N)^2) * (16/5)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  apply hx.trans
  calc _ ≤ (1/100000 : ℝ)*N + F * ((10001/10000) * (L:ℝ)^2 * B) := by
           exact add_le_add hs (mul_le_mul_of_nonneg_left hwu hF)
       _ ≤ (1/100000 : ℝ)*N + F * ((10001/10000) * ((Real.log N)^2 / (6931/10000)^2) * B) := by
           gcongr
       _ = ((1/100000 : ℝ) + (532/100) * (16/5) / (48 * (6931/10000)^2) * (10001/10000) * B)*N := by
           dsimp only [F]
           field_simp [hlog.ne']
       _ ≤ _ := mul_le_mul_of_nonneg_right hcoll (Nat.cast_nonneg N)

theorem support_from_moments {N : ℕ} (k : Fin 105)
    (hfirst : (firstCoeff (rowIndex k) : ℝ) * N ≤ S1 ell N k)
    (hcoll : (XU ell N k : ℝ) ≤ (collisionCoeff (rowIndex k) : ℝ) * N) :
    (supportCoeff (rowIndex k) : ℝ) * N ≤
      (((cls ell N k).filter fun n => 0 < rep n).card : ℝ) := by
  let i : Fin 8 := ⟨rowIndex k, rowIndex_lt k⟩
  let j := pintzIndex i
  have hj : 0 < j := (row_arithmetic i).2.2.1
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hp := pintz_sum (cls ell N k) rep j hj
  have hmoment : (2 * (j : ℝ) + 1) * S1 ell N k - S2 ell N k ≤
      (j : ℝ) * (j + 1) * (((cls ell N k).filter fun n => 0 < rep n).card : ℝ) := by
    simpa only [S1, S2, Nat.cast_sum, Nat.cast_pow] using hp
  rw [S2_eq, Nat.cast_add] at hmoment
  change (2 * (j : ℝ) + 1) * S1 ell N k - ((S1 ell N k : ℝ) + XU ell N k) ≤ _ at hmoment
  unfold supportCoeff
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_natCast]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < (j : ℝ) * (j + 1) by positivity)).mpr
  change (2 * (j : ℝ) * (firstCoeff i : ℝ) - (collisionCoeff i : ℝ)) * N ≤ _
  nlinarith only [hmoment, hcoll, mul_le_mul_of_nonneg_left hfirst hjr.le]

theorem density_from_estimates (hc : ClassOrderCaps) (hp : ClassPairEstimate) :
    LowerDensityGe (1004 / 10000) := by
  intro ε hε
  filter_upwards [first_bound, collision_bound hc hp, eventually_ge_atTop (1 : ℕ)]
    with N hf hu hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have htotal : (1004 / 10000 : ℝ) ≤ ∑ k ∈ range 105, (supportCoeff (rowIndex k) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_sum] using (Rat.cast_le (K := ℝ)).mpr support_total
  have hlow : (1004 / 10000 : ℝ) * N ≤ count N := by
    apply (mul_le_mul_of_nonneg_right htotal hpos.le).trans
    rw [Finset.sum_mul, count_eq_sum ell N (by decide)]
    change (∑ k ∈ range 105, _) ≤ ∑ k ∈ range 105, _
    refine sum_le_sum fun k hk => ?_
    let x : Fin 105 := ⟨k, mem_range.mp hk⟩
    exact support_from_moments x (hf x) (hu x)
  exact (sub_le_self _ hε.le).trans ((le_div_iff₀ hpos).mpr hlow)

end Romanoff
end

section
namespace Romanoff

open Filter

theorem pair_estimate_verified : ClassPairEstimate := by
  filter_upwards [RomanovAP.positive_integer_pairs_rational ell (by decide)] with N hN
  intro h hh _ k hk
  apply (hN h k hh hk).trans
  apply mul_le_mul_of_nonneg_right _ (Binary13.Products.Qy _).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)

theorem strict_density_of_order_bound (hR : R0Upper) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → 4 * x < 10 * (oddSupport (4 * x)).card :=
  frozen_of_lowerDensity (by norm_num : (1 / 10 : ℝ) < 1004 / 10000)
    (density_from_estimates (class_order_budget hR) pair_estimate_verified)

end Romanoff
end

theorem Conjectures.Cuts.Task673f697f43800a8914d984c0 : (let x1 : ℕ → Prop := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | (2 : ℕ) ^ (x2 + (1 : ℕ)) ≤ x1 ∧ Nat.Prime (x1 - (2 : ℕ) ^ (x2 + (1 : ℕ)))}.Nonempty; ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (4 : ℕ) * x3 < (10 : ℕ) * {x5 ∈ Finset.range ((4 : ℕ) * x3) | Odd x5 ∧ x1 x5}.card) := by
  exact Romanoff.strict_density_of_order_bound fun S hS =>
    (RomanovOrder.finite_sum_lt_199_over_100 S hS).le
