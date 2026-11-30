import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort
import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.Cuts.Task384f96fed86c001313e32e28

open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergError


open Filter Finset
open scoped Topology


namespace EebTwinTailGlue

noncomputable def window (X : ℕ) := (range (2 * X + 1)).filter (fun p => X < p ∧ 50 * p < 51 * X)
noncomputable def primes (X : ℕ) := (window X).filter Nat.Prime
noncomputable def totalRaw (X : ℕ) : ℝ :=
  ∑ p ∈ primes X, Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)

noncomputable def twinMass (X : ℕ) : ℝ :=
  ∑ p ∈ (primes X).filter (fun p => Nat.Prime (p + 2)),
    Real.log (p : ℝ) * Real.log ((p + 2 : ℕ) : ℝ)


end EebTwinTailGlue


open Finset

namespace EebTwinLocalGeometry

noncomputable section

def z (X : ℕ) : ℕ := 2 ^ (Nat.log 2 X / 5)
def scale (X : ℕ) : ℕ := z X ^ 5

theorem cutoff {X : ℕ} (hX : 2 ^ 30 ≤ X) :
    2 ≤ z X ∧ z X ^ 5 ≤ X ∧ Real.log (X : ℝ) / 6 ≤ Real.log (z X : ℝ) ∧
      ((z X ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (19/40 : ℝ) := by
  let k := Nat.log 2 X
  have hk : 30 ≤ k := Nat.le_log_of_pow_le (by decide) hX
  have hXpos : 0 < X := by omega
  have hz2 : 2 ≤ z X := by
    change (2 : ℕ)^1 ≤ 2^(k/5)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hz5 : z X ^ 5 ≤ X := by
    change ((2 : ℕ) ^ (k/5))^5 ≤ X
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : k/5*5 ≤ k)).trans
      (Nat.pow_log_le_self 2 hXpos.ne')
  have hLog : Real.log (X : ℝ) / 6 ≤ Real.log (z X : ℝ) := by
    have htNat : X < (2:ℕ)^(k+1) := Nat.lt_pow_succ_log_self (by decide) X
    have ht : (X:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast htNat.le
    have hu := Real.log_le_log (by exact_mod_cast hXpos) ht
    rw [Real.log_pow] at hu
    have hExp : ((k+1:ℕ):ℝ) ≤ 6 * ((k/5:ℕ):ℝ) := by
      exact_mod_cast (by omega : k+1 ≤ 6*(k/5))
    have hExp' := mul_le_mul_of_nonneg_right hExp
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    change _ ≤ Real.log (((2:ℕ)^(k/5):ℕ):ℝ)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith
  refine ⟨hz2,hz5,hLog,?_⟩
  have hzR : (0 : ℝ) ≤ z X := Nat.cast_nonneg _
  have hpow : (z X : ℝ)^5 ≤ X := by exact_mod_cast hz5
  rw [Nat.cast_pow]
  calc
    (z X : ℝ)^2 = ((z X : ℝ)^5)^(2/5:ℝ) := by
      rw [← Real.rpow_natCast (z X : ℝ) 5, ← Real.rpow_mul hzR]
      norm_num [Real.rpow_two]
    _ ≤ (X : ℝ)^(2/5:ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    _ ≤ (X : ℝ)^(19/40:ℝ) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)

theorem two_dvd_scale {X : ℕ} (hz : 2 ≤ z X) : 2 ∣ scale X := by
  have he : Nat.log 2 X / 5 ≠ 0 := by
    intro h
    simp [z,h] at hz
  have hpos : 0 < Nat.log 2 X / 5 := Nat.pos_of_ne_zero he
  unfold scale z
  exact dvd_trans (dvd_pow_self 2 he) (dvd_pow_self _ (by decide))

theorem log_two_mul_le {X : ℕ} (hX : 32 ≤ X) :
    Real.log (2 * (X : ℝ)) ≤ (6/5 : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [Real.log_mul (by norm_num) hXpos.ne']
  have h := Real.log_le_log (show (0 : ℝ) < 2^5 by norm_num)
    (show (2:ℝ)^5 ≤ X by exact_mod_cast hX)
  rw [Real.log_pow] at h
  norm_num at h
  linarith

end
end EebTwinLocalGeometry


open ArithmeticFunction Finset

namespace EebTwinLocalCrude

noncomputable section

theorem inv_totient_le {d : ℕ} (hd : 0 < d) :
    1 / (d.totient : ℝ) ≤ 2 ^ d.primeFactors.card / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have htR : (0 : ℝ) < d.totient := by exact_mod_cast (Nat.totient_pos.mpr hd)
  have hRat := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at hRat
  have hProd : (1 / 2 : ℝ) ^ d.primeFactors.card ≤
      ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
    intro p hp
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hi : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hpR
    linarith
  have hMul := mul_le_mul_of_nonneg_left hProd hdR.le
  rw [← hRat, one_div, inv_pow] at hMul
  have hPow : 0 < (2 : ℝ) ^ d.primeFactors.card := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hPow] at hMul
  apply (div_le_div_iff₀ htR hdR).mpr
  simpa only [one_mul, mul_one, mul_comm] using hMul

theorem multiples_weight_le (X Y d : ℕ) :
    (∑ n ∈ Ioc X Y, if d ∣ n then vonMangoldt (n + 2) else 0) ≤
      (Y : ℝ) / (d : ℝ) * Real.log ((Y+2 : ℕ) : ℝ) := by
  let T := (Ioc X Y).filter (fun n => d ∣ n)
  have hsub : T ⊆ (Finset.range (Y+1)).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    intro n hn
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hn
    obtain ⟨hX, hY⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hdiv⟩
  have hCard : T.card ≤ Y/d := by
    simpa only [Nat.card_multiples'] using Finset.card_le_card hsub
  rw [← Finset.sum_filter]
  change (∑ n ∈ T, vonMangoldt (n + 2)) ≤ _
  have hLog : 0 ≤ Real.log ((Y+2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  calc
    _ ≤ ∑ _n ∈ T, Real.log ((Y+2 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hny := (mem_Ioc.mp (mem_filter.mp hn).1).2
      exact vonMangoldt_le_log.trans
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hny 2))
    _ = (T.card : ℝ) * Real.log ((Y+2 : ℕ) : ℝ) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hLog
      exact (show (T.card : ℝ) ≤ ((Y/d : ℕ) : ℝ) by exact_mod_cast hCard).trans Nat.cast_div_le

end
end EebTwinLocalCrude


open ArithmeticFunction Finset Filter OAI.LargePrimeGaps

namespace EebTwinLocalSieve

noncomputable section

def upper (X : ℕ) : ℕ := (51 * X - 1) / 50

theorem le_upper {X : ℕ} (hX : 1 ≤ X) : X ≤ upper X := by
  unfold upper
  omega

theorem upper_add_two_le {X : ℕ} (hX : 3 ≤ X) : upper X + 2 ≤ 2 * X := by
  unfold upper
  omega

theorem cast_upper_diff_le (X : ℕ) : (upper X : ℝ) - X ≤ (X : ℝ) / 50 := by
  have hNat : 50 * upper X ≤ 51 * X := by
    unfold upper
    omega
  have hReal : (50 : ℝ) * (upper X : ℝ) ≤ 51 * (X : ℝ) := by exact_mod_cast hNat
  linarith

def localPrimes (z : ℕ) : Finset ℕ := (Nat.primesLE z).erase 2

theorem mem_localPrimes {z q : ℕ} :
    q ∈ localPrimes z ↔ q.Prime ∧ q ≤ z ∧ q ≠ 2 := by
  simp only [localPrimes, mem_erase, Nat.mem_primesLE]
  tauto

def localPrimorial (z : ℕ) : ℕ := ∏ q ∈ localPrimes z, q

theorem localPrimorial_squarefree (z : ℕ) : Squarefree (localPrimorial z) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_localPrimes.mp hp).1 (mem_localPrimes.mp hq).1).mpr hpq)
  · intro p hp
    exact (mem_localPrimes.mp hp).1.squarefree

theorem two_coprime_local (z : ℕ) : (2 : ℕ).Coprime (localPrimorial z) := by
  rw [localPrimorial, Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨hprime,_,hne⟩ := mem_localPrimes.mp hp
  exact (Nat.coprime_primes Nat.prime_two hprime).mpr hne.symm

def localDensity : ArithmeticFunction ℝ := ⟨fun d => (d.totient : ℝ)⁻¹, by simp⟩

theorem localDensity_mult : localDensity.IsMultiplicative := by
  constructor
  · simp [localDensity]
  · intro a b hab
    change ((Nat.totient (a*b) : ℝ))⁻¹ = ((a.totient : ℝ))⁻¹ * ((b.totient : ℝ))⁻¹
    rw [Nat.totient_mul hab, Nat.cast_mul, mul_inv_rev, mul_comm]

def windowSieve (X Y z : ℕ) : BoundingSieve where
  support := Ioc X Y
  prodPrimes := localPrimorial z
  prodPrimes_squarefree := localPrimorial_squarefree z
  weights := fun n => vonMangoldt (n + 2)
  weights_nonneg := fun _ => vonMangoldt_nonneg
  totalMass := (Y : ℝ) - (X : ℝ)
  nu := localDensity
  nu_mult := localDensity_mult
  nu_pos_of_prime p hp _ := by
    change 0 < (p.totient : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast (Nat.totient_pos.mpr hp.pos))
  nu_lt_one_of_prime p hp hd := by
    have hg := (hp.prime.dvd_finsetProd_iff id).mp hd
    obtain ⟨q,hq,hdq⟩ := hg
    obtain ⟨hqp,_,hneq⟩ := mem_localPrimes.mp hq
    have heq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdq
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    change (p.totient : ℝ)⁻¹ < 1
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one, ← one_div]
    exact (div_lt_one (by linarith [(show (3 : ℝ) ≤ p by exact_mod_cast h3)])).mpr
      (by linarith [(show (3 : ℝ) ≤ p by exact_mod_cast h3)])

theorem windowSieve_multSum (X Y S : ℕ) (d : ℕ) :
    (windowSieve X Y S).multSum d = residueSlice vonMangoldt (X + 2) (Y + 2) d (2 % d) := by
  change (∑ n ∈ Ioc X Y, if d ∣ n then vonMangoldt (n + 2) else 0) = _
  rw [residueSlice, Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n + 2) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hXn, hnY⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n _ m _ h
    omega
  · intro n hn
    obtain ⟨hXn, hnY⟩ := Finset.mem_Ioc.mp hn
    exact ⟨n - 2, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n _
    have hn : 2 ≤ n+2 := by omega
    have h := (Nat.modEq_iff_dvd' (n := d) hn)
    unfold Nat.ModEq at h
    rw [Nat.add_sub_cancel] at h
    have hs : (n + 2) % d = 2 % d ↔ d ∣ n := by simpa only [eq_comm] using h
    simp only [hs]

def prefixError (x d : ℕ) : ℝ :=
  residuePrefix vonMangoldt x d (2 % d) - (x : ℝ) / d.totient

private theorem slice_prefix_difference (w : ℕ → ℝ) {x y : ℕ} (hxy : x ≤ y) (d a : ℕ) :
    residueSlice w x y d a = residuePrefix w y d a - residuePrefix w x d a := by
  let A := (Ioc 0 x).filter (fun k => k % d = a)
  let B := (Ioc 0 y).filter (fun k => k % d = a)
  have hAB : A ⊆ B := by
    intro k hk
    obtain ⟨hx, hc⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2.trans hxy⟩, hc⟩
  have hdiff : (Ioc x y).filter (fun k => k % d = a) = B \ A := by
    ext k
    simp only [A, B, mem_filter, mem_Ioc]
    grind
  change (∑ k ∈ (Ioc x y).filter _, w k) = (∑ k ∈ B, w k) - ∑ k ∈ A, w k
  rw [hdiff, eq_sub_iff_add_eq]
  exact sum_sdiff hAB

theorem windowSieve_rem_eq (X Y S : ℕ) (hXY : X ≤ Y) (d : ℕ) :
    (windowSieve X Y S).rem d = prefixError (Y+2) d - prefixError (X+2) d := by
  rw [BoundingSieve.rem, windowSieve_multSum,
    slice_prefix_difference vonMangoldt (Nat.add_le_add_right hXY 2) d (2 % d)]
  change _ - (↑d.totient : ℝ)⁻¹ * ((Y : ℝ) - ↑X) = _
  simp only [prefixError, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]
  ring

def divisorsThrough (P D : ℕ) : Finset ℕ :=
  (Icc 1 D).filter (fun d => d ∣ P)

private theorem prefix_sum_le_endpoints {x D P : ℕ} (hcop : (2 : ℕ).Coprime P)
    (hD : (D : ℝ) ≤ (x : ℝ)^(19/40 : ℝ)) :
    (∑ d ∈ divisorsThrough P D, |prefixError x d|) ≤
      ∑ d ∈ Icc 1 ⌊(x : ℝ)^(19/40 : ℝ)⌋₊, (endpointError x d : ℝ) := by
  calc
    _ ≤ ∑ d ∈ divisorsThrough P D, (endpointError x d : ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hi, hdP⟩ := mem_filter.mp hd
      have hdpos : 0 < d := (mem_Icc.mp hi).1
      have hmod : (2 % d).Coprime d := by
        have hc := hcop.coprime_dvd_right hdP
        unfold Nat.Coprime at *
        rwa [← Nat.gcd_rec, Nat.gcd_comm]
      exact endpointClassError_le x (Nat.mod_lt 2 hdpos) hmod
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact (filter_subset _ _).trans
          (Icc_subset_Icc_right ((Nat.le_floor_iff (by positivity)).mpr hD))
      · exact fun d _ _ => (endpointError x d).coe_nonneg

theorem window_remainder_bv :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ S D : ℕ,
      (D : ℝ) ≤ (X : ℝ)^(19/40 : ℝ) →
      (∑ d ∈ divisorsThrough (localPrimorial S) D,
        |(windowSieve X (upper X) S).rem d|) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ (48 : ℕ) := by
  obtain ⟨C, hC, hBV⟩ := roughFifthBVSubHalf (19/40) 48 (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV)
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max T 3)] with X hX
  intro S D hD
  have hcop := two_coprime_local S
  let P := localPrimorial S
  let G := divisorsThrough P D
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXlog : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hXY : X ≤ upper X := le_upper (by omega)
  have hcap : ∀ Z : ℕ, X ≤ Z → Z ≤ 2*X →
      (∑ d ∈ G, |prefixError Z d|) ≤
        (2*C) * (X : ℝ)/(Real.log (X:ℝ))^48 := by
    intro Z hXZ hZ
    have hXZreal : (X : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hXZ
    have hHD : (D : ℝ) ≤ (Z : ℝ)^(19/40 : ℝ) :=
      hD.trans (Real.rpow_le_rpow (Nat.cast_nonneg X) hXZreal (by norm_num))
    have hZlog := Real.log_le_log hXpos hXZreal
    have hb := (prefix_sum_le_endpoints hcop hHD).trans (hT Z (by omega))
    rw [Real.rpow_neg (lt_of_lt_of_le hXlog hZlog).le] at hb
    rw [show (48 : ℝ) = (48 : ℕ) from rfl, Real.rpow_natCast, ← div_eq_mul_inv] at hb
    have hZreal : (Z : ℝ) ≤ 2*(X : ℝ) := by exact_mod_cast hZ
    have hNumer : C*(Z:ℝ) ≤ (2*C)*(X:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hZreal hC.le]
    calc
      _ ≤ C*(Z:ℝ)/(Real.log (Z:ℝ))^48 := hb
      _ ≤ (2*C)*(X:ℝ)/(Real.log (Z:ℝ))^48 :=
        div_le_div_of_nonneg_right hNumer (pow_nonneg (hXlog.le.trans hZlog) _)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hXlog _)
        (pow_le_pow_left₀ hXlog.le hZlog _)
  have hL := hcap (X+2) (by omega) (by omega)
  have hR := hcap (upper X+2) (by omega) (upper_add_two_le hX3)
  calc
    _ ≤ ∑ d ∈ G, (|prefixError (upper X+2) d| + |prefixError (X+2) d|) := by
      apply sum_le_sum
      intro d _
      rw [windowSieve_rem_eq X (upper X) S hXY d]
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (prefixError (upper X+2) d)
        (-prefixError (X+2) d)
    _ ≤ (2*C)*(X:ℝ)/(Real.log (X:ℝ))^48 + (2*C)*(X:ℝ)/(Real.log (X:ℝ))^48 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add hR hL
    _ = _ := by ring
end
end EebTwinLocalSieve


open Finset
open scoped BigOperators

namespace EebTwinDenominator

private theorem sum_Icc_one_range {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (z : ℕ) :
    (∑ i ∈ Icc 1 z, f i) = ∑ i ∈ range z, f (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 z (c := 1)]
  simp only [Finset.Ico_add_one_right_eq_Icc]

private theorem harmonic_identity (z : ℕ) :
    (∑ d ∈ Icc 1 z, (d : ℝ)⁻¹) = (harmonic z : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private theorem sum_sq_inv_range_succ (z : ℕ) :
    (∑ i ∈ range (z + 1), (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      ≤ 2 - ((z + 1 : ℕ) : ℝ)⁻¹ := by
  induction z with
  | zero => norm_num
  | succ z ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have hstep : (((z : ℝ) + 1 + 1)^2)⁻¹
        ≤ ((z : ℝ) + 1)⁻¹ - ((z : ℝ) + 1 + 1)⁻¹ := by
      have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg _
      field_simp
      nlinarith
    linarith

private theorem square_harmonic_bound (z : ℕ) :
    (∑ d ∈ Icc 1 z, ((d : ℝ) ^ 2)⁻¹) ≤ 2 := by
  cases z with
  | zero => simp
  | succ z =>
    rw [sum_Icc_one_range]
    exact (sum_sq_inv_range_succ z).trans (sub_le_self _ (by positivity))

private theorem half_harmonic_le_odd (z : ℕ) :
    (∑ d ∈ Icc 1 z, (d : ℝ)⁻¹) / 2 ≤
      ∑ d ∈ (Icc 1 z).filter Odd, (d : ℝ)⁻¹ := by
  classical
  let s := Icc 1 z
  have hcover : s.filter (fun n => ¬ Odd n) ⊆ s.image (fun n : ℕ => (2 * n : ℕ)) := by
    intro n hn
    obtain ⟨hn, hnot⟩ := mem_filter.mp hn
    have h := mem_Icc.mp hn
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hnot
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hhalf :
      (∑ d ∈ s.filter (fun n => ¬ Odd n), (d : ℝ)⁻¹) ≤
        (∑ d ∈ s, (d : ℝ)⁻¹) / 2 := calc
    _ ≤ ∑ d ∈ s.image (fun n : ℕ => (2 * n : ℕ)), (d : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hcover (fun d _ _ => by positivity)
    _ ≤ ∑ d ∈ s, ((2 * d : ℕ) : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = _ := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_inv, div_eq_mul_inv]
      rw [← mul_sum, mul_comm]
  have hsplit := sum_filter_add_sum_filter_not (s := s) Odd (fun d => (d : ℝ)⁻¹)
  change (∑ d ∈ s, (d : ℝ)⁻¹) / 2 ≤ ∑ d ∈ s.filter Odd, (d : ℝ)⁻¹
  linarith

theorem squarefree_odd_harmonic_lower (z : ℕ) :
    Real.log ((z : ℝ) + 1) / 4 ≤
      ∑ d ∈ (Icc 1 z).filter (fun d => Odd d ∧ Squarefree d), (d : ℝ)⁻¹ := by
  classical
  let s := Icc 1 z
  let g := s.filter (fun d => Odd d ∧ Squarefree d)
  let join : ℕ × ℕ → ℕ := fun p => p.1 ^ 2 * p.2
  have hcover : s.filter Odd ⊆ (s ×ˢ g).image join := by
    intro n hn
    obtain ⟨hn, ho⟩ := mem_filter.mp hn
    obtain ⟨h1, hz⟩ := mem_Icc.mp hn
    obtain ⟨a, b, ha, hb, hab, hsf⟩ := Nat.sq_mul_squarefree_of_pos h1
    have hda : a ∣ n := ⟨b ^ 2, by rw [← hab, Nat.mul_comm]⟩
    have hdb : b ∣ n := ⟨b * a, by rw [← hab, pow_two, mul_assoc]⟩
    have hoa : Odd a := (Nat.odd_mul.mp (show Odd (b ^ 2 * a) by rw [hab]; exact ho)).2
    have hmemA : a ∈ g :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, (Nat.le_of_dvd h1 hda).trans hz⟩, hoa, hsf⟩
    have hmemB : b ∈ s := mem_Icc.mpr ⟨hb, (Nat.le_of_dvd h1 hdb).trans hz⟩
    exact mem_image.mpr ⟨(b, a), mem_product.mpr ⟨hmemB, hmemA⟩, hab⟩
  have hsum :
      (∑ d ∈ s.filter Odd, (d : ℝ)⁻¹) ≤ 2 * ∑ d ∈ g, (d : ℝ)⁻¹ := calc
    _ ≤ ∑ d ∈ (s ×ˢ g).image join, (d : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ s ×ˢ g, (join p : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ e ∈ s, ((e : ℝ) ^ 2)⁻¹) * (∑ d ∈ g, (d : ℝ)⁻¹) := by
      rw [sum_product]
      simp only [join, Nat.cast_mul, Nat.cast_pow, mul_inv]
      simp_rw [← mul_sum]
      rw [← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (square_harmonic_bound z) (by positivity)
  have hodd := half_harmonic_le_odd z
  have hlog := log_add_one_le_harmonic z
  push_cast at hlog
  rw [← harmonic_identity] at hlog
  change Real.log ((z : ℝ) + 1)/4 ≤ ∑ d ∈ g, (d : ℝ)⁻¹
  change (∑ d ∈ s, (d : ℝ)⁻¹) / 2 ≤ ∑ d ∈ s.filter Odd, (d : ℝ)⁻¹ at hodd
  change Real.log ((z : ℝ) + 1) ≤ ∑ d ∈ s, (d : ℝ)⁻¹ at hlog
  linarith


/-- A squarefree odd number up to the cutoff divides any sieve product
containing the odd primes up to the cutoff. -/
theorem dvd_of_odd_squarefree {d z P : ℕ} (hd : d ≤ z) (ho : Odd d)
    (hsf : Squarefree d) (hP : P ≠ 0)
    (hprime : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≤ z → p ∣ P) :
    d ∣ P := by
  rw [← Nat.prod_primeFactors_of_squarefree hsf]
  apply (Nat.prod_primeFactors_dvd_iff hP).2
  intro p hp
  obtain ⟨hpr, hpdiv, -⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hpr, hprime p hpr ?_ ?_, hP⟩
  · intro htwo
    have hd2 : 2 ∣ d := by simpa [htwo] using hpdiv
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd2)) ho
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hsf.ne_zero) hpdiv).trans hd

/-- Supply the odd squarefree terms of the normalizer by a lower bound for each weight. -/
theorem normalizer_lower (z P : ℕ) (f : ℕ → ℝ) (hP : P ≠ 0)
    (hprime : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≤ z → p ∣ P)
    (hnonneg : ∀ d ∈ P.divisors.filter (· ≤ z), 0 ≤ f d)
    (hweight : ∀ d ∈ (Icc 1 z).filter (fun d => Odd d ∧ Squarefree d),
      (d : ℝ)⁻¹ ≤ f d) :
    Real.log ((z : ℝ) + 1) / 4 ≤ ∑ d ∈ P.divisors.filter (· ≤ z), f d := by
  classical
  refine (squarefree_odd_harmonic_lower z).trans ((sum_le_sum hweight).trans ?_)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d hd _ => hnonneg d hd)
  intro d hd
  obtain ⟨hinterval, ho, hsf⟩ := mem_filter.mp hd
  have hcut := (mem_Icc.mp hinterval).2
  exact mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_of_odd_squarefree hcut ho hsf hP hprime, hP⟩, hcut⟩


theorem oddPrime_dvd_oddPrimorial {p z : ℕ} (hp : Nat.Prime p)
    (hnot : p ≠ 2) (hcut : p ≤ z) :
    p ∣ ∏ q ∈ (Nat.primesLE z).erase 2, q :=
  Finset.dvd_prod_of_mem (fun q => q)
    (mem_erase.mpr ⟨hnot, Nat.mem_primesLE.mpr ⟨hcut, hp⟩⟩)

theorem selberg_normalizer_lower (S : BoundingSieve) (z : ℕ)
    (hprime : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≤ z → p ∣ S.prodPrimes)
    (hnu : ∀ d : ℕ, d ≤ z → Odd d → Squarefree d → d ∣ S.prodPrimes →
      S.nu d = (d.totient : ℝ)⁻¹) :
    Real.log ((z : ℝ) + 1) / 4 ≤
      ∑ d ∈ S.prodPrimes.divisors, if d ≤ z then S.selbergTerms d else 0 := by
  classical
  rw [← sum_filter]
  refine normalizer_lower z S.prodPrimes S.selbergTerms S.prodPrimes_ne_zero
    hprime ?_ ?_
  · intro d hd
    exact (S.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le
  · intro d hd
    obtain ⟨hinterval, ho, hsf⟩ := mem_filter.mp hd
    obtain ⟨hd1, hdz⟩ := mem_Icc.mp hinterval
    have hdvd := dvd_of_odd_squarefree hdz ho hsf S.prodPrimes_ne_zero hprime
    have hprod : 1 ≤ ∏ p ∈ d.primeFactors, (1 - S.nu p)⁻¹ := by
      apply Finset.one_le_prod₀
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
      have hlt := S.nu_lt_one_of_prime p hpp hpP
      have hpos := S.nu_pos_of_prime p hpp hpP
      exact (one_le_inv₀ (sub_pos.mpr hlt)).mpr (by linarith)
    have hphi : 0 < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < d from hd1)
    calc
      (d : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ :=
        inv_anti₀ hphi (by exact_mod_cast Nat.totient_le d)
      _ ≤ S.selbergTerms d := by
        rw [BoundingSieve.selbergTerms_apply, hnu d hdz ho hsf hdvd]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (by positivity :
          0 ≤ (d.totient : ℝ)⁻¹)

theorem odd_squarefree_dvd_oddPrimorial {d z : ℕ} (hd : d ≤ z)
    (ho : Odd d) (hsf : Squarefree d) :
    d ∣ ∏ q ∈ (Nat.primesLE z).erase 2, q := by
  apply dvd_of_odd_squarefree hd ho hsf
  · exact Finset.prod_ne_zero_iff.mpr (fun q hq =>
      (Nat.mem_primesLE.mp (mem_of_mem_erase hq)).2.ne_zero)
  · exact fun _ hp hnot hcut => oddPrime_dvd_oddPrimorial hp hnot hcut

end EebTwinDenominator


open Finset

theorem EebtwinSelberg_weighted_cauchy (S : Finset ℕ) (w r : ℕ → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i) :
    (∑ i ∈ S, w i * r i)^2 ≤ (∑ i ∈ S, r i) * ∑ i ∈ S, (w i)^2 * r i := by
  have hl : (∑ i ∈ S, √(r i) * (w i * √(r i))) = ∑ i ∈ S, w i * r i := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = w i * (√(r i))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hr i hi)]
  have h₁ : (∑ i ∈ S, (√(r i))^2) = ∑ i ∈ S, r i := by
    exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hr i hi))
  have h₂ : (∑ i ∈ S, (w i * √(r i))^2) = ∑ i ∈ S, (w i)^2 * r i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hr i hi)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => √(r i)) (fun i => w i * √(r i))
  rw [hl, h₁, h₂] at h
  exact h

theorem EebtwinSelberg_lambda_sq_bound (z d : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i ∈ d.divisors, |w i| ≤ 1) (hsupport : ∀ i, z < i → w i = 0) :
    |∑ a ∈ d.divisors, ∑ b ∈ d.divisors, if d = Nat.lcm a b then w a * w b else 0| ≤
      if d ≤ z ^ 2 then (d.divisors.card : ℝ)^2 else 0 := by
  split_ifs with hd
  · calc
      _ ≤ ∑ a ∈ d.divisors,
          |∑ b ∈ d.divisors, if d = Nat.lcm a b then w a * w b else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
          |if d = Nat.lcm a b then w a * w b else 0| := by
        exact Finset.sum_le_sum (fun a ha => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        split_ifs
        · rw [abs_mul]
          calc
            _ ≤ 1 * 1 := mul_le_mul (hw a ha) (hw b hb) (abs_nonneg _) (by norm_num)
            _ = _ := by ring
        · simp
      _ = _ := by simp [pow_two]
  · have hz : z^2 < d := Nat.lt_of_not_ge hd
    have hzero : (∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then w a * w b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro b hb
      by_cases ha' : z < a
      · simp [hsupport a ha']
      by_cases hb' : z < b
      · simp [hsupport b hb']
      have hlcm : Nat.lcm a b ≤ z^2 := by
        calc
          _ ≤ a * b := Nat.lcm_le_mul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
          _ ≤ z * z := Nat.mul_le_mul (Nat.le_of_not_gt ha') (Nat.le_of_not_gt hb')
          _ = _ := by rw [pow_two]
      simp [(ne_of_gt (hlcm.trans_lt hz))]
    rw [hzero, abs_zero]

theorem EebtwinSelberg_lambda_err_le (s : BoundingSieve) (z : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i ∈ s.prodPrimes.divisors, |w i| ≤ 1)
    (hsupport : ∀ i, z < i → w i = 0) :
    s.errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z^2),
        (d.divisors.card : ℝ)^2 * |s.rem d| := by
  unfold BoundingSieve.errSum
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d hd
  have hpoint := EebtwinSelberg_lambda_sq_bound z d w (fun i hi => hw i
    (Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hi).trans
      (Nat.dvd_of_mem_divisors hd), (Nat.mem_divisors.mp hd).2⟩)) hsupport
  have he := mul_le_mul_of_nonneg_right hpoint (abs_nonneg (s.rem d))
  simpa only [BoundingSieve.lambdaSquared, ite_mul, zero_mul] using he

theorem EebtwinSelberg_prime_powers (k : ℕ) :
    ((4:ℝ)^k)^2 * (2:ℝ)^k = (32:ℝ)^k := by
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul, ← mul_pow]
  norm_num

theorem EebtwinSelberg_weighted_square_bound (S : Finset ℕ) (r : ℕ → ℝ) (A B : ℝ)
    (hA : 0 ≤ A)
    (hr : ∀ d ∈ S, 0 ≤ r d)
    (hpoint : ∀ d ∈ S, r d ≤ A * (2:ℝ)^d.primeFactors.card / (d:ℝ))
    (hweighted : (∑ d ∈ S, (32:ℝ)^d.primeFactors.card / (d:ℝ)) ≤ B) :
    (∑ d ∈ S, (4:ℝ)^d.primeFactors.card * r d)^2 ≤ (∑ d ∈ S, r d) * (A * B) := by
  refine (EebtwinSelberg_weighted_cauchy S (fun d => (4:ℝ)^d.primeFactors.card) r hr).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg hr)
  calc
    _ ≤ ∑ d ∈ S, A * ((32:ℝ)^d.primeFactors.card / (d:ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      let k := d.primeFactors.card
      calc
        ((4:ℝ)^k)^2 * r d ≤ ((4:ℝ)^k)^2 * (A * (2:ℝ)^k / (d:ℝ)) :=
          mul_le_mul_of_nonneg_left (hpoint d hd) (sq_nonneg _)
        _ = A * ((((4:ℝ)^k)^2 * (2:ℝ)^k) / (d:ℝ)) := by ring
        _ = _ := by rw [EebtwinSelberg_prime_powers]
    _ = A * ∑ d ∈ S, (32:ℝ)^d.primeFactors.card / (d:ℝ) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hweighted hA


theorem EebtwinSelberg_card_divisors_sq (d : ℕ) (hd : Squarefree d) :
    (d.divisors.card : ℝ)^2 = (4:ℝ)^d.primeFactors.card := by
  have hcount : divisorTupleCount 2 d = d.divisors.card := by
    unfold divisorTupleCount
    rw [show (2:ℕ) = 1+1 by decide, pow_succ, pow_one, ArithmeticFunction.mul_zeta_apply]
    calc
      _ = ∑ i ∈ d.divisors, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hi).ne'
      _ = _ := by simp
  rw [← hcount, divisorTupleCount_squarefree 2 d hd, Nat.cast_pow]
  rw [← pow_mul, Nat.mul_comm d.primeFactors.card 2, pow_mul]
  norm_num

theorem EebtwinSelberg_squarefree_weighted_harmonic
    (S : Finset ℕ) (D : ℕ) (hD : S ⊆ Finset.Icc 1 D)
    (hsq : ∀ d ∈ S, Squarefree d) :
    (∑ d ∈ S, (32:ℝ)^d.primeFactors.card / (d:ℝ)) ≤ (harmonic D : ℝ)^32 := by
  calc
    _ = ∑ d ∈ S, (divisorTupleCount 32 d : ℝ) / d := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [divisorTupleCount_squarefree 32 d (hsq d hd), Nat.cast_pow]
      norm_num
    _ ≤ ∑ d ∈ Finset.Icc 1 D, (divisorTupleCount 32 d : ℝ) / d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hD
      intro d _ _
      positivity
    _ ≤ _ := divisorTuple_harmonic_le 32 D

theorem EebtwinSelberg_err_square_le (s : BoundingSieve) (z : ℕ) (w : ℕ → ℝ) (A : ℝ)
    (hA : 0 ≤ A)
    (hw : ∀ i ∈ s.prodPrimes.divisors, |w i| ≤ 1)
    (hsupport : ∀ i, z < i → w i = 0)
    (hpoint : ∀ d ∈ s.prodPrimes.divisors, d ≤ z^2 →
      |s.rem d| ≤ A * (2:ℝ)^d.primeFactors.card / (d:ℝ)) :
    (s.errSum (BoundingSieve.lambdaSquared w))^2 ≤
      (∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z^2), |s.rem d|) *
        (A * (harmonic (z^2) : ℝ)^32) := by
  let R := s.prodPrimes.divisors.filter (fun d => d ≤ z^2)
  have hRS : R ⊆ Finset.Icc 1 (z^2) := by
    intro d hd
    obtain ⟨hp, hdz⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp, hdz⟩
  have hSF (d : ℕ) (hd : d ∈ R) : Squarefree d :=
    s.squarefree_of_mem_divisors_prodPrimes (Finset.mem_filter.mp hd).1
  have hnon : 0 ≤ s.errSum (BoundingSieve.lambdaSquared w) := by
    unfold BoundingSieve.errSum
    exact Finset.sum_nonneg (fun d hd => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc
    _ ≤ (∑ d ∈ R, (d.divisors.card : ℝ)^2 * |s.rem d|)^2 :=
      pow_le_pow_left₀ hnon (EebtwinSelberg_lambda_err_le s z w hw hsupport) 2
    _ = (∑ d ∈ R, (4:ℝ)^d.primeFactors.card * |s.rem d|)^2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      rw [EebtwinSelberg_card_divisors_sq d (hSF d hd)]
    _ ≤ _ := EebtwinSelberg_weighted_square_bound
      R (fun d => |s.rem d|) A ((harmonic (z^2) : ℝ)^32) hA
      (fun d hd => abs_nonneg _) (fun d hd => hpoint d (Finset.mem_filter.mp hd).1
        (Finset.mem_filter.mp hd).2) (EebtwinSelberg_squarefree_weighted_harmonic R (z^2) hRS hSF)



open Filter

theorem EebtwinSelberg_log_eventually_pow_ge (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, B ≤ (Real.log (X:ℝ))^13 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop (max 1 B)] with X hX
  have h₁ : (1:ℝ) ≤ Real.log (X:ℝ) := (le_max_left _ _).trans hX
  have h₂ : (1:ℝ) ≤ (Real.log (X:ℝ))^12 := one_le_pow₀ h₁
  calc
    B ≤ Real.log (X:ℝ) := (le_max_right _ _).trans hX
    _ = Real.log (X:ℝ) * 1 := by ring
    _ ≤ Real.log (X:ℝ) * (Real.log (X:ℝ))^12 :=
      mul_le_mul_of_nonneg_left h₂ ((by norm_num : (0:ℝ) ≤ 1).trans h₁)
    _ = _ := by ring

theorem EebtwinSelberg_err_small_scalar (K C X L err : ℝ)
    (hx : 0 < X) (hl : 0 < L)
    (hsize : K * C * (2:ℝ)^32 * 100 ≤ L^13)
    (herror : err^2 ≤ (K * X / L^48) * (C * X * L * (2 * L)^32)) :
    err ≤ X / (10 * L) := by
  have hl' : L ≠ 0 := hl.ne'
  have hK : K * C * (2:ℝ)^32 ≤ L^13/100 := by linarith only [hsize]
  have hs : err^2 ≤ (X / (10 * L))^2 := calc
    _ ≤ (K * X / L^48) * (C * X * L * (2 * L)^32) := herror
    _ = (K * C * (2:ℝ)^32) * (X^2/L^15) := by field_simp [hl']
    _ ≤ (L^13/100) * (X^2/L^15) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by
      field_simp [hl']
      ring
  by_contra! h
  have hb : 0 < X/(10*L) := by positivity
  have hpos : 0 < err + X/(10*L) := by linarith only [hb,h]
  nlinarith only [hs,mul_pos (sub_pos.mpr h) hpos]

theorem EebtwinSelberg_total_small_scalar (X L G Δ E logTop total : ℝ)
    (hx : 0 < X) (hl : 0 < L)
    (hG : L / 24 ≤ G) (hΔ : Δ ≤ X / 50)
    (hE : E ≤ X / (10 * L))
    (hlog0 : 0 ≤ logTop) (hlog : logTop ≤ (6/5 : ℝ) * L)
    (htotal : total ≤ logTop * (Δ/G+E)) :
    total / X ≤ (7/10 : ℝ) := by
  have hGpos : 0 < G := (show 0 < L/24 by positivity).trans_le hG
  have hm : Δ/G ≤ (12/25:ℝ)*(X/L) := calc
    _ ≤ (X/50)/G := div_le_div_of_nonneg_right hΔ hGpos.le
    _ ≤ (X/50)/(L/24) := div_le_div_of_nonneg_left (by positivity) (by positivity) hG
    _ = _ := by ring
  have hsum : Δ/G+E ≤ (29/50:ℝ)*(X/L) := calc
    _ ≤ (12/25:ℝ)*(X/L)+X/(10*L) := add_le_add hm hE
    _ = _ := by ring
  apply (div_le_iff₀ hx).2
  calc
    _ ≤ logTop * (Δ/G+E) := htotal
    _ ≤ logTop * ((29/50:ℝ)*(X/L)) := mul_le_mul_of_nonneg_left hsum hlog0
    _ ≤ (6/5:ℝ) * L * ((29/50:ℝ)*(X/L)) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = (87/125:ℝ)*X := by
      field_simp [hl.ne']
      ring
    _ ≤ _ := by linarith only [hx]


open ArithmeticFunction Finset Filter

namespace EebTwinLocalUpper

noncomputable section

open EebTwinLocalSieve EebTwinLocalGeometry
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal

private theorem window_eq (X : ℕ) (hX : 3 ≤ X) :
    EebTwinTailGlue.window X = Ioc X (upper X) := by
  ext n
  simp only [EebTwinTailGlue.window, mem_filter, mem_range, mem_Ioc, upper]
  omega

private theorem weights_le (X : ℕ) (hX : 3 ≤ X) (hzX : z X ≤ X) :
    EebTwinTailGlue.totalRaw X ≤ Real.log ((upper X + 2 : ℕ) : ℝ) *
      (windowSieve X (upper X) (z X)).siftedSum := by
  rw [EebTwinTailGlue.totalRaw, EebTwinTailGlue.primes, window_eq X hX]
  change (∑ p ∈ (Ioc X (upper X)).filter Nat.Prime,
      Real.log (p:ℝ) * vonMangoldt (p+2)) ≤
    Real.log ((upper X + 2 : ℕ) : ℝ) *
      ∑ p ∈ Ioc X (upper X),
        if (localPrimorial (z X)).Coprime p then vonMangoldt (p+2) else 0
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hXp,hpu⟩ := Finset.mem_Ioc.mp hp
  by_cases hP : Nat.Prime p
  · have hpC : (localPrimorial (z X)).Coprime p := by
      rw [Nat.coprime_comm, localPrimorial, Nat.coprime_prod_right_iff]
      intro q hq
      obtain ⟨hqP,hqz,_⟩ := mem_localPrimes.mp hq
      apply hP.coprime_iff_not_dvd.mpr
      intro hd
      exact (not_le_of_gt (lt_of_le_of_lt (hqz.trans hzX) hXp)) (Nat.le_of_dvd hqP.pos hd)
    simp only [ite_eq_left hP, ite_eq_left hpC]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast hP.pos) (by exact_mod_cast (show p ≤ upper X + 2 by omega)))
      vonMangoldt_nonneg
  · rw [ite_eq_right hP]
    exact mul_nonneg (Real.log_natCast_nonneg _) (by split_ifs <;> simp [vonMangoldt_nonneg])

private theorem remainder_point (X d : ℕ) (hX : 32 ≤ X)
    (hd : 0 < d) (hLog : 1 ≤ Real.log (X : ℝ)) :
    |(windowSieve X (upper X) (z X)).rem d| ≤
      (4 * (X : ℝ) * Real.log (X : ℝ)) * (2 : ℝ)^d.primeFactors.card / (d : ℝ) := by
  let Y := upper X
  let Δ := (Y : ℝ) - (X : ℝ)
  let l := Real.log (X : ℝ)
  let W := windowSieve X Y (z X)
  let P := (2 : ℝ)^d.primeFactors.card
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (by exact_mod_cast (le_upper (by omega) : X ≤ Y))
  have hX0 : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hXL := (le_of_lt (by norm_num : (0 : ℝ) < 1)).trans hLog
  have hΔX : Δ ≤ (X : ℝ) := (cast_upper_diff_le X).trans (by linarith)
  have hYpos : (0 : ℝ) < (Y + 2 : ℕ) := by exact_mod_cast (show 0 < Y + 2 by omega)
  have hΔY : (Y : ℝ) ≤ (3/2 : ℝ)*(X : ℝ) := by
    have h := cast_upper_diff_le X
    dsimp [Y]
    linarith
  have hTop : Real.log ((Y+2:ℕ):ℝ) ≤ (6/5:ℝ)*l := by
    have h := upper_add_two_le (X := X) (by omega)
    exact (Real.log_le_log hYpos (by exact_mod_cast h)).trans (log_two_mul_le hX)
  have hTopNonneg : 0 ≤ Real.log ((Y+2:ℕ):ℝ) := Real.log_natCast_nonneg _
  have hW : W.multSum d ≤ 2 * (X : ℝ) * l / d := by
    change (∑ n ∈ Ioc X Y, if d ∣ n then vonMangoldt (n+2) else 0) ≤ _
    calc
      _ ≤ (Y : ℝ) / d * Real.log ((Y+2:ℕ):ℝ) := EebTwinLocalCrude.multiples_weight_le X Y d
      _ ≤ ((3/2:ℝ)*(X:ℝ))/d * ((6/5:ℝ)*l) :=
        mul_le_mul (div_le_div_of_nonneg_right hΔY hdR.le) hTop hTopNonneg (by positivity)
      _ = (9/5:ℝ)*(X:ℝ)*l/d := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg hX0 hXL]) hdR.le
  have hW0 : 0 ≤ W.multSum d := by
    change 0 ≤ ∑ n ∈ Ioc X Y, if d ∣ n then vonMangoldt (n+2) else 0
    exact Finset.sum_nonneg (fun n _ => by split_ifs <;> simp [vonMangoldt_nonneg])
  have hV0 : 0 ≤ (d.totient : ℝ)⁻¹ := by positivity
  have hVc : (d.totient : ℝ)⁻¹ ≤ P / d := by
    simpa [P, one_div] using EebTwinLocalCrude.inv_totient_le hd
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hLprod : (X : ℝ) ≤ (X : ℝ) * l :=
    le_mul_of_one_le_right hX0 hLog
  rw [BoundingSieve.rem]
  change |W.multSum d - (d.totient : ℝ)⁻¹ * Δ| ≤ _
  calc
    _ ≤ W.multSum d + (d.totient : ℝ)⁻¹ * Δ := by
      simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hW0,
        abs_of_nonneg (mul_nonneg hV0 hΔ0)] using
          abs_add_le (W.multSum d) (-((d.totient : ℝ)⁻¹ * Δ))
    _ ≤ 2 * (X : ℝ) * l / d + (P / d) * ((X : ℝ) * l) := by
      exact add_le_add hW (mul_le_mul hVc (hΔX.trans hLprod) hΔ0 (by positivity))
    _ = (2*(X:ℝ)*l + P*((X:ℝ)*l))/d := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hdR.le
      change 2*(X:ℝ)*l + P*((X:ℝ)*l) ≤ 4*(X:ℝ)*l*P
      have hA : 0 ≤ (X : ℝ) * l := mul_nonneg hX0 hXL
      nlinarith only [hA, mul_nonneg (sub_nonneg.mpr hP) hA]

theorem eventual_total_upper :
    ∀ᶠ X : ℕ in atTop, EebTwinTailGlue.totalRaw X ≤ (9/10 : ℝ) * (X : ℝ) := by
  obtain ⟨K,hK,hBV⟩ := window_remainder_bv
  have hLg := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop ((2:ℕ)^30),hLg,hBV,
    EebtwinSelberg_log_eventually_pow_ge (K * 4 * (2:ℝ)^32 * 100)] with X hX hLog hB hSize
  change 1 ≤ Real.log (X:ℝ) at hLog
  obtain ⟨hz,hzx,hzlog,hZ⟩ := cutoff hX
  have hX32 : 32 ≤ X := by omega
  have hzX : z X ≤ X := calc
    z X = z X ^ (1 : ℕ) := by simp
    _ ≤ z X ^ (5 : ℕ) := Nat.pow_le_pow_right (by omega : 0 < z X) (by decide)
    _ ≤ X := hzx
  have hz1 : 1 ≤ z X := by omega
  let Y := upper X
  let W := windowSieve X Y (z X)
  let l := Real.log (X : ℝ)
  let L := Real.log ((Y+2:ℕ):ℝ)
  let A := 4*(X:ℝ)*l
  let w := optimalWeight W (z X)
  let E := W.errSum (BoundingSieve.lambdaSquared w)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hLp : 0 < l := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hLog
  have hNormal : l / 24 ≤ normalizer W (z X) := by
    have h := EebTwinDenominator.selberg_normalizer_lower W (z X)
      (fun p hp hne hle => Finset.dvd_prod_of_mem id (mem_localPrimes.mpr ⟨hp,hle,hne⟩))
      (fun _ _ _ _ _ => rfl)
    have hlog : Real.log (z X : ℝ) ≤ Real.log ((z X : ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast (show 0 < z X by omega)) (by linarith)
    change l/6 ≤ Real.log (z X : ℝ) at hzlog
    change _ ≤ normalizer W (z X) at h
    linarith
  have hW : ∀ d ∈ W.prodPrimes.divisors, |w d| ≤ 1 := by
    intro d hd
    dsimp [w]
    rw [optimalWeight_formula W (z X) d (Nat.dvd_of_mem_divisors hd)]
    convert abs_normalized_complement_le_one W hz1 (Nat.dvd_of_mem_divisors hd) using 1
    unfold complementNormalizer
    congr 1
    ring
  have hError := EebtwinSelberg_err_square_le W (z X) w A (by positivity) hW
    (fun i hi => optimalWeight_eq_zero_of_lt W hi)
    (fun d hd _ => remainder_point X d hX32 (Nat.pos_of_mem_divisors hd) hLog)
  let G := divisorsThrough W.prodPrimes (z X ^ 2)
  have hSet : W.prodPrimes.divisors.filter (fun d => d ≤ z X ^ 2) = G := by
    ext d
    constructor
    · intro hd
      obtain ⟨hP,hD⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hP,hD⟩,Nat.dvd_of_mem_divisors hP⟩
    · intro hd
      obtain ⟨hD,hP⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hP,W.prodPrimes_ne_zero⟩,(mem_Icc.mp hD).2⟩
  rw [hSet] at hError
  have hB0 : (∑ d ∈ G, |W.rem d|) ≤ K * (X : ℝ)/l^48 := hB _ _ hZ
  have hH : (harmonic (z X ^ 2) : ℝ) ≤ 2*l := by
    have hZd : z X^2 ≤ X := (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)).trans hzx
    have hLogZ : Real.log ((z X ^ 2 : ℕ) : ℝ) ≤ l :=
      Real.log_le_log (by exact_mod_cast (show 0 < z X^2 by positivity)) (by exact_mod_cast hZd)
    refine (harmonic_le_one_add_log (z X^2)).trans ?_
    have hOne : (1:ℝ) ≤ l := hLog
    linarith only [hLogZ,hOne]
  have hH0 : 0 ≤ (harmonic (z X ^ 2) : ℝ) := by
    have hh : 0 < harmonic (z X ^ 2) := harmonic_pos (by positivity)
    exact_mod_cast hh.le
  have hSquare : E^2 ≤ (K*(X:ℝ)/l^48) * (4*(X:ℝ)*l*(2*l)^32) :=
    hError.trans (mul_le_mul hB0 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hH0 hH _) (by positivity)) (by positivity) (by positivity))
  have hEs := EebtwinSelberg_err_small_scalar K 4 (X:ℝ) l E hXpos hLp hSize hSquare
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
  have hLbound : L ≤ (6/5:ℝ)*l :=
    (Real.log_le_log (by exact_mod_cast (show 0 < Y+2 by omega))
      (by exact_mod_cast (upper_add_two_le (X := X) (by omega)))).trans (log_two_mul_le hX32)
  have hMass : EebTwinTailGlue.totalRaw X ≤ L*(W.totalMass/normalizer W (z X)+E) := by
    refine (weights_le X (by omega) hzX).trans ?_
    exact mul_le_mul_of_nonneg_left (siftedSum_le W hz1) hL0
  have hSmall := EebtwinSelberg_total_small_scalar (X:ℝ) l (normalizer W (z X)) W.totalMass E L
    (EebTwinTailGlue.totalRaw X) hXpos hLp hNormal (cast_upper_diff_le X) hEs hL0 hLbound hMass
  have hSmall' := (div_le_iff₀ hXpos).mp hSmall
  linarith

end
end EebTwinLocalUpper

open Filter Finset
open scoped Topology

namespace TwinTailGlue

noncomputable def window (X : ℕ) := (range (2 * X + 1)).filter (fun p => X < p ∧ 50 * p < 51 * X)
noncomputable def primes (X : ℕ) := (window X).filter Nat.Prime
noncomputable def weight (d : ℕ) : ℝ := -(ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
noncomputable def lower (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊
noncomputable def upper (X : ℕ) : ℕ := ⌊Real.sqrt (X : ℝ) / Real.log (2 + (X : ℝ)) ^ 5⌋₊
noncomputable def twinC : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def short (X : ℕ) : ℝ :=
  (∑ p ∈ primes X, Real.log (p : ℝ) *
    ∑ d ∈ (p + 2).divisors.filter (fun d => d ≤ lower X), weight d) / (X : ℝ)

noncomputable def middle (X : ℕ) : ℝ :=
  (∑ p ∈ primes X, Real.log (p : ℝ) *
    ∑ d ∈ (p + 2).divisors.filter (fun d => lower X < d ∧ d ≤ upper X), weight d) / (X : ℝ)

noncomputable def tail (X : ℕ) : ℝ :=
  (∑ p ∈ primes X, Real.log (p : ℝ) *
    ∑ d ∈ (p + 2).divisors.filter (fun d => lower X < d ∧ upper X < d), weight d) / (X : ℝ)

noncomputable def totalRaw (X : ℕ) : ℝ :=
  ∑ p ∈ primes X, Real.log (p : ℝ) * ArithmeticFunction.vonMangoldt (p + 2)

private theorem weight_sum (n : ℕ) :
    (∑ d ∈ n.divisors, weight d) = ArithmeticFunction.vonMangoldt n := by
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
  dsimp only [weight]
  simp only [neg_mul, Finset.sum_neg_distrib]
  change -(∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
    ArithmeticFunction.log d) = ArithmeticFunction.vonMangoldt n
  rw [h, neg_neg]

private theorem weight_partition (X p : ℕ) :
    (∑ d ∈ (p + 2).divisors, weight d) =
      (∑ d ∈ (p + 2).divisors.filter (fun d => d ≤ lower X), weight d) +
      (∑ d ∈ (p + 2).divisors.filter (fun d => lower X < d ∧ d ≤ upper X), weight d) +
      ∑ d ∈ (p + 2).divisors.filter (fun d => lower X < d ∧ upper X < d), weight d := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hlo : d ≤ lower X
  · simp [hlo, not_lt_of_ge hlo]
  · have hAbove : lower X < d := lt_of_not_ge hlo
    by_cases hup : d ≤ upper X
    · simp [hlo, hAbove, hup, not_lt_of_ge hup]
    · simp [hlo, hAbove, hup, lt_of_not_ge hup]

theorem total_partition (X : ℕ) : totalRaw X / (X : ℝ) = short X + middle X + tail X := by
  dsimp only [totalRaw, short, middle, tail]
  rw [← add_div, ← add_div]
  congr 1
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_add, ← mul_add, ← weight_partition X p, weight_sum]

private theorem twinC_nonneg : 0 ≤ twinC := by
  apply tprod_nonneg
  intro p
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hb : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    exact sub_nonneg.2 ((div_le_one (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1))).2 hb)
  · norm_num

theorem refute_from_total_upper
    {c : ℝ} (hc : c < 1)
    (hShort : Tendsto short atTop (nhds (2 * twinC / 50)))
    (hMiddle : Tendsto middle atTop (nhds 0))
    (hRaw : ∀ᶠ X : ℕ in atTop, totalRaw X ≤ c * X) :
    ¬ (∀ B : ℕ, ∃ X : ℕ, B < X ∧ 1 ≤ tail X) := by
  have hSM : Tendsto (fun X => short X + middle X) atTop (nhds (2 * twinC / 50)) := by
    simpa only [add_zero] using hShort.add hMiddle
  have hLim : -(1 - c) / 2 < 2 * twinC / 50 := by linarith [twinC_nonneg]
  have hUpper : ∀ᶠ X : ℕ in atTop, tail X < 1 := by
    filter_upwards [hSM.eventually (Ioi_mem_nhds hLim), hRaw,
      eventually_ge_atTop (1 : ℕ)] with X hSMX hRawX hX
    have hPos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hTotal := (div_le_iff₀ hPos).2 hRawX
    linarith only [hc, hTotal, total_partition X, hSMX]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hUpper
  intro h
  obtain ⟨X, hNX, hX⟩ := h N
  exact (not_lt_of_ge hX) (hN X hNX.le)

end TwinTailGlue

theorem Conjectures.Cuts.Refute28bbe0f3c4ec18acd63afcc5 :
    ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) | x1 < x2 ∧ (50 : ℕ) * x2 < (51 : ℕ) * x1}; have x2 : ℕ → ℝ := fun (x2 : ℕ) => -(↑((ArithmeticFunction.moebius : ℕ → ℤ) x2) : ℝ) * Real.log (↑x2 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊√(↑x4 : ℝ) / Real.log ((2 : ℝ) + (↑x4 : ℝ)) ^ (5 : ℕ)⌋₊; have x5 : ℕ → ℝ := fun (x5 : ℕ) => (∑ x6 ∈ x1 x5 with Nat.Prime x6, Real.log (↑x6 : ℝ) * {x7 ∈ (x6 + (2 : ℕ)).divisors | x3 x5 < x7 ∧ x4 x5 < x7}.sum x2) / (↑x5 : ℝ); ∀ (x6 : ℕ), ∃ (x7 : ℕ), x6 < x7 ∧ (1 : ℝ) ≤ x5 x7) := by
  exact TwinTailGlue.refute_from_total_upper (c := 9 / 10) (by norm_num)
    Conjectures.TwinPrimes.UnconditionalShort
    Conjectures.Cuts.Task384f96fed86c001313e32e28
    EebTwinLocalUpper.eventual_total_upper
