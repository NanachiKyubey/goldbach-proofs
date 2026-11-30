import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort

open Finset Filter OAI.LargePrimeGaps

private lemma principalAtOne (n : ℕ) :
    ‖primeCharacterError (n:ℝ) (1 : DirichletCharacter ℂ 1)‖ =
      |(∑ i ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt i) - (n:ℝ)| := by
  have hchar (i : ℕ) : (1 : DirichletCharacter ℂ 1) (i : ZMod 1) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime i 1).mpr (Nat.coprime_one_right i))
  simp only [primeCharacterError, primeCharacterPrefix, Nat.floor_natCast, hchar, one_mul,
    ite_true]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma logRank (n : ℕ) (hn : 0 < n) : (Nat.log 2 n : ℝ) ≤ 2*Real.log n := by
  have hpow := Nat.pow_log_le_self 2 (ne_of_gt hn)
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) (Nat.log 2 n))
     (by exact_mod_cast hpow : (2:ℝ)^(Nat.log 2 n) ≤ n)
  rw [Real.log_pow] at hlog
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))
    (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]

private lemma uniformMass (A : ℝ) (ha : 0 < A) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ n →
      |(∑ i ∈ Ioc 0 n with i.Coprime q, ArithmeticFunction.vonMangoldt i) - (n:ℝ)| ≤
        C*n/(Real.log n)^A := by
  obtain ⟨M,hM,X,_,hSW⟩ := siegelWalfisz A 1 ha (by norm_num)
  refine ⟨M+2,by linarith,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hgrowth := hnat.eventually (eventually_log_rpow_le_rpow (A+2) (s := 1) (by norm_num))
  filter_upwards [hnat.eventually_ge_atTop X, hnat.eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop 1, hgrowth] with n hx he hn hg
  have hL : 1 ≤ Real.log (n:ℝ) := by simpa using Real.log_le_log (Real.exp_pos _) he
  have hpos : 0 < Real.log (n:ℝ) := by linarith
  have hR := Real.rpow_pos_of_pos hpos A
  have hlogpow : (Real.log (n:ℝ))^2 ≤ n / (Real.log n)^A := by
    apply (le_div_iff₀ hR).mpr
    rw [Real.rpow_one, Real.rpow_add hpos, Real.rpow_two] at hg
    linarith
  have h := hSW n hx 1 (by decide) (by simpa using hL) 1 DirichletCharacter.isPrimitive_one_level_one
  rw [principalAtOne,Real.rpow_neg hpos.le,←div_eq_mul_inv] at h
  intro q hq hqn
  have hc := vonMangoldt_noncoprime_sum_le n (q:=q) hq
  have hqlog : Real.log (q:ℝ) ≤ Real.log (n:ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hqn)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Ioc 0 n) (fun i => i.Coprime q)
    ArithmeticFunction.vonMangoldt
  have hnc : 0 ≤ ∑ i ∈ Ioc 0 n with ¬i.Coprime q, ArithmeticFunction.vonMangoldt i :=
    sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hcost := mul_le_mul (logRank n hn) hqlog (Real.log_natCast_nonneg _) (by linarith)
  apply abs_le.mpr
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> rw [add_mul,add_div] <;> nlinarith only [hl,hu,hcost,hc,hnc,hsplit,hlogpow,
    div_nonneg (Nat.cast_nonneg n) hR.le,show 2*(n:ℝ)/(Real.log n)^A=2*(n/(Real.log n)^A) by ring]

theorem Conjectures.Cuts.Task260e511cb1958a9ade7ca90b : (∀ (x1 x2 : ℝ),   (0 : ℝ) < x1 →     (0 : ℝ) < x2 →       ∃ (x5 : ℝ),         (0 : ℝ) < x5 ∧           ∃ (x6 : ℕ),             ∀ x7 ≥ x6,               have x9 : Finset ℕ := {x9 ∈ Finset.Ioc ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊ ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊ | ∀ x10 ∈ x9.primeFactors, x10 ^ (4 : ℕ) ≤ x7};               ∑ x10 ∈ x9, |(∑ x11 ∈ Finset.Ioc (0 : ℕ) x7 with x11.Coprime x10, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x11) / (↑x10.totient : ℝ) - (↑x7 : ℝ) / (↑x10.totient : ℝ)| ≤ x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro A B ha _
  obtain ⟨C,hC,hN⟩ := uniformMass (A+2) (by linarith)
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hN.and (hnat.eventually_ge_atTop (Real.exp 1)))
  refine ⟨4*C,by positivity,N,?_⟩
  intro n hn
  obtain ⟨hm,he⟩ := hN n hn
  have hL : 1 ≤ Real.log (n:ℝ) := by simpa using Real.log_le_log (Real.exp_pos _) he
  have hpos : 0 < Real.log (n:ℝ) := by linarith
  have hn1 : 1 ≤ (n:ℝ) := by linarith [Real.add_one_le_exp 1]
  let S := (Ioc ⌊(n:ℝ)^(1/2:ℝ)/(Real.log n)^B⌋₊ ⌊(n:ℝ)^(1/2:ℝ)⌋₊).filter
    (fun q => ∀ p ∈ q.primeFactors, p^4 ≤ n)
  have hsub : S ⊆ Icc 1 n := by
    intro q hq
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    have hup : (n:ℝ)^(1/2:ℝ) ≤ n := by
      simpa using (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/2:ℝ) ≤ 1))
    exact mem_Icc.mpr ⟨by omega,hhi.trans (Nat.floor_le_of_le hup)⟩
  have hharm : (∑ q ∈ S, (1:ℝ)/q.totient) ≤ (2 * Real.log (n:ℝ))^2 := calc
    _ ≤ ∑ q ∈ Icc 1 n, (1:ℝ)/q.totient := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ _ := (sum_totient_reciprocal_le n).trans (pow_le_pow_left₀ (by exact_mod_cast (harmonic_pos (show n ≠ 0 by intro hn0; subst n; norm_num at hn1)).le)
      (harmonic_le_twice_log (le_refl n) hL) 2)
  let U := C*n/(Real.log n)^(A+2)
  change ∑ q ∈ S, _ ≤ _
  calc
    _ ≤ ∑ q ∈ S, U*(1/(q.totient:ℝ)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨h1,h2⟩ := mem_Icc.mp (hsub hq)
      rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.totient),mul_one_div]
      exact div_le_div_of_nonneg_right (hm q h1 h2) (Nat.cast_nonneg _)
    _ = U * ∑ q ∈ S, 1/(q.totient:ℝ) := (mul_sum ..).symm
    _ ≤ U * (2 * Real.log n)^2 := mul_le_mul_of_nonneg_left hharm (by dsimp [U]; positivity)
    _ = _ := by
      dsimp [U]
      rw [Real.rpow_add hpos,Real.rpow_two]
      field_simp [ne_of_gt hpos,ne_of_gt (Real.rpow_pos_of_pos hpos A)]
      <;> ring
