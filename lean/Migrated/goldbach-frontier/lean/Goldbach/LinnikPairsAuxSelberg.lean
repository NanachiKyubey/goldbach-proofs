import Goldbach.ModelCountAux5
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.Basic

/-! The coefficient of the logarithm in the Selberg mean square. -/

namespace Goldbach.LinnikPairs

open ArithmeticFunction Filter Finset
open scoped Classical Topology

noncomputable section

private def selbergTerm : ArithmeticFunction ℝ :=
  ⟨fun n => ((moebius n : ℤ) : ℝ)^2 / (n.totient : ℝ), by simp⟩

private def harmonicTerm : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩

private def mobiusHarmonicTerm : ArithmeticFunction ℝ :=
  (moebius : ArithmeticFunction ℝ).pmul harmonicTerm

private lemma mobiusHarmonicTerm_apply (n : ℕ) :
    mobiusHarmonicTerm n = ((moebius n : ℤ) : ℝ) * (n : ℝ)⁻¹ := rfl

private def residual : ArithmeticFunction ℝ := selbergTerm * mobiusHarmonicTerm

private lemma selbergTerm_multiplicative : selbergTerm.IsMultiplicative := by
  refine ⟨by simp [selbergTerm], fun {m n} hmn => ?_⟩
  change ((moebius (m*n) : ℤ) : ℝ)^2 / ((m*n).totient : ℝ) =
    ((moebius m : ℤ) : ℝ)^2 / (m.totient : ℝ) *
      (((moebius n : ℤ) : ℝ)^2 / (n.totient : ℝ))
  rw [isMultiplicative_moebius.2 hmn, Nat.totient_mul hmn]
  push_cast
  ring

private lemma harmonicTerm_multiplicative : harmonicTerm.IsMultiplicative := by
  refine ⟨by simp [harmonicTerm], fun {m n} _ => ?_⟩
  change ((m*n : ℕ) : ℝ)⁻¹ = (m : ℝ)⁻¹ * (n : ℝ)⁻¹
  rw [Nat.cast_mul, mul_inv]

private lemma residual_multiplicative : residual.IsMultiplicative :=
  selbergTerm_multiplicative.mul (isMultiplicative_moebius.intCast.pmul harmonicTerm_multiplicative)

private lemma mobiusHarmonicTerm_mul : mobiusHarmonicTerm * harmonicTerm = 1 := by
  ext n
  have h := congrArg (fun a : ArithmeticFunction ℝ => a n)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.mul_apply] at h
  calc
    (mobiusHarmonicTerm * harmonicTerm) n =
        ∑ x ∈ n.divisorsAntidiagonal, (n : ℝ)⁻¹ *
          ((moebius : ArithmeticFunction ℝ) x.1 * (zeta : ArithmeticFunction ℝ) x.2) := by
      rw [ArithmeticFunction.mul_apply]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx₂ : x.2 ≠ 0 := by
        rintro hx₂
        simp [hx₂] at hprod
        exact hn hprod.symm
      have hcast : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by exact_mod_cast hprod
      simp only [mobiusHarmonicTerm_apply, harmonicTerm, coe_mk, natCoe_apply,
        intCoe_apply, zeta_apply_ne hx₂, Nat.cast_one, mul_one]
      rw [← hcast, mul_inv]
      ring
    _ = (n : ℝ)⁻¹ * (1 : ArithmeticFunction ℝ) n := by rw [← mul_sum, h]
    _ = (1 : ArithmeticFunction ℝ) n := by by_cases hn : n = 1 <;> simp [one_apply, hn]

private lemma residual_mul_harmonic : residual * harmonicTerm = selbergTerm := by
  rw [residual, mul_assoc, mobiusHarmonicTerm_mul, mul_one]

private def localResidual (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))

private lemma residual_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    residual (p ^ k) = if k = 0 then 1 else if k = 1 then localResidual p
      else if k = 2 then -localResidual p else 0 := by
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp₁ : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hμ (i : ℕ) (hi : 2 ≤ i) : moebius (p ^ i) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
  have hterm : ∀ i ∈ range (k + 1),
      selbergTerm (p ^ i) * mobiusHarmonicTerm (p ^ k / p ^ i) =
        selbergTerm (p ^ i) * mobiusHarmonicTerm (p ^ (k-i)) := by
    intro i hi
    have hi' : i ≤ k := by simpa using hi
    rw [Nat.pow_div hi' hp.pos]
  rw [residual, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => selbergTerm a * mobiusHarmonicTerm b),
    Nat.sum_divisors_prime_pow hp, sum_congr rfl hterm]
  rcases k with _ | _ | _ | k
  · simp [selbergTerm, mobiusHarmonicTerm_apply]
  · simp [Finset.sum_range_succ, selbergTerm, mobiusHarmonicTerm_apply,
      moebius_apply_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le, localResidual]
    field_simp; ring
  · simp [Finset.sum_range_succ, selbergTerm, mobiusHarmonicTerm_apply, hμ 2 le_rfl,
      moebius_apply_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le, localResidual]
  · simp only [Nat.succ_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    apply sum_eq_zero
    intro i hi
    have hi' : i ≤ k + 3 := by simpa using hi
    by_cases h : 2 ≤ i
    · simp [selbergTerm, hμ i h]
    · have hk : 2 ≤ k + 3 - i := by omega
      simp [mobiusHarmonicTerm_apply, hμ _ hk]

private lemma localResidual_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ localResidual p := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))

private lemma localResidual_le {p : ℕ} (hp : p.Prime) :
    2 * localResidual p ≤ 4 / (p : ℝ)^2 := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p : ℝ) := by linarith
  rw [localResidual, mul_one_div]
  apply (div_le_div_iff₀ (mul_pos hp₀ (by linarith)) (sq_pos_of_pos hp₀)).2
  nlinarith only [mul_nonneg hp₀.le (sub_nonneg.mpr hp₂)]

private lemma residual_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk : k ∉ range 3) :
    residual (p ^ k) = 0 := by
  have hk' : 3 ≤ k := not_lt.mp (fun h => hk (mem_range.mpr h))
  rw [residual_prime_pow hp, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma residual_summable_norm : Summable (fun n => ‖residual n‖) := by
  let v : ℕ → ℝ := fun p => 4 / (p : ℝ)^2
  let u : ℕ → ℝ := fun k => if k ∈ Icc 1 2 then 1 else 0
  let b : ℕ × ℕ → ℝ := fun z => v z.1 * u z.2
  have hv : Summable v := by
    simp only [v, div_eq_mul_inv]
    exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).mul_left 4
  have hu : Summable u :=
    summable_of_ne_finset_zero (s := Icc 1 2) fun k hk => if_neg hk
  have hv₀ : 0 ≤ v := fun p => by dsimp [v]; positivity
  have hu₀ : 0 ≤ u := fun k => by dsimp [u]; split_ifs <;> norm_num
  have hb : Summable b := hv.mul_of_nonneg hu hv₀ hu₀
  have hb₀ (z : ℕ × ℕ) : 0 ≤ b z := mul_nonneg (hv₀ z.1) (hu₀ z.2)
  let s (n : ℕ) : Finset (ℕ × ℕ) := n.primeFactors.image (fun p => (p, n.factorization p))
  have hpair (n : ℕ) : Function.Injective (fun p => (p, n.factorization p)) :=
    fun _ _ h => congrArg Prod.fst h
  have hrecover {n : ℕ} (hn : n ≠ 0) : (∏ z ∈ s n, z.1 ^ z.2) = n := by
    rw [show s n = _ from rfl, prod_image (hpair n).injOn]
    exact Nat.prod_factorization_pow_eq_self hn
  have hs : Function.Injective (fun n => s (n + 1)) := by
    intro n m he
    have hnm : n + 1 = m + 1 := (hrecover (Nat.succ_ne_zero n)).symm.trans
      ((congrArg (fun t : Finset (ℕ × ℕ) => ∏ z ∈ t, z.1 ^ z.2) he).trans
        (hrecover (Nat.succ_ne_zero m)))
    exact Nat.add_right_cancel hnm
  apply (summable_nat_add_iff (f := fun n => ‖residual n‖) 1).mp
  refine ((summable_finsetProd_of_summable_nonneg hb₀ hb).comp_injective hs).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  change ‖residual (n + 1)‖ ≤ ∏ z ∈ s (n + 1), b z
  rw [IsMultiplicative.multiplicative_factorization _ residual_multiplicative (Nat.succ_ne_zero n),
    Finsupp.prod, Nat.support_factorization, norm_prod, show s (n + 1) = _ from rfl,
    prod_image (hpair (n + 1)).injOn]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hk : (n + 1).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hloc : localResidual p ≤ v p :=
    (show localResidual p ≤ 2 * localResidual p by
      linarith only [localResidual_nonneg hprime]).trans (localResidual_le hprime)
  rw [residual_prime_pow hprime, if_neg hk]
  dsimp [b, u]
  split_ifs <;> simp_all [mem_Icc, abs_of_nonneg (localResidual_nonneg hprime)]
  exact hv₀ p

private lemma residual_tsum : ∑' d, residual d = 1 := by
  rw [← residual_multiplicative.eulerProduct_tprod residual_summable_norm]
  have hlocal (p : Nat.Primes) : ∑' k : ℕ, residual (p.val ^ k) = 1 := by
    rw [tsum_eq_sum (s := range 3) (fun _ hk => residual_pow_eq_zero p.property hk)]
    simp [sum_range_succ, residual_prime_pow p.property]
  simp [hlocal]

private lemma selbergG_convolution (Q : ℕ) :
    selbergG Q = ∑ d ∈ Icc 1 Q, residual d * (harmonic (Q / d) : ℝ) := by
  calc
    selbergG Q = ∑ n ∈ Icc 1 Q, ∑ p ∈ n.divisorsAntidiagonal,
        residual p.1 * harmonicTerm p.2 := by
      unfold selbergG
      exact sum_congr rfl fun n _ => congrArg (fun a : ArithmeticFunction ℝ => a n)
        residual_mul_harmonic.symm
    _ = ∑ d ∈ Icc 1 Q, ∑ m ∈ Icc 1 (Q / d), residual d * harmonicTerm m := by
      rw [sum_sigma' (Icc 1 Q) Nat.divisorsAntidiagonal (fun _ p => residual p.1 * harmonicTerm p.2),
        sum_sigma' (Icc 1 Q) (fun d => Icc 1 (Q / d)) (fun d m => residual d * harmonicTerm m)]
      refine sum_bij (fun a _ => ⟨a.2.1, a.2.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨n, d, m⟩ ha
        obtain ⟨hn, hdm⟩ := mem_sigma.mp ha
        obtain ⟨hprod, hn₀⟩ := Nat.mem_divisorsAntidiagonal.mp hdm
        change d * m = n at hprod
        change n ≠ 0 at hn₀
        change n ∈ Icc 1 Q at hn
        subst n
        obtain ⟨hn₁, hnQ⟩ := mem_Icc.mp hn
        have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn₀)
        have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn₀)
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd, (Nat.le_of_dvd hn₁ (dvd_mul_right _ _)).trans hnQ⟩,
          mem_Icc.mpr ⟨hm, (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hnQ)⟩⟩
      · rintro ⟨n, d, m⟩ ha ⟨n', d', m'⟩ ha' he
        have h := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).2).1
        have h' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha').2).1
        change d * m = n at h
        change d' * m' = n' at h'
        have hd : d = d' := congrArg Sigma.fst he
        have hm : m = m' := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
        subst d' m' n n'
        rfl
      · rintro ⟨d, m⟩ ha
        obtain ⟨hd, hm⟩ := mem_sigma.mp ha
        obtain ⟨hd₀, _⟩ := mem_Icc.mp hd
        obtain ⟨hm₀, hmQ⟩ := mem_Icc.mp hm
        have hprod : 0 < d * m := Nat.mul_pos hd₀ hm₀
        refine ⟨⟨d * m, d, m⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hprod, ?_⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod.ne'⟩⟩, rfl⟩
        simpa [mul_comm] using (Nat.le_div_iff_mul_le hd₀).mp hmQ
      · intros
        rfl
    _ = _ := by
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_sum, harmonic_eq_sum_Icc]
      push_cast
      rfl

private lemma harmonic_div_le (Q d : ℕ) :
    (harmonic (Q / d) : ℝ) ≤ 1 + Real.log Q := by
  calc
    _ ≤ (harmonic Q : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ hm => mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩)
        (fun _ _ _ => by positivity)
    _ ≤ _ := harmonic_le_one_add_log _

private lemma harmonic_div_tendsto {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun Q : ℕ => (harmonic (Q / d) : ℝ) / Real.log Q) atTop (𝓝 1) := by
  have hlog : Tendsto (fun Q : ℕ => Real.log Q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim (c : ℝ) : Tendsto (fun Q : ℕ => 1 + c / Real.log Q) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := c)).div_atTop hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-Real.log d)) (hlim 1) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with Q hQ
    have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
    have hQ₀ : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hdiv : (Q : ℝ) / d ≤ ((Q / d + 1 : ℕ) : ℝ) := by
      apply (div_le_iff₀ hd₀).mpr
      have h := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd)).mp
        (Nat.lt_succ_self (Q / d))
      exact_mod_cast h.le
    have hlower : Real.log Q - Real.log d ≤ (harmonic (Q / d) : ℝ) := by
      rw [← Real.log_div hQ₀ hd₀.ne']
      exact (Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) hd₀) hdiv).trans
        (log_add_one_le_harmonic _)
    calc
      _ = (Real.log Q - Real.log d) / Real.log Q := by
        rw [sub_div, div_self hlogQ.ne', neg_div, sub_eq_add_neg]
      _ ≤ _ := (div_le_div_iff_of_pos_right hlogQ).mpr hlower
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with Q hQ
    have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
    calc
      _ ≤ (Real.log Q + 1) / Real.log Q :=
        (div_le_div_iff_of_pos_right hlogQ).mpr (by linarith [harmonic_div_le Q d])
      _ = _ := by rw [add_div, div_self hlogQ.ne']

lemma selbergG_div_log :
    Tendsto (fun Q : ℕ => selbergG Q / Real.log Q) atTop (𝓝 1) := by
  have hpoint (d : ℕ) : Tendsto
      (fun Q : ℕ => residual d * ((harmonic (Q / d) : ℝ) / Real.log Q))
      atTop (𝓝 (residual d)) := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · simpa using (harmonic_div_tendsto hd).const_mul (residual d)
  have hlog : Tendsto (fun Q : ℕ => Real.log Q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := tendsto_tsum_of_dominated_convergence (residual_summable_norm.mul_right 2) hpoint
    (show ∀ᶠ Q : ℕ in atTop, ∀ d, ‖residual d *
        ((harmonic (Q / d) : ℝ) / Real.log Q)‖ ≤ ‖residual d‖ * 2 by
      filter_upwards [hlog.eventually_ge_atTop 1] with Q hQ
      intro d
      have hh : 0 ≤ (harmonic (Q / d) : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        exact sum_nonneg fun _ _ => by positivity
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg hh (by linarith))]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (div_le_iff₀ (show 0 < Real.log Q by linarith)).mpr (by linarith [harmonic_div_le Q d]))
  rw [residual_tsum] at ht
  apply ht.congr
  intro Q
  rw [tsum_eq_sum (s := Icc 1 Q)]
  · rw [selbergG_convolution, sum_div]
    exact sum_congr rfl fun _ _ => by rw [mul_div_assoc]
  · intro d hd
    rcases eq_or_ne d 0 with rfl | hd₀
    · simp
    have hQd : Q < d := by
      by_contra! h
      exact hd (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd₀, h⟩)
    simp [Nat.div_eq_of_lt hQd]

end
end Goldbach.LinnikPairs
