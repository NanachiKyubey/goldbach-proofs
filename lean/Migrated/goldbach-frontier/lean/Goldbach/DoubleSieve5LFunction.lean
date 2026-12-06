import Goldbach.DoubleSieve5LFunctionAuxLocal
import Goldbach.DoubleSieve5LFunctionAuxInterp
import Goldbach.HeathBrownAuxDivisors

/-! Subpower estimates for Dirichlet L-functions in a fixed strip to the
right of the critical line. -/

open Complex DirichletCharacter

namespace Goldbach
namespace DS5LFunction

private theorem norm_line_two_sub_le (s : ℂ) (hl : 1 / 2 ≤ s.re) (hr : s.re ≤ 2)
    (h : 1 / 10 ≤ ‖s - 1‖) :
    ‖2 + (s.im : ℂ) * I - 1‖ ≤ 16 * ‖s - 1‖ := by
  let w : ℂ := 2 + (s.im : ℂ) * I
  have hw : w - s = ((2 - s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [w, sub_re, sub_im]
  calc
    ‖w - 1‖ = ‖(w - s) + (s - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖w - s‖ + ‖s - 1‖ := norm_add_le _ _
    _ = 2 - s.re + ‖s - 1‖ := by rw [hw, Complex.norm_of_nonneg (sub_nonneg.mpr hr)]
    _ ≤ _ := by linarith

private theorem primitive_lFunction_subpower (H : DirichletLZerosOnLine)
    {κ ε : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ s : ℂ, 1 / 2 + κ ≤ s.re → s.re ≤ 2 →
        (χ ≠ 1 ∨ 1 / 10 ≤ ‖s - 1‖) →
        ‖LFunction χ s‖ ≤ C * ((q : ℝ) * (|s.im| + 2)) ^ ε := by
  obtain ⟨A, hA, hlocal⟩ := regularL_logDeriv_bound H (δ := κ / 2) (by linarith) (by linarith)
  obtain ⟨B, hB, hright⟩ := regularL_logDeriv_line_two H
  obtain ⟨D, hD, hbase⟩ := lFunction_line_two
  let J : ℝ := 4 * (2 * A + B + 1)
  have hJ : 0 < J := by dsimp [J]; positivity
  obtain ⟨C, hC, hsub⟩ := exp_log_rpow_subpower (A := J) (a := 1 - κ / 4) hJ.le
    (by linarith) (by linarith) hε
  refine ⟨16 * D * C, by positivity, fun q _ χ hχ s hl hr hp => ?_⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let w : ℂ := 2 + (s.im : ℂ) * I
  let Q : ℝ := q * (|s.im| + 2)
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [abs_nonneg s.im]
  have hdiff := differentiable_regularL χ
  have hanalytic (z : ℂ) (hz : 1 / 2 < z.re) :
      DifferentiableAt ℂ (logDeriv (regularL χ)) z :=
    ((hdiff.analyticAt z).deriv.differentiableAt).div (hdiff z) (regularL_ne_zero H χ hz)
  have hlocal' (z : ℂ) (hz : 1 / 2 + κ ≤ z.re) (hz' : z.re ≤ 2) :
      ‖logDeriv (regularL χ) z‖ ≤
        (J / 2) * (1 + Real.log ((q : ℝ) * (|z.im| + 2))) ^ (1 - κ / 4) := by
    convert interpolate_logDeriv hq hκ hκ' hA hB (hlocal q χ hχ) (hright q χ) hanalytic hz hz'
      using 1
    dsimp [J]
    ring
  have hw2 : w.re = 2 := by simp [w]
  have hsw := log_norm_compare (f := regularL χ) (A := J / 2 * (1 + Real.log Q) ^ (1 - κ / 4)) hr
    (fun u _ => hdiff _) (fun u hu => regularL_ne_zero H χ (by simp; linarith [hu.1]))
    (fun u hu => by
      have hu' : 1 / 2 + κ ≤ u := hl.trans hu.1
      have hure : ((u : ℂ) + (s.im : ℂ) * I).re = u := by simp
      simpa [Q] using hlocal' (u + (s.im : ℂ) * I) (hure.symm ▸ hu') (hure.symm ▸ hu.2))
  have he := (hsub Q hQ)
  have hL : Real.log ‖regularL χ s‖ ≤ Real.log ‖regularL χ w‖ +
      J * (1 + Real.log Q) ^ (1 - κ / 4) := by
    have hn : 0 ≤ J / 2 * (1 + Real.log Q) ^ (1 - κ / 4) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Real.log_nonneg hQ]) _)
    have hdist : 2 - s.re ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left hdist hn
    dsimp [w] at hsw ⊢
    linarith
  have hnorm : ‖regularL χ s‖ ≤ ‖regularL χ w‖ * (C * Q ^ ε) := by
    have hs0 := norm_pos_iff.mpr (regularL_ne_zero H χ (by linarith : 1 / 2 < s.re))
    have hw0 := norm_pos_iff.mpr (regularL_ne_zero H χ (by rw [hw2]; norm_num))
    calc
      _ = Real.exp (Real.log ‖regularL χ s‖) := (Real.exp_log hs0).symm
      _ ≤ _ := Real.exp_le_exp.mpr hL
      _ = ‖regularL χ w‖ * Real.exp (J * (1 + Real.log Q) ^ (1 - κ / 4)) := by
        rw [Real.exp_add, Real.exp_log hw0]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (norm_nonneg _)
  by_cases hχ1 : χ = 1
  · have hs1 : s ≠ 1 := by
      intro e
      have := hp.resolve_left (fun h => h hχ1)
      subst s
      norm_num at this
    have hw1 : w ≠ 1 := fun e => by rw [e] at hw2; norm_num at hw2
    rw [regularL, if_pos hχ1, LFunctionTrivChar₁, Function.update_of_ne hs1,
      Function.update_of_ne hw1, norm_mul, norm_mul] at hnorm
    have hratio := norm_line_two_sub_le s (by linarith) hr (hp.resolve_left (fun h => h hχ1))
    have hwB := hbase q χ w hw2
    have hspos : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
    apply le_of_mul_le_mul_left ?_ hspos
    calc
      ‖s - 1‖ * ‖LFunction χ s‖ ≤ (‖w - 1‖ * ‖LFunction χ w‖) * (C * Q ^ ε) := by
        simpa only [hχ1] using hnorm
      _ ≤ ((16 * ‖s - 1‖) * D) * (C * Q ^ ε) := by gcongr
      _ = _ := by ring
  · rw [regularL, if_neg hχ1] at hnorm
    calc
      _ ≤ D * (C * Q ^ ε) :=
        hnorm.trans (mul_le_mul_of_nonneg_right (hbase q χ w hw2) (by positivity))
      _ ≤ (16 * D * C) * Q ^ ε := by
        rw [show 16 * D * C * Q ^ ε = 16 * (D * (C * Q ^ ε)) by ring]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem card_divisors_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hk' : (k : ℝ)⁻¹ ≤ ε := by
    rw [inv_eq_one_div, div_le_iff₀ hkpos]
    exact (le_of_lt ((div_lt_iff₀ hε).mp hk)).trans_eq (mul_comm _ _)
  obtain ⟨C, hC, hpow⟩ := card_divisors_pow_le k
  refine ⟨C ^ (k : ℝ)⁻¹, Real.rpow_pos_of_pos hC _, fun q hq => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  calc
    (q.divisors.card : ℝ) = ((q.divisors.card : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by positivity) (Nat.cast_pos.mp hkpos).ne').symm
    _ ≤ (C * q) ^ (k : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (hpow q hq.ne') (by positivity)
    _ = C ^ (k : ℝ)⁻¹ * (q : ℝ) ^ (k : ℝ)⁻¹ := Real.mul_rpow hC.le (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hk') (by positivity)

private theorem euler_product_norm_le {m q : ℕ} [NeZero m] [NeZero q]
    (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - χ (p : ZMod m) * (p : ℂ) ^ (-s))‖ ≤ q.divisors.card := by
  rw [Nat.card_divisors (NeZero.ne q), Nat.cast_prod, norm_prod]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  have hpow : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_mem_primeFactors hp), neg_re, ← Real.rpow_zero (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (neg_nonpos.mpr hs)
  have hfactor : 1 ≤ q.factorization p := by
    apply Nat.pos_of_ne_zero
    rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
  calc
    ‖1 - χ (p : ZMod m) * (p : ℂ) ^ (-s)‖ ≤ 1 + ‖χ (p : ZMod m)‖ * ‖(p : ℂ) ^ (-s)‖ := by
      simpa only [norm_one, _root_.norm_mul] using norm_sub_le (1 : ℂ) (χ (p : ZMod m) * (p : ℂ) ^ (-s))
    _ ≤ 2 := by
      have h := mul_le_mul (χ.norm_le_one (p : ZMod m)) hpow (norm_nonneg _) zero_le_one
      linarith
    _ ≤ _ := by exact_mod_cast (show 2 ≤ q.factorization p + 1 by omega)

end DS5LFunction

open DS5LFunction in
/-- Under Dirichlet GRH, uniformly in the modulus and height on a fixed
strip to the right of the critical line, with a fixed exclusion at the principal pole. -/
theorem ds5_lfunction_subpower (H : DirichletLZerosOnLine) (κ ε : ℝ)
    (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 + κ ≤ s.re → s.re ≤ 2 → (χ ≠ 1 ∨ 1 / 10 ≤ ‖s - 1‖) →
      ‖LFunction χ s‖ ≤ C * ((q : ℝ) * (|s.im| + 2)) ^ ε := by
  obtain ⟨A, hA, hprim⟩ := DS5LFunction.primitive_lFunction_subpower H hκ hκ' (show 0 < ε / 2 by positivity)
  obtain ⟨D, hD, hdiv⟩ := DS5LFunction.card_divisors_subpower (show 0 < ε / 2 by positivity)
  refine ⟨A * D, by positivity, fun q _ χ s hl hr hp => ?_⟩
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hcq : (χ.conductor : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq0 χ.conductor_dvd_level
  have hprincipal : χ.primitiveCharacter = 1 → χ = 1 := fun h =>
    (changeLevel_eq_one_iff χ.conductor_dvd_level).mpr h ▸ χ.changeLevel_primitiveCharacter.symm
  have hp' : χ.primitiveCharacter ≠ 1 ∨ 1 / 10 ≤ ‖s - 1‖ :=
    hp.imp (fun h hc => h (hprincipal hc)) id
  have hhol : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := hp'.imp id (fun h hs => by
    subst s
    norm_num at h)
  have hchange := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hhol
  rw [χ.changeLevel_primitiveCharacter] at hchange
  let Q : ℝ := q * (|s.im| + 2)
  have hQ : (q : ℝ) ≤ Q := by
    simpa [Q] using le_mul_of_one_le_right (Nat.cast_nonneg q) (by linarith [abs_nonneg s.im] :
      1 ≤ |s.im| + 2)
  have hL := hprim χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hl hr hp'
  rw [hchange, norm_mul]
  calc
    _ ≤ (A * Q ^ (ε / 2)) * (D * Q ^ (ε / 2)) := by
      apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
      · exact hL.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_right hcq (by positivity)) (by positivity)) hA.le)
      · exact (DS5LFunction.euler_product_norm_le χ.primitiveCharacter (by linarith)).trans
          ((hdiv q hq0).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg q) hQ (by positivity)) hD.le))
    _ = (A * D) * Q ^ ε := by
      rw [show ε = ε / 2 + ε / 2 by ring, Real.rpow_add (by positivity : 0 < Q)]
      ring_nf

end Goldbach
