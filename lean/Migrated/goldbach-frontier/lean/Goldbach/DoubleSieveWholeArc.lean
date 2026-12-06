import Goldbach.DoubleSieveDefs
import Goldbach.SieveRangeShellAuxArcs

/-! # Double sieve · A2: the unit density of `q` and the model on the major arc of `q`

For `α = a/q + β`, `gcd(a, q) = 1`, both prefix sums have the same main term
`μ(q)/φ(q) · ∑_{n ≤ N} e(nβ)`, uniformly in the prefix length `N`:

* `unit_arc_main`: the unit density `(q/φ(q)) 1_{(n,q)=1}` is itself a divisor model with weights
  `(q/φ(q)) μ(l)`, `l ∣ q`. In its Möbius expansion (`unit_expansion`, copied from
  `PowerSavingRankRangeAuxUnit`) the proper divisors `l` give geometric sums of size `≤ 2q`
  (`ModelMajor.norm_major_not_dvd` with the cutoff `q`), and `l = q` gives the main term up to
  `π + 1` (`ModelMajor.norm_major_dvd`). Error `≤ (q/φ(q)) (2q τ(q) + π + 1) ≤ 7 q³`.
* `model_arc_main`: `modelMajorArcBoundSharp` at the cutoff `R₀ ≥ q`. Error `≤ 9 C L³ R₀`.
* `prefix_arc_le`: the difference of the two prefix sums on a Dirichlet arc with `q ≤ R₀`.

This is the pointwise comparison of PLAN Lemma W4, with the step equal to the denominator of the
arc itself (so no sub-denominator `q'' ∣ q` occurs). -/

namespace Goldbach

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

namespace DsA2

/-- The Möbius function as a complex number. -/
abbrev mobius (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

lemma mobius_indicator {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ l ∈ d.divisors.filter (fun l => l ∣ n), mobius l =
      if n.Coprime d then 1 else 0 := by
  have hset : d.divisors.filter (fun l => l ∣ n) = (Nat.gcd n d).divisors := by
    ext l
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    simp [hd.ne', (Nat.gcd_pos_of_pos_right n hd).ne', and_comm]
  rw [hset, ← Int.cast_sum, ModelCount.sum_moebius_divisors]
  simp [Nat.Coprime]

/-- Möbius expansion of the prefix sums of the unit density. -/
lemma unit_expansion {d : ℕ} (hd : 0 < d) (hi : ℕ) (α : ℝ) :
    expSum (unitDensity d) hi α = ((d : ℂ) / d.totient) *
      ∑ l ∈ d.divisors, mobius l * ∑ k ∈ Icc 1 (hi / l), e (((l * k : ℕ) : ℝ) * α) := by
  have hterm (n : ℕ) : unitDensity d n * e ((n : ℝ) * α) = ((d : ℂ) / d.totient) *
      ∑ l ∈ d.divisors, if l ∣ n then mobius l * e ((n : ℝ) * α) else 0 := by
    rw [← sum_filter, ← sum_mul, mobius_indicator hd]
    unfold unitDensity
    split_ifs <;> simp
  simp only [expSum, hterm]
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl₀ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hl) hd
  rw [← sum_filter, ← mul_sum, ModelMajor.sum_filter_dvd_Icc _ _ hl₀]

/-- A proper divisor `l` of `q`: the geometric sum over the multiples of `l` on the arc of `q`. -/
lemma proper_divisor_sum_le {q a l : ℕ} (hq : 0 < q) (hcop : a.Coprime q)
    (hl : l ∈ q.properDivisors) {β : ℝ} (hβ : |β| ≤ 1 / (2 * (q : ℝ) * q)) (K : ℕ) :
    ‖∑ k ∈ Icc 1 K, e (((l * k : ℕ) : ℝ) * ((a : ℝ) / q + β))‖ ≤ 2 * (q : ℝ) := by
  obtain ⟨hlq, hlt⟩ := Nat.mem_properDivisors.mp hl
  have hl1 : 1 ≤ l := Nat.pos_of_dvd_of_pos hlq hq
  have hnd : ¬ q ∣ l := fun h => absurd (Nat.le_of_dvd hl1 h) (by omega)
  refine (ModelMajor.norm_major_not_dvd q q a l K β hq hcop hl1 hlt.le hnd hβ).trans ?_
  have hrq : l * a % q < q := Nat.mod_lt _ hq
  have hr0 : 0 < l * a % q := by
    rcases Nat.eq_zero_or_pos (l * a % q) with h0 | h0
    · exact absurd ((Nat.Coprime.symm hcop).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)) hnd
    · exact h0
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hR1 : (1 : ℝ) ≤ ((l * a % q : ℕ) : ℝ) := Nat.one_le_cast.mpr hr0
  have hR2 : (1 : ℝ) ≤ (q : ℝ) - ((l * a % q : ℕ) : ℝ) := by
    have h : ((l * a % q + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hrq)
    push_cast at h
    linarith
  have h1 : (q : ℝ) / ((l * a % q : ℕ) : ℝ) ≤ q := div_le_self hqpos.le hR1
  have h2 : (q : ℝ) / ((q : ℝ) - ((l * a % q : ℕ) : ℝ)) ≤ q := div_le_self hqpos.le hR2
  linarith

/-- The unit density of `q` on the major arc of `q`: main term `μ(q)/φ(q) ∑_{n ≤ N} e(nβ)`,
error `≤ 7 q³`, uniformly in `N`. -/
lemma unit_arc_main {q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q) {β : ℝ}
    (hβ : |β| ≤ 1 / (2 * (q : ℝ) * q)) (N : ℕ) :
    ‖expSum (unitDensity q) N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
      7 * (q : ℝ) ^ 3 := by
  have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hφ : 0 < q.totient := Nat.totient_pos.mpr hq
  have hφr : (1 : ℝ) ≤ (q.totient : ℝ) := Nat.one_le_cast.mpr hφ
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hφc : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφ.ne'
  let T (l : ℕ) : ℂ := ∑ k ∈ Icc 1 (N / l), e (((l * k : ℕ) : ℝ) * ((a : ℝ) / q + β))
  let G : ℂ := expSum (fun _ => 1) N β
  let c : ℂ := ((1 / (q : ℝ) : ℝ) : ℂ)
  -- the divisor `q`
  have hdβ : |(q : ℝ) * β| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hqr]
    calc (q : ℝ) * |β| ≤ (q : ℝ) * (1 / (2 * (q : ℝ) * q)) :=
          mul_le_mul_of_nonneg_left hβ hqr.le
      _ = 1 / (2 * (q : ℝ)) := by field_simp
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hTq : ‖T q - c * G‖ ≤ Real.pi + 1 := by
    have h := ModelMajor.norm_major_dvd 1 q q a N β hq hq (dvd_refl q) hdβ
    rwa [Complex.ofReal_one, one_mul, abs_one, one_mul] at h
  -- the proper divisors
  have hTl : ∀ l ∈ q.properDivisors, ‖mobius l * T l‖ ≤ 2 * (q : ℝ) := by
    intro l hl
    rw [norm_mul, Complex.norm_intCast]
    exact (mul_le_mul (Progression.abs_muR_le_one l)
      (proper_divisor_sum_le hq hcop hl hβ (N / l)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  have hcard : ((q.properDivisors.card : ℕ) : ℝ) ≤ (q : ℝ) :=
    Nat.cast_le.mpr ((card_le_card Nat.properDivisors_subset_divisors).trans
      (Nat.card_divisors_le_self q))
  have hexp : expSum (unitDensity q) N ((a : ℝ) / q + β) = ((q : ℂ) / q.totient) *
      (∑ l ∈ q.properDivisors, mobius l * T l + mobius q * T q) := by
    rw [unit_expansion hq, ← Nat.insert_self_properDivisors hq.ne',
      sum_insert Nat.self_notMem_properDivisors, add_comm]
  have hmain : muOverPhi q * G = ((q : ℂ) / q.totient) * (mobius q * (c * G)) := by
    simp only [muOverPhi, c, mobius]
    push_cast
    field_simp
  have hrewrite : expSum (unitDensity q) N ((a : ℝ) / q + β) - muOverPhi q * G =
      ((q : ℂ) / q.totient) *
        (∑ l ∈ q.properDivisors, mobius l * T l + mobius q * (T q - c * G)) := by
    rw [hexp, hmain]
    ring
  have hmq : ‖mobius q‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact Progression.abs_muR_le_one q
  have hinner : ‖∑ l ∈ q.properDivisors, mobius l * T l + mobius q * (T q - c * G)‖ ≤
      (q : ℝ) * (2 * (q : ℝ)) + (Real.pi + 1) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ l ∈ q.properDivisors, mobius l * T l‖
          ≤ ∑ l ∈ q.properDivisors, ‖mobius l * T l‖ := norm_sum_le _ _
        _ ≤ ∑ _l ∈ q.properDivisors, 2 * (q : ℝ) := sum_le_sum hTl
        _ = (q.properDivisors.card : ℝ) * (2 * (q : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    · rw [norm_mul]
      calc ‖mobius q‖ * ‖T q - c * G‖ ≤ 1 * (Real.pi + 1) :=
            mul_le_mul hmq hTq (norm_nonneg _) zero_le_one
        _ = Real.pi + 1 := one_mul _
  have hscale : (q : ℝ) / (q.totient : ℝ) ≤ (q : ℝ) := div_le_self hqr.le hφr
  have hpi : Real.pi + 1 ≤ 5 := by linarith only [Real.pi_le_four]
  change ‖expSum (unitDensity q) N ((a : ℝ) / q + β) - muOverPhi q * G‖ ≤ 7 * (q : ℝ) ^ 3
  rw [hrewrite, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc (q : ℝ) / (q.totient : ℝ) *
        ‖∑ l ∈ q.properDivisors, mobius l * T l + mobius q * (T q - c * G)‖
      ≤ (q : ℝ) * ((q : ℝ) * (2 * (q : ℝ)) + 5) :=
        mul_le_mul hscale (hinner.trans (by linarith only [hpi])) (norm_nonneg _) hqr.le
    _ ≤ 7 * (q : ℝ) ^ 3 := by
        have h1 : (q : ℝ) ≤ (q : ℝ) ^ 3 := by
          calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (q : ℝ) ^ 3 := pow_le_pow_right₀ hq1 (by norm_num)
        nlinarith only [h1]

/-- The model with cutoff `R₀` on the major arc of `q ≤ R₀`: the same main term,
error `≤ C L³ R₀`, uniformly in `N`. -/
lemma model_arc_main :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (p : SRParams), 1 ≤ X → ∀ (q a N : ℕ) (β : ℝ), 0 < q →
      q ≤ srR₀ X p → a.Coprime q → 1 ≤ N → |β| ≤ 1 / (2 * (q : ℝ) * srR₀ X p) →
      ‖expSum (model (srR₀ X p)) N ((a : ℝ) / q + β) -
          muOverPhi q * expSum (fun _ => 1) N β‖ ≤ C * L X ^ 3 * (srR₀ X p : ℝ) := by
  obtain ⟨C, hC, hModel⟩ := modelMajorArcBoundSharp
  refine ⟨9 * C, by positivity, ?_⟩
  intro X p hX q a N β hq hqR hcop hN hβ
  have hR := cutoff_pos hX p
  have h := hModel (srR₀ X p) q a N β (weightBound (srR₀ X p)) hR hq hcop hN
    (ps_model_weights_of _ hR).1 hβ
  rw [if_pos hqR] at h
  refine h.trans ?_
  have hW := cutoff_weight_le hX p
  have hlogR := cutoff_log_le hX p
  have hL := one_le_L hX
  have hqr : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hqR' : (q : ℝ) ≤ (srR₀ X p : ℝ) := Nat.cast_le.mpr hqR
  have hR0 : (0 : ℝ) ≤ (srR₀ X p : ℝ) := Nat.cast_nonneg _
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hlogq : 1 + Real.log (q : ℝ) ≤ L X :=
    (add_le_add_right (Real.log_le_log (by linarith) hqR') 1).trans hlogR
  have hbr : (srR₀ X p : ℝ) / q + ((srR₀ X p : ℝ) + q) * (1 + Real.log q) ≤
      3 * L X * (srR₀ X p : ℝ) := by
    have h1 : (srR₀ X p : ℝ) / q ≤ (srR₀ X p : ℝ) := div_le_self hR0 hqr
    have h2 : ((srR₀ X p : ℝ) + q) * (1 + Real.log q) ≤ (2 * (srR₀ X p : ℝ)) * L X :=
      mul_le_mul (by linarith) hlogq (by linarith) (by linarith)
    nlinarith [mul_nonneg hR0 (sub_nonneg.mpr hL)]
  have hWB : 0 ≤ weightBound (srR₀ X p) := by unfold weightBound; positivity
  calc C * weightBound (srR₀ X p) *
        ((srR₀ X p : ℝ) / q + ((srR₀ X p : ℝ) + q) * (1 + Real.log q))
      ≤ C * (3 * L X ^ 2) * (3 * L X * (srR₀ X p : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW hC.le) hbr
          (add_nonneg (div_nonneg hR0 (by linarith)) (mul_nonneg (by linarith) (by linarith)))
          (by positivity)
    _ = 9 * C * L X ^ 3 * (srR₀ X p : ℝ) := by ring

/-- On a Dirichlet arc whose denominator `q` is at most the model cutoff, the prefix sums of the
unit density of `q` and of the model differ by at most `7 q³ + C L³ R₀`. -/
lemma prefix_arc_le :
    ∃ C : ℝ, 0 < C ∧ ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d → d.q ≤ srR₀ X p → ∀ N : ℕ, 1 ≤ N →
      ‖expSum (unitDensity d.q) N α - expSum (model (srR₀ X p)) N α‖ ≤
        7 * (d.q : ℝ) ^ 3 + C * L X ^ 3 * (srR₀ X p : ℝ) := by
  obtain ⟨C, hC, hModel⟩ := model_arc_main
  obtain ⟨X₁, hX₁, hBudget⟩ := ps_log_budget_of 2 (1 / 4) 0 (by norm_num)
  refine ⟨C, hC, fun p => ⟨X₁, hX₁, ?_⟩⟩
  intro X hX α d hd hqR N hN
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  have hq : (1 : ℝ) ≤ (d.q : ℝ) := Nat.one_le_cast.mpr hd.1
  have hR := cutoff_pos hX1 p
  have hRr : (1 : ℝ) ≤ (srR₀ X p : ℝ) := Nat.one_le_cast.mpr hR
  have hQlt : Real.sqrt (x X) < (Q X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBudget' : 2 ≤ x X ^ (1 / 4 : ℝ) := by simpa using hBudget X hX
  have htwice : 2 * (srR₀ X p : ℝ) ≤ (Q X : ℝ) + 1 := calc
    _ ≤ x X ^ (1 / 4 : ℝ) * x X ^ (1 / 4 : ℝ) :=
      mul_le_mul hBudget' (cutoff_le_quarter hX1 p) (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    _ = Real.sqrt (x X) := by rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]; norm_num
    _ ≤ _ := hQlt.le
  have hβ : |d.β| ≤ 1 / (2 * (d.q : ℝ) * srR₀ X p) := by
    refine hd.2.2.2.1.trans (one_div_le_one_div_of_le (by positivity) ?_)
    calc
      _ = (2 * (srR₀ X p : ℝ)) * d.q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htwice (Nat.cast_nonneg _)
  have hβ' : |d.β| ≤ 1 / (2 * (d.q : ℝ) * d.q) :=
    hβ.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqR) (by positivity)))
  rw [hd.2.2.2.2, Exc.expSum_add_int, Exc.expSum_add_int]
  have hu := unit_arc_main hd.1 hd.2.2.1 hβ' N
  have hm := hModel X p hX1 d.q d.num N d.β hd.1 hqR hd.2.2.1 hN hβ
  calc ‖expSum (unitDensity d.q) N ((d.num : ℝ) / d.q + d.β) -
        expSum (model (srR₀ X p)) N ((d.num : ℝ) / d.q + d.β)‖
      = ‖(expSum (unitDensity d.q) N ((d.num : ℝ) / d.q + d.β) -
            muOverPhi d.q * expSum (fun _ => 1) N d.β) -
          (expSum (model (srR₀ X p)) N ((d.num : ℝ) / d.q + d.β) -
            muOverPhi d.q * expSum (fun _ => 1) N d.β)‖ := by
        congr 1
        ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hu hm)

end DsA2

end

end Goldbach
