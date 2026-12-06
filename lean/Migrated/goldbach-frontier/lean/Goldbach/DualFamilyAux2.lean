import Goldbach.MajorArcGRHAux

/-!
# Goldbach.DualFamilyAux2

The number-theoretic side of the dual-family exceptional set (`Goldbach.DualFamily`).

* `nuF N a`: the weight `ν`, equal to `log p` when the least residue `p = a.val < N` is prime;
* `Sch N χ = ∑_{x ∈ (ZMod N)ˣ} ν(x) χ(x)`;
* `Sch_eq`: `S_χ` as a sum over the primes `p < N` (units correspond to residues coprime to `N`,
  and characters vanish off the units);
* `prime_power_part_le`: removal of the prime powers, from Mathlib's `Chebyshev.psi_sub_theta_le`;
* `Sch_sub_main_le`: from the abstract bound `CharSumBound K` (supplied by the Riemann hypothesis
  for Dirichlet L-functions in `Goldbach.MajorArcGRH`), `|S_χ − [χ = 1](N − 1)| ≤ (9K+2)√N log² N`;
* `exists_N0`: the elementary fact `K √N log² N + 1 ≤ N/4` for large `N`.

Everything is unconditional; the hypothesis `CharSumBound K` is an explicit argument.
-/

namespace Goldbach.DualFamily

open Finset

section Weights

variable {N : ℕ} [NeZero N]

/-- The weight `ν(a) = log p` if the least non-negative residue `p = a.val` of `a ∈ ZMod N` is
prime, and `0` otherwise. -/
noncomputable def nuF (N : ℕ) (a : ZMod N) : ℝ :=
  if a.val.Prime then Real.log (a.val : ℝ) else 0

omit [NeZero N] in
lemma nuF_nonneg (a : ZMod N) : 0 ≤ nuF N a := by
  unfold nuF
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_rfl

lemma nuF_le_log (a : ZMod N) : nuF N a ≤ Real.log N := by
  unfold nuF
  split_ifs with h
  · exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast (ZMod.val_lt a).le)
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))

lemma sum_nuF_sq_le :
    ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) ^ 2 ≤
      Real.log N * ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h0 := nuF_nonneg (N := N) (y : ZMod N)
  have h1 := nuF_le_log (N := N) (y : ZMod N)
  nlinarith

/-- A sum over the reduced residues, in terms of their least non-negative representatives. -/
lemma sum_units_val {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ y : (ZMod N)ˣ, g (y : ZMod N).val =
      ∑ n ∈ (range N).filter (fun n => n.Coprime N), g n := by
  refine Finset.sum_bij (fun y _ => (y : ZMod N).val) ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime y⟩
  · intro y₁ _ y₂ _ h
    exact Units.ext (ZMod.val_injective N h)
  · intro b hb
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hb
    refine ⟨ZMod.unitOfCoprime b hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hlt)]
  · intro y _
    rfl

/-- `S_χ = ∑_{x ∈ (ZMod N)ˣ} ν(x) χ(x)`. -/
noncomputable def Sch (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ x : (ZMod N)ˣ, (nuF N (x : ZMod N) : ℂ) * χ (x : ZMod N)

lemma Sch_one :
    Sch N (1 : DirichletCharacter ℂ N) =
      ((∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) : ℝ) : ℂ) := by
  unfold Sch
  push_cast
  exact Finset.sum_congr rfl fun y _ => by rw [MulChar.one_apply_coe, mul_one]

/-- `S_χ` as a sum over the primes `p < N`. -/
lemma Sch_eq (χ : DirichletCharacter ℂ N) :
    Sch N χ = ∑ n ∈ Ioc 0 (N - 1),
      (if n.Prime then ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) * χ (n : ZMod N) := by
  set g : ℕ → ℂ := fun n =>
    (if n.Prime then ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) * χ (n : ZMod N) with hg
  have h1 : Sch N χ = ∑ y : (ZMod N)ˣ, g (y : ZMod N).val := by
    unfold Sch
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hg, ZMod.natCast_zmod_val, nuF]
    by_cases hp : (y : ZMod N).val.Prime <;> simp [hp]
  have hnc : ∀ n : ℕ, ¬ n.Coprime N → g n = 0 := by
    intro n hn
    have hnu : ¬ IsUnit (n : ZMod N) := fun h => hn ((ZMod.isUnit_iff_coprime n N).mp h)
    simp [hg, MulChar.map_nonunit χ hnu]
  have h2 : ∑ n ∈ (range N).filter (fun n => n.Coprime N), g n = ∑ n ∈ range N, g n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : n.Coprime N
    · simp [h]
    · simp [h, hnc n h]
  have h3 : ∑ n ∈ Ioc 0 (N - 1), g n = ∑ n ∈ range N, g n := by
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [mem_Ioc, mem_range] at hn ⊢
      have := NeZero.pos N
      omega
    · intro n hn hn'
      simp only [mem_Ioc, mem_range, not_and, not_le] at hn hn'
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp [hg]
      · exact absurd (hn' hpos) (by omega)
  rw [h1, sum_units_val, h2, ← h3]

lemma norm_gcoef_nuF (χ : DirichletCharacter ℂ N) :
    ‖gcoef (fun a => (nuF N a : ℂ)) χ‖ = ‖Sch N χ‖ := by
  have h : (starRingEnd ℂ) (gcoef (fun a => (nuF N a : ℂ)) χ) = Sch N χ := by
    rw [conj_gcoef]
    unfold Sch
    exact Finset.sum_congr rfl fun z _ => by rw [Complex.conj_ofReal, mul_comm]
  rw [← h]
  exact (RCLike.norm_conj _).symm

end Weights

section PrimePowers

variable {N : ℕ} [NeZero N]

lemma Icc_one_eq_Ioc_zero (M : ℕ) : Icc 1 M = Ioc 0 M := by
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

omit [NeZero N] in
/-- Removal of the prime powers: the sum of `Λ(n) χ(n)` over `n ≤ M` differs from the sum over the
primes by at most `ψ(M) − θ(M) ≤ 2 √M log M`. -/
lemma prime_power_part_le (χ : DirichletCharacter ℂ N) (M : ℕ) (hM : 1 ≤ M) :
    ‖(∑ n ∈ Icc 1 M, vM n * χ (n : ZMod N)) -
      ∑ n ∈ Ioc 0 M,
        (if n.Prime then ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) * χ (n : ZMod N)‖ ≤
      2 * Real.sqrt M * Real.log M := by
  rw [Icc_one_eq_Ioc_zero, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Ioc 0 M,
      ‖vM n * χ (n : ZMod N) -
        (if n.Prime then ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) * χ (n : ZMod N)‖ ≤
        if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
    intro n _
    by_cases hp : n.Prime
    · simp [hp, vM, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp only [hp, if_false, zero_mul, sub_zero, norm_mul]
      unfold vM
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod N)‖
          ≤ ArithmeticFunction.vonMangoldt n * 1 :=
            mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _)
              ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt n := mul_one _
  calc _ ≤ ∑ n ∈ Ioc 0 M,
          ‖vM n * χ (n : ZMod N) -
            (if n.Prime then ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) * χ (n : ZMod N)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc 0 M, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) :=
        Finset.sum_le_sum hterm
    _ = ∑ n ∈ (Ioc 0 M).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun n _ => by by_cases hp : n.Prime <;> simp [hp]
    _ = Chebyshev.psi (M : ℝ) - Chebyshev.theta (M : ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    _ ≤ 2 * Real.sqrt M * Real.log M := Chebyshev.psi_sub_theta_le (by exact_mod_cast hM)

/-- `S_χ ≈ [χ = 1] (N − 1)` with error `(9K + 2) √N log² N`, from the abstract uniform bound
`CharSumBound K` on `∑ Λ(n) χ(n)`. -/
theorem Sch_sub_main_le {K : ℝ} (hK0 : 0 ≤ K) (hK : CharSumBound K) (hN : 3 ≤ N)
    (χ : DirichletCharacter ℂ N) :
    ‖Sch N χ - (if χ = 1 then (((N - 1 : ℕ) : ℝ) : ℂ) else 0)‖ ≤
      (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 := by
  have hM2 : 2 ≤ N - 1 := by omega
  have h1 := hK N χ (N - 1) hM2
  have h2 := prime_power_part_le (N := N) χ (N - 1) (by omega)
  rw [Sch_eq]
  set P : ℂ := ∑ n ∈ Ioc 0 (N - 1),
    (if n.Prime then ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) * χ (n : ZMod N) with hP
  set L : ℂ := ∑ n ∈ Icc 1 (N - 1), vM n * χ (n : ZMod N) with hL
  set main : ℂ := if χ = 1 then (((N - 1 : ℕ) : ℝ) : ℂ) else 0 with hmain
  have h3 : ‖P - main‖ ≤ ‖L - main‖ + ‖L - P‖ := by
    have h : P - main = (L - main) - (L - P) := by ring
    rw [h]
    exact norm_sub_le _ _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have hMpos : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    linarith
  have hsq : Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt hM1
  have hlogM : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log N := Real.log_le_log (by linarith) hM1
  have hprod : 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 := by
    have e1 : 2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) * N :=
      mul_le_mul_of_nonneg_left hM1 (by positivity)
    have e2 : 2 * (N : ℝ) * N ≤ (N : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (by linarith : (0 : ℝ) ≤ N - 2)]
    exact e1.trans e2
  have hlog3 : Real.log (2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ)) ≤ 3 * Real.log N := by
    calc Real.log (2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ)) ≤ Real.log ((N : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) hprod
      _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num
  have hl0 : 0 ≤ Real.log (2 * (N : ℝ) * ((N - 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hE1 : ‖L - main‖ ≤ K * Real.sqrt N * (3 * Real.log N) ^ 2 := by
    refine h1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hK0) (pow_le_pow_left₀ hl0 hlog3 2)
      (by positivity) (by positivity)
  have hE2 : ‖L - P‖ ≤ 2 * Real.sqrt N * Real.log N ^ 2 := by
    refine h2.trans ?_
    calc 2 * Real.sqrt ((N - 1 : ℕ) : ℝ) * Real.log ((N - 1 : ℕ) : ℝ)
        ≤ 2 * Real.sqrt N * Real.log N :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hlogM
            (Real.log_nonneg hMpos) (by positivity)
      _ ≤ 2 * Real.sqrt N * Real.log N ^ 2 := by
          have : Real.log N ≤ Real.log N ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
  calc ‖P - main‖ ≤ ‖L - main‖ + ‖L - P‖ := h3
    _ ≤ K * Real.sqrt N * (3 * Real.log N) ^ 2 + 2 * Real.sqrt N * Real.log N ^ 2 :=
        add_le_add hE1 hE2
    _ = (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 := by ring

/-- The mean: `S = ∑_x ν(x)` is within `(9K+2) √N log² N` of `N − 1`. -/
theorem sumNu_sub_le {K : ℝ} (hK0 : 0 ≤ K) (hK : CharSumBound K) (hN : 3 ≤ N) :
    |(∑ y : (ZMod N)ˣ, nuF N (y : ZMod N)) - ((N - 1 : ℕ) : ℝ)| ≤
      (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 := by
  have h := Sch_sub_main_le hK0 hK hN (1 : DirichletCharacter ℂ N)
  rw [Sch_one, if_pos rfl] at h
  have e : ((∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) : ℝ) : ℂ) - (((N - 1 : ℕ) : ℝ) : ℂ) =
      ((((∑ y : (ZMod N)ˣ, nuF N (y : ZMod N)) - ((N - 1 : ℕ) : ℝ) : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- Non-principal characters: `‖gcoef ν χ‖ ≤ (9K+2) √N log² N`. -/
theorem norm_gcoef_nuF_le {K : ℝ} (hK0 : 0 ≤ K) (hK : CharSumBound K) (hN : 3 ≤ N)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ‖gcoef (fun a => (nuF N a : ℂ)) χ‖ ≤ (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 := by
  have h := Sch_sub_main_le hK0 hK hN χ
  rw [if_neg hχ, sub_zero] at h
  rw [norm_gcoef_nuF]
  exact h

end PrimePowers

/-- `K √N log² N + 1 ≤ N/4` for all large `N`. -/
lemma exists_N0 (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * Real.sqrt N * Real.log N ^ 2 + 1 ≤ (N : ℝ) / 4 := by
  refine ⟨⌈(512 * K + 8) ^ 4⌉₊, fun N hN => ?_⟩
  set c : ℝ := 512 * K + 8 with hc
  have hc8 : 8 ≤ c := by rw [hc]; linarith
  have hNc : c ^ 4 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have h84 : (8 : ℝ) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc8 4
  have hx1 : (1 : ℝ) ≤ N := by norm_num at h84; linarith
  have hx : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) with hxdef
  set s : ℝ := x ^ (1 / 8 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hx _
  have hs8 : s ^ 8 = x := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hlog : Real.log x ≤ 8 * s := by
    have h := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 8)
    have e : x ^ (1 / 8 : ℝ) / (1 / 8) = 8 * s := by rw [hs]; ring
    linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hsq : Real.sqrt x = s ^ 4 := by
    rw [← hs8, show s ^ 8 = (s ^ 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hs2 : c ≤ s ^ 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    calc c ^ 4 ≤ x := hNc
      _ = s ^ 8 := hs8.symm
      _ = (s ^ 2) ^ 4 := by ring
  have h1 : K * Real.sqrt x * Real.log x ^ 2 ≤ K * (s ^ 4 * (8 * s) ^ 2) := by
    rw [hsq]
    have h := pow_le_pow_left₀ hlog0 hlog 2
    calc K * s ^ 4 * Real.log x ^ 2 = (K * s ^ 4) * Real.log x ^ 2 := by ring
      _ ≤ (K * s ^ 4) * (8 * s) ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = K * (s ^ 4 * (8 * s) ^ 2) := by ring
  have h2 : K * (s ^ 4 * (8 * s) ^ 2) ≤ s ^ 8 / 8 := by
    have h512 : 512 * K ≤ s ^ 2 := by linarith
    nlinarith [mul_nonneg (pow_nonneg hs0.le 6) (sub_nonneg.mpr h512)]
  have h3 : 1 ≤ s ^ 8 / 8 := by
    have h8 : (8 : ℝ) ≤ s ^ 2 := le_trans hc8 hs2
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) h8 4]
  calc K * Real.sqrt x * Real.log x ^ 2 + 1 ≤ s ^ 8 / 8 + s ^ 8 / 8 :=
        add_le_add (h1.trans h2) h3
    _ = x / 4 := by rw [hs8]; ring

end Goldbach.DualFamily
