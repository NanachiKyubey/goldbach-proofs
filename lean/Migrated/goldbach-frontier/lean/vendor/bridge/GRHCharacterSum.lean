import GRHCompact.Statements
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ChebyshevPsiProgressionRelativeError
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ExplicitFormulaDirichletZerosRightHalf

/-! A conductor-uniform sharp-cutoff estimate from the closed explicit formula and
unit-window zero counts in the vendored GRH library. The hypothesis is the
release's `DirichletLZerosOnLine`, proved there by `LFunction_eq_zero_re`. -/

namespace GoldbachBridge.GRHTransfer

open Finset ArithmeticFunction GlobalTheory.Mem.An GlobalTheory.ExplicitFormulaRight
open Formalism.MainNotions

private theorem low_zeros_reciprocal (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * zsumR χ 0 1 (fun _ => 1) := by
  classical
  rw [zsumR_eq, zsumR_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  obtain ⟨h0, h1, _, hz⟩ := (zfin χ 0 1).mem_toFinset.mp hρ
  have hnorm : (1 / 2 : ℝ) ≤ ‖ρ‖ := (hGRH q χ ρ h0 h1 hz) ▸ Complex.re_le_norm ρ
  have hrec : 1 / ‖ρ‖ ≤ 2 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hnorm
  calc
    _ ≤ (zmult χ ρ : ℝ) * 2 := mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem split_at_height_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 1 ≤ T) :
    zsumR χ 0 T (fun ρ => 1 / ‖ρ‖) = zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) +
      zsumR χ 0 T (fun ρ => if 1 < |ρ.im| then 1 / ‖ρ‖ else 0) := by
  classical
  have low : (zfin χ 0 1).toFinset =
      (zfin χ 0 T).toFinset.filter (fun ρ => |ρ.im| ≤ 1) := by
    ext ρ
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, zerosIn, Set.mem_ofPred_eq, sub_zero]
    constructor
    · rintro ⟨a,b,c,d⟩
      exact ⟨⟨a,b,c.trans hT,d⟩,c⟩
    · rintro ⟨⟨a,b,_,d⟩,c⟩
      exact ⟨a,b,c,d⟩
  rw [zsumR_eq, zsumR_eq, zsumR_eq, low, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : 1 < |ρ.im|
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

private theorem critical_zero_sum (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 < u) (T : ℝ) :
    ‖zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
      Real.sqrt u * zsumR χ 0 T (fun ρ => 1 / ‖ρ‖) := by
  classical
  rw [zsum, finsum_mem_eq_finite_toFinset_sum _ (zfin χ 0 T), zsumR_eq, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro ρ hρ
  obtain ⟨h0, h1, _, hz⟩ := (zfin χ 0 T).mem_toFinset.mp hρ
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu,
    hGRH q χ ρ h0 h1 hz, ← Real.sqrt_eq_rpow]
  exact le_of_eq (by ring)

private theorem log_square_compare {q u : ℝ} (hq : 1 ≤ q) (hu : 2 ≤ u) :
    Real.log (q * u * u) ^ 2 ≤ 4 * Real.log (2 * q * u) ^ 2 := by
  have hp : 0 < u := by linarith
  have hqu : 0 < q * u := mul_pos (by linarith) hp
  have hu' : u ≤ 2 * q * u := le_mul_of_one_le_left hp.le (by linarith)
  have hprod : q * u * u ≤ (2 * q * u) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith : q * u ≤ 2 * q * u) hu' hp.le (by positivity)
  have h₁ := Real.log_le_log (mul_pos hqu hp) hprod
  rw [Real.log_pow] at h₁
  have h₂ : 0 ≤ Real.log (q * u * u) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hq (by linarith)) (by linarith))
  calc
    _ ≤ ((2 : ℝ) * Real.log (2 * q * u)) ^ 2 := pow_le_pow_left₀ h₂ h₁ 2
    _ = _ := by ring

/-- The centered von Mangoldt sum of a primitive character, uniformly in the
conductor and the real sharp cutoff. -/
theorem primitive_vonMangoldt_bound (hGRH : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ u : ℝ, 2 ≤ u → ‖(∑ n ∈ Icc 1 ⌊u⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) -
        (if χ = 1 then (u : ℂ) else 0)‖ ≤ K * Real.sqrt u * Real.log (2 * q * u) ^ 2 := by
  obtain ⟨A, hA⟩ := GlobalTheory.T.norm_psi0_add_zsum_le
  obtain ⟨B, hB⟩ := zsumR_recip_le zeroCount_holds
  let a := |A| + 1
  let b := |B| + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hAa : A ≤ a := (le_abs_self _).trans (by dsimp [a]; linarith)
  have hBb : B ≤ b := (le_abs_self _).trans (by dsimp [b]; linarith)
  let k := a * (2 + 2 * b) + 3 * b
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨4 * k, by positivity, ?_⟩
  intro q _ χ hχ u hu
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : 0 < u := by linarith
  have hs : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith)
  let L := Real.log (q * u * u)
  obtain ⟨hL, _, hlog, _, hsq, _⟩ := logs hq le_rfl hu le_rfl (L := L) rfl
  have h3 : Real.log (3 * q) ≤ L ^ 2 := by
    have h3q : (0 : ℝ) < 3 * q := by positivity
    have h3u : (3 : ℝ) ≤ u * u := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left h3u (show 0 ≤ (q : ℝ) by positivity)
    have hmono : Real.log (3 * q) ≤ L := Real.log_le_log h3q (by nlinarith)
    exact hmono.trans (by nlinarith [sq_nonneg (L - 1)])
  obtain ⟨high, card⟩ := hB q χ hχ u hu
  have hsmall : zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * b * L ^ 2 := by
    have h3p : 0 ≤ Real.log (3 * q : ℝ) := Real.log_nonneg (by linarith)
    have hcard := card.trans ((mul_le_mul_of_nonneg_right hBb h3p).trans
      (mul_le_mul_of_nonneg_left h3 hb.le))
    linarith [low_zeros_reciprocal hGRH χ]
  have hhigh := high.trans ((mul_le_mul_of_nonneg_right hBb (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hsq hb.le))
  let Z := zsum χ 0 u (fun ρ => (u : ℂ) ^ ρ / ρ)
  have hz : ‖Z‖ ≤ Real.sqrt u * (3 * b * L ^ 2) := by
    apply (critical_zero_sum hGRH χ hp u).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [split_at_height_one χ (by linarith : 1 ≤ u)]
    linarith
  have he := hA q χ hχ u u hu le_rfl
  change ‖GlobalTheoryTheory.psi0 χ u + Z‖ ≤
    A * (u * L ^ 2 / u + Real.log (q * u) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) at he
  rw [mul_div_cancel_left₀ _ hp.ne'] at he
  have hlo : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [zsumR_eq]; positivity
  have hlog0 : 0 ≤ Real.log (q * u : ℝ) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hform : ‖GlobalTheoryTheory.psi0 χ u + Z‖ ≤ a * ((2 + 2 * b) * L ^ 2) :=
    he.trans ((mul_le_mul_of_nonneg_right hAa (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) ha.le))
  have centered : GlobalTheoryTheory.psi0 χ u =
      (∑ n ∈ Icc 1 ⌊u⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) -
        (if χ = 1 then (u : ℂ) else 0) := by
    unfold GlobalTheoryTheory.psi0
    congr 1
    by_cases h : χ = 1 <;> simp [h]
  rw [← centered]
  calc
    _ ≤ ‖GlobalTheoryTheory.psi0 χ u + Z‖ + ‖Z‖ := by linarith [norm_sub_le_norm_add (GlobalTheoryTheory.psi0 χ u) Z]
    _ ≤ a * ((2 + 2 * b) * L ^ 2) + Real.sqrt u * (3 * b * L ^ 2) := add_le_add hform hz
    _ ≤ k * Real.sqrt u * L ^ 2 := by
      have := mul_le_mul_of_nonneg_right hs (show 0 ≤ a * ((2 + 2 * b) * L ^ 2) by positivity)
      dsimp [k]; nlinarith only [this]
    _ ≤ k * Real.sqrt u * (4 * Real.log (2 * q * u) ^ 2) :=
      mul_le_mul_of_nonneg_left (log_square_compare hq hu) (by positivity)
    _ = _ := by ring

/-- The same bound for every character of the given modulus, including the
principal and imprimitive characters. -/
theorem vonMangoldt_character_bound (hGRH : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ),
      2 ≤ u → ‖(∑ n ∈ Icc 1 ⌊u⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) -
        (if χ = 1 then (u : ℂ) else 0)‖ ≤ K * Real.sqrt u * Real.log (2 * q * u) ^ 2 := by
  obtain ⟨K,hK,hprim⟩ := primitive_vonMangoldt_bound hGRH
  refine ⟨K + 8, by positivity, ?_⟩
  intro q _ χ u hu
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hc : (1 : ℝ) ≤ χ.conductor := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
  have hcq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) χ.conductor_dvd_level
  have hone : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    constructor
    · intro h
      rw [← χ.changeLevel_primitiveCharacter, h, map_one]
    · rintro rfl
      exact DirichletCharacter.primitiveCharacter_one
  let S := ∑ n ∈ Icc 1 ⌊u⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)
  let S' := ∑ n ∈ Icc 1 ⌊u⌋₊, ((Λ n : ℝ) : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor)
  let main := if χ = 1 then (u : ℂ) else 0
  let L := Real.log (2 * q * u)
  have hs : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith)
  have hbase : 1 ≤ 2 * (χ.conductor : ℝ) * u :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hlog : Real.log (2 * χ.conductor * u) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hbase) (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcq (by norm_num)) (by linarith))) 2
  have h' : ‖S' - main‖ ≤ K * Real.sqrt u * Real.log (2 * χ.conductor * u) ^ 2 := by
    simpa only [S', main, hone] using hprim χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive u hu
  have he₁ : ‖S' - main‖ ≤ K * Real.sqrt u * L ^ 2 := h'.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  obtain ⟨_,_,_,_,_,hn⟩ := logs hq le_rfl hu le_rfl (L := Real.log (q * u * u)) rfl
  have herr : ‖S - S'‖ ≤ (Nat.log 2 ⌊u⌋₊ : ℝ) * Real.log q :=
    GlobalTheory.MangoldtSeries.norm_sub_primitive_le χ ⌊u⌋₊
  have he₂ : ‖S - S'‖ ≤ 8 * L ^ 2 := (herr.trans hn).trans (by
    dsimp [L]; linarith [log_square_compare hq hu])
  change ‖S - main‖ ≤ (K + 8) * Real.sqrt u * L ^ 2
  calc
    _ = ‖(S - S') + (S' - main)‖ := by congr 1; abel
    _ ≤ ‖S - S'‖ + ‖S' - main‖ := norm_add_le _ _
    _ ≤ 8 * L ^ 2 + K * Real.sqrt u * L ^ 2 := add_le_add he₂ he₁
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 8 * L ^ 2 by positivity)]

/-- The sharp sum of the von Mangoldt function in any reduced residue class,
with one constant for every modulus, class and real endpoint. -/
theorem vonMangoldt_progression_bound (hGRH : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (a : ℕ), a.Coprime q → ∀ u : ℝ, 2 ≤ u →
      |(∑ n ∈ (Icc 1 ⌊u⌋₊).filter (fun n => n ≡ a [MOD q]), (Λ n : ℝ)) - u / q.totient| ≤
        K * Real.sqrt u * Real.log (2 * q * u) ^ 2 := by
  obtain ⟨K,hK,hχ⟩ := vonMangoldt_character_bound hGRH
  refine ⟨K,hK,?_⟩
  intro q _ a ha u hu
  let E := K * Real.sqrt u * Real.log (2 * q * u) ^ 2
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hi : IsUnit (a : ZMod q)⁻¹ := IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hau)
  let S (χ : DirichletCharacter ℂ q) := ∑ n ∈ Icc 1 ⌊u⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)
  let main (χ : DirichletCharacter ℂ q) := if χ = 1 then (u : ℂ) else 0
  have principal : ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * main χ = (u : ℂ) := by
    dsimp only [main]
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), MulChar.one_apply hi, one_mul]
  have key : (((q.totient : ℝ) * GlobalTheory.Lin.psiAP q a u - u : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (S χ - main χ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [Complex.ofReal_sub, GlobalTheory.Lin.PsiRel.orth q a ha u, principal]
  have bound : |(q.totient : ℝ) * GlobalTheory.Lin.psiAP q a u - u| ≤ (q.totient : ℝ) * E := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, key]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => E) ?_).trans_eq ?_)
    · intro χ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hχ q χ u hu)
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have scaled : (q.totient : ℝ) * (GlobalTheory.Lin.psiAP q a u - u / q.totient) =
      (q.totient : ℝ) * GlobalTheory.Lin.psiAP q a u - u := by field_simp
  rw [← scaled, abs_mul, abs_of_pos hφ] at bound
  exact (mul_le_mul_iff_right₀ hφ).mp bound

end GoldbachBridge.GRHTransfer
