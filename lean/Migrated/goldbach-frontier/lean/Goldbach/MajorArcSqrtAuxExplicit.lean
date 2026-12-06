import Goldbach.Defs
import GRHCharacterSum
import Batteries.Tactic.OpenPrivate

/-! The release's closed explicit formula at a common height on each dyadic block. -/

namespace Goldbach

open Finset GlobalTheory.Mem.An GlobalTheory.ExplicitFormulaRight Formalism.MainNotions
open scoped Classical

noncomputable section

open private low_zeros_reciprocal split_at_height_one log_square_compare from GRHCharacterSum

/-- The principal-character coefficient of the main term. -/
def majorArcPrincipal {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then 1 else 0

/-- Mangoldt coefficients centered by the principal-character main term. -/
def majorArcCentered {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  vM n * χ (n : ZMod q) - majorArcPrincipal χ

theorem majorArc_log_one_le {q X : ℝ} (hq : 1 ≤ q) (hX : 2 ≤ X) :
    1 ≤ Real.log (2 * q * X) := by
  apply (Real.le_log_iff_exp_le (by positivity)).2
  exact Real.exp_one_lt_three.le.trans (by
    have h := mul_le_mul_of_nonneg_right hq (show 0 ≤ X by linarith)
    nlinarith only [h, hX])

theorem majorArc_log_mono {q Q X Y : ℝ} (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hX : 2 ≤ X) (hXY : X ≤ Y) :
    Real.log (2 * q * X) ≤ Real.log (2 * Q * Y) := by
  apply Real.log_le_log (by positivity)
  apply mul_le_mul (by linarith only [hqQ]) hXY (by linarith only [hX]) (by linarith only [hq, hqQ])

theorem majorArc_log_product_bound (q N : ℕ) [NeZero q] (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) * Real.log q ≤ 8 * Real.log (2 * q * N) ^ 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨_, _, _, _, _, hnlog⟩ := logs hq le_rfl hn le_rfl rfl
  rw [Nat.floor_natCast] at hnlog
  exact hnlog.trans (by linarith only [log_square_compare hq hn])

/-- The reciprocal zero sum, with an absolute constant on every primitive level. -/
theorem majorArc_zero_reciprocal_bound (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ X : ℝ, 2 ≤ X →
        zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ C * Real.log (2 * q * X) ^ 2 ∧
        zsumR χ 0 X (fun ρ => 1 / ‖ρ‖) ≤ C * Real.log (2 * q * X) ^ 2 := by
  obtain ⟨B, hB⟩ := zsumR_recip_le zeroCount_holds
  let b := |B| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hBb : B ≤ b := (le_abs_self B).trans (by dsimp [b]; linarith)
  refine ⟨3 * b, by positivity, ?_⟩
  intro q _ χ hχ X hX
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let L := Real.log (2 * (q : ℝ) * X)
  have hL : 1 ≤ L := majorArc_log_one_le hq hX
  have hXq : (q : ℝ) * X ≤ 2 * q * X := by
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (show 0 ≤ X by linarith)
    nlinarith only [h]
  have h3q : 3 * (q : ℝ) ≤ 2 * q * X := by
    have h := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg (α := ℝ) q)
    nlinarith only [h, Nat.cast_nonneg (α := ℝ) q]
  have hlog3 : Real.log (3 * q) ≤ L ^ 2 := by
    refine (Real.log_le_log (by positivity) h3q).trans ?_
    nlinarith only [hL, sq_nonneg (L - 1)]
  have hlogX : Real.log ((q : ℝ) * X) ^ 2 ≤ L ^ 2 := by
    have h : 1 ≤ (q : ℝ) * X := one_le_mul_of_one_le_of_one_le hq (by linarith)
    exact pow_le_pow_left₀ (Real.log_nonneg h) (Real.log_le_log (by positivity) hXq) 2
  obtain ⟨hhigh, hcount⟩ := hB q χ hχ X hX
  have hlow : zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * b * L ^ 2 := by
    have hc : Real.log (3 * (q : ℝ)) ≥ 0 := Real.log_nonneg (by linarith only [hq])
    have he := hcount.trans ((mul_le_mul_of_nonneg_right hBb hc).trans
      (mul_le_mul_of_nonneg_left hlog3 hb.le))
    linarith only [low_zeros_reciprocal H χ, he]
  have hhigh' := hhigh.trans ((mul_le_mul_of_nonneg_right hBb (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hlogX hb.le))
  constructor
  · exact hlow.trans (by linarith only [mul_nonneg hb.le (sq_nonneg L)])
  · rw [split_at_height_one χ (by linarith : 1 ≤ X)]
    linarith only [hlow, hhigh']

private theorem centered_prefix_sub_psi0 {q : ℕ} (χ : DirichletCharacter ℂ q)
    {u : ℝ} (hu : 0 ≤ u) :
    ‖(∑ n ∈ Icc 0 ⌊u⌋₊, majorArcCentered χ n) - GlobalTheoryTheory.psi0 χ u‖ ≤ 1 := by
  have hsplit : Icc 0 ⌊u⌋₊ = insert 0 (Icc 1 ⌊u⌋₊) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  have hg : (∑ n ∈ Icc 0 ⌊u⌋₊, vM n * χ (n : ZMod q)) =
      ∑ n ∈ Icc 1 ⌊u⌋₊, vM n * χ (n : ZMod q) := by
    rw [hsplit, sum_insert (by simp)]
    simp [vM]
  have hmain : GlobalTheoryTheory.psi0 χ u =
      (∑ n ∈ Icc 1 ⌊u⌋₊, vM n * χ (n : ZMod q)) - (u : ℂ) * majorArcPrincipal χ := by
    unfold GlobalTheoryTheory.psi0 majorArcPrincipal
    by_cases h : χ = 1 <;> simp [h, vM, GlobalTheoryTheory.abelian₂]
  simp only [majorArcCentered, sum_sub_distrib, hg, sum_const, Nat.card_Icc, Nat.sub_zero,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hmain]
  rw [show ∀ a b c d : ℂ, a - (b + 1) * c - (a - d * c) = (d - b - 1) * c by
    intros; ring]
  have hdiff : |u - (⌊u⌋₊ : ℝ) - 1| ≤ 1 := abs_le.mpr
    ⟨by linarith only [Nat.floor_le hu], by linarith only [Nat.lt_floor_add_one u]⟩
  rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hprincipal : ‖majorArcPrincipal χ‖ ≤ 1 := by
    unfold majorArcPrincipal
    split_ifs <;> simp
  exact (mul_le_mul hdiff hprincipal (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

/-- Abel summation uses the same finite zero set at every point of the block.
The error includes the floor in the discrete principal-character term. -/
theorem majorArc_dyadic_explicit (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ {X u : ℝ}, 2 ≤ X → X ≤ u → u ≤ 2 * X →
        ‖(∑ n ∈ Icc 0 ⌊u⌋₊, majorArcCentered χ n) +
          zsum χ 0 X (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤ C * Real.log (2 * q * X) ^ 2 := by
  obtain ⟨A, hA⟩ := GlobalTheory.T.norm_psi0_add_zsum_le
  obtain ⟨B, hB, hZ⟩ := majorArc_zero_reciprocal_bound H
  let a := |A| + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hAa : A ≤ a := (le_abs_self A).trans (by dsimp [a]; linarith)
  refine ⟨a * (9 + B) + 1, by positivity, ?_⟩
  intro q _ χ hχ X u hX hXu huX
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hXp : 0 < X := by linarith
  have hup : 0 < u := hXp.trans_le hXu
  let L := Real.log (2 * (q : ℝ) * X)
  have hL : 1 ≤ L := majorArc_log_one_le hq hX
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL, sq_nonneg (L - 1)]
  have hqu : 1 ≤ (q : ℝ) * u := one_le_mul_of_one_le_of_one_le hq (by linarith)
  have hquX : (q : ℝ) * u ≤ 2 * q * X :=
    (mul_le_mul_of_nonneg_left huX (Nat.cast_nonneg q)).trans_eq (by ring)
  have hprod : (q : ℝ) * u * X ≤ (2 * q * X) ^ 2 := by
    have hscale : X ≤ 2 * (q : ℝ) * X := by
      have h := mul_le_mul_of_nonneg_right hq hXp.le
      nlinarith only [h, hXp]
    rw [pow_two]
    exact mul_le_mul hquX hscale hXp.le (by positivity)
  have hl := Real.log_le_log (by positivity) hprod
  rw [Real.log_pow] at hl
  have hlsq : Real.log ((q : ℝ) * u * X) ^ 2 ≤ 4 * L ^ 2 := by
    have h0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hqu (by linarith : 1 ≤ X))
    exact (pow_le_pow_left₀ h0 hl 2).trans_eq (by dsimp only [L]; ring)
  have hscaled : u * Real.log ((q : ℝ) * u * X) ^ 2 / X ≤ 8 * L ^ 2 := by
    apply (div_le_iff₀ hXp).2
    exact (mul_le_mul huX hlsq (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hgl : Real.log ((q : ℝ) * u) ≤ L ^ 2 :=
    (Real.log_le_log (by positivity) hquX).trans
      (by nlinarith only [hL, sq_nonneg (L - 1)])
  have hZlow := (hZ q χ hχ X hX).1
  have hZ0 : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [zsumR_eq]
    positivity
  have hraw := hA q χ hχ u X hX hXu
  have herror : ‖GlobalTheoryTheory.psi0 χ u + zsum χ 0 X (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
      a * ((9 + B) * L ^ 2) := calc
    _ ≤ A * (u * Real.log (q * u * X) ^ 2 / X + Real.log (q * u) +
      zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) := hraw
    _ ≤ a * (u * Real.log (q * u * X) ^ 2 / X + Real.log (q * u) +
      zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) :=
      mul_le_mul_of_nonneg_right hAa (by positivity [Real.log_nonneg hqu])
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      change zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) ≤ B * L ^ 2 at hZlow
      linarith only [hscaled, hgl, hZlow]) ha.le
  let P := ∑ n ∈ Icc 0 ⌊u⌋₊, majorArcCentered χ n
  let Z := zsum χ 0 X (fun ρ => (u : ℂ) ^ ρ / ρ)
  change ‖P + Z‖ ≤ _
  have he : P + Z = (P - GlobalTheoryTheory.psi0 χ u) + (GlobalTheoryTheory.psi0 χ u + Z) := by
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (centered_prefix_sub_psi0 χ hup.le) herror).trans
    (by change 1 + a * ((9 + B) * L ^ 2) ≤ (a * (9 + B) + 1) * L ^ 2
        linarith only [hL2]))

end

end Goldbach
