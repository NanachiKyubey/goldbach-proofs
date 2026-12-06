import Goldbach.SubrootQuarterModel
import Goldbach.Subroot
import Goldbach.BSG

/-! Endpoint deduction from a covered progression of fixed logarithmic degree. -/

namespace Goldbach.SubrootQuarter

open Finset Filter
open scoped Classical Pointwise

/-- For each fixed positive coefficient the logarithmic losses fit below the
saving, beyond one common threshold. -/
private theorem threshold (CE CP q η : ℝ) (BE BP : ℕ) (hq : 0 < q) (hη : 0 < η) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, 1 ≤ q * t ^ η ∧
      Real.log CE + BE * Real.log (t + Real.log 2) ≤ q * t ^ η ∧
      3 * Real.log CP + 3 * BP * Real.log (t + Real.log 2) ≤ q * t ^ η := by
  have h₁ := Subroot.eventually_log_le_rpow (Real.log CE / q) (BE / q) η (by positivity) hη
  have h₂ := Subroot.eventually_log_le_rpow (3 * Real.log CP / q) (3 * BP / q) η (by positivity) hη
  have h₃ := (tendsto_rpow_atTop hη).eventually_ge_atTop (1 / q)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (h₁.and (h₂.and h₃))
  refine ⟨max 1 t₀, le_max_left _ _, fun t ht => ?_⟩
  obtain ⟨he, hp, hu⟩ := ht₀ t ((le_max_right _ _).trans ht)
  refine ⟨by linarith only [(div_le_iff₀ hq).mp hu], ?_, ?_⟩
  · field_simp [hq.ne'] at he
    linarith only [he]
  · field_simp [hq.ne'] at hp
    linarith only [hp]

private theorem energy_parameter {A : Finset ℕ} {R : ℝ}
    (hA : 0 < (A.card : ℝ)) (hR : 0 ≤ R)
    (hE : (A.card : ℝ) ^ 4 ≤ R * (Finset.addEnergy A A : ℝ)) :
    ((A.image (Nat.cast : ℕ → ℤ)).card : ℝ) ^ 3 ≤
      max 2 (R / (A.card : ℝ)) * (Finset.addEnergy (A.image (Nat.cast : ℕ → ℤ))
        (A.image (Nat.cast : ℕ → ℤ)) : ℝ) := by
  let AI := A.image (Nat.cast : ℕ → ℤ)
  have hcard : AI.card = A.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hcast : (Finset.addEnergy A A : ℝ) ≤ (Finset.addEnergy AI AI : ℝ) :=
    Nat.cast_le.mpr (Subroot.addEnergy_le_cast A)
  change (AI.card : ℝ) ^ 3 ≤ max 2 (R / (A.card : ℝ)) * (Finset.addEnergy AI AI : ℝ)
  rw [hcard]
  calc
    _ ≤ (R / (A.card : ℝ)) * (Finset.addEnergy AI AI : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hA, ← pow_succ]
      exact hE.trans (mul_le_mul_of_nonneg_left hcast hR)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

/-- With saving `exp(-u)`, the model, BSG and the progression estimate together
bound `log X / 2` by an absolute multiple of `u^n`. -/
private theorem size_obstruction {n BP : ℕ} (hn : 1 ≤ n) {b W u S L CP K h m bsize : ℝ}
    (hb : 1 ≤ b) (hW : 0 ≤ W) (hu : 1 ≤ u) (hS : 0 < S) (hL : 0 < L) (hCP : 0 < CP)
    (hK : 2 ≤ K) (hh : 1 ≤ h) (hbs : 0 < bsize)
    (hm : S * Real.exp (-u) < m) (hlogK : Real.log K ≤ 2 * u)
    (hP : 3 * Real.log CP + 3 * BP * Real.log L ≤ u)
    (hsize : m ≤ K ^ b * bsize)
    (hcover : h ≤ (K ^ b) ^ (7 : ℕ) * (CP * h ^ (2 / 3 : ℝ) * L ^ BP))
    (hlogB : Real.log bsize ≤ W * (1 + Real.log (K ^ b) + Real.log h) ^ n) :
    Real.log S < (2 * b + 1 + W * (2 + 44 * b) ^ n) * u ^ n := by
  have hb0 := zero_le_one.trans hb
  have hK1 : 1 ≤ K := by linarith
  have hK0 := zero_lt_one.trans_le hK1
  have hD := Real.rpow_pos_of_pos hK0 b
  have hD1 := Real.one_le_rpow hK1 hb0
  have hDlog : Real.log (K ^ b) ≤ 2 * b * u := by
    rw [Real.log_rpow hK0]
    linarith only [mul_le_mul_of_nonneg_left hlogK hb0]
  have hhlog := Subroot.log_H_le (K := K ^ b) (c := (7 : ℝ)) hCP hD hL hh (by
    simpa only [show (7 : ℝ) = ↑(7 : ℕ) by norm_num, Real.rpow_natCast] using hcover)
  have hbase : 1 + Real.log (K ^ b) + Real.log h ≤ (2 + 44 * b) * u := by
    linarith only [hhlog, hP, hDlog, hu]
  have hup := hlogB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith [Real.log_nonneg hD1, Real.log_nonneg hh]) hbase n) hW)
  rw [mul_pow] at hup
  have hM0 := mul_pos hS (Real.exp_pos (-u))
  have hlo := Real.log_lt_log hM0 hm
  rw [Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp] at hlo
  have hhi := Real.log_le_log (hM0.trans hm) hsize
  rw [Real.log_mul hD.ne' hbs.ne'] at hhi
  have hu' : u ≤ u ^ n := by simpa using pow_le_pow_right₀ hu hn
  have hh' := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2*b+1 by linarith)
  linarith only [hlo, hhi, hDlog, hup, hh']

/-- Endpoint estimate for a family in `[X,2X]` satisfying the energy and row
bounds, given the degree-`n` covered progression theorem. -/
theorem endpoint {n : ℕ} (hn : 1 ≤ n) (hcov : ∃ W : ℝ, 0 < W ∧ Covered n W)
    (E : ℕ → Finset ℕ) (hsub : ∀ X, E X ⊆ Icc X (2 * X))
    (hE : ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((E X).card : ℝ) ^ 4 ≤
        C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy (E X) (E X) : ℝ))
    (hP : ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X a d h : ℕ), 3 ≤ X → 0 < d →
      (((range h).filter (fun j => a + d * j ∈ E X)).card : ℝ) ≤
        C * (h : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((E X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / (n : ℝ)))) := by
  obtain ⟨W, hW, hcov⟩ := hcov
  obtain ⟨b, hb, hBSG⟩ := bsgStatement
  obtain ⟨CE, BE, hCE, hE⟩ := hE
  obtain ⟨CP, BP, hCP, hP⟩ := hP
  let Z := 2 * b + 1 + W * (2 + 44 * b) ^ n
  have hZ : 1 ≤ Z := by
    dsimp [Z]
    have := mul_nonneg hW.le (pow_nonneg (show 0 ≤ 2 + 44*b by linarith) n)
    linarith
  let c := 1 / (2 * Z)
  have hc : 0 < c := by dsimp [c]; positivity [hZ]
  have hc1 : c ≤ 1 := by dsimp [c]; rw [div_le_iff₀ (by positivity [hZ])]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let η : ℝ := 1 / n
  have hη : 0 < η := one_div_pos.mpr hn0
  obtain ⟨t₀, ht₀, hthr⟩ := threshold CE CP c η BE BP hc hη
  let C := 2 * Real.exp (t₀ + c * t₀ ^ η)
  have hC1 : 1 ≤ C := by
    have hh := Real.one_le_exp_iff.mpr (show 0 ≤ t₀ + c * t₀ ^ η by positivity [ht₀])
    dsimp [C]
    linarith
  refine ⟨c, C, hc, zero_lt_one.trans_le hC1, fun X hX => ?_⟩
  let t := Real.log (X : ℝ)
  let u := c * t ^ η
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hX0 := zero_lt_one.trans_le hX1
  change ((E X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-u)
  by_cases hlarge : t₀ ≤ t
  · suffices hmain : ((E X).card : ℝ) ≤ Real.sqrt X * Real.exp (-u) by
      apply hmain.trans
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg (X : ℝ))) (Real.exp_pos (-u)).le
    by_contra! hm
    obtain ⟨hu, he, hp⟩ := hthr t hlarge
    let L := Real.log (2 * (X : ℝ))
    have hL : L = t + Real.log 2 := by
      dsimp [L, t]; rw [Real.log_mul (by norm_num) hX0.ne', add_comm]
    rw [← hL] at he hp
    have ht0 : 0 < t := zero_lt_one.trans_le (ht₀.trans hlarge)
    have hL0 : 0 < L := by rw [hL]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hS := Real.sqrt_pos.mpr hX0
    have hm0 := (mul_pos hS (Real.exp_pos (-u))).trans hm
    have hA := card_pos.mp (Nat.cast_pos.mp hm0)
    let A := (E X).image (Nat.cast : ℕ → ℤ)
    have hcA : A.card = (E X).card := card_image_of_injective _ Nat.cast_injective
    let K := max 2 (CE * Real.sqrt X * L ^ BE / (E X).card)
    have hK : 2 ≤ K := le_max_left _ _
    have hlogK : Real.log K ≤ 2 * u := by
      simpa only [K, Real.rpow_one] using Subroot.log_K_le (η := (1 : ℝ)) (t := u)
        (BE := BE) (M := ((E X).card : ℝ)) hCE hS hL0 (by simpa using hu)
        (by simpa using he) (by simpa using hm)
    have henergy : (A.card : ℝ)^3 ≤ K * (Finset.addEnergy A A : ℝ) :=
      energy_parameter hm0 (by positivity) (hE X hX)
    obtain ⟨B, hBA, hB, hsize, hdiff⟩ := hBSG A K (hA.image _) hK henergy
    have hD1 := Real.one_le_rpow (show 1 ≤ K by linarith) (zero_le_one.trans hb)
    obtain ⟨a, d, h, hd, hh, hlogB, hcount⟩ := hcov B _ hB hD1 hdiff
    obtain ⟨a', d', hd', hrow⟩ := Subroot.prog_count (E X) a d h hd
    have hinc : ((range h).filter (fun j : ℕ => a + d * (j : ℤ) ∈ B)) ⊆
        (range h).filter (fun j : ℕ => a + d * (j : ℤ) ∈ A) := by
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1, hBA (mem_filter.mp hj).2⟩
    have hcover := hcount.trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr ((card_le_card hinc).trans hrow)).trans (hP X a' d' h hX hd'))
      (pow_nonneg (zero_le_one.trans hD1) 7))
    rw [hcA] at hsize
    have hobs : Real.log (Real.sqrt X) < Z * u ^ n :=
      size_obstruction hn hb hW.le hu hS hL0 hCP hK (by exact_mod_cast hh)
        (Nat.cast_pos.mpr hB.card_pos) hm hlogK hp hsize hcover hlogB
    rw [Real.log_sqrt hX0.le] at hobs
    have hpow : u ^ n = c ^ n * t := by
      dsimp [u]
      rw [mul_pow, ← Real.rpow_natCast (t ^ η), ← Real.rpow_mul ht0.le]
      simp [η, hn0.ne']
    have hcn : c ^ n ≤ c := by
      simpa using pow_le_pow_of_le_one hc.le hc1 hn
    have hZc : Z * c = 1 / 2 := by dsimp [c]; field_simp [show Z ≠ 0 by linarith]
    rw [hpow, ← mul_assoc] at hobs
    have hlim := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn (zero_le_one.trans hZ)) ht0.le
    rw [hZc] at hlim
    change t / 2 < _ at hobs
    linarith only [hobs, hlim]
  · have ht := le_of_not_ge hlarge
    have hcardN : (E X).card ≤ X + 1 := by
      have hh := card_le_card (hsub X)
      rw [Nat.card_Icc] at hh
      omega
    have hcard : ((E X).card : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast hcardN
    have hXe : (X : ℝ) ≤ Real.exp t₀ := (Real.exp_log hX0).symm.le.trans (Real.exp_le_exp.mpr ht)
    have hexp : Real.exp (-(c * t₀ ^ η)) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.log_nonneg hX1) ht hη.le) hc.le))
    calc
      _ ≤ (X : ℝ) + 1 := hcard
      _ ≤ 2 * Real.exp t₀ := by linarith only [hXe, hX1]
      _ = (C * 1) * Real.exp (-(c * t₀ ^ η)) := by
        dsimp [C]
        rw [mul_one, mul_assoc, ← Real.exp_add, add_neg_cancel_right]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hX1) (zero_le_one.trans hC1))
        hexp (Real.exp_pos _).le (mul_nonneg (zero_le_one.trans hC1) (Real.sqrt_nonneg _))

end Goldbach.SubrootQuarter
