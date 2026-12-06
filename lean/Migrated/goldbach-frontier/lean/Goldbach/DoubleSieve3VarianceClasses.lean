import Goldbach.DoubleSieveVarianceClasses
import Goldbach.DoubleSieve3VarianceLabels

/-! # Double sieve 3 · V2: characters, classes, progressions (Step 7), generic

`DoubleSieveVarianceClasses` for an arbitrary pair `(R, ρ)` of real sequences in place of
`(dsR τ X, dsRho τ X)`, with the roughness `x^{17/131}`. Inputs: the character windows of
`R χ − δ_χ ρ` (Step 6), a pointwise bound `|R| ≤ B·L`, the support of `R` (integers `≤ X` with all
prime factors `≥ Z`) and the regularity of `ρ`. The generic helpers (`res_parseval`, `beta_le`,
`nonunit_window_le`, `sum_windows_le`, …) are imported from `Goldbach.DsV`. -/

namespace Goldbach.Ds3V

open Finset
open Goldbach.DsV (classSumW cWin resErr resMass res_parseval beta_le nonunit_window_le
  sum_windows_le card_dvd_window one_le_L)
open scoped Classical

noncomputable section

/-- The sequence whose progression sums are bounded: `R - ρ · unitDensity d`. -/
def seqG (R ρ : ℕ → ℝ) (d : ℕ) (n : ℕ) : ℂ :=
  ((R n : ℝ) : ℂ) - ((ρ n : ℝ) : ℂ) * unitDensity d n

lemma classSum_unit (R ρ : ℕ → ℝ) {d : ℕ} [NeZero d] (N h s : ℕ) {z : ZMod d}
    (hz : IsUnit z) :
    classSumW (seqG R ρ d) N h s z =
      ((resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z +
        (d : ℝ) / d.totient * ((∑ n ∈ cWin N h s, ρ n) / d -
          resMass d ρ (cWin N h s) z) : ℝ) : ℂ) := by
  have hφ : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hterm : ∀ n ∈ (cWin N h s).filter (fun n : ℕ => (n : ZMod d) = z),
      seqG R ρ d n = ((R n : ℝ) : ℂ) - ((ρ n : ℝ) : ℂ) * ((d : ℂ) / d.totient) := by
    intro n hn
    have hcop : n.Coprime d :=
      (ZMod.isUnit_iff_coprime n d).mp (by rw [(mem_filter.mp hn).2]; exact hz)
    unfold seqG unitDensity
    rw [if_pos hcop]
  unfold classSumW
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold resErr resMass
  rw [if_pos hz]
  have e : resMass d R (cWin N h s) z - (∑ n ∈ cWin N h s, ρ n) / d.totient +
      (d : ℝ) / d.totient * ((∑ n ∈ cWin N h s, ρ n) / d -
        resMass d ρ (cWin N h s) z) =
      resMass d R (cWin N h s) z -
        resMass d ρ (cWin N h s) z * ((d : ℝ) / d.totient) := by
    field_simp
    ring
  unfold resMass at e
  rw [e]
  push_cast
  rfl

lemma classSum_nonunit (R ρ : ℕ → ℝ) {d : ℕ} [NeZero d] (N h s : ℕ) {z : ZMod d}
    (hz : ¬ IsUnit z) :
    classSumW (seqG R ρ d) N h s z = ((resMass d R (cWin N h s) z : ℝ) : ℂ) := by
  have hterm : ∀ n ∈ (cWin N h s).filter (fun n : ℕ => (n : ZMod d) = z),
      seqG R ρ d n = ((R n : ℝ) : ℂ) := by
    intro n hn
    have hcop : ¬ n.Coprime d := fun hc =>
      hz (by rw [← (mem_filter.mp hn).2]; exact (ZMod.isUnit_iff_coprime n d).mpr hc)
    unfold seqG unitDensity
    rw [if_neg hcop, mul_zero, sub_zero]
  unfold classSumW resMass
  rw [Finset.sum_congr rfl hterm, Complex.ofReal_sum]

/-! ### Nonunit classes -/

lemma card_bigprimes_le {X d : ℕ} (hd : 0 < d) (hdX : d ≤ X) :
    (((d.primeFactors.filter (fun p => sr2Z X ds3Theta ≤ p)).card : ℕ) : ℝ) ≤ 2 * L X := by
  set S := d.primeFactors.filter (fun p => sr2Z X ds3Theta ≤ p) with hS
  have hX : 0 < X := lt_of_lt_of_le hd hdX
  have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p :=
    Finset.pow_card_le_prod S (fun p => p) 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have h2 : ∏ p ∈ S, p ≤ ∏ p ∈ d.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  have h3 : ∏ p ∈ d.primeFactors, p ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  have h4 : (2 : ℝ) ^ S.card ≤ (X : ℝ) := by
    exact_mod_cast (h1.trans (h2.trans (h3.trans hdX)))
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at h5
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h6 : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hXr (by linarith)
  have h7 : (S.card : ℝ) * (1 / 2) ≤ (S.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
  unfold L x
  linarith

/-- Step 7 (c): `∑_{(n,d)>1} R(n)^2 ≤ 4 B² L³ x / Z`. -/
lemma nonunit_energy_le (R : ℕ → ℝ) {B : ℝ} {X d : ℕ} (hX : 16 ≤ X) (hd : 0 < d)
    (hdX : d ≤ X) (hRle : ∀ n, |R n| ≤ B * L X)
    (hRsupp : ∀ n, R n ≠ 0 → 0 < n ∧ n ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ n → sr2Z X ds3Theta ≤ p) :
    ∑ n ∈ (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 ≤
      4 * B ^ 2 * L X ^ 3 * (x X / (sr2Z X ds3Theta : ℝ)) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts (show 3 ≤ X by omega)
  have hZ' : (2 : ℝ) ≤ (sr2Z X ds3Theta : ℝ) := hZ
  have hZx' : (sr2Z X ds3Theta : ℝ) ≤ x X := hZx
  have hZ0 : (0 : ℝ) < (sr2Z X ds3Theta : ℝ) := by linarith
  have hZn : 0 < sr2Z X ds3Theta := by exact_mod_cast hZ0
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := one_le_L (by omega)
  set S := d.primeFactors.filter (fun p => sr2Z X ds3Theta ≤ p) with hS
  set F := (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d) with hF
  set F' := F.filter (fun n => R n ≠ 0) with hF'
  have hsq : ∀ n : ℕ, (R n) ^ 2 ≤ (B * L X) ^ 2 := by
    intro n
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hRle n) 2
  have hsub : F' ⊆ S.biUnion (fun p => (Ioc 0 (0 + X)).filter (fun n => p ∣ n)) := by
    intro n hn
    obtain ⟨hnF, hne⟩ := mem_filter.mp hn
    obtain ⟨-, hcop⟩ := mem_filter.mp hnF
    obtain ⟨hn0, hnX, hfac⟩ := hRsupp n hne
    obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    rw [Finset.mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩, hfac p hp hpn⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, by omega⟩, hpn⟩
  have hcardp : ∀ p ∈ S, ((((Ioc 0 (0 + X)).filter (fun n => p ∣ n)).card : ℕ) : ℝ) ≤
      2 * (x X / (sr2Z X ds3Theta : ℝ)) := by
    intro p hp
    have hpZ : sr2Z X ds3Theta ≤ p := (mem_filter.mp hp).2
    have hp0 : 0 < p := lt_of_lt_of_le hZn hpZ
    have hc := card_dvd_window 0 X p hp0
    have hpr : (sr2Z X ds3Theta : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpZ
    have h1 : (X : ℝ) / p ≤ x X / (sr2Z X ds3Theta : ℝ) := by
      unfold x
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg X) hZ0 hpr
    have h2 : (1 : ℝ) ≤ x X / (sr2Z X ds3Theta : ℝ) := by
      rw [le_div_iff₀ hZ0]
      linarith
    linarith
  have hcardF : ((F'.card : ℕ) : ℝ) ≤ 2 * L X * (2 * (x X / (sr2Z X ds3Theta : ℝ))) := by
    have h1 : F'.card ≤ ∑ p ∈ S, ((Ioc 0 (0 + X)).filter (fun n => p ∣ n)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((F'.card : ℕ) : ℝ) ≤
        ∑ p ∈ S, ((((Ioc 0 (0 + X)).filter (fun n => p ∣ n)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    calc ((F'.card : ℕ) : ℝ) ≤ ∑ p ∈ S, 2 * (x X / (sr2Z X ds3Theta : ℝ)) :=
          h2.trans (Finset.sum_le_sum hcardp)
      _ = (S.card : ℝ) * (2 * (x X / (sr2Z X ds3Theta : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * L X * (2 * (x X / (sr2Z X ds3Theta : ℝ))) :=
          mul_le_mul_of_nonneg_right (card_bigprimes_le hd hdX) (by positivity)
  calc ∑ n ∈ F, (R n) ^ 2 = ∑ n ∈ F', (R n) ^ 2 :=
        (Finset.sum_filter_of_ne fun n _ hne => by
          intro h0
          apply hne
          rw [h0]
          norm_num).symm
    _ ≤ ∑ _n ∈ F', (B * L X) ^ 2 := Finset.sum_le_sum fun n _ => hsq n
    _ = ((F'.card : ℕ) : ℝ) * (B * L X) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * L X * (2 * (x X / (sr2Z X ds3Theta : ℝ))) * (B * L X) ^ 2 :=
        mul_le_mul_of_nonneg_right hcardF (sq_nonneg _)
    _ = 4 * B ^ 2 * L X ^ 3 * (x X / (sr2Z X ds3Theta : ℝ)) := by ring

/-! ### All classes of all windows -/

/-- Unit classes of one window: the centred class sums and the lattice comparison. -/
lemma unit_window_le (R ρ : ℕ → ℝ) {d : ℕ} [NeZero d] (N h s : ℕ) {Cρ : ℝ}
    (hρ1 : ∀ n, |ρ n| ≤ Cρ) (hρ2 : ∑ n ∈ Icc 1 N, |ρ (n + 1) - ρ n| ≤ Cρ) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit, ‖classSumW (seqG R ρ d) N h s z‖ ^ 2 ≤
      2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2) +
      (d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) := by
  have hq0 : 0 ≤ (d : ℝ) / d.totient := by positivity
  have hUcard : (((univ : Finset (ZMod d)).filter IsUnit).card : ℝ) ≤ d := by
    have : ((univ : Finset (ZMod d)).filter IsUnit).card ≤ d :=
      (card_filter_le _ _).trans_eq (by rw [card_univ, ZMod.card])
    exact_mod_cast this
  have hpt : ∀ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
      ‖classSumW (seqG R ρ d) N h s z‖ ^ 2 ≤
        2 * (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2 +
          2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2 := by
    intro z hz
    have hzu : IsUnit z := (mem_filter.mp hz).2
    rw [classSum_unit R ρ N h s hzu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hβ := beta_le ρ (N := N) (h := h) (s := s) hρ1 hρ2 z
    generalize (∑ n ∈ cWin N h s, ρ n) / d - resMass d ρ (cWin N h s) z = β at hβ ⊢
    generalize resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z = t
    generalize (d : ℝ) / d.totient = q at hq0 ⊢
    have hβ2 : (q * β) ^ 2 ≤ (q * (2 * Cρ)) ^ 2 := by
      rw [← sq_abs (q * β), abs_mul, abs_of_nonneg hq0]
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hq0
      linarith
    nlinarith [sq_nonneg (t - q * β)]
  calc ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit, ‖classSumW (seqG R ρ d) N h s z‖ ^ 2
      ≤ ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
          (2 * (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2 +
            2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) := Finset.sum_le_sum hpt
    _ = 2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
          (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2) +
        (((univ : Finset (ZMod d)).filter IsUnit).card : ℝ) *
          (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hUcard
          (show (0 : ℝ) ≤ 2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2 by positivity)
        linarith

/-- Nonunit classes of one window. -/
lemma nonunit_window_classes (R ρ : ℕ → ℝ) {d H : ℕ} [NeZero d] (N s : ℕ) (hH : 1 ≤ H) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        ‖classSumW (seqG R ρ d) N (d * H) s z‖ ^ 2 ≤
      2 * (H : ℝ) * ∑ n ∈ (cWin N (d * H) s).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 := by
  have e : ∀ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
      ‖classSumW (seqG R ρ d) N (d * H) s z‖ ^ 2 = (resMass d R (cWin N (d * H) s) z) ^ 2 := by
    intro z hz
    rw [classSum_nonunit R ρ N (d * H) s (mem_filter.mp hz).2, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl e]
  exact nonunit_window_le R N s hH

/-- Orthogonality for one window. -/
lemma pars_window (R ρ : ℕ → ℝ) {d : ℕ} [NeZero d] (N h s : ℕ) :
    (d.totient : ℝ) * ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2 =
      ∑ χ : DirichletCharacter ℂ d, ‖∑ n ∈ cWin N h s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 := by
  rw [res_parseval]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.sum_sub_distrib]
  by_cases hχ : χ = 1
  · simp only [if_pos hχ]
    rw [Complex.ofReal_sum]
  · simp only [if_neg hχ, Finset.sum_const_zero]

lemma totient_ratio_le {X d : ℕ} (hd : 0 < d) (hdX : d ≤ X) : (d : ℝ) / d.totient ≤ 3 * L X := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := Progression.rowScale_le d hd
  have h2 : Real.log (d : ℝ) ≤ Real.log (2 * x X) := by
    apply Real.log_le_log hd0
    have : (d : ℝ) ≤ x X := by unfold x; exact_mod_cast hdX
    linarith
  have h3 : (1 : ℝ) + Real.log d ≤ L X := by unfold L; linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))

/-- Step 7 (a): the centred unit class sums over all windows. -/
lemma unit_T_sum_le (R ρ : ℕ → ℝ) {CW : ℝ} {K : ℕ} (hCW : 0 < CW) {X d H : ℕ} [NeZero d]
    (hX : 16 ≤ X) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    (hchar : ∀ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X),
      ‖∑ n ∈ cWin (Y X) (d * H) s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      CW * L X ^ (K + 2) * (x X * ((d * H : ℕ) : ℝ) + (if χ = 1 then
        x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0))) :
    ∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2 ≤
      (d : ℝ) * (3 * CW * L X ^ (K + 3) *
        (x X * H + x X * (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ))) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts (show 3 ≤ X by omega)
  have hZ' : (2 : ℝ) ≤ (sr2Z X ds3Theta : ℝ) := hZ
  have hZ0 : (0 : ℝ) < (sr2Z X ds3Theta : ℝ) := by linarith
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := one_le_L (by omega)
  have hd : 0 < d := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hqL := totient_ratio_le hd hdX
  have hhr : ((d * H : ℕ) : ℝ) = (d : ℝ) * H := by push_cast; ring
  have hcharacterCard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hchar' : (d.totient : ℝ) * ∑ s ∈ range (d * H + Y X),
      ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2 ≤
      CW * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
        x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ => pars_window R ρ (Y X) (d * H) s,
      Finset.sum_comm]
    calc ∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X), ‖∑ n ∈ cWin (Y X) (d * H) s,
          (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2
        ≤ ∑ χ : DirichletCharacter ℂ d, CW * L X ^ (K + 2) *
            (x X * ((d * H : ℕ) : ℝ) + (if χ = 1 then
              x X * (((d * H : ℕ) : ℝ)) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0)) :=
          Finset.sum_le_sum fun χ _ => hchar χ
      _ = CW * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
            x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_univ,
            hcharacterCard, nsmul_eq_mul]
          have hone : ∑ χ : DirichletCharacter ℂ d, (if χ = 1 then
              x X * (((d * H : ℕ) : ℝ)) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0) =
              x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) := by
            rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
            · rw [if_pos rfl]
            · intro χ _ hne
              rw [if_neg hne]
            · intro h1
              exact absurd (Finset.mem_univ _) h1
          rw [hone]
  have h1 : ∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2 ≤
      CW * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
        x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) / d.totient := by
    rw [le_div_iff₀ hφ, mul_comm]
    exact hchar'
  refine h1.trans ?_
  have e : CW * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
      x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) / d.totient =
      (d : ℝ) * (CW * L X ^ (K + 2) * (x X * H + (d : ℝ) / d.totient *
        (x X * (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)))) := by
    rw [hhr]
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hd0.le
  have hA : 0 ≤ x X * (H : ℝ) := by positivity
  have hB : 0 ≤ x X * (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) := by positivity
  have h3L : 1 ≤ 3 * L X := by linarith
  have hinner : x X * H + (d : ℝ) / d.totient * (x X * (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) ≤
      3 * L X * (x X * H + x X * (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) := by
    have t1 : x X * (H : ℝ) ≤ 3 * L X * (x X * H) := le_mul_of_one_le_left hA h3L
    have t2 : (d : ℝ) / d.totient * (x X * (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) ≤
        3 * L X * (x X * (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) :=
      mul_le_mul_of_nonneg_right hqL hB
    linarith
  calc CW * L X ^ (K + 2) * (x X * H + (d : ℝ) / d.totient *
        (x X * (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)))
      ≤ CW * L X ^ (K + 2) * (3 * L X * (x X * H + x X * (H : ℝ) ^ 2 /
          (sr2Z X ds3Theta : ℝ))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 3 * CW * L X ^ (K + 3) * (x X * H + x X * (H : ℝ) ^ 2 /
          (sr2Z X ds3Theta : ℝ)) := by ring

/-- The constant of `class_variance_gen`. -/
def CT (CW Cρ B : ℝ) : ℝ := 6 * CW + 216 * Cρ ^ 2 + 8 * B ^ 2

lemma CT_pos {CW : ℝ} (hCW : 0 < CW) (Cρ B : ℝ) : 0 < CT CW Cρ B := by
  unfold CT
  positivity

/-- The final arithmetic of `class_variance_gen`. -/
lemma class_arith (CWc Cρ B : ℝ) {x L Z D Hr : ℝ} (K : ℕ) (hx : 0 < x) (hL : 1 ≤ L)
    (hZ : 0 < Z) (hD : 0 < D) (hH : 1 ≤ Hr) :
    2 * (D * (3 * CWc * L ^ (K + 3) * (x * Hr + x * Hr ^ 2 / Z))) +
        3 * x * (D * (2 * (3 * L * (2 * Cρ)) ^ 2)) +
        2 * Hr * (D * Hr * (4 * B ^ 2 * L ^ 3 * (x / Z))) ≤
      D * ((6 * CWc + 216 * Cρ ^ 2 + 8 * B ^ 2) * x * L ^ (K + 3) * (Hr + Hr ^ 2 / Z)) := by
  have hLK2 : L ^ 2 ≤ L ^ (K + 3) := pow_le_pow_right₀ hL (by omega)
  have hLK3 : L ^ 3 ≤ L ^ (K + 3) := pow_le_pow_right₀ hL (by omega)
  have hLpos : 0 ≤ L ^ (K + 3) := by positivity
  set A : ℝ := x * Hr with hA
  set Bq : ℝ := x * Hr ^ 2 / Z with hBq
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bq := by positivity
  have hxA : x ≤ A := by rw [hA]; exact le_mul_of_one_le_right hx.le hH
  have e1 : 2 * (D * (3 * CWc * L ^ (K + 3) * (A + Bq))) +
      3 * x * (D * (2 * (3 * L * (2 * Cρ)) ^ 2)) +
      2 * Hr * (D * Hr * (4 * B ^ 2 * L ^ 3 * (x / Z))) =
      D * (6 * CWc * (L ^ (K + 3) * (A + Bq)) + 216 * Cρ ^ 2 * (L ^ 2 * x) +
        8 * B ^ 2 * (L ^ 3 * Bq)) := by
    rw [hBq]
    field_simp
    ring
  have e2 : D * ((6 * CWc + 216 * Cρ ^ 2 + 8 * B ^ 2) * x * L ^ (K + 3) * (Hr + Hr ^ 2 / Z)) =
      D * (6 * CWc * (L ^ (K + 3) * (A + Bq)) + 216 * Cρ ^ 2 * (L ^ (K + 3) * (A + Bq)) +
        8 * B ^ 2 * (L ^ (K + 3) * (A + Bq))) := by
    rw [hA, hBq]
    ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ hD.le
  have t1 : L ^ 2 * x ≤ L ^ (K + 3) * (A + Bq) :=
    mul_le_mul hLK2 (by linarith) hx.le hLpos
  have t2 : L ^ 3 * Bq ≤ L ^ (K + 3) * (A + Bq) :=
    mul_le_mul hLK3 (by linarith) hB0 hLpos
  have c1 : 0 ≤ 216 * Cρ ^ 2 := by positivity
  have c2 : (0 : ℝ) ≤ 8 * B ^ 2 := by positivity
  have u1 := mul_le_mul_of_nonneg_left t1 c1
  have u2 := mul_le_mul_of_nonneg_left t2 c2
  linarith

/-- Step 7, for an arbitrary pair `(R, ρ)`: the class sums of
`R - ρ · unitDensity d` over all clipped windows of length `d · H` and all residue classes. -/
theorem class_variance_gen (R ρ : ℕ → ℝ) {CW B : ℝ} {K : ℕ} (hCW : 0 < CW) {X d H : ℕ}
    [NeZero d] (hX : 16 ≤ X) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    (hRle : ∀ n, |R n| ≤ B * L X)
    (hRsupp : ∀ n, R n ≠ 0 → 0 < n ∧ n ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ n → sr2Z X ds3Theta ≤ p)
    (hchar : ∀ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X),
      ‖∑ n ∈ cWin (Y X) (d * H) s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      CW * L X ^ (K + 2) * (x X * ((d * H : ℕ) : ℝ) + (if χ = 1 then
        x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0)))
    {Cρ : ℝ} (hρ1 : ∀ n, |ρ n| ≤ Cρ)
    (hρ2 : ∑ n ∈ Icc 1 (Y X), |ρ (n + 1) - ρ n| ≤ Cρ) :
    ∑ s ∈ range (d * H + Y X), ∑ z : ZMod d, ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2 ≤
      (d : ℝ) * (CT CW Cρ B * x X * L X ^ (K + 3) *
        (H + (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ))) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts (show 3 ≤ X by omega)
  have hZ' : (2 : ℝ) ≤ (sr2Z X ds3Theta : ℝ) := hZ
  have hZ0 : (0 : ℝ) < (sr2Z X ds3Theta : ℝ) := by linarith
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := one_le_L (by omega)
  have hd : 0 < d := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
  have hCρ : 0 ≤ Cρ := (abs_nonneg _).trans (hρ1 0)
  have hqL := totient_ratio_le hd hdX
  have hq0 : 0 ≤ (d : ℝ) / d.totient := by positivity
  have hhr : ((d * H : ℕ) : ℝ) = (d : ℝ) * H := by push_cast; ring
  have hU1 := unit_T_sum_le R ρ hCW hX hH hspan hchar
  have hN1 : ∑ s ∈ range (d * H + Y X),
      ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 ≤
      ((d * H : ℕ) : ℝ) * (4 * B ^ 2 * L X ^ 3 * (x X / (sr2Z X ds3Theta : ℝ))) :=
    (sum_windows_le (fun n => (R n) ^ 2) (fun n => sq_nonneg _) (Y X) (d * H) _).trans
      (mul_le_mul_of_nonneg_left (nonunit_energy_le R hX hd hdX hRle hRsupp) (Nat.cast_nonneg _))
  have hcount : ((d * H + Y X : ℕ) : ℝ) ≤ 3 * x X := by
    have : d * H + Y X ≤ 3 * X := by unfold Y; omega
    unfold x
    exact_mod_cast this
  have hsplit : ∀ s : ℕ, ∑ z : ZMod d, ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2 =
      (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2) +
      ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2 := fun s =>
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hlat : (d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) ≤
      (d : ℝ) * (2 * (3 * L X * (2 * Cρ)) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hd0.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right hqL (by positivity)
  calc ∑ s ∈ range (d * H + Y X), ∑ z : ZMod d,
        ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2
      ≤ ∑ s ∈ range (d * H + Y X),
          ((2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
            (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2) +
            (d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d),
            (R n) ^ 2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [hsplit s]
        exact add_le_add (unit_window_le R ρ (Y X) (d * H) s hρ1 hρ2)
          (nonunit_window_classes R ρ (Y X) s hH)
    _ = 2 * (∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
            (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2) +
          ((d * H + Y X : ℕ) : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ∑ s ∈ range (d * H + Y X),
            ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ((d : ℝ) * (3 * CW * L X ^ (K + 3) *
            (x X * H + x X * (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)))) +
          3 * x X * ((d : ℝ) * (2 * (3 * L X * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ((d : ℝ) * H *
            (4 * B ^ 2 * L X ^ 3 * (x X / (sr2Z X ds3Theta : ℝ)))) := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul_of_nonneg_left hU1 (by norm_num)
          · exact mul_le_mul hcount hlat (by positivity) (by positivity)
        · rw [← hhr]
          exact mul_le_mul_of_nonneg_left hN1 (by positivity)
    _ ≤ (d : ℝ) * (CT CW Cρ B * x X * L X ^ (K + 3) *
          (H + (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ))) := by
        unfold CT
        exact class_arith CW Cρ B K hx0 hL hZ0 hd0 hHr

end

end Goldbach.Ds3V
