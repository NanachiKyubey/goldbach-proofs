import Goldbach.DoubleSieve5Defs
import Goldbach.DoubleSieve3VarianceClasses

/-! From additive character windows to the restricted step estimate at the actual rough cutoff. -/

namespace Goldbach.DS5Variance

open Finset DS5Plan DsV Ds3V
open scoped Classical

noncomputable section

private theorem card_bigprimes_le {X d : ℕ} (Z : ℝ) (hd : 0 < d) (hdX : d ≤ X) :
    (((d.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ))).card : ℕ) : ℝ) ≤ 2 * L X := by
  set S : Finset ℕ := d.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ)) with hS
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
private theorem nonunit_energy_le (R : ℕ → ℝ) {B Z : ℝ} {X d : ℕ}
    (hX : 16 ≤ X) (hZ0 : 0 < Z) (hZx : Z ≤ x X) (hd : 0 < d)
    (hdX : d ≤ X) (hRle : ∀ n, |R n| ≤ B * L X)
    (hRsupp : ∀ n, R n ≠ 0 → 0 < n ∧ n ≤ Y X ∧ ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ (p : ℝ)) :
    ∑ n ∈ (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 ≤
      16 * B ^ 2 * L X ^ 3 * (x X / Z) := by
  have hx0 : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L X := one_le_L (by omega)
  set S : Finset ℕ := d.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ)) with hS
  set F := (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d) with hF
  set F' := F.filter (fun n => R n ≠ 0) with hF'
  have hsq : ∀ n : ℕ, (R n) ^ 2 ≤ (B * L X) ^ 2 := by
    intro n
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hRle n) 2
  have hsub : F' ⊆ S.biUnion (fun p => (Ioc 0 (0 + Y X)).filter (fun n => p ∣ n)) := by
    intro n hn
    obtain ⟨hnF, hne⟩ := mem_filter.mp hn
    obtain ⟨-, hcop⟩ := mem_filter.mp hnF
    obtain ⟨hn0, hnX, hfac⟩ := hRsupp n hne
    obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    rw [Finset.mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩, hfac p hp hpn⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, by omega⟩, hpn⟩
  have hcardp : ∀ p ∈ S, ((((Ioc 0 (0 + Y X)).filter (fun n => p ∣ n)).card : ℕ) : ℝ) ≤
      8 * (x X / Z) := by
    intro p hp
    have hpZ : Z ≤ (p : ℝ) := (mem_filter.mp hp).2
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    have hc := card_dvd_window 0 (Y X) p hp0
    have hYr : (Y X : ℝ) = 2 * x X := by simp [Y, x]
    have h1 : (Y X : ℝ) / p ≤ 2 * (x X / Z) := by
      rw [hYr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hx0.le hZ0 hpZ) (by norm_num)
    have h2 : (1 : ℝ) ≤ x X / Z := (le_div_iff₀ hZ0).mpr (by simpa using hZx)
    linarith
  have hcardF : ((F'.card : ℕ) : ℝ) ≤ 2 * L X * (8 * (x X / Z)) := by
    have h1 : F'.card ≤ ∑ p ∈ S, ((Ioc 0 (0 + Y X)).filter (fun n => p ∣ n)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((F'.card : ℕ) : ℝ) ≤
        ∑ p ∈ S, ((((Ioc 0 (0 + Y X)).filter (fun n => p ∣ n)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    calc ((F'.card : ℕ) : ℝ) ≤ ∑ p ∈ S, 8 * (x X / Z) :=
          h2.trans (Finset.sum_le_sum hcardp)
      _ = (S.card : ℝ) * (8 * (x X / Z)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * L X * (8 * (x X / Z)) :=
          mul_le_mul_of_nonneg_right (card_bigprimes_le Z hd hdX) (by positivity)
  calc ∑ n ∈ F, (R n) ^ 2 = ∑ n ∈ F', (R n) ^ 2 :=
        (Finset.sum_filter_of_ne fun n _ hne => by
          intro h0
          apply hne
          rw [h0]
          norm_num).symm
    _ ≤ ∑ _n ∈ F', (B * L X) ^ 2 := Finset.sum_le_sum fun n _ => hsq n
    _ = ((F'.card : ℕ) : ℝ) * (B * L X) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * L X * (8 * (x X / Z)) * (B * L X) ^ 2 :=
        mul_le_mul_of_nonneg_right hcardF (sq_nonneg _)
    _ = 16 * B ^ 2 * L X ^ 3 * (x X / Z) := by ring

/-- Step 7 (a): the centred unit class sums over all windows. -/
private theorem unit_T_sum_le (R ρ : ℕ → ℝ) {CW Z : ℝ} {K : ℕ} (hCW : 0 < CW) {X d H : ℕ} [NeZero d]
    (hX : 16 ≤ X) (hZ0 : 0 < Z) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    (hchar : ∀ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X),
      ‖∑ n ∈ cWin (Y X) (d * H) s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      CW * L X ^ (K + 2) * (x X * ((d * H : ℕ) : ℝ) + (if χ = 1 then
        x X * ((d * H : ℕ) : ℝ) ^ 2 / Z else 0))) :
    ∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2 ≤
      (d : ℝ) * (3 * CW * L X ^ (K + 3) *
        (x X * H + x X * (H : ℝ) ^ 2 / Z)) := by
  have hx0 : 0 < x X := Nat.cast_pos.mpr (by omega)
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
        x X * ((d * H : ℕ) : ℝ) ^ 2 / Z) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ => pars_window R ρ (Y X) (d * H) s,
      Finset.sum_comm]
    calc ∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X), ‖∑ n ∈ cWin (Y X) (d * H) s,
          (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2
        ≤ ∑ χ : DirichletCharacter ℂ d, CW * L X ^ (K + 2) *
            (x X * ((d * H : ℕ) : ℝ) + (if χ = 1 then
              x X * (((d * H : ℕ) : ℝ)) ^ 2 / Z else 0)) :=
          Finset.sum_le_sum fun χ _ => hchar χ
      _ = CW * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
            x X * ((d * H : ℕ) : ℝ) ^ 2 / Z) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_univ,
            hcharacterCard, nsmul_eq_mul]
          have hone : ∑ χ : DirichletCharacter ℂ d, (if χ = 1 then
              x X * (((d * H : ℕ) : ℝ)) ^ 2 / Z else 0) =
              x X * ((d * H : ℕ) : ℝ) ^ 2 / Z := by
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
        x X * ((d * H : ℕ) : ℝ) ^ 2 / Z) / d.totient := by
    rw [le_div_iff₀ hφ, mul_comm]
    exact hchar'
  refine h1.trans ?_
  have e : CW * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
      x X * ((d * H : ℕ) : ℝ) ^ 2 / Z) / d.totient =
      (d : ℝ) * (CW * L X ^ (K + 2) * (x X * H + (d : ℝ) / d.totient *
        (x X * (H : ℝ) ^ 2 / Z))) := by
    rw [hhr]
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hd0.le
  have hA : 0 ≤ x X * (H : ℝ) := by positivity
  have hB : 0 ≤ x X * (H : ℝ) ^ 2 / Z := by positivity
  have h3L : 1 ≤ 3 * L X := by linarith
  have hinner : x X * H + (d : ℝ) / d.totient * (x X * (H : ℝ) ^ 2 / Z) ≤
      3 * L X * (x X * H + x X * (H : ℝ) ^ 2 / Z) := by
    have t1 : x X * (H : ℝ) ≤ 3 * L X * (x X * H) := le_mul_of_one_le_left hA h3L
    have t2 : (d : ℝ) / d.totient * (x X * (H : ℝ) ^ 2 / Z) ≤
        3 * L X * (x X * (H : ℝ) ^ 2 / Z) :=
      mul_le_mul_of_nonneg_right hqL hB
    linarith
  calc CW * L X ^ (K + 2) * (x X * H + (d : ℝ) / d.totient *
        (x X * (H : ℝ) ^ 2 / Z))
      ≤ CW * L X ^ (K + 2) * (3 * L X * (x X * H + x X * (H : ℝ) ^ 2 /
          Z)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 3 * CW * L X ^ (K + 3) * (x X * H + x X * (H : ℝ) ^ 2 /
          Z) := by ring

/-- Step 7, for an arbitrary pair `(R, ρ)`: the class sums of
`R - ρ · unitDensity d` over all clipped windows of length `d · H` and all residue classes. -/
private theorem class_variance (R ρ : ℕ → ℝ) {CW B Z : ℝ} {K : ℕ} (hCW : 0 < CW) {X d H : ℕ}
    [NeZero d] (hX : 16 ≤ X) (hZ0 : 0 < Z) (hZx : Z ≤ x X) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    (hRle : ∀ n, |R n| ≤ B * L X)
    (hRsupp : ∀ n, R n ≠ 0 → 0 < n ∧ n ≤ Y X ∧ ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ (p : ℝ))
    (hchar : ∀ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X),
      ‖∑ n ∈ cWin (Y X) (d * H) s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      CW * L X ^ (K + 2) * (x X * ((d * H : ℕ) : ℝ) + (if χ = 1 then
        x X * ((d * H : ℕ) : ℝ) ^ 2 / Z else 0)))
    {Cρ : ℝ} (hρ1 : ∀ n, |ρ n| ≤ Cρ)
    (hρ2 : ∑ n ∈ Icc 1 (Y X), |ρ (n + 1) - ρ n| ≤ Cρ) :
    ∑ s ∈ range (d * H + Y X), ∑ z : ZMod d, ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2 ≤
      (d : ℝ) * (Ds3V.CT CW Cρ (2 * B) * x X * L X ^ (K + 3) *
        (H + (H : ℝ) ^ 2 / Z)) := by
  have hx0 : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L X := one_le_L (by omega)
  have hd : 0 < d := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
  have hCρ : 0 ≤ Cρ := (abs_nonneg _).trans (hρ1 0)
  have hqL := totient_ratio_le hd hdX
  have hq0 : 0 ≤ (d : ℝ) / d.totient := by positivity
  have hhr : ((d * H : ℕ) : ℝ) = (d : ℝ) * H := by push_cast; ring
  have hU1 := unit_T_sum_le R ρ hCW hX hZ0 hH hspan hchar
  have hN1 : ∑ s ∈ range (d * H + Y X),
      ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 ≤
      ((d * H : ℕ) : ℝ) * (16 * B ^ 2 * L X ^ 3 * (x X / Z)) :=
    (sum_windows_le (fun n => (R n) ^ 2) (fun n => sq_nonneg _) (Y X) (d * H) _).trans
      (mul_le_mul_of_nonneg_left (nonunit_energy_le R hX hZ0 hZx hd hdX hRle hRsupp) (Nat.cast_nonneg _))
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
            (x X * H + x X * (H : ℝ) ^ 2 / Z))) +
          3 * x X * ((d : ℝ) * (2 * (3 * L X * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ((d : ℝ) * H *
            (16 * B ^ 2 * L X ^ 3 * (x X / Z))) := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul_of_nonneg_left hU1 (by norm_num)
          · exact mul_le_mul hcount hlat (by positivity) (by positivity)
        · rw [← hhr]
          exact mul_le_mul_of_nonneg_left hN1 (by positivity)
    _ ≤ (d : ℝ) * (Ds3V.CT CW Cρ (2 * B) * x X * L X ^ (K + 3) *
          (H + (H : ℝ) ^ 2 / Z)) := by
        unfold Ds3V.CT
        have h := Ds3V.class_arith CW Cρ (2 * B) K hx0 hL hZ0 hd0 hHr
        convert h using 1; ring


/-- DS Theorem V transfer with an arbitrary positive rough cutoff and support through \(2X\). -/
theorem step_variance_of_character_windows {R ρ : DSWeight} {X d H : ℕ} {CW B Z Cρ : ℝ} {K : ℕ}
    (hX : 16 ≤ X) (hd : 1 ≤ d) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    (hCW : 0 < CW) (hZ : 0 < Z) (hZX : Z ≤ x X)
    (hRle : ∀ n, |R X n| ≤ B * L X)
    (hRsupp : ∀ n, R X n ≠ 0 → 0 < n ∧ n ≤ Y X ∧
      ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ (p : ℝ))
    (hρ1 : ∀ n, |ρ X n| ≤ Cρ)
    (hρ2 : ∑ n ∈ Icc 1 (Y X), |ρ X (n + 1) - ρ X n| ≤ Cρ)
    [NeZero d]
    (hchar : ∀ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X),
      ‖∑ n ∈ cWin (Y X) (d * H) s,
        (((R X n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ X n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      CW * L X ^ (K + 2) * (x X * ((d * H : ℕ) : ℝ) + (if χ = 1 then
        x X * ((d * H : ℕ) : ℝ) ^ 2 / Z else 0))) :
    gridMean (P X) (grid (P X)) (fun α => step R ρ X d α * negativeBlock H ((d : ℝ) * α)) ≤
      Ds3V.CT CW Cρ (2 * B) * x X * L X ^ (K + 3) * (H + (H : ℝ) ^ 2 / Z) := by
  have h₁ := DsV.grid_le_class_variance (seqG (R X) (ρ X) d) hspan
  have h₂ := class_variance (R X) (ρ X) hCW hX hZ hZX hH hspan hRle hRsupp hchar hρ1 hρ2
  exact le_of_mul_le_mul_left (h₁.trans h₂) (Nat.cast_pos.mpr hd)

end

end Goldbach.DS5Variance
