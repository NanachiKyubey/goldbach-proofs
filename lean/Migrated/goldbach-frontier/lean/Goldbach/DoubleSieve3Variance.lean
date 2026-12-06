import Goldbach.DoubleSieve3VarianceWindow
import Goldbach.DoubleSieve3VarianceFinite

/-! # Double sieve 3 · module V2: the restricted step variance of the overshoot weight

Theorem V (Steps 6–7) for the two parts of `R = R₂ + R₅` (Lemma V2), and
their sum (Lemma W):

* `ds3_step_window5_of : ds3_box_window5 → ds3_rho_regular5 → ds3_step_window5`;
* `ds3_step_window2_of : ds3_box_window2 → ds3_rho_regular2 → ds3_step_window2`;
* `ds3_step_window_of : ds3_box_window5 → ds3_box_window2 → ds3_rho_regular5 → ds3_rho_regular2 →
  ds3_step_window` (via `ds3_step_window_of_parts`, `|a + b|² ≤ 2|a|² + 2|b|²`).

For `X ≥ 16` (five factors) or `X ≥ 4^8` (two factors, where `Z ≥ 5`) at which the profile is
regular, Parseval and the reindexing (`DsV.grid_le_class_variance`) reduce the grid mean to the class
sums of all windows (`class_variance_gen`), whose inputs are the character windows
(`char_window5/2`), the size `|R_k| ≤ 1436·L` and the support of `R_k`. Small `X` and the
uniformity in the table: `stepWindow_of`. -/

namespace Goldbach.Ds3V

open Finset
open DsM1 (tupleSet tupList)
open scoped Classical

noncomputable section

/-! ### Size and support of the parts -/

lemma log_le_L {X : ℕ} (hX : 1 ≤ X) : Real.log (x X) ≤ L X := by
  have h := log_div_le_L hX (c := 1) le_rfl
  rwa [div_one] at h

lemma ds3Ord5_nonneg (τ : DSTable) (X n : ℕ) : 0 ≤ ds3Ord5 τ X n := by
  rw [ds3Ord5_eq]
  refine sum_nonneg fun t _ => ?_
  split_ifs
  · exact ds3Psi_nonneg _ _ _ _
  · exact le_rfl

lemma ds3Ord5_le {τ : DSTable} (hτ : ds3TableOK τ) (X n : ℕ) : ds3Ord5 τ X n ≤ 120 * 1436 := by
  rw [ds3Ord5_eq]
  calc _ ≤ ∑ _t ∈ tupleSet n, (1436 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        split_ifs
        · exact ds3Psi_le5 hτ X _ rfl
        · norm_num
    _ = ((tupleSet n).card : ℝ) * 1436 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 120 * 1436 := by
        have : ((tupleSet n).card : ℝ) ≤ 120 := by exact_mod_cast DsM1.card_tupleSet_le n
        linarith

lemma ds3R5_abs_le {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hX : 1 ≤ X) (n : ℕ) :
    |ds3R5 τ X n| ≤ 1436 * L X := by
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have h2 := DsM1.dsRw_nonneg X n
  have h2' := DsM1.dsRw_le_one X n
  have h3 := ds3Ord5_nonneg τ X n
  have h3' := ds3Ord5_le hτ X n
  have h0 : 0 ≤ ds3R5 τ X n := by unfold ds3R5; positivity
  rw [abs_of_nonneg h0]
  have hw : dsRw X n * ds3Ord5 τ X n ≤ 1 * (120 * 1436) := mul_le_mul h2' h3' h3 zero_le_one
  have hlog := log_le_L hX
  unfold ds3R5
  calc Real.log (x X) / 120 * dsRw X n * ds3Ord5 τ X n =
        Real.log (x X) / 120 * (dsRw X n * ds3Ord5 τ X n) := by ring
    _ ≤ Real.log (x X) / 120 * (120 * 1436) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1436 * Real.log (x X) := by ring
    _ ≤ 1436 * L X := by linarith

lemma ds3R5_ne_zero_factors {τ : DSTable} {X n : ℕ} (hX : 16 ≤ X) (h : ds3R5 τ X n ≠ 0) :
    0 < n ∧ n ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ n → sr2Z X ds3Theta ≤ p := by
  have hw : dsRw X n ≠ 0 := by
    intro h0
    apply h
    unfold ds3R5
    rw [h0]
    ring
  obtain ⟨h1, h2⟩ := DsV.dsRw_nat_support hX hw
  have hn0 : 0 < n := by omega
  refine ⟨hn0, h2, ?_⟩
  have hord : ds3Ord5 τ X n ≠ 0 := by
    intro h0
    apply h
    unfold ds3R5
    rw [h0, mul_zero]
  rw [ds3Ord5_eq] at hord
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hord
  have hmin : sr2Z X ds3Theta ≤ min t.1 (min t.2.1 (min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2))) := by
    by_contra hc
    exact hne (if_neg hc)
  simp only [le_min_iff] at hmin
  obtain ⟨m1, m2, m3, m4, m5⟩ := hmin
  intro p hp hpn
  have hmem : p ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn0.ne').mpr ⟨hp, hpn⟩
  have hmem' : p ∈ DsM1.tupList t := (DsM1.tupList_perm ht).mem_iff.mpr hmem
  simp only [DsM1.tupList, List.mem_cons, List.mem_nil_iff, or_false] at hmem'
  rcases hmem' with rfl | rfl | rfl | rfl | rfl <;> assumption

lemma ds3Ord2_nonneg (τ : DSTable) (X n : ℕ) : 0 ≤ ds3Ord2 τ X n := by
  rw [ds3Ord2_eq]
  refine sum_nonneg fun t _ => ?_
  split_ifs
  · exact ds3Psi_nonneg _ _ _ _
  · exact le_rfl

lemma ds3Ord2_le {τ : DSTable} (hτ : ds3TableOK τ) (X n : ℕ) : ds3Ord2 τ X n ≤ 2 * 528 := by
  rw [ds3Ord2_eq]
  calc _ ≤ ∑ _t ∈ pairSet n, (528 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        split_ifs
        · exact ds3Psi_le2 hτ X _ rfl
        · norm_num
    _ = ((pairSet n).card : ℝ) * 528 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * 528 := by
        have : ((pairSet n).card : ℝ) ≤ 2 := by exact_mod_cast card_pairSet_le n
        linarith

lemma ds3R2_abs_le {τ : DSTable} (hτ : ds3TableOK τ) {X : ℕ} (hX : 1 ≤ X) (n : ℕ) :
    |ds3R2 τ X n| ≤ 1436 * L X := by
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have h2 := DsM1.dsRw_nonneg X n
  have h2' := DsM1.dsRw_le_one X n
  have h3 := ds3Ord2_nonneg τ X n
  have h3' := ds3Ord2_le hτ X n
  have h0 : 0 ≤ ds3R2 τ X n := by unfold ds3R2; positivity
  rw [abs_of_nonneg h0]
  have hw : dsRw X n * ds3Ord2 τ X n ≤ 1 * (2 * 528) := mul_le_mul h2' h3' h3 zero_le_one
  have hlog := log_le_L hX
  unfold ds3R2
  calc Real.log (x X) / 2 * dsRw X n * ds3Ord2 τ X n =
        Real.log (x X) / 2 * (dsRw X n * ds3Ord2 τ X n) := by ring
    _ ≤ Real.log (x X) / 2 * (2 * 528) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 528 * Real.log (x X) := by ring
    _ ≤ 1436 * L X := by
        have : 0 ≤ L X := by linarith
        nlinarith

lemma ds3R2_ne_zero_factors {τ : DSTable} {X n : ℕ} (hX : 16 ≤ X) (h : ds3R2 τ X n ≠ 0) :
    0 < n ∧ n ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ n → sr2Z X ds3Theta ≤ p := by
  have hw : dsRw X n ≠ 0 := by
    intro h0
    apply h
    unfold ds3R2
    rw [h0]
    ring
  obtain ⟨h1, h2⟩ := DsV.dsRw_nat_support hX hw
  have hn0 : 0 < n := by omega
  refine ⟨hn0, h2, ?_⟩
  have hord : ds3Ord2 τ X n ≠ 0 := by
    intro h0
    apply h
    unfold ds3R2
    rw [h0, mul_zero]
  rw [ds3Ord2_eq] at hord
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hord
  have hmin : sr2Z X ds3Theta ≤ min t.1 t.2 := by
    by_contra hc
    exact hne (if_neg hc)
  simp only [le_min_iff] at hmin
  obtain ⟨m1, m2⟩ := hmin
  intro p hp hpn
  have hmem : p ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn0.ne').mpr ⟨hp, hpn⟩
  have hmem' : p ∈ pairList t := (pairList_perm ht).mem_iff.mpr hmem
  simp only [pairList, List.mem_cons, List.mem_nil_iff, or_false] at hmem'
  rcases hmem' with rfl | rfl <;> assumption

/-! ### Large `X` -/

/-- Theorem V for `R₅` at `X ≥ 16` at which `ρ₅` is regular. -/
theorem step_large5 {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound5 C K) {τ : DSTable}
    (hτ : ds3TableOK τ) {X d H : ℕ} (hX : 16 ≤ X) (hd : 1 ≤ d) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    {Cρ : ℝ} (hreg : Reg ds3Rho5 Cρ τ X) :
    gridMean (P X) (grid (P X))
        (fun α => ds3StepRk ds3R5 ds3Rho5 τ X d α * negativeBlock H ((d : ℝ) * α)) ≤
      CT ((2 + 2 * 1024 ^ 2) * CV5 C) Cρ 1436 * x X * L X ^ (K + 3) *
        (H + (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
  have hh1 : 1 ≤ d * H := Nat.mul_pos hd hH
  have hρ1 : ∀ n, |ds3Rho5 τ X n| ≤ Cρ := fun n => by
    rw [abs_of_nonneg (hreg.1 n).1]
    exact (hreg.1 n).2.1
  have hCW : 0 < (2 + 2 * 1024 ^ 2) * CV5 C := by
    have := CV5_pos hC
    positivity
  have h1 := DsV.grid_le_class_variance (seqG (ds3R5 τ X) (ds3Rho5 τ X) d) hspan
  have h2 := class_variance_gen (ds3R5 τ X) (ds3Rho5 τ X) (B := 1436) (K := K) hCW hX hH hspan
    (fun n => ds3R5_abs_le hτ (by omega) n) (fun n hn => ds3R5_ne_zero_factors hX hn)
    (fun χ => char_window5 hC hbox hτ hX hdX χ hh1 hspan) hρ1 hreg.2
  exact le_of_mul_le_mul_left (h1.trans h2) hd0

/-- Theorem V for `R₂` at `X ≥ 4^8` at which `ρ₂` is regular. -/
theorem step_large2 {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound2 C K) {τ : DSTable}
    (hτ : ds3TableOK τ) {X d H : ℕ} (hX : 65536 ≤ X) (hd : 1 ≤ d) (hH : 1 ≤ H)
    (hspan : d * H ≤ X) {Cρ : ℝ} (hreg : Reg ds3Rho2 Cρ τ X) :
    gridMean (P X) (grid (P X))
        (fun α => ds3StepRk ds3R2 ds3Rho2 τ X d α * negativeBlock H ((d : ℝ) * α)) ≤
      CT ((2 + 2 * 1024 ^ 2) * CV2 C) Cρ 1436 * x X * L X ^ (K + 3) *
        (H + (H : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hX16 : 16 ≤ X := by omega
  have hZ5 := five_le_Z hX
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
  have hh1 : 1 ≤ d * H := Nat.mul_pos hd hH
  have hρ1 : ∀ n, |ds3Rho2 τ X n| ≤ Cρ := fun n => by
    rw [abs_of_nonneg (hreg.1 n).1]
    exact (hreg.1 n).2.1
  have hCW : 0 < (2 + 2 * 1024 ^ 2) * CV2 C := by
    have := CV2_pos hC
    positivity
  have h1 := DsV.grid_le_class_variance (seqG (ds3R2 τ X) (ds3Rho2 τ X) d) hspan
  have h2 := class_variance_gen (ds3R2 τ X) (ds3Rho2 τ X) (B := 1436) (K := K) hCW hX16 hH hspan
    (fun n => ds3R2_abs_le hτ (by omega) n) (fun n hn => ds3R2_ne_zero_factors hX16 hn)
    (fun χ => char_window2 hC hbox hτ hX16 hZ5 hdX χ hh1 hspan) hρ1 hreg.2
  exact le_of_mul_le_mul_left (h1.trans h2) hd0

end

end Goldbach.Ds3V

namespace Goldbach

open Ds3V

/-! ### The interface theorems -/

/-- **Module V2, five factors** (step variance for `R₅`): the restricted step variance of `R₅`, from
the window variance of five-fold prime boxes (module B2) and the regularity of `ρ₅` (module A2r). -/
theorem ds3_step_window5_of (hBox : ds3_box_window5) (hRho : ds3_rho_regular5) :
    ds3_step_window5 :=
  stepWindow_of ds3R5 ds3Rho5 ds3R5_clip ds3Rho5_clip hRho fun hGRH Cρ => by
    obtain ⟨C, K, hC, hbox⟩ := hBox hGRH
    exact ⟨CT ((2 + 2 * 1024 ^ 2) * CV5 C) Cρ 1436, K + 3, 16,
      CT_pos (by have := CV5_pos hC; positivity) Cρ 1436,
      fun τ hτ X d H hX hd hH hspan hreg => step_large5 hC hbox hτ hX hd hH hspan hreg⟩

/-- **Module V2, two factors** (Lemma V2): the restricted step variance of `R₂`, from
the window variance of two-fold prime boxes (module B2) and the regularity of `ρ₂` (module A2r). -/
theorem ds3_step_window2_of (hBox : ds3_box_window2) (hRho : ds3_rho_regular2) :
    ds3_step_window2 :=
  stepWindow_of ds3R2 ds3Rho2 ds3R2_clip ds3Rho2_clip hRho fun hGRH Cρ => by
    obtain ⟨C, K, hC, hbox⟩ := hBox hGRH
    exact ⟨CT ((2 + 2 * 1024 ^ 2) * CV2 C) Cρ 1436, K + 3, 65536,
      CT_pos (by have := CV2_pos hC; positivity) Cρ 1436,
      fun τ hτ X d H hX hd hH hspan hreg => step_large2 hC hbox hτ hX hd hH hspan hreg⟩

/-! ### The sum of the parts (Lemma W) -/

lemma Ds3V.ds3StepRk_add (τ : DSTable) (X d : ℕ) (α : ℝ) :
    ds3StepRk ds3R ds3Rho τ X d α =
      ds3StepRk ds3R2 ds3Rho2 τ X d α + ds3StepRk ds3R5 ds3Rho5 τ X d α := by
  unfold ds3StepRk expSum ds3R ds3Rho
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  ring

lemma Ds3V.gridMean_add_le (M : ℕ) (E : Finset ℕ) (F G : ℝ → ℂ) :
    gridMean M E (fun α => F α + G α) ≤ 2 * gridMean M E F + 2 * gridMean M E G := by
  unfold gridMean
  have e : 2 * ((∑ k ∈ E, ‖F (gridPoint M k)‖ ^ 2) / (M : ℝ)) +
      2 * ((∑ k ∈ E, ‖G (gridPoint M k)‖ ^ 2) / (M : ℝ)) =
      (∑ k ∈ E, (2 * ‖F (gridPoint M k)‖ ^ 2 + 2 * ‖G (gridPoint M k)‖ ^ 2)) / (M : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun k _ => DsV.sq_norm_add_le _ _

/-- **Lemma W**: the step variance of `R = R₂ + R₅` from the two parts. -/
theorem ds3_step_window_of_parts (h2 : ds3_step_window2) (h5 : ds3_step_window5) :
    ds3_step_window := by
  intro hGRH
  obtain ⟨C₂, K₂, hC₂, hb₂⟩ := h2 hGRH
  obtain ⟨C₅, K₅, hC₅, hb₅⟩ := h5 hGRH
  refine ⟨2 * C₂ + 2 * C₅, K₂ + K₅, by positivity, ?_⟩
  intro τ hτ X d len hX hd hlen hspan
  have e : (fun α => ds3StepRk ds3R ds3Rho τ X d α * negativeBlock len ((d : ℝ) * α)) =
      fun α => ds3StepRk ds3R2 ds3Rho2 τ X d α * negativeBlock len ((d : ℝ) * α) +
        ds3StepRk ds3R5 ds3Rho5 τ X d α * negativeBlock len ((d : ℝ) * α) := by
    funext α
    rw [Ds3V.ds3StepRk_add, add_mul]
  rw [e]
  refine (Ds3V.gridMean_add_le _ _ _ _).trans ?_
  have hA := hb₂ τ hτ X d len hX hd hlen hspan
  have hB := hb₅ τ hτ X d len hX hd hlen hspan
  have hL : 1 ≤ L X := DsV.one_le_L (by omega)
  have hx0 : 0 ≤ x X := Nat.cast_nonneg _
  have hF : 0 ≤ (len : ℝ) + (len : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) := by positivity
  have hL2 : L X ^ K₂ ≤ L X ^ (K₂ + K₅) := pow_le_pow_right₀ hL (by omega)
  have hL5 : L X ^ K₅ ≤ L X ^ (K₂ + K₅) := pow_le_pow_right₀ hL (by omega)
  have t2 : C₂ * x X * L X ^ K₂ * (len + (len : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) ≤
      C₂ * x X * L X ^ (K₂ + K₅) * (len + (len : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ hF
    exact mul_le_mul_of_nonneg_left hL2 (by positivity)
  have t5 : C₅ * x X * L X ^ K₅ * (len + (len : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) ≤
      C₅ * x X * L X ^ (K₂ + K₅) * (len + (len : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ hF
    exact mul_le_mul_of_nonneg_left hL5 (by positivity)
  have e2 : (2 * C₂ + 2 * C₅) * x X * L X ^ (K₂ + K₅) *
      (len + (len : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ)) =
      2 * (C₂ * x X * L X ^ (K₂ + K₅) * (len + (len : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ))) +
      2 * (C₅ * x X * L X ^ (K₂ + K₅) * (len + (len : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ))) := by
    ring
  rw [e2]
  linarith

/-- **Module V2** (Lemmas V2 and W): the restricted step variance of the whole
overshoot weight `R = R₂ + R₅`, from the box windows (B2) and the profile regularity (A2r). -/
theorem ds3_step_window_of (hBox5 : ds3_box_window5) (hBox2 : ds3_box_window2)
    (hRho5 : ds3_rho_regular5) (hRho2 : ds3_rho_regular2) : ds3_step_window :=
  ds3_step_window_of_parts (ds3_step_window2_of hBox2 hRho2) (ds3_step_window5_of hBox5 hRho5)

end Goldbach
