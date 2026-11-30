import Mathlib
import Conjectures.Cuts.Task5f859b375754df9a135c4965

open Filter

private theorem rpow_bound_step {C δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {H : ℕ} (hH1 : 1 ≤ H) (hLarge : 4 * C ≤ (H : ℝ) ^ (δ / 2)) :
    C * ((H + 1 : ℕ) : ℝ) ^ (1 - δ) ≤ (1 / 2 : ℝ) * (H : ℝ) ^ ((1 : ℝ) - δ / 2) := by
  have hHr1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hHr0 : (0 : ℝ) < (H : ℝ) := zero_lt_one.trans_le hHr1
  have h1d0 : 0 ≤ 1 - δ := by linarith
  have hstep1 : ((H + 1 : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by
    push_cast
    linarith
  have hstep2 : ((H + 1 : ℕ) : ℝ) ^ (1 - δ) ≤ (2 * (H : ℝ)) ^ (1 - δ) :=
    Real.rpow_le_rpow (by positivity) hstep1 h1d0
  have hstep3 : (2 * (H : ℝ)) ^ (1 - δ) = (2 : ℝ) ^ (1 - δ) * (H : ℝ) ^ (1 - δ) :=
    Real.mul_rpow (by norm_num) hHr0.le
  have h2pow : (2 : ℝ) ^ (1 - δ) ≤ (2 : ℝ) := by
    calc (2 : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hHpow_nonneg : 0 ≤ (H : ℝ) ^ (1 - δ) := Real.rpow_nonneg hHr0.le _
  have hstep4 : ((H + 1 : ℕ) : ℝ) ^ (1 - δ) ≤ 2 * (H : ℝ) ^ (1 - δ) := by
    calc ((H + 1 : ℕ) : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (1 - δ) * (H : ℝ) ^ (1 - δ) := by
          rwa [hstep3] at hstep2
      _ ≤ 2 * (H : ℝ) ^ (1 - δ) := mul_le_mul_of_nonneg_right h2pow hHpow_nonneg
  have hsplit : (H : ℝ) ^ ((1 : ℝ) - δ / 2) = (H : ℝ) ^ (δ / 2) * (H : ℝ) ^ (1 - δ) := by
    rw [← Real.rpow_add hHr0]
    congr 1
    ring
  rw [hsplit]
  calc C * ((H + 1 : ℕ) : ℝ) ^ (1 - δ)
      ≤ C * (2 * (H : ℝ) ^ (1 - δ)) := mul_le_mul_of_nonneg_left hstep4 hC.le
    _ = (1 / 2 : ℝ) * (4 * C) * (H : ℝ) ^ (1 - δ) := by ring
    _ ≤ (1 / 2 : ℝ) * (H : ℝ) ^ (δ / 2) * (H : ℝ) ^ (1 - δ) := by
        refine mul_le_mul_of_nonneg_right ?_ hHpow_nonneg
        linarith
    _ = (1 / 2 : ℝ) * ((H : ℝ) ^ (δ / 2) * (H : ℝ) ^ (1 - δ)) := by ring

theorem Conjectures.Cuts.Taskafead159beeb1193cbaf92f1 :
    have x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ [x2 : DecidablePred x1], ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∀ (x7 : ℕ), x5 ≤ x7 ^ (2 : ℕ) → x7 ≤ x5 → ↑(Finset.filter x1 (Finset.Icc x5 (x5 + x7))).card ≤ (1 / 2 : ℝ) * ↑x7 ^ ((1 : ℝ) - x3) := by
  classical
  dsimp only
  intro inst
  obtain ⟨δ, C, hδ0, hδ1, hC0, T₀, hMain⟩ :=
    Conjectures.Cuts.Task5f859b375754df9a135c4965 1 zero_lt_one
  have htend : Tendsto (fun m : ℕ => (m : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hδ0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨H₀, hH₀⟩ := tendsto_atTop_atTop.mp htend (4 * C)
  refine ⟨δ / 2, half_pos hδ0, by linarith, max (max T₀ 1) (H₀ ^ 2), ?_⟩
  intro X hX H hXH2 hHX
  have hT₀ : T₀ ≤ X := (le_max_left T₀ 1).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := (le_max_right T₀ 1).trans ((le_max_left _ _).trans hX)
  have hH₀sq : H₀ ^ 2 ≤ H ^ 2 := ((le_max_right _ _).trans hX).trans hXH2
  have hH₀le : H₀ ≤ H := by nlinarith
  have hH1 : 1 ≤ H := by nlinarith
  let X' : ℕ := X + H
  let H' : ℕ := H + 1
  have hTX' : T₀ ≤ X' := by omega
  have hH'X' : H' ≤ X' := by omega
  have hX'leH'2 : (X' : ℝ) ≤ (H' : ℝ) ^ 2 := by
    have hnat : X' ≤ H' ^ 2 := by
      dsimp [X', H']
      nlinarith
    exact_mod_cast hnat
  have hBound := hMain X' H' hTX' hH'X' hX'leH'2
  let B : Finset ℕ := (Finset.Icc (X' - H') X').filter
    (fun n => Even n ∧ ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)
  have hset : {n : ℕ | n ∈ (Finset.Icc (X' - H') X' : Set ℕ) ∧ Even n ∧
      ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n} = (B : Set ℕ) := by
    ext n
    simp [B]
  rw [hset, Set.ncard_coe_finset] at hBound
  let P : ℕ → Prop := fun n =>
    n % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x2 x3 : ℕ, Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = n
  have hSub : @Finset.filter ℕ P inst (Finset.Icc X (X + H)) ⊆ B := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnIcc, hmod, hno⟩ := hn
    rw [Finset.mem_Icc] at hnIcc
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ⟨⟨n / 6 * 3 + 2, by omega⟩, hno⟩⟩
    dsimp [X', H']
    omega
  have hCardLe : ((@Finset.filter ℕ P inst (Finset.Icc X (X + H))).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSub
  exact hCardLe.trans (hBound.trans (rpow_bound_step hC0 hδ0 hδ1 hH1 (hH₀ H hH₀le)))
