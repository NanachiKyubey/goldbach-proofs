import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

private noncomputable def cellIdx (t : ℝ) : Fin 4 :=
  if t < 1 then 0 else if t < 2 then 1 else if t < 3 then 2 else 3

private lemma cellIdx_eq_imp {t u : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 4) (hu0 : 0 ≤ u)
    (hu4 : u ≤ 4) (h : cellIdx t = cellIdx u) : |t - u| ≤ 1 := by
  simp only [cellIdx] at h
  split_ifs at h <;>
    first
      | exact absurd h (by decide)
      | (rw [abs_le]; constructor <;> linarith)

theorem Conjectures.Cuts.Task7947af6c15a885b82c48f7c1 : (∀ (x1 x2 : Fin (17 : ℕ) → ℝ), (∀ (x3 : Fin (17 : ℕ)), (1 / 2 : ℝ) ≤ x1 x3 ∧ x1 x3 ≤ (4161 / 1000 : ℝ) ∧ (1 / 2 : ℝ) ≤ x2 x3 ∧ x2 x3 ≤ (4161 / 1000 : ℝ)) → ∃ (x4 : Fin (17 : ℕ)) (x5 : Fin (17 : ℕ)), x4 ≠ x5 ∧ |x1 x5 - x1 x4| ≤ (3661 / 4000 : ℝ) ∧ |x2 x5 - x2 x4| ≤ (3661 / 4000 : ℝ)) := by
  intro x1 x2 hb
  have hs0 : (0 : ℝ) < 3661 / 4000 := by norm_num
  have hbx : ∀ p, (0 : ℝ) ≤ (x1 p - 1 / 2) / (3661 / 4000) ∧
      (x1 p - 1 / 2) / (3661 / 4000) ≤ 4 := by
    intro p
    obtain ⟨h1, h2, h3, h4⟩ := hb p
    refine ⟨div_nonneg (by linarith) hs0.le, ?_⟩
    rw [div_le_iff₀ hs0]
    linarith
  have hby : ∀ p, (0 : ℝ) ≤ (x2 p - 1 / 2) / (3661 / 4000) ∧
      (x2 p - 1 / 2) / (3661 / 4000) ≤ 4 := by
    intro p
    obtain ⟨h1, h2, h3, h4⟩ := hb p
    refine ⟨div_nonneg (by linarith) hs0.le, ?_⟩
    rw [div_le_iff₀ hs0]
    linarith
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p => (cellIdx ((x1 p - 1 / 2) / (3661 / 4000)),
      cellIdx ((x2 p - 1 / 2) / (3661 / 4000)))) (by simp)
  have hxeq : cellIdx ((x1 a - 1 / 2) / (3661 / 4000)) =
      cellIdx ((x1 b - 1 / 2) / (3661 / 4000)) := congrArg Prod.fst hfab
  have hyeq : cellIdx ((x2 a - 1 / 2) / (3661 / 4000)) =
      cellIdx ((x2 b - 1 / 2) / (3661 / 4000)) := congrArg Prod.snd hfab
  refine ⟨a, b, hab, ?_, ?_⟩
  · have h1 := cellIdx_eq_imp (hbx a).1 (hbx a).2 (hbx b).1 (hbx b).2 hxeq
    have he : x1 b - x1 a = (3661 / 4000 : ℝ) *
        ((x1 b - 1 / 2) / (3661 / 4000) - (x1 a - 1 / 2) / (3661 / 4000)) := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hs0), mul_div_cancel₀ _ (ne_of_gt hs0)]
      ring
    rw [he, abs_mul, abs_of_pos hs0]
    have h1' : |(x1 b - 1 / 2) / (3661 / 4000) - (x1 a - 1 / 2) / (3661 / 4000)| ≤ 1 := by
      rw [abs_sub_comm]
      exact h1
    calc (3661 / 4000 : ℝ) * |(x1 b - 1 / 2) / (3661 / 4000) - (x1 a - 1 / 2) / (3661 / 4000)|
        ≤ 3661 / 4000 * 1 := mul_le_mul_of_nonneg_left h1' hs0.le
      _ = 3661 / 4000 := mul_one _
  · have h1 := cellIdx_eq_imp (hby a).1 (hby a).2 (hby b).1 (hby b).2 hyeq
    have he : x2 b - x2 a = (3661 / 4000 : ℝ) *
        ((x2 b - 1 / 2) / (3661 / 4000) - (x2 a - 1 / 2) / (3661 / 4000)) := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hs0), mul_div_cancel₀ _ (ne_of_gt hs0)]
      ring
    rw [he, abs_mul, abs_of_pos hs0]
    have h1' : |(x2 b - 1 / 2) / (3661 / 4000) - (x2 a - 1 / 2) / (3661 / 4000)| ≤ 1 := by
      rw [abs_sub_comm]
      exact h1
    calc (3661 / 4000 : ℝ) * |(x2 b - 1 / 2) / (3661 / 4000) - (x2 a - 1 / 2) / (3661 / 4000)|
        ≤ 3661 / 4000 * 1 := mul_le_mul_of_nonneg_left h1' hs0.le
      _ = 3661 / 4000 := mul_one _
