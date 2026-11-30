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

theorem Conjectures.Cuts.Task8237f19c8af83b1434c5e027 : (∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) → ∃ (x6 : Fin (17 : ℕ)) (x7 : Fin (17 : ℕ)), x6 ≠ x7 ∧ |x1 x6 - x1 x7| ≤ (367553 / 400000 : ℝ) ∧ |x2 x6 - x2 x7| ≤ (367553 / 400000 : ℝ)) := by
  intro x1 x2 x3 x4 hb
  have hone : ∀ i, (1 : ℝ) ≤ |x3 i| + |x4 i| := by
    intro i
    obtain ⟨hfr, -, -, -, -⟩ := hb i
    have ha1 : x3 i ^ 2 ≤ |x3 i| := by
      have h1 : |x3 i| ≤ 1 := by
        nlinarith [abs_nonneg (x3 i), sq_abs (x3 i), hfr, sq_nonneg (x4 i)]
      nlinarith [sq_abs (x3 i), abs_nonneg (x3 i), h1]
    have ha2 : x4 i ^ 2 ≤ |x4 i| := by
      have h1 : |x4 i| ≤ 1 := by
        nlinarith [abs_nonneg (x4 i), sq_abs (x4 i), hfr, sq_nonneg (x3 i)]
      nlinarith [sq_abs (x4 i), abs_nonneg (x4 i), h1]
    linarith
  have hs0 : (0 : ℝ) < 367553 / 400000 := by norm_num
  have hbx : ∀ p, (0 : ℝ) ≤ (x1 p - 1 / 2) / (367553 / 400000) ∧
      (x1 p - 1 / 2) / (367553 / 400000) ≤ 4 := by
    intro p
    obtain ⟨-, hw1, hw2, -, -⟩ := hb p
    have h1 := hone p
    refine ⟨div_nonneg (by linarith) hs0.le, ?_⟩
    rw [div_le_iff₀ hs0]
    linarith
  have hby : ∀ p, (0 : ℝ) ≤ (x2 p - 1 / 2) / (367553 / 400000) ∧
      (x2 p - 1 / 2) / (367553 / 400000) ≤ 4 := by
    intro p
    obtain ⟨-, -, -, hw3, hw4⟩ := hb p
    have h1 := hone p
    refine ⟨div_nonneg (by linarith) hs0.le, ?_⟩
    rw [div_le_iff₀ hs0]
    linarith
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p => (cellIdx ((x1 p - 1 / 2) / (367553 / 400000)),
      cellIdx ((x2 p - 1 / 2) / (367553 / 400000)))) (by simp)
  have hxeq : cellIdx ((x1 a - 1 / 2) / (367553 / 400000)) =
      cellIdx ((x1 b - 1 / 2) / (367553 / 400000)) := congrArg Prod.fst hfab
  have hyeq : cellIdx ((x2 a - 1 / 2) / (367553 / 400000)) =
      cellIdx ((x2 b - 1 / 2) / (367553 / 400000)) := congrArg Prod.snd hfab
  refine ⟨a, b, hab, ?_, ?_⟩
  · have h1 := cellIdx_eq_imp (hbx a).1 (hbx a).2 (hbx b).1 (hbx b).2 hxeq
    have he : x1 a - x1 b = (367553 / 400000 : ℝ) *
        ((x1 a - 1 / 2) / (367553 / 400000) - (x1 b - 1 / 2) / (367553 / 400000)) := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hs0), mul_div_cancel₀ _ (ne_of_gt hs0)]
      ring
    rw [he, abs_mul, abs_of_pos hs0]
    have h1' : |(x1 a - 1 / 2) / (367553 / 400000) - (x1 b - 1 / 2) / (367553 / 400000)| ≤ 1 := h1
    calc (367553 / 400000 : ℝ) * |(x1 a - 1 / 2) / (367553 / 400000) - (x1 b - 1 / 2) / (367553 / 400000)|
        ≤ 367553 / 400000 * 1 := mul_le_mul_of_nonneg_left h1' hs0.le
      _ = 367553 / 400000 := mul_one _
  · have h1 := cellIdx_eq_imp (hby a).1 (hby a).2 (hby b).1 (hby b).2 hyeq
    have he : x2 a - x2 b = (367553 / 400000 : ℝ) *
        ((x2 a - 1 / 2) / (367553 / 400000) - (x2 b - 1 / 2) / (367553 / 400000)) := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hs0), mul_div_cancel₀ _ (ne_of_gt hs0)]
      ring
    rw [he, abs_mul, abs_of_pos hs0]
    have h1' : |(x2 a - 1 / 2) / (367553 / 400000) - (x2 b - 1 / 2) / (367553 / 400000)| ≤ 1 := h1
    calc (367553 / 400000 : ℝ) * |(x2 a - 1 / 2) / (367553 / 400000) - (x2 b - 1 / 2) / (367553 / 400000)|
        ≤ 367553 / 400000 * 1 := mul_le_mul_of_nonneg_left h1' hs0.le
      _ = 367553 / 400000 := mul_one _
