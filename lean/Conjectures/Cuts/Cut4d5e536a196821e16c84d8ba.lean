import Mathlib

-- Parent: L-goldbach-cut-732c7de4d430495dae9e7b88, the two sided psi error bound on [10^6, 10^8] with 0 <= x.
-- Split by side. The upper side is exactly the verified statement L-goldbach-cut-16e69cc98eb5e79078b13618.
-- The lower side is the open task L-goldbach-cut-5aaad173885db78a4f9c8fa7, which is shared with
-- the canonical two sided task L-goldbach-cut-7297637066adea8289a754b2, so one lower side proof closes both.
-- Both sides hold by Buethe 2018, Math. Comp. 87: the psi error is below 0.94 sqrt x for 11 < x <= 10^19.

-- child 1 zh: [10^6, 10^8] 上 ψ(x) − x ≤ 0.94√x（上侧，已由核验模块 Task16e69cc98 证明）。
-- child 1 en: On [10^6, 10^8], psi(x) - x is at most 0.94 sqrt(x) (upper side, already verified as Task16e69cc98).
-- child 2 zh: [10^6, 10^8] 上 −0.94√x ≤ ψ(x) − x（下侧，唯一剩下的卡点）。
-- child 2 en: On [10^6, 10^8], psi(x) - x is at least -0.94 sqrt(x) (lower side, the only remaining obstacle).

theorem Conjectures.Cuts.Cut4d5e536a196821e16c84d8ba
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 hlo hhi
  refine ⟨abs_le.mpr ⟨h₂ x1 hlo hhi, h₁ x1 hlo hhi⟩, ?_⟩
  exact le_trans (by positivity) hlo
