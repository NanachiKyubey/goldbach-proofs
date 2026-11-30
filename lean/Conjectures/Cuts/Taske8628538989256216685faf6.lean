import Mathlib

theorem Conjectures.Cuts.Taske8628538989256216685faf6 : (∀ M h : ℤ, 0 ≤ h → 2 ≤ M-h → M-h ≤ 3 → 2*h^3 ≤ M^2 → M ≤ 5) := by
  intro M h hh hlow hhigh hr
  by_contra! hM
  have h3 : 3 ≤ h := by omega
  have hb : M ≤ 2*h := by omega
  have sq := mul_nonneg (show 0 ≤ 2*h-M by omega) (show 0 ≤ 2*h+M by omega)
  have cube := mul_nonneg (show 0 ≤ h-3 by omega) (sq_nonneg h)
  nlinarith [sq_nonneg (h-1)]
