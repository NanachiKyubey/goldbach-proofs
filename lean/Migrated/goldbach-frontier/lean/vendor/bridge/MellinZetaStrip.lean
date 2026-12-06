import GRHCompact.Statements

namespace GoldbachBridge.GRHTransfer

/-- The only zero location required by the sampled prime-pair argument. -/
def MellinZetaStrip : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1/2

theorem mellin_strip_from_dirichlet (h : DirichletLZerosOnLine) : MellinZetaStrip := by
  intro s h₀ h₁ hz
  exact h 1 1 s h₀ h₁ (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz)

theorem mellin_strip_from_riemann (h : RiemannHypothesis) : MellinZetaStrip := by
  intro s h₀ h₁ hz
  apply h s hz
  · rintro ⟨n,rfl⟩
    have he : ((-2:ℂ)*((n:ℂ)+1)).re = -2*((n:ℝ)+1) := by simp [Complex.mul_re]
    change 0 < ((-2:ℂ)*((n:ℂ)+1)).re at h₀
    rw [he] at h₀
    linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  · intro he
    simp only [he,Complex.one_re,lt_self_iff_false] at h₁

end GoldbachBridge.GRHTransfer
