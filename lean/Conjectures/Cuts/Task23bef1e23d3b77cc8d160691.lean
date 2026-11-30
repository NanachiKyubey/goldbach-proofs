import Mathlib

open MeasureTheory

theorem Conjectures.Cuts.Task23bef1e23d3b77cc8d160691 : (∀ (x1 : Set ℝ) (x2 x3 x4 x5 x6 : ℝ → ℂ) (x7 x8 : ℝ), MeasureTheory.MemLp x2 (2 : ENNReal) (MeasureTheory.MeasureSpace.volume.restrict x1) → MeasureTheory.MemLp x3 (2 : ENNReal) (MeasureTheory.MeasureSpace.volume.restrict x1) → MeasureTheory.MemLp (fun (x11 : ℝ) => x4 x11 - x2 x11) (2 : ENNReal) (MeasureTheory.MeasureSpace.volume.restrict x1) → MeasureTheory.MemLp (fun (x12 : ℝ) => x5 x12 - x3 x12) (2 : ENNReal) (MeasureTheory.MeasureSpace.volume.restrict x1) → MeasureTheory.AEStronglyMeasurable x6 (MeasureTheory.MeasureSpace.volume.restrict x1) → (∀ᵐ (x14 : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict x1, ‖x6 x14‖ = (1 : ℝ)) → ∫ (x15 : ℝ) in x1, ‖x2 x15‖ ^ (2 : ℕ) ≤ x7 → ∫ (x16 : ℝ) in x1, ‖x3 x16‖ ^ (2 : ℕ) ≤ x7 → ∫ (x17 : ℝ) in x1, ‖x4 x17 - x2 x17‖ ^ (2 : ℕ) ≤ x8 → ∫ (x18 : ℝ) in x1, ‖x5 x18 - x3 x18‖ ^ (2 : ℕ) ≤ x8 → ‖(∫ (x19 : ℝ) in x1, x2 x19 * x3 x19 * x6 x19) - ∫ (x19 : ℝ) in x1, x4 x19 * x5 x19 * x6 x19‖ ≤ (2 : ℝ) * √(x7 * x8) + x8) := by
  intro M f g F G z B E hf hg hF hG zm zu bf bg ef eg
  have phase_pair_bound {μ : Measure ℝ}
      {f g z : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
      (hz : ∀ᵐ x ∂μ, ‖z x‖=1) {B E : ℝ}
      (bf : (∫ x, ‖f x‖^2 ∂μ) ≤ B) (eg : (∫ x, ‖g x‖^2 ∂μ) ≤ E) :
      ‖∫ x, f x * g x * z x ∂μ‖ ≤ Real.sqrt (B*E) := by
    have cs := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) Real.HolderConjugate.two_two
      (by simpa using hf : MemLp f (ENNReal.ofReal 2) μ)
      (by simpa using hg : MemLp g (ENNReal.ofReal 2) μ)
    simp only [Real.rpow_two, ←Real.sqrt_eq_rpow] at cs
    have b0 : 0≤B := (integral_nonneg (fun x => sq_nonneg ‖f x‖)).trans bf
    rw [Real.sqrt_mul b0]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := integral_congr_ae (hz.mono fun x hx => by simp [hx])
      _ ≤ _ := cs.trans (mul_le_mul (Real.sqrt_le_sqrt bf) (Real.sqrt_le_sqrt eg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let u := fun x => F x-f x
  let v := fun x => G x-g x
  let I (a b : ℝ → ℂ) := ∫ x in M, a x*b x*z x
  have int {a b : ℝ → ℂ} (ha : MemLp a 2 (volume.restrict M)) (hb : MemLp b 2 (volume.restrict M)) :
      Integrable (fun x => a x*b x*z x) (volume.restrict M) :=
    (ha.integrable_mul hb).mul_bdd zm (zu.mono fun _ h => h.le)
  have ident : I F G = I f g + (I f v + I u g + I u v) := by
    let h₀ := fun x => f x*g x*z x
    let h₁ := fun x => f x*v x*z x
    let h₂ := fun x => u x*g x*z x
    let h₃ := fun x => u x*v x*z x
    have i₀ : Integrable h₀ (volume.restrict M) := int hf hg
    have i₁ : Integrable h₁ (volume.restrict M) := int hf hG
    have i₂ : Integrable h₂ (volume.restrict M) := int hF hg
    have i₃ : Integrable h₃ (volume.restrict M) := int hF hG
    have eqn : (fun x => F x*G x*z x) = h₀+(h₁+h₂+h₃) := by
      funext x
      dsimp [h₀,h₁,h₂,h₃,u,v]
      ring
    calc
      _ = ∫ x in M, (h₀+(h₁+h₂+h₃)) x := congrArg (fun h : ℝ → ℂ => ∫ x in M, h x) eqn
      _ = _ := by
        rw [integral_add' i₀ ((i₁.add i₂).add i₃),integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂]
  change ‖I f g - I F G‖ ≤ _
  rw [ident,sub_add_cancel_left,norm_neg]
  have v1 := phase_pair_bound hf hG zu bf eg
  have v2 := phase_pair_bound hF hg zu ef bg
  have v3 := phase_pair_bound hF hG zu ef eg
  have e0 : 0≤E := (integral_nonneg (fun x => sq_nonneg ‖F x-f x‖)).trans ef
  rw [mul_comm E B] at v2
  rw [←sq,Real.sqrt_sq e0] at v3
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add v1 v2)) v3).trans_eq (by ring))
