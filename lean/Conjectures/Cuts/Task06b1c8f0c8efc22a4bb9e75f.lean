import Mathlib

open MeasureTheory Set

theorem Conjectures.Cuts.Task06b1c8f0c8efc22a4bb9e75f : (∀ (x1 : Set ℝ) (x2 x3 x4 : ℝ → ℂ), x1 ⊆ Set.Icc (0 : ℝ) (1 : ℝ) → Continuous x2 → Continuous x3 → Continuous x4 → ‖∫ (x9 : ℝ) in x1, x2 x9 * x3 x9 * x4 x9‖ ^ (8 : ℕ) ≤ (∫ (x9 : ℝ) in x1, ‖x2 x9‖ ^ (4 : ℕ)) * (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖x2 x9‖ ^ (2 : ℕ)) ^ (2 : ℕ) * (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖x3 x9‖ ^ (2 : ℕ)) ^ (4 : ℕ) * ∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖x4 x9‖ ^ (8 : ℕ)) := by
  intro s S A K hs hS hA hK
  have cauchy_sq {s : Set ℝ} (hs : s ⊆ Icc 0 1) {u v : ℝ → ℝ}
      (cu : Continuous u) (cv : Continuous v) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
      (∫ x in s, u x * v x)^2 ≤ (∫ x in s, (u x)^2)*(∫ x in s, (v x)^2) := by
    have mem {f : ℝ → ℝ} (cf : Continuous f) : MemLp f 2 (volume.restrict s) :=
      (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).2
        (((cf.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set hs)
    have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume.restrict s) Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall hu) (Filter.Eventually.of_forall hv)
      (by simpa using mem cu) (by simpa using mem cv)
    simp only [Real.rpow_two, ←Real.sqrt_eq_rpow] at cs
    have pos : 0 ≤ ∫ x in s, u x * v x := integral_nonneg (fun x => mul_nonneg (hu x) (hv x))
    have eqn := pow_le_pow_left₀ pos cs 2
    simpa only [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] using eqn
  let z := ‖∫ x in s, S x * A x * K x‖
  let u := ∫ x in s, ‖A x‖*(‖S x‖*‖K x‖)
  let v := ∫ x in s, ‖S x‖^2 * ‖K x‖^2
  let w := ∫ x in s, ‖S x‖^2 * ‖K x‖^4
  have zu : z ≤ u := by
    simpa only [z,u,norm_mul,mul_assoc,mul_left_comm,mul_comm] using
      norm_integral_le_integral_norm (μ:=volume.restrict s) (fun x => S x*A x*K x)
  have uv : u^2 ≤ (∫ x in s, ‖A x‖^2)*v := by
    simpa only [u,v,Pi.mul_apply,mul_pow] using cauchy_sq hs hA.norm (hS.norm.mul hK.norm)
      (fun _ => norm_nonneg _) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have vw : v^2 ≤ (∫ x in s, ‖S x‖^2)*w := by
    convert cauchy_sq hs hS.norm (hS.norm.mul (hK.norm.pow 2))
      (fun _ => norm_nonneg _) (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) using 1 <;>
      dsimp [v,w] <;> ring_nf
  have w8 : w^2 ≤ (∫ x in s, ‖S x‖^4) * (∫ x in s, ‖K x‖^8) := by
    simpa only [w,Pi.pow_apply,←pow_mul] using cauchy_sq hs (hS.norm.pow 2) (hK.norm.pow 4)
      (fun _ => sq_nonneg _) (fun _ => pow_nonneg (norm_nonneg _) _)
  have nonlocal (T : ℝ → ℂ) (cT : Continuous T) (k : ℕ) :
      (∫ x in s, ‖T x‖^k) ≤ (∫ x in Icc (0:ℝ) 1, ‖T x‖^k) :=
    setIntegral_mono_set ((cT.norm.pow k).continuousOn.integrableOn_compact isCompact_Icc)
      (Filter.Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) k) (Filter.Eventually.of_forall hs)
  have vp : 0≤v := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have wp : 0≤w := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (by positivity)
  have ap : 0≤ ∫ x in s, ‖A x‖^2 := integral_nonneg fun _ => sq_nonneg _
  have sp : 0≤ ∫ x in s, ‖S x‖^2 := integral_nonneg fun _ => sq_nonneg _
  have cp : 0≤ ∫ x in s, ‖S x‖^4 := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have kp : 0≤ ∫ x in s, ‖K x‖^8 := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have za := pow_le_pow_left₀ (norm_nonneg _) zu 8
  calc
    z^8 ≤ u^8 := za
    _ = (u^2)^4 := by ring
    _ ≤ ((∫ x in s, ‖A x‖^2)*v)^4 := pow_le_pow_left₀ (sq_nonneg _) uv 4
    _ = (∫ x in s, ‖A x‖^2)^4 * (v^2)^2 := by ring
    _ ≤ (∫ x in s, ‖A x‖^2)^4 * ((∫ x in s, ‖S x‖^2)*w)^2 := by gcongr
    _ = (∫ x in s, ‖A x‖^2)^4 * (∫ x in s, ‖S x‖^2)^2 * w^2 := by ring
    _ ≤ (∫ x in s, ‖A x‖^2)^4 * (∫ x in s, ‖S x‖^2)^2 *
      ((∫ x in s, ‖S x‖^4) * (∫ x in s, ‖K x‖^8)) := by gcongr
    _ = (∫ x in s, ‖S x‖^4) * (∫ x in s, ‖S x‖^2)^2 * (∫ x in s, ‖A x‖^2)^4 *
      (∫ x in s, ‖K x‖^8) := by ring
    _ ≤ _ := by
      have a := nonlocal S hS 2
      have b := nonlocal A hA 2
      have c := nonlocal K hK 8
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp a 2) cp)
        (pow_le_pow_left₀ ap b 4) (pow_nonneg ap 4) (mul_nonneg cp (sq_nonneg _)))
        c kp (mul_nonneg (mul_nonneg cp (sq_nonneg _)) (pow_nonneg (ap.trans b) _))
