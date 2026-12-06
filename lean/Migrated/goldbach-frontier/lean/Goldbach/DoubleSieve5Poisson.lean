import Goldbach.DoubleSieve5PoissonAuxShell
import Goldbach.MajorArcGRHAux

/-! The complete bilinear sum and the double Poisson identity in K3H (5). -/

namespace Goldbach

open Finset DS5Plan DoubleSieve5Poisson Function
open scoped Classical ContDiff

noncomputable section

private theorem ds5_sum_complete_character {q : ℕ} [NeZero q] (c : ZMod q) :
    (∑ b : ZMod q, ZMod.stdAddChar (c * b)) = if c = 0 then (q : ℂ) else 0 := by
  by_cases hc : c = 0
  · simp [hc, ZMod.card]
  · rw [if_neg hc]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hc)

/-- The complete sum over both residues, including at modulus one. -/
theorem ds5_complete_bilinear : DS5Plan.completeBilinear := by
  intro q _ c j k hc
  have cinv : c * c⁻¹ = 1 := ZMod.mul_inv_of_unit c hc
  let a₀ := -k * c⁻¹
  have hzero (a : ZMod q) : c * a + k = 0 ↔ a = a₀ := by
    constructor
    · intro h
      have h' := congrArg (fun z : ZMod q => c⁻¹ * z) (eq_neg_of_add_eq_zero_left h)
      simpa [a₀, ← mul_assoc, mul_comm c⁻¹ c, cinv, mul_comm c⁻¹ (-k)] using h'
    · rintro rfl
      rw [show c * a₀ = -k * (c * c⁻¹) by dsimp [a₀]; ring, cinv]
      simp
  calc
    _ = ∑ a : ZMod q, ZMod.stdAddChar (j * a) *
          (∑ b : ZMod q, ZMod.stdAddChar ((c * a + k) * b)) := by
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ a : ZMod q, if a = a₀ then ZMod.stdAddChar (j * a₀) * (q : ℂ) else 0 := by
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a = a₀
      · simp [ds5_sum_complete_character, hzero, ha]
      · simp [ds5_sum_complete_character, hzero, ha]
    _ = (q : ℂ) * ZMod.stdAddChar (-j * k * c⁻¹) := by
      simp [a₀, mul_comm, mul_assoc]

namespace DoubleSieve5Poisson

/-- The paper's compact-support contract uses smooth amplitudes. -/
def poissonBilinearSmooth : Prop :=
  ∀ (q : ℕ) [NeZero q] (c : ZMod q) (A B : ℝ) (W : ℝ → ℝ → ℂ),
    IsUnit c → 0 < A → 0 < B → ContDiff ℝ ∞ (uncurry W) → HasCompactSupport (uncurry W) →
    (∑' jk : ℤ × ℤ, W ((jk.1 : ℝ) / A) ((jk.2 : ℝ) / B) *
        ZMod.stdAddChar (c * (jk.1 : ZMod q) * (jk.2 : ZMod q))) =
      ((A * B / q : ℝ) : ℂ) * ∑' jk : ℤ × ℤ,
        ft2 W ((jk.1 : ℝ) * A / q) ((jk.2 : ℝ) * B / q) *
          ZMod.stdAddChar (-(jk.1 : ZMod q) * (jk.2 : ZMod q) * c⁻¹)

theorem stdAddChar_int {q : ℕ} [NeZero q] (z : ℤ) :
    ZMod.stdAddChar (z : ZMod q) = e ((z : ℝ) / q) := by
  rw [ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

private def residueEquiv (q : ℕ) [NeZero q] : (ZMod q × ℤ) ≃ ℤ :=
  Equiv.ofBijective (fun p => (p.1.val : ℤ) + (q : ℤ) * p.2) (by
    constructor
    · rintro ⟨a, j⟩ ⟨b, k⟩ h
      have hr : a = b := by
        have hc := congrArg (fun n : ℤ => (n : ZMod q)) h
        simpa using hc
      subst b
      have hq : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne q)
      exact Prod.ext rfl (mul_left_cancel₀ hq (add_left_cancel h))
    · intro n
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_iff q n (n : ZMod q)).mp rfl
      exact ⟨⟨(n : ZMod q), k⟩, hk.symm⟩)

private def residueGrid (q : ℕ) [NeZero q] :
    ((ZMod q × ZMod q) × (ℤ × ℤ)) ≃ (ℤ × ℤ) :=
  (Equiv.prodProdProdComm _ _ _ _).trans ((residueEquiv q).prodCongr (residueEquiv q))

private theorem scaled_residue (q : ℕ) [NeZero q] (A : ℝ) (a : ZMod q) (j : ℤ) :
    (((a.val : ℤ) + (q : ℤ) * j : ℤ) : ℝ) / A = ((j : ℝ) + (a.val : ℝ) / q) / (A / q) := by
  push_cast
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ hq, mul_comm (j : ℝ), add_comm]

private theorem char_residue {q : ℕ} [NeZero q] (a : ZMod q) (j : ℤ) :
    e ((j : ℝ) * ((a.val : ℝ) / q)) = ZMod.stdAddChar ((j : ZMod q) * a) := by
  have h := stdAddChar_int (q := q) (j * (a.val : ℤ))
  simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_div_assoc] using h.symm

end DoubleSieve5Poisson

/-- The double Poisson identity with arbitrary smooth weights and both signed frequency axes. -/
theorem ds5_poisson_bilinear_smooth : poissonBilinearSmooth := by
  intro q _ c A B W hc hA hB hW hS
  let a := A / (q : ℝ)
  let b := B / (q : ℝ)
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ha : 0 < a := div_pos hA hq
  have hb : 0 < b := div_pos hB hq
  let F (p : ℤ × ℤ) := W ((p.1 : ℝ) / A) ((p.2 : ℝ) / B) *
    ZMod.stdAddChar (c * (p.1 : ZMod q) * (p.2 : ZMod q))
  let G (p : ℤ × ℤ) := ft2 W ((p.1 : ℝ) * a) ((p.2 : ℝ) * b)
  let H (u : ZMod q × ZMod q) (p : ℤ × ℤ) := G p *
    ZMod.stdAddChar (c * u.1 * u.2 + (p.1 : ZMod q) * u.1 + (p.2 : ZMod q) * u.2)
  have hF : Summable F := by
    apply Summable.of_norm
    simpa [F, norm_mul, norm_stdAddChar] using summable_scaled_lattice hS hA hB 0 0
  have hH (u : ZMod q × ZMod q) : Summable (H u) := by
    apply Summable.of_norm
    simpa [H, G, norm_mul, norm_stdAddChar] using summable_scaled_ft2 hW hS ha hb
  have unfold_residue (u : ZMod q × ZMod q) (p : ℤ × ℤ) :
      F (residueGrid q (u, p)) =
        W (((p.1 : ℝ) + (u.1.val : ℝ) / q) / a) (((p.2 : ℝ) + (u.2.val : ℝ) / q) / b) *
          ZMod.stdAddChar (c * u.1 * u.2) := by
    change W ((((u.1.val : ℤ) + (q : ℤ) * p.1 : ℤ) : ℝ) / A)
        ((((u.2.val : ℤ) + (q : ℤ) * p.2 : ℤ) : ℝ) / B) * _ = _
    rw [scaled_residue, scaled_residue]
    congr 1
    simp [residueGrid, residueEquiv, Equiv.prodProdProdComm]
  have hPoisson (u : ZMod q × ZMod q) :
      (∑' p : ℤ × ℤ, F (residueGrid q (u, p))) = ((a * b : ℝ) : ℂ) * ∑' p : ℤ × ℤ, H u p := by
    simp_rw [unfold_residue, tsum_mul_right]
    rw [lattice_poisson_scaled hW hS ha hb, mul_assoc, ← tsum_mul_right]
    congr 1
    apply tsum_congr
    intro p
    rw [e_add, char_residue, char_residue]
    simp only [G, H, AddChar.map_add_eq_mul]
    ring
  change (∑' p : ℤ × ℤ, F p) = _
  rw [← (residueGrid q).tsum_eq F]
  change (∑' p, (F ∘ (residueGrid q)) p) = _
  rw [(hF.comp_injective (residueGrid q).injective).tsum_prod, tsum_fintype]
  simp_rw [Function.comp_apply, hPoisson, ← mul_sum]
  rw [← Summable.tsum_finsetSum (fun u _ => hH u)]
  have hComplete (p : ℤ × ℤ) : (∑ u : ZMod q × ZMod q, H u p) =
      (q : ℂ) * (G p * ZMod.stdAddChar (-(p.1 : ZMod q) * (p.2 : ZMod q) * c⁻¹)) := by
    simp only [H, ← mul_sum, ← univ_product_univ, Finset.sum_product]
    rw [ds5_complete_bilinear q c _ _ hc]
    ring
  simp_rw [hComplete, tsum_mul_left, ← mul_assoc]
  have hprefactor : ((a * b : ℝ) : ℂ) * (q : ℂ) = ((A * B / q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    dsimp [a, b]
    field_simp
  rw [hprefactor]
  simp only [G, a, b, mul_div_assoc]

/-- The frozen statement follows from the version for arbitrary smooth compactly supported weights. -/
theorem ds5_poisson_bilinear : DS5Plan.poissonBilinear := by
  intro q _ c A B W hc hA hB hW hS
  exact ds5_poisson_bilinear_smooth q c A B W hc hA hB (hW.of_le le_top) hS

/-- Cancelling the gcd of the modulus and the fixed multiplier preserves the residual unit. -/
theorem ds5_reduced_modulus_dvd {q d V : ℕ} (hdq : d ∣ q) (hdV : d ∣ V) :
    q / q.gcd V ∣ q / d := by
  apply (Nat.dvd_div_iff_mul_dvd hdq).mpr
  have h := Nat.mul_dvd_mul_right (Nat.dvd_gcd hdq hdV) (q / q.gcd V)
  rwa [Nat.mul_div_cancel_left' (Nat.gcd_dvd_left _ _)] at h

/-- The unit mask on the divided coordinate follows from the exact gcd. -/
theorem ds5_exact_gcd_coprime {q m d : ℕ} [NeZero q] (hd : m.gcd q = d) :
    (m / d).Coprime (q / d) := by
  rw [← hd]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (NeZero.pos q))

/-- Formula (5) after dividing the short coordinate and expanding the two smooth masks.
Here `e₁` and `e₂` are the fixed multipliers on the two smooth sides. -/
theorem ds5_poisson_exact_gcd {q d₀ e₁ e₂ n h : ℕ} [NeZero q] [NeZero h]
    (a : (ZMod q)ˣ) (A B : ℝ) (W : ℝ → ℝ → ℂ) (hd₀ : d₀ ∣ q)
    (hn : n.Coprime (q / d₀)) (hh : h = q / q.gcd (d₀ * e₁ * e₂))
    (hA : 0 < A) (hB : 0 < B) (hW : ContDiff ℝ ∞ (uncurry W)) (hS : HasCompactSupport (uncurry W)) :
    let V := d₀ * e₁ * e₂
    let c : ZMod h := (((a : ZMod q).val * (V / q.gcd V) * n : ℕ) : ZMod h)
    (∑' p : ℤ × ℤ, W ((p.1 : ℝ) / A) ((p.2 : ℝ) / B) *
        e (((a : ZMod q).val : ℝ) * V * n * (p.1 : ℝ) * (p.2 : ℝ) / q)) =
      ((A * B / h : ℝ) : ℂ) * ∑' p : ℤ × ℤ,
        ft2 W ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h) *
          ZMod.stdAddChar (-(p.1 : ZMod h) * (p.2 : ZMod h) * c⁻¹) := by
  dsimp only
  set V := d₀ * e₁ * e₂ with hV
  set g := q.gcd V with hg
  let u := (a : ZMod q).val
  let c : ZMod h := ((u * (V / g) * n : ℕ) : ZMod h)
  have hgdq : g ∣ q := Nat.gcd_dvd_left _ _
  have hgdV : g ∣ V := Nat.gcd_dvd_right _ _
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos q)
  have hq : g * h = q := by rw [hh]; exact Nat.mul_div_cancel_left' hgdq
  have hhq : h ∣ q := ⟨g, by rw [← hq, Nat.mul_comm]⟩
  have hhd₀ : h ∣ q / d₀ := by
    rw [hh]
    apply ds5_reduced_modulus_dvd hd₀
    exact ⟨e₁ * e₂, by simp only [hV, Nat.mul_assoc]⟩
  have hcg : (V / g).Coprime h := by
    rw [hh]
    exact (Nat.coprime_div_gcd_div_gcd hgp).symm
  have hc : IsUnit c := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    have hu := (ZMod.val_coe_unit_coprime a).coprime_dvd_right hhq
    exact (hu.mul_left hcg).mul_left (hn.coprime_dvd_right hhd₀)
  have hfreq (p : ℤ × ℤ) :
      e ((u : ℝ) * V * n * (p.1 : ℝ) * (p.2 : ℝ) / q) =
        ZMod.stdAddChar (c * (p.1 : ZMod h) * (p.2 : ZMod h)) := by
    have hx := stdAddChar_int (q := h) (((u * (V / g) * n : ℕ) : ℤ) * p.1 * p.2)
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at hx
    simp only [c, Nat.cast_mul]
    rw [hx]
    congr 1
    have hqR : (q : ℝ) = (g : ℝ) * h := by exact_mod_cast hq.symm
    have hVR : (V : ℝ) = (g : ℝ) * (V / g : ℕ) := by exact_mod_cast (Nat.mul_div_cancel_left' hgdV).symm
    rw [hqR, hVR]
    field_simp [show (g : ℝ) ≠ 0 by exact_mod_cast hgp.ne',
      show (h : ℝ) ≠ 0 by exact_mod_cast NeZero.ne h]
  change (∑' p : ℤ × ℤ, W ((p.1 : ℝ) / A) ((p.2 : ℝ) / B) *
    e ((u : ℝ) * V * n * (p.1 : ℝ) * (p.2 : ℝ) / q)) = _
  simp_rw [hfreq]
  exact ds5_poisson_bilinear_smooth h c A B W hc hA hB hW hS

/-- Either zero frequency makes the Poisson summand independent of the numerator. -/
theorem ds5_project_poisson_axis {q h : ℕ} [NeZero q] [NeZero h] (c : (ZMod q)ˣ → ZMod h)
    (A : ℂ) {j k : ℤ} (hjk : j * k = 0) (a : (ZMod q)ˣ) :
    project (fun b => A * ZMod.stdAddChar (-(j : ZMod h) * (k : ZMod h) * (c b)⁻¹)) a = 0 := by
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hk (b : (ZMod q)ˣ) : A * ZMod.stdAddChar (-(j : ZMod h) * (k : ZMod h) * (c b)⁻¹) = A := by
    rcases mul_eq_zero.mp hjk with rfl | rfl <;> simp
  simp only [hk, project, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
    mul_comm (Nat.totient q : ℂ), mul_div_cancel_right₀ _ hφ, sub_self]

end

end Goldbach
