import Goldbach.DoubleSieve7PoissonDyad

namespace Goldbach.DS7

open Finset Function DS5Plan DoubleSieve5TypeI2Shell
open scoped ContDiff

noncomputable section

/-- The phase convention in `smoothChart_dual` expressed using the
ordinary inverse on the reduced residue ring. -/
theorem dualPhase_unitsMap {q h c : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    (z : (ZMod h)ˣ) (hz : (z : ZMod h) = c) (a : (ZMod q)ˣ) (n : ℕ) (k : ℤ) :
    ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ) * z⁻¹ * (ZMod.unitsMap hh a)⁻¹) : ZMod h) *
      (k : ZMod h) * invResidue n) = dualPhase c n (ZMod.unitsMap hh a : ZMod h) k := by
  unfold dualPhase
  rw [Units.val_mul, Units.val_mul, Units.coe_neg_one, ← ZMod.inv_coe_unit, ← ZMod.inv_coe_unit, hz]
  ring_nf

/-- The two axes have phase one and are annihilated by unit projection.
The residue mask and grouped coefficients use the same indices at every lift. -/
theorem project_common_rectangle {q h : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    (c : ℕ) (I : Finset ℕ) (S : Finset (ℤ × ℤ)) (J : Finset ℤ) (P : ℂ)
    (hJ : ∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ J)
    (W : ℕ → ℤ × ℤ → ℂ) (a : (ZMod q)ˣ) :
    project (fun v => P * ∑ n ∈ I.filter (fun n => n.Coprime h), ∑ p ∈ S,
      W n p * dualPhase c n (ZMod.unitsMap hh v : ZMod h) (p.1 * p.2)) a =
    project (fun v => P * shortPoissonSum c I J 0 (fun n k _ => dualCoefficient S (W n) k)
      (ZMod.unitsMap hh v : ZMod h)) a := by
  let I' := I.filter (fun n => n.Coprime h)
  let F (v : (ZMod q)ˣ) := P * ∑ n ∈ I', ∑ p ∈ S,
    W n p * dualPhase c n (ZMod.unitsMap hh v : ZMod h) (p.1 * p.2)
  let G (v : (ZMod q)ˣ) := P * shortPoissonSum c I J 0 (fun n k _ => dualCoefficient S (W n) k)
    (ZMod.unitsMap hh v : ZMod h)
  let A := P * ∑ n ∈ I', ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), W n p
  have hsplit (v : (ZMod q)ˣ) (n : ℕ) :
      (∑ p ∈ S, W n p * dualPhase c n (ZMod.unitsMap hh v : ZMod h) (p.1 * p.2)) =
        (∑ k ∈ J, dualCoefficient S (W n) k * dualPhase c n (ZMod.unitsMap hh v : ZMod h) k) +
          ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), W n p := by
    let phase := dualPhase c n (ZMod.unitsMap hh v : ZMod h)
    rw [← dual_group_sum S J (W n) phase hJ]
    have haxis : (∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), W n p) =
        ∑ p ∈ S.filter (fun p => p.1 * p.2 = 0), W n p * phase (p.1 * p.2) := by
      refine sum_congr rfl fun p hp => ?_
      simp [phase, dualPhase, (mem_filter.mp hp).2]
    rw [haxis]
    simpa only [not_not] using (sum_filter_add_sum_filter_not S
      (fun p => p.1 * p.2 ≠ 0) (fun p => W n p * phase (p.1 * p.2))).symm
  have he : (fun v => F v - G v) = fun _ => A := by
    funext v
    unfold F G A shortPoissonSum
    simp_rw [hsplit v]
    rw [sum_add_distrib]
    ring
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hconst : project (fun _ : (ZMod q)ˣ => A) a = 0 := by
    simp only [project, sum_const, card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, mul_comm (q.totient : ℂ), mul_div_cancel_right₀ _ hφ, sub_self]
  have h := project_sub F G a
  rw [he, hconst] at h
  exact sub_eq_zero.mp h.symm

/-- Project the common Poisson approximation in a fixed divisor stratum.
The resulting short sum is defined also on the extra unit lifts. -/
theorem projected_common_poisson_truncation {r : ℝ} (Derv : ℕ → ℝ) (hDerv : ∀ j, 0 ≤ Derv j)
    (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X g h d₀ d₁ d₂ t₁ t₂ : ℕ) [NeZero (g * h)] [NeZero h]
      (b : TwoSmoothBox) (W : ℕ → ℝ → ℝ → ℂ) (H : ℝ) (J : Finset ℤ),
      let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
      let c := V / g
      let A := b.left / (d₁ * t₁ : ℕ)
      let B := b.right / (d₂ * t₂ : ℕ)
      let T := A * B / h
      let S := commonRectangle X r A B H
      let I := dividedShort X g 1 d₀ b
      let f := commonPoissonCoeff S A B H (fun n => b.c (d₀ * n)) (fun n => W (d₀ * n))
      let hh : h ∣ g * h := dvd_mul_left _ _
      g ∣ V → h.Coprime c → d₀ ∣ g →
      0 < H → (h : ℝ) / H ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) →
      1 ≤ x X → (x X)⁻¹ ≤ A / h → (x X)⁻¹ ≤ B / h → T ≤ x X ^ 2 →
      0 ≤ L X → L X ≤ 2 * x X →
      (∀ n, ContDiff ℝ ∞ (uncurry (W n))) →
      (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) →
      (∀ n j p, ‖iteratedFDeriv ℝ j (uncurry (W n)) p‖ ≤ Derv j * x X ^ (11 * r * j) * L X ^ 2) →
      (∀ p ∈ S, p.1 * p.2 ≠ 0 → p.1 * p.2 ∈ J) →
      ∀ a : (ZMod (g * h))ˣ,
        ‖project (smoothChart X b d₀ d₁ d₂ t₁ t₂ W) a -
          project (fun v => (T : ℂ) * shortPoissonSum c I J ((h : ℝ) / H) f
            (ZMod.unitsMap hh v : ZMod h)) a‖ ≤
          C * x X ^ (-50 : ℝ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ‖b.c (d₀ * n)‖ := by
  obtain ⟨C, hC, ht⟩ := common_poisson_truncation Derv hDerv hr
  refine ⟨2 * C, by positivity, ?_⟩
  intro X g h d₀ d₁ d₂ t₁ t₂ _ _ b W H J V c A B T S I f hh hgV hc hd hH hDy hx hA hB hT hL hLX hW hS hder hJ a
  have hq := NeZero.pos (g * h)
  have hg : 0 < g := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hq)
  have hgd : (g * h).gcd V = g := by
    rw [← gcd_mul_eq_left_iff hg] at hc
    rwa [Nat.mul_div_cancel_left' hgV] at hc
  have hdq : d₀ ∣ g * h := hd.trans (dvd_mul_right _ _)
  have hd₀ : 0 < d₀ := Nat.pos_of_dvd_of_pos hd hg
  have hhv : h = (g * h) / (g * h).gcd V := by
    rw [hgd, Nat.mul_div_cancel_left _ hg]
  let z := ZMod.unitOfCoprime c hc.symm
  have hz : (z : ZMod h) = (V / (g * h).gcd V : ℕ) := by
    rw [hgd, ZMod.coe_unitOfCoprime]
  let U (n : ℕ) (p : ℤ × ℤ) := b.c (d₀ * n) *
    modulusScaledFT (W (d₀ * n)) A B H p ((h : ℝ) / H)
  let B₀ (v : (ZMod (g * h))ˣ) := (T : ℂ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ∑ p ∈ S,
    U n p * dualPhase c n (ZMod.unitsMap hh v : ZMod h) (p.1 * p.2)
  have hlocal (v : (ZMod (g * h))ˣ) : ‖smoothChart X b d₀ d₁ d₂ t₁ t₂ W v - B₀ v‖ ≤
      C * x X ^ (-50 : ℝ) * ∑ n ∈ I.filter (fun n => n.Coprime h), ‖b.c (d₀ * n)‖ := by
    have he : ∀ (v : (ZMod (g * h))ˣ) (n : ℕ) (k : ℤ), ZMod.stdAddChar ((↑((-1 : (ZMod h)ˣ) * z⁻¹ *
        (ZMod.unitsMap hh v)⁻¹) : ZMod h) * (k : ZMod h) * invResidue n) =
        dualPhase c n (ZMod.unitsMap hh v : ZMod h) k :=
      dualPhase_unitsMap hh z (ZMod.coe_unitOfCoprime _ _)
    have h := ht X (g * h) h d₀ d₁ d₂ t₁ t₂ b W H hdq hh hhv hH hDy hx hA hB hT hL hLX hW hS hder z hz v
    simpa only [B₀, U, dividedShort_eq_filter hd₀ hd, he] using h
  have hp : project B₀ a = project (fun v => (T : ℂ) *
      shortPoissonSum c I J ((h : ℝ) / H) f (ZMod.unitsMap hh v : ZMod h)) a :=
    project_common_rectangle hh c I S J (T : ℂ) hJ U a
  rw [← hp, ← project_sub]
  exact (norm_project_le_uniform hlocal a).trans_eq (by ring)

end

end Goldbach.DS7
