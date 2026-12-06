import Goldbach.DoubleSieve5LocalFourierAuxTwist

/-! The bounded-height Mellin estimate before the joint product cutoff. -/

namespace Goldbach.DoubleSieve5LocalFourier

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

/-- Uniform Mellin bound for the uncut centered principal product on its full height range. -/
theorem centeredPrincipal_uncut_bound (H : DirichletLZerosOnLine) (K ε : ℝ)
    (family : ℕ → Set TwoSmoothBox) (hK : 1 ≤ K) (hε : 0 < ε) (hfamily : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q : ℕ) [NeZero q] (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ),
      3 ≤ X → b ∈ family X → FixedBox X b K → q ≤ Q X →
      (d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) →
      (d.2.1 : ℝ) ≤ 2 * b.left → (d.2.2 : ℝ) ≤ 2 * b.right →
      ∀ t : ℝ, |t| ≤ x X ^ (4 : ℕ) →
        ‖centeredPrincipal X q { b with productCut := Set.univ } d (fun y => DS5Plan.mellin (y / x X) t)‖ ≤
          C * Real.sqrt ((x X / (d.1 * d.2.1 * d.2.2 : ℕ)) * (b.short / d.1)) * x X ^ ε := by
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨B, hB, hCoeff⟩ := hfamily η hη
  obtain ⟨C, hC, hTwist⟩ := smoothError_mellin_le H η hη
  refine ⟨2 * B * C ^ 2 * Real.sqrt K, by positivity,
    fun X q _ b d hX hf hb hqX hd hd₁D hd₂D t ht => ?_⟩
  obtain ⟨hshort, hleft, hright, _, hsc, _, ⟨l₁, r₁, hv⟩, ⟨l₂, r₂, hw⟩, _⟩ := hb
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hxp : 0 < x X := zero_lt_one.trans_le hx
  have hq := NeZero.pos q
  have hd₀ := Nat.pos_of_dvd_of_pos hd.1 hq
  have hd₁ := Nat.pos_of_dvd_of_pos hd.2.1 hq
  have hd₂ := Nat.pos_of_dvd_of_pos hd.2.2 hq
  have hd₀R : 0 < (d.1 : ℝ) := by exact_mod_cast hd₀
  have hd₁R : 0 < (d.2.1 : ℝ) := by exact_mod_cast hd₁
  have hd₂R : 0 < (d.2.2 : ℝ) := by exact_mod_cast hd₂
  have hqR : (q : ℝ) ≤ x X ^ (4 : ℕ) := calc
    _ ≤ Real.sqrt (x X) := (by exact_mod_cast hqX : (q : ℝ) ≤ (Q X : ℝ)).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
    _ ≤ x X := (Real.sqrt_le_iff).mpr ⟨hxp.le, by nlinarith⟩
    _ ≤ _ := by simpa using (pow_le_pow_right₀ hx (show 1 ≤ 4 by decide))
  have hm₁ : 0 < q / d.2.1 := Nat.div_pos (Nat.le_of_dvd hq hd.2.1) hd₁
  have hm₂ : 0 < q / d.2.2 := Nat.div_pos (Nat.le_of_dvd hq hd.2.2) hd₂
  let F := b.short / (d.1 : ℝ)
  let A := b.left / (d.2.1 : ℝ)
  let B' := b.right / (d.2.2 : ℝ)
  let D := d.1 * d.2.1 * d.2.2
  let W := (x X / (D : ℝ)) * F
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hD : 0 < (D : ℝ) := by dsimp [D]; push_cast; positivity
  let S := maskedAtoms X d.1 (q / d.1) b.short b.nCut
  have hS : ‖∑ n ∈ S, b.c n * DS5Plan.mellin (n : ℝ) t‖ ≤ 2 * F * (B * x X ^ η) := calc
    _ ≤ ∑ n ∈ S, ‖b.c n * DS5Plan.mellin (n : ℝ) t‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, B * x X ^ η := by
      refine Finset.sum_le_sum fun n hn => ?_
      simpa only [norm_mul, DS5Plan.mellin, norm_e, mul_one] using (hCoeff X b hX hf).1 n (mem_filter.mp hn).1
    _ = (S.card : ℝ) * (B * x X ^ η) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (maskedAtoms_card_le X _ _ (zero_le_one.trans hshort) hd₀ _)
      (by positivity)
  have hE₁ : ‖smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1) (fun u => DS5Plan.mellin u t)‖ ≤
      C * Real.sqrt A * x X ^ η := by
    rw [hv]
    exact hTwist X _ _ _ _ _ _ t hX hd₁ hm₁
      ((by exact_mod_cast Nat.le_of_dvd hq hd.2.1 : (d.2.1 : ℝ) ≤ q).trans hqR)
      ((by exact_mod_cast Nat.div_le_self q d.2.1 : ((q / d.2.1 : ℕ) : ℝ) ≤ q).trans hqR)
      hleft hd₁D ht
  have hE₂ : ‖smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2) (fun v => DS5Plan.mellin v t)‖ ≤
      C * Real.sqrt B' * x X ^ η := by
    rw [hw]
    exact hTwist X _ _ _ _ _ _ t hX hd₂ hm₂
      ((by exact_mod_cast Nat.le_of_dvd hq hd.2.2 : (d.2.2 : ℝ) ≤ q).trans hqR)
      ((by exact_mod_cast Nat.div_le_self q d.2.2 : ((q / d.2.2 : ℕ) : ℝ) ≤ q).trans hqR)
      hright hd₂D ht
  have hScale : F * A * B' ≤ K * (x X / (D : ℝ)) := by
    rw [← mul_div_assoc K (x X) (D : ℝ)]
    calc
      _ = (b.short * b.left * b.right) / (D : ℝ) := by
        dsimp only [F, A, B', D]
        push_cast
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hsc hD.le
  have hscale' : F * Real.sqrt A * Real.sqrt B' ≤ Real.sqrt K * Real.sqrt W := by
    rw [← Real.sqrt_mul (zero_le_one.trans hK)]
    have hs : F * Real.sqrt A * Real.sqrt B' = Real.sqrt (F * A * B' * F) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ F * A * B'), Real.sqrt_mul (by positivity : 0 ≤ F * A),
        Real.sqrt_mul hF]
      calc
        _ = (Real.sqrt F * Real.sqrt F) * Real.sqrt A * Real.sqrt B' := by rw [Real.mul_self_sqrt hF]
        _ = _ := by ring
    rw [hs]
    apply Real.sqrt_le_sqrt
    simpa only [W, mul_assoc] using mul_le_mul_of_nonneg_right hScale hF
  have hpow : x X ^ η * x X ^ η * x X ^ η = x X ^ ε := by
    simp only [← Real.rpow_add hxp]
    congr 1
    dsimp [η]
    ring
  rw [centeredPrincipal_mellin_uncut X q b d t hxp (zero_lt_one.trans_le hleft)
    (zero_lt_one.trans_le hright) (hv ▸ measurableSet_Ioc) (hw ▸ measurableSet_Ioc)]
  simp only [norm_mul, show ‖DS5Plan.mellin (x X)⁻¹ t‖ = 1 from norm_e _, one_mul]
  rw [← Finset.sum_filter]
  calc
    _ ≤ (2 * F * (B * x X ^ η)) * (C * Real.sqrt A * x X ^ η) *
        (C * Real.sqrt B' * x X ^ η) := by
      apply mul_le_mul (mul_le_mul hS hE₁ (norm_nonneg _) (by positivity)) hE₂ (norm_nonneg _) (by positivity)
    _ = (2 * B * C ^ 2) * (F * Real.sqrt A * Real.sqrt B') * x X ^ ε := by rw [← hpow]; ring
    _ ≤ _ := by
      change _ ≤ (2 * B * C ^ 2 * Real.sqrt K) * Real.sqrt W * x X ^ ε
      calc
        _ ≤ (2 * B * C ^ 2) * (Real.sqrt K * Real.sqrt W) * x X ^ ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale' (by positivity)) (by positivity)
        _ = _ := by ring

end

end Goldbach.DoubleSieve5LocalFourier
