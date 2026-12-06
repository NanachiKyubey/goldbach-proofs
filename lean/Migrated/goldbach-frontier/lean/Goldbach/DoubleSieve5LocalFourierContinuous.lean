import Goldbach.DoubleSieve5LocalFourierAuxSide
import Goldbach.DoubleSieve5LocalFourierAuxUnitMean
import Goldbach.DoubleSieve5LocalFourierAuxPhase

/-! The pointwise continuous-density part of the principal estimate in X1B §2. -/

namespace Goldbach

open Finset MeasureTheory Set DS5Plan
open scoped Classical

noncomputable section

namespace DoubleSieve5LocalFourier

private def additiveTest (n : ℕ) (cut : Set ℝ) (β : ℝ) (uv : ℝ × ℝ) : ℂ :=
  if (n : ℝ) * uv.1 * uv.2 ∈ cut then e (β * ((n : ℝ) * uv.1 * uv.2)) else 0

private theorem additiveTest_measurable (n : ℕ) {cut : Set ℝ} (hc : MeasurableSet cut) (β : ℝ) :
    Measurable (additiveTest n cut β) := by
  let p : ℝ × ℝ → ℝ := fun uv => (n : ℝ) * uv.1 * uv.2
  have hp : Measurable p := (measurable_fst.const_mul _).mul measurable_snd
  exact (contDiff_e.continuous.measurable.comp (hp.const_mul β)).piecewise (hp hc) measurable_const

private theorem additiveTest_bound (n : ℕ) (cut : Set ℝ) (β : ℝ) (uv : ℝ × ℝ) :
    ‖additiveTest n cut β uv‖ ≤ 1 := by
  unfold additiveTest
  split_ifs <;> simp [norm_e]

private theorem masked_box_atoms (X q : ℕ) (b : TwoSmoothBox) (d : ℕ × ℕ × ℕ)
    (hprod : b.productCut ⊆ Iic (x (Y X))) (β : ℝ) :
    maskedBox X b d (q / d.1, q / d.2.1, q / d.2.2) β =
      ∑ n ∈ maskedAtoms X d.1 (q / d.1) b.short b.nCut, b.c n *
        atomicSide X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog (fun u =>
          atomicSide X d.2.2 (q / d.2.2) b.right b.wCut b.rightLog (fun v =>
            additiveTest n b.productCut β (u,v))) := by
  simp only [maskedBox, boxSumWith, atomicSide, maskedAtoms, Finset.sum_filter]
  simp only [mul_sum, mul_ite, mul_zero, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  simp only [additiveTest, Nat.cast_mul, mul_ite, mul_zero, ← ite_and]
  let N : Prop := (n : ℝ) ∈ b.nCut ∧ d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1)
  let U : Prop := (u : ℝ) ∈ b.vCut ∧ d.2.1 ∣ u ∧ (u / d.2.1).Coprime (q / d.2.1)
  let V : Prop := (v : ℝ) ∈ b.wCut ∧ d.2.2 ∣ v ∧ (v / d.2.2).Coprime (q / d.2.2)
  let P : Prop := (n : ℝ) * u * v ∈ b.productCut
  have hcap : P → n * u * v ≤ Y X := by
    intro hp
    have h : (n : ℝ) * u * v ≤ (Y X : ℝ) := hprod hp
    exact_mod_cast h
  have heq : ((n : ℝ) ∈ b.nCut ∧ (u : ℝ) ∈ b.vCut ∧ (v : ℝ) ∈ b.wCut ∧ P ∧
      n * u * v ≤ Y X ∧
      (d.1 ∣ n ∧ d.2.1 ∣ u ∧ d.2.2 ∣ v ∧ (n / d.1).Coprime (q / d.1) ∧
        (u / d.2.1).Coprime (q / d.2.1) ∧ (v / d.2.2).Coprime (q / d.2.2))) ↔
      N ∧ U ∧ V ∧ P := by
    dsimp only [N, U, V]
    tauto
  simp only [and_assoc] at heq ⊢
  by_cases H : N ∧ U ∧ V ∧ P
  · rw [if_pos (heq.mpr H)]
    simp only [N, U, V, P, and_assoc] at H
    rw [if_pos H]
    rw [show β * ((n : ℝ) * u * v) = (n : ℝ) * u * v * β by ring]
    ring
  · rw [if_neg (H ∘ heq.mp)]
    simp only [N, U, V, P, and_assoc] at H
    rw [if_neg H]

private theorem difference_side_bounds (X q n : ℕ) (hX : 3 ≤ X) (b : TwoSmoothBox)
    (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (h₁ : 1 ≤ b.left) (h₂ : 1 ≤ b.right)
    (l₁ r₁ l₂ r₂ lo hi β : ℝ) (hv : b.vCut = Ioc l₁ r₁) (hw : b.wCut = Ioc l₂ r₂)
    (hp : b.productCut = Ioc lo hi) (hlo : x X / 8 ≤ lo) :
    let A₁ := atomicSide X d₁ (q / d₁) b.left b.vCut b.leftLog
    let A₂ := atomicSide X d₂ (q / d₂) b.right b.wCut b.rightLog
    let E₁ := smoothError X b.left b.vCut b.leftLog d₁ (q / d₁)
    let E₂ := smoothError X b.right b.wCut b.rightLog d₂ (q / d₂)
    let F := additiveTest n b.productCut β
    ‖A₁ (fun u => A₂ (fun v => F (u,v))) - E₁ (fun u => E₂ (fun v => F (u,v)))‖ ≤
      320 * (b.left / d₁) * (b.right / d₂) * L X ^ 2 / (1 + x X * |β|) := by
  let A₁ := atomicSide X d₁ (q / d₁) b.left b.vCut b.leftLog
  let A₂ := atomicSide X d₂ (q / d₂) b.right b.wCut b.rightLog
  let E₁ := smoothError X b.left b.vCut b.leftLog d₁ (q / d₁)
  let E₂ := smoothError X b.right b.wCut b.rightLog d₂ (q / d₂)
  let C₁ := continuousSide X d₁ (q / d₁) b.left b.vCut b.leftLog
  let C₂ := continuousSide X d₂ (q / d₂) b.right b.wCut b.rightLog
  let F := additiveTest n b.productCut β
  have hcw := hw ▸ (measurableSet_Ioc : MeasurableSet (Ioc l₂ r₂))
  have hFm : Measurable F := additiveTest_measurable n (hp ▸ measurableSet_Ioc) β
  have hFb : ∀ uv, ‖F uv‖ ≤ 1 := additiveTest_bound n b.productCut β
  have hC₁ (v : ℝ) : ‖C₁ (fun u => F (u,v))‖ ≤
      64 * (b.left / d₁) * L X / (1 + x X * |β|) := by
    have h := continuousSide_product_bound X d₁ (q / d₁) hX hd₁ b.leftLog h₁ hlo β ((n : ℝ) * v)
      (l := l₁) (r := r₁) (hi := hi)
    simpa only [C₁, F, additiveTest, hv, hp, mul_right_comm (n : ℝ)] using h
  have hC₂ (u : ℝ) : ‖C₂ (fun v => F (u,v))‖ ≤
      64 * (b.right / d₂) * L X / (1 + x X * |β|) := by
    simpa only [C₂, F, additiveTest, hw, hp] using
      continuousSide_product_bound X d₂ (q / d₂) hX hd₂ b.rightLog h₂ hlo β ((n : ℝ) * u)
        (l := l₂) (r := r₂) (hi := hi)
  have hC₁m : Measurable (fun v => C₁ (fun u => F (u,v))) :=
    continuousSide_right_measurable X d₁ (q / d₁) b.left b.vCut b.leftLog hFm
  have hexp : A₁ (fun u => A₂ (fun v => F (u,v))) - E₁ (fun u => E₂ (fun v => F (u,v))) =
      A₁ (fun u => C₂ (fun v => F (u,v))) + E₂ (fun v => C₁ (fun u => F (u,v))) :=
    mixed_side_eq X d₁ (q / d₁) d₂ (q / d₂) (zero_lt_one.trans_le h₁) (zero_lt_one.trans_le h₂)
      b.vCut b.wCut hcw b.leftLog b.rightLog F hFm hFb
  have hV := smoothSideVariation_div_le X d₂ (q / d₂) hX h₂ hd₂ b.wCut hcw b.rightLog
  have hLX := zero_le_one.trans (smooth_height_le_log X hX)
  have hX0 : 0 ≤ x X := by unfold x; positivity
  change ‖A₁ (fun u => A₂ (fun v => F (u,v))) - E₁ (fun u => E₂ (fun v => F (u,v)))‖ ≤ _
  rw [hexp]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (2 * (b.left / d₁) * L X) * (64 * (b.right / d₂) * L X / (1 + x X * |β|)) +
        (3 * (b.right / d₂) * L X) * (64 * (b.left / d₁) * L X / (1 + x X * |β|)) := by
      apply add_le_add
      · exact atomicSide_norm_le X d₁ (q / d₁) hX h₁ hd₁ b.vCut b.leftLog _ hC₂
      · exact (smoothError_norm_le X d₂ (q / d₂) (zero_lt_one.trans_le h₂) b.wCut hcw
          b.rightLog _ hC₁m hC₁).trans (mul_le_mul_of_nonneg_right hV (by positivity))
    _ = _ := by ring

private theorem mixed_box_bound (X : ℕ) (hX : 3 ≤ X) (b : TwoSmoothBox) {q : ℕ} [NeZero q]
    (d : ℕ × ℕ × ℕ) (hd : d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) {K B : ℝ}
    (hb : FixedBox X b K) (hc : ∀ n ∈ dyad X b.short, ‖b.c n‖ ≤ B) (hB : 0 ≤ B) (β : ℝ) :
    ‖maskedBox X b d (q / d.1, q / d.2.1, q / d.2.2) β -
      centeredPrincipal X q b d (fun y => e (β * y))‖ ≤
      640 * (b.short / d.1) * (b.left / d.2.1) * (b.right / d.2.2) * B * L X ^ 2 /
        (1 + x X * |β|) := by
  obtain ⟨hshort, hleft, hright, _, _, _, ⟨l₁, r₁, hv⟩, ⟨l₂, r₂, hw⟩, lo, hi, hlo, hhi, hp⟩ := hb
  have hd₀ := Nat.pos_of_dvd_of_pos hd.1 (NeZero.pos q)
  have hd₁ := Nat.pos_of_dvd_of_pos hd.2.1 (NeZero.pos q)
  have hd₂ := Nat.pos_of_dvd_of_pos hd.2.2 (NeZero.pos q)
  have hprod : b.productCut ⊆ Iic (x (Y X)) := by
    rw [hp, show x (Y X) = 2 * x X by simp [x, Y]]
    exact fun _ hy => hy.2.trans hhi
  let S := maskedAtoms X d.1 (q / d.1) b.short b.nCut
  let A₁ := atomicSide X d.2.1 (q / d.2.1) b.left b.vCut b.leftLog
  let A₂ := atomicSide X d.2.2 (q / d.2.2) b.right b.wCut b.rightLog
  let E₁ := smoothError X b.left b.vCut b.leftLog d.2.1 (q / d.2.1)
  let E₂ := smoothError X b.right b.wCut b.rightLog d.2.2 (q / d.2.2)
  let F (n : ℕ) := additiveTest n b.productCut β
  let V := 320 * (b.left / d.2.1) * (b.right / d.2.2) * L X ^ 2 / (1 + x X * |β|)
  rw [masked_box_atoms X q b d hprod β]
  have hE : centeredPrincipal X q b d (fun y => e (β * y)) =
      ∑ n ∈ S, b.c n * E₁ (fun u => E₂ (fun v => F n (u,v))) := by
    simp only [centeredPrincipal, S, maskedAtoms, sum_filter, E₁, E₂, F, additiveTest]
  rw [hE, ← sum_sub_distrib]
  change ‖∑ n ∈ S, (b.c n * A₁ (fun u => A₂ (fun v => F n (u,v))) -
    b.c n * E₁ (fun u => E₂ (fun v => F n (u,v))))‖ ≤ _
  simp only [← mul_sub]
  have hV : 0 ≤ V := by
    have : 0 ≤ x X := by unfold x; positivity
    positivity
  calc
    _ ≤ ∑ n ∈ S, ‖b.c n * (A₁ (fun u => A₂ (fun v => F n (u,v))) -
        E₁ (fun u => E₂ (fun v => F n (u,v))))‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, B * V := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [norm_mul]
      exact mul_le_mul (hc n (Finset.mem_filter.mp hn).1)
        (difference_side_bounds X q n hX b _ _ hd₁ hd₂ hleft hright _ _ _ _ _ _ β hv hw hp hlo)
        (norm_nonneg _) hB
    _ = (S.card : ℝ) * (B * V) := by simp
    _ ≤ (2 * (b.short / d.1)) * (B * V) :=
      mul_le_mul_of_nonneg_right (maskedAtoms_card_le X _ _ (zero_le_one.trans hshort) hd₀ _) (mul_nonneg hB hV)
    _ = _ := by dsimp only [V]; ring

end DoubleSieve5LocalFourier

open DoubleSieve5LocalFourier in
/-- The second inequality of `DS5Plan.principalEstimates`, valid at every real offset.
It only requires the pointwise coefficient clause of `HasMaskedTwists`. -/
theorem ds5_principal_continuous_box (K ε : ℝ) (family : ℕ → Set TwoSmoothBox)
    (hK : 1 ≤ K) (hε : 0 < ε) (hfamily : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q] (d : ℕ × ℕ × ℕ),
        b ∈ family X → FixedBox X b K → q ≤ Q X →
        (d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q) →
        let T := maskedBox X b d (q / d.1, q / d.2.1, q / d.2.2)
        ∀ β : ℝ, ‖(∑ a : (ZMod q)ˣ, chart T β a) / (Nat.totient q : ℂ) - principalError X q b d β‖ ≤
          C * x X ^ (1 + ε) / ((q : ℝ) * (1 + x X * |β|)) := by
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨M, hM, hLM⟩ := height_subpower η hη
  obtain ⟨B, hB, hcoeff⟩ := hfamily η hη
  obtain ⟨X₀, hX₀, hdiv⟩ := sr_divisor_budget_of η hη
  refine ⟨640 * B * K * M ^ 2, by positivity, X₀, hX₀,
    fun X hXX₀ b q _ d hf hb hqX hd β => ?_⟩
  let D := d.1 * d.2.1 * d.2.2
  let h := q / q.gcd D
  let R : ℂ := ((srMu h / (Nat.totient h : ℝ) : ℝ) : ℂ)
  let T := maskedBox X b d (q / d.1, q / d.2.1, q / d.2.2)
  let E := centeredPrincipal X q b d (fun y => e (β * y))
  let H := 1 + x X * |β|
  have hX : 3 ≤ X := hX₀.trans hXX₀
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx' : 0 < x X := zero_lt_one.trans_le hx
  have hH : 0 < H := by dsimp [H]; positivity
  have hL : 0 ≤ L X := zero_le_one.trans (smooth_height_le_log X hX)
  have hq := NeZero.pos q
  have hd₀ := Nat.pos_of_dvd_of_pos hd.1 hq
  have hd₁ := Nat.pos_of_dvd_of_pos hd.2.1 hq
  have hd₂ := Nat.pos_of_dvd_of_pos hd.2.2 hq
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos hd₀ hd₁) hd₂
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hq)
  let : NeZero h := ⟨hh.ne'⟩
  have hR : ‖R‖ ≤ (D : ℝ) * x X ^ η / q :=
    principal_ramanujan_bound hX hXX₀ hdiv hq hqX hD
  have hmix : ‖T β - E‖ ≤
      640 * (b.short / d.1) * (b.left / d.2.1) * (b.right / d.2.2) *
        (B * x X ^ η) * L X ^ 2 / H :=
    mixed_box_bound X hX b d hd hb (hcoeff X b hX hf).1 (by positivity) β
  have hpow : x X * (x X ^ η * x X ^ η) * (x X ^ η) ^ 2 = x X ^ (1 + ε) := calc
    _ = x X ^ (1 : ℝ) * (x X ^ η * x X ^ η) * (x X ^ η * x X ^ η) := by
      rw [Real.rpow_one, pow_two]
    _ = x X ^ (1 + (η + η) + (η + η)) := by
      simp only [← Real.rpow_add hx']
    _ = _ := by congr 1; dsimp [η]; ring
  change ‖(∑ a : (ZMod q)ˣ, chart T β a) / (Nat.totient q : ℂ) - principalError X q b d β‖ ≤ _
  rw [principal_chart_mean X b d hd (rfl : h = q / q.gcd D) β, principalError_test, ← mul_sub, norm_mul]
  change ‖R‖ * ‖T β - E‖ ≤ _
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  calc
    _ ≤ ((D : ℝ) * x X ^ η / q) *
        (640 * (b.short / d.1) * (b.left / d.2.1) * (b.right / d.2.2) *
          (B * x X ^ η) * L X ^ 2 / H) := mul_le_mul hR hmix (norm_nonneg _) (by positivity)
    _ = (640 * B * (b.short * b.left * b.right) * (x X ^ η * x X ^ η) * L X ^ 2) /
          ((q : ℝ) * H) := by
      dsimp only [D]
      push_cast
      field_simp
    _ ≤ (640 * B * (K * x X) * (x X ^ η * x X ^ η) * (M * x X ^ η) ^ 2) / ((q : ℝ) * H) := by
      have hScale := hb.2.2.2.2.1
      have hL' := hLM X hX
      gcongr
    _ = _ := by
      change _ = (640 * B * K * M ^ 2) * x X ^ (1 + ε) / ((q : ℝ) * H)
      rw [← hpow]
      ring

end

end Goldbach
