import Goldbach.DoubleSieve6VarianceFine
import Goldbach.DoubleSieve6VariancePrime

/-! Finite nonnegative combinations of exact prime and composite-box whole
factors, with their common-ramp profile and step variance. -/

namespace Goldbach.DS6

open Finset DS5Plan DS5Variance
open scoped Classical

noncomputable section

structure WholeFactor (s : Slot) (t : ℝ) where
  weight : DSWeight
  profile : DSWeight
  mass : ℝ
  atom : ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X), |weight X n| ≤ C * L X
  regular : ProfileRegular profile
  uniform : UniformProfile profile (commonCutoff s) mass
  variance : StepVariance (step weight profile) t

def WholeFactor.prime (H : DirichletLZerosOnLine) (s : Slot) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    WholeFactor s t where
  weight := primeWeight s t
  profile := primeProfile s
  mass := 1
  atom := ⟨1, by norm_num, 3, le_rfl, fun X hX n _ => by
    simpa only [one_mul] using primeWeight_atom_bound s t (by omega : 1 ≤ X) n⟩
  regular := primeProfile_regular s
  uniform := primeProfile_uniform s
  variance := prime_stepVariance H s ht ht'

def WholeFactor.fine (H : DirichletLZerosOnLine) {J k : ℕ} (hJ : 0 < J)
    (hk : 2 ≤ k) (hk' : k ≤ 7) (s : Slot) {g : Layout} (ht : 1 / 8 < g.cutoff)
    (ht' : g.cutoff < 1 / 7) (j : FineCell J k) : WholeFactor s g.cutoff where
  weight := fineWeight s g j
  profile := fineProfile s g j
  mass := fineMass g j
  atom := ⟨5040, by norm_num, 3, le_rfl, fun X hX n _ => by
    unfold fineWeight
    split_ifs
    · exact fineRawWeight_bound hk' s g j (by omega) n
    · rw [abs_zero]
      exact mul_nonneg (by norm_num) (zero_le_one.trans (PowerSavingGap.one_le_L X))⟩
  regular := fineProfile_regular hJ hk hk' s ht ht' j
  uniform := fineProfile_uniform hJ hk hk' s ht ht' j
  variance := fine_stepVariance H hJ hk hk' s ht ht' j

private theorem step_add (R S ρ σ : DSWeight) (X d : ℕ) (α : ℝ) :
    step (fun X n => R X n + S X n) (fun X n => ρ X n + σ X n) X d α =
      step R ρ X d α + step S σ X d α := by
  simp only [step, expSum, dsWC, Complex.ofReal_add, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

private theorem step_smul (c : ℝ) (R ρ : DSWeight) (X d : ℕ) (α : ℝ) :
    step (fun X n => c * R X n) (fun X n => c * ρ X n) X d α =
      (c : ℂ) * step R ρ X d α := by
  simp only [step, expSum, dsWC, Complex.ofReal_mul, mul_sum]
  exact sum_congr rfl fun n _ => by ring

private theorem stepVariance_add {R S ρ σ : DSWeight} {t : ℝ}
    (hR : StepVariance (step R ρ) t) (hS : StepVariance (step S σ) t) :
    StepVariance (step (fun X n => R X n + S X n) (fun X n => ρ X n + σ X n)) t := by
  obtain ⟨C₁, K₁, hC₁, X₁, hX₁, h₁⟩ := hR
  obtain ⟨C₂, K₂, hC₂, X₂, _, h₂⟩ := hS
  refine ⟨2 * (C₁ + C₂), K₁ + K₂, by positivity, max X₁ X₂,
    hX₁.trans (le_max_left ..), ?_⟩
  intro X hX d H hd hH hspan
  have hX₃ : 3 ≤ X := hX₁.trans ((le_max_left ..).trans hX)
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hLog := PowerSavingGap.one_le_L X
  let k (α : ℝ) := negativeBlock H ((d : ℝ) * α)
  let M := (H : ℝ) + (H : ℝ) ^ 2 / x X ^ t
  have hM : 0 ≤ M := by dsimp [M]; positivity
  simp_rw [step_add, add_mul]
  refine (Ds3V.gridMean_add_le _ _ _ _).trans ?_
  show 2 * gridMean (P X) (grid (P X)) (fun α => step R ρ X d α * k α) +
        2 * gridMean (P X) (grid (P X)) (fun α => step S σ X d α * k α) ≤
    2 * (C₁ + C₂) * x X * L X ^ (K₁ + K₂) * M
  have ha := (h₁ X ((le_max_left ..).trans hX) d H hd hH hspan).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLog (by omega : K₁ ≤ K₁ + K₂)) (by positivity)) hM)
  have hb := (h₂ X ((le_max_right ..).trans hX) d H hd hH hspan).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLog (by omega : K₂ ≤ K₁ + K₂)) (by positivity)) hM)
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
    (mul_le_mul_of_nonneg_left hb (by norm_num))).trans_eq (by ring)

private theorem stepVariance_smul {R ρ : DSWeight} {t : ℝ} (c : ℝ)
    (h : StepVariance (step R ρ) t) :
    StepVariance (step (fun X n => c * R X n) (fun X n => c * ρ X n)) t := by
  obtain ⟨C, K, hC, X₀, hX₀, h⟩ := h
  refine ⟨1 + c ^ 2 * C, K, by positivity, X₀, hX₀, ?_⟩
  intro X hX d H hd hH hspan
  have hLog := PowerSavingGap.one_le_L X
  let F (α : ℝ) := step R ρ X d α * negativeBlock H ((d : ℝ) * α)
  have he : gridMean (P X) (grid (P X)) (fun α => (c : ℂ) * F α) =
      c ^ 2 * gridMean (P X) (grid (P X)) F := by
    unfold gridMean
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_sum, mul_div_assoc]
  simp_rw [step_smul, mul_assoc]
  change gridMean (P X) (grid (P X)) (fun α => (c : ℂ) * F α) ≤ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (h X hX d H hd hH hspan) (sq_nonneg c)).trans ?_
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hMass : 0 ≤ (H : ℝ) + (H : ℝ) ^ 2 / x X ^ t :=
    add_nonneg (Nat.cast_nonneg H) (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hx _))
  calc
    _ = (c ^ 2 * C) * x X * L X ^ K * ((H : ℝ) + (H : ℝ) ^ 2 / x X ^ t) := by ring
    _ ≤ _ := by
      have hC' : c ^ 2 * C ≤ 1 + c ^ 2 * C := le_add_of_nonneg_left zero_le_one
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hx)
          (pow_nonneg (zero_le_one.trans hLog) K)) hMass

def WholeFactor.add {s : Slot} {t : ℝ} (U V : WholeFactor s t) : WholeFactor s t where
  weight X n := U.weight X n + V.weight X n
  profile X n := U.profile X n + V.profile X n
  mass := U.mass + V.mass
  atom := by
    obtain ⟨C, hC, X₁, hX₁, h₁⟩ := U.atom
    obtain ⟨D, hD, X₂, _, h₂⟩ := V.atom
    refine ⟨C + D, by positivity, max X₁ X₂, hX₁.trans (le_max_left ..), fun X hX n hn => ?_⟩
    exact (abs_add_le _ _).trans ((add_le_add (h₁ X ((le_max_left ..).trans hX) n hn)
      (h₂ X ((le_max_right ..).trans hX) n hn)).trans_eq (by ring))
  regular := by
    obtain ⟨C, hC, X₁, hX₁, h₁⟩ := U.regular
    obtain ⟨D, hD, X₂, _, h₂⟩ := V.regular
    refine ⟨C + D, by positivity, max X₁ X₂, hX₁.trans (le_max_left ..), fun X hX => ?_⟩
    obtain ⟨ha, hb⟩ := h₁ X ((le_max_left ..).trans hX)
    obtain ⟨hc, hd⟩ := h₂ X ((le_max_right ..).trans hX)
    constructor
    · exact fun n hn => ⟨add_nonneg (ha n hn).1 (hc n hn).1, add_le_add (ha n hn).2 (hc n hn).2⟩
    · calc
        _ ≤ ∑ n ∈ Icc 1 (Y X), (|U.profile X (n + 1) - U.profile X n| +
            |V.profile X (n + 1) - V.profile X n|) := by
          refine sum_le_sum fun n _ => ?_
          change |U.profile X (n + 1) + V.profile X (n + 1) - (U.profile X n + V.profile X n)| ≤ _
          rw [show U.profile X (n + 1) + V.profile X (n + 1) - (U.profile X n + V.profile X n) =
            (U.profile X (n + 1) - U.profile X n) + (V.profile X (n + 1) - V.profile X n) by ring]
          exact abs_add_le _ _
        _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hb hd
  uniform := by
    intro ε hε
    obtain ⟨X₁, hX₁, h₁⟩ := U.uniform (ε / 2) (by positivity)
    obtain ⟨X₂, _, h₂⟩ := V.uniform (ε / 2) (by positivity)
    refine ⟨max X₁ X₂, hX₁.trans (le_max_left ..), fun X hX n hn => ?_⟩
    rw [show U.profile X n + V.profile X n - (U.mass + V.mass) * commonCutoff s X n =
      (U.profile X n - U.mass * commonCutoff s X n) +
        (V.profile X n - V.mass * commonCutoff s X n) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (h₁ X ((le_max_left ..).trans hX) n hn)
      (h₂ X ((le_max_right ..).trans hX) n hn)).trans_eq (by ring))
  variance := stepVariance_add U.variance V.variance

def WholeFactor.smul {s : Slot} {t : ℝ} (c : ℝ) (hc : 0 ≤ c) (U : WholeFactor s t) : WholeFactor s t where
  weight X n := c * U.weight X n
  profile X n := c * U.profile X n
  mass := c * U.mass
  atom := by
    obtain ⟨C, hC, X₀, hX₀, h⟩ := U.atom
    refine ⟨1 + c * C, by positivity, X₀, hX₀, fun X hX n hn => ?_⟩
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (h X hX n hn) hc).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (PowerSavingGap.one_le_L X)))
  regular := by
    obtain ⟨C, hC, X₀, hX₀, h⟩ := U.regular
    refine ⟨1 + c * C, by positivity, X₀, hX₀, fun X hX => ?_⟩
    obtain ⟨hb, hv⟩ := h X hX
    constructor
    · exact fun n hn => ⟨mul_nonneg hc (hb n hn).1,
        (mul_le_mul_of_nonneg_left (hb n hn).2 hc).trans (by linarith)⟩
    · simp_rw [← mul_sub, abs_mul, abs_of_nonneg hc]
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hv hc).trans (by linarith)
  uniform := by
    intro ε hε
    have hDen : 0 < c + 1 := by positivity
    let δ := ε / (c + 1)
    have hδ : 0 < δ := div_pos hε hDen
    obtain ⟨X₀, hX₀, h⟩ := U.uniform δ hδ
    refine ⟨X₀, hX₀, fun X hX n hn => ?_⟩
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (h X hX n hn) hc).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
        (by dsimp [δ]; field_simp))
  variance := stepVariance_smul c U.variance

/-- Any such finite combination supplies the exact center and step fields
for a branch with that whole weight and profile. -/
theorem WholeFactor.wholeOK {s : Slot} {t : ℝ} (h : WholeFactor s t) (ht : 1 / 8 ≤ t)
    (b : Branch) (p : RangeParams) (hW : b.whole = h.weight) (hρ : b.profile = h.profile) :
    DS6.WholeOK (b.wholeTransform p.primeSide) b.stepTransform p := by
  obtain ⟨C, hC, hAtom⟩ := h.atom
  refine branch_wholeOK_of_stepVariance b p hC ht ?_ ?_ ?_
  · simpa only [hW] using hAtom
  · rw [hρ]
    exact h.regular
  · simpa only [Branch.stepTransform, hW, hρ] using h.variance

end

end Goldbach.DS6
