import Goldbach.DoubleSieveMeanAuxLimit

/-! # Double sieve, module M2: the limit of the mark term with the eligibility cut

Parameterized copy of the second half of `SieveRange4MeanAuxLimit` and of
`SieveRange4MeanAuxMarked` (without the final theorem), for the interval `(⌊βx⌋, ⌊γx⌋]` and the exact
eligibility `d ^ 30 ≤ n ^ 17`: if `d ^ 30 ≤ (βx) ^ 17` every cofactor is eligible, and if
`x ^ 17 < d ^ 30` none is; in between there is a window of width `O(1 / log x)` in
`s_d = 1 - log d / log x`, which the ramps at `13/30` absorb. -/

namespace Goldbach.DsM2

open Finset Filter MeasureTheory
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical Interval Topology

noncomputable section

/-! ### Exact eligibility of the cofactor interval -/

/-- Every cofactor is eligible when `d ^ 30 ≤ (β x) ^ 17`. -/
lemma rcE_eq_rc (I : Iv) {X d : ℕ} (hd : 0 < d) (h : (d : ℝ) ^ 30 ≤ (I.β * x X) ^ 17) :
    rcE I X d = rc I X d := by
  unfold rcE rc sr2RoughCount
  rw [cofactor_interval]
  refine sum_congr rfl fun m hm => ?_
  have hn : d * m ∈ I.J X := (mem_prod_J I hd).mpr hm
  have hlo : I.β * x X < ((d * m : ℕ) : ℝ) := I.lt_of_mem hn
  have hx : 0 ≤ I.β * x X := mul_nonneg I.beta_pos.le (x_nonneg X)
  have hel : d ^ 30 ≤ (d * m) ^ 17 := by
    have h3 : (d : ℝ) ^ 30 ≤ ((d * m : ℕ) : ℝ) ^ 17 :=
      h.trans (pow_le_pow_left₀ hx hlo.le 17)
    refine Nat.cast_le (α := ℝ).mp ?_
    rw [Nat.cast_pow, Nat.cast_pow]
    exact h3
  rw [if_pos hel, mul_one]

/-- No cofactor is eligible when `x ^ 17 < d ^ 30`. -/
lemma rcE_eq_zero (I : Iv) {X d : ℕ} (hd : 0 < d) (h : (x X) ^ 17 < (d : ℝ) ^ 30) :
    rcE I X d = 0 := by
  unfold rcE
  refine sum_eq_zero fun m hm => ?_
  have hn : d * m ∈ I.J X := (mem_prod_J I hd).mpr hm
  have hhi := I.le_x hn
  have hnel : ¬ d ^ 30 ≤ (d * m) ^ 17 := by
    intro hel
    have h1 : (d : ℝ) ^ 30 ≤ ((d * m : ℕ) : ℝ) ^ 17 := by
      have h4 := (Nat.cast_le (α := ℝ)).mpr hel
      rwa [Nat.cast_pow, Nat.cast_pow] at h4
    have h2 : ((d * m : ℕ) : ℝ) ^ 17 ≤ (x X) ^ 17 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 17
    exact absurd (h1.trans h2) (not_le.mpr h)
  rw [if_neg hnel, mul_zero]

/-- The exponent form of full eligibility: `s_d ≥ 13/30 + δ` and `log x` large. -/
lemma elig_full (I : Iv) {X d : ℕ} {δ : ℝ} (hx : 1 < x X) (hd : 0 < d)
    (hδ : 17 / 30 * Real.log 4 ≤ δ * Real.log (x X))
    (hs : 13 / 30 + δ ≤ 1 - primeExponent X d) : (d : ℝ) ^ 30 ≤ (I.β * x X) ^ 17 := by
  have hlx : 0 < Real.log (x X) := Real.log_pos hx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 < x X := zero_lt_one.trans hx
  have hβ : 0 < I.β := I.beta_pos
  have hβx : 0 < I.β * x X := mul_pos hβ hx0
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul hβ.ne' hx0.ne']
  have h1 : Real.log d ≤ 17 / 30 * Real.log (x X) - δ * Real.log (x X) := by
    have h := hs
    unfold primeExponent at h
    have h2 : Real.log d / Real.log (x X) ≤ 17 / 30 - δ := by linarith
    rw [div_le_iff₀ hlx] at h2
    linarith
  have h4 : Real.log (1 / 4 : ℝ) ≤ Real.log I.β := Real.log_le_log (by norm_num) I.lo
  have h5 : Real.log (1 / 4 : ℝ) = - Real.log 4 := by
    rw [one_div, Real.log_inv]
  push_cast
  linarith

/-- The exponent form of no eligibility: `s_d < 13/30`. -/
lemma elig_none {X d : ℕ} (hx : 1 < x X) (hd : 0 < d)
    (hs : 1 - primeExponent X d < 13 / 30) : (x X) ^ 17 < (d : ℝ) ^ 30 := by
  have hlx : 0 < Real.log (x X) := Real.log_pos hx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 < x X := zero_lt_one.trans hx
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h1 : 17 / 30 * Real.log (x X) < Real.log d := by
    have h := hs
    unfold primeExponent at h
    have h2 : 17 / 30 < Real.log d / Real.log (x X) := by linarith
    rwa [lt_div_iff₀ hlx] at h2
  push_cast
  linarith

/-- The normalized eligible slice. -/
def sliceE (I : Iv) (X d : ℕ) : ℝ := Real.log (x X) * rcE I X d / I.len X

lemma sliceE_nonneg (I : Iv) (X d : ℕ) : 0 ≤ sliceE I X d := by
  unfold sliceE
  have := rcE_nonneg I X d
  have : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have : 0 ≤ I.len X := mul_nonneg I.sub_pos'.le (x_nonneg X)
  positivity

lemma sliceE_le_slice (I : Iv) (X d : ℕ) : sliceE I X d ≤ slice I X d := by
  unfold sliceE slice
  have : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have : 0 ≤ I.len X := mul_nonneg I.sub_pos'.le (x_nonneg X)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rcE_le_rc I X d) (Real.log_natCast_nonneg X)) this

lemma SliceBounds.C_nonneg {I : Iv} {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds I C F X₀) : 0 ≤ C := by
  have hx : 1 ≤ x X₀ := by
    unfold x
    exact_mod_cast (show 1 ≤ X₀ by have := hb.two_le; omega)
  have hL : 0 < L X₀ := by
    have := PowerSavingGap.one_le_L X₀
    linarith
  have h := hb.est X₀ le_rfl 1 one_pos (by simpa using Real.one_le_rpow hx (by norm_num))
  have := (abs_nonneg _).trans h
  exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hL))

/-- The leafwise sandwich for the eligible slice: with `s_d = 1 - log d / log x`,
`gMinus δ s_d - C/L ≤ d · sliceE ≤ gPlus δ s_d + C/L` once `log x` is large against `1 / δ`. -/
lemma sliceE_bounds {I : Iv} {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds I C F X₀)
    (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ dsF s) {δ : ℝ} (hδ : 0 < δ) {X d : ℕ}
    (hX : X₀ ≤ X) (hlog : 17 / 30 * Real.log 4 ≤ δ * Real.log (x X)) (hd : 0 < d)
    (hdx : (d : ℝ) ≤ x X ^ (3 / 5 : ℝ)) :
    gMinus δ (1 - primeExponent X d) - C / L X ≤ d * sliceE I X d ∧
    d * sliceE I X d ≤ gPlus δ (1 - primeExponent X d) + C / L X := by
  have hx : 1 < x X := x_gt_one (by have := hb.two_le; omega)
  have hL : 0 < L X := by
    have := PowerSavingGap.one_le_L X
    linarith
  have hCL : 0 ≤ C / L X := div_nonneg hb.C_nonneg hL.le
  have hs0 : 1 - primeExponent X d ∈ Set.Icc (2 / 5 : ℝ) 1 :=
    ⟨by linarith [(primeExponent_le_iff hx hd).mpr hdx],
      by linarith [primeExponent_nonneg hx hd]⟩
  have hest := hb.est X hX d hd hdx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hFs : clampWeight dsF (1 - primeExponent X d) = dsF (1 - primeExponent X d) :=
    clampWeight_eq hs0
  constructor
  · by_cases h : 13 / 30 + δ ≤ 1 - primeExponent X d
    · have hE : sliceE I X d = slice I X d := by
        unfold sliceE slice
        rw [rcE_eq_rc I hd (elig_full I hx hd hlog h)]
      rw [hE]
      have h1 := (abs_le.mp hest).1
      have h2 : gMinus δ (1 - primeExponent X d) ≤ dsF (1 - primeExponent X d) := by
        rw [← hFs]
        exact gMinus_le_Ft hF0 δ _
      linarith
    · have h0 : gMinus δ (1 - primeExponent X d) = 0 := by
        have : ramp δ (1 - primeExponent X d - δ) = 0 :=
          ramp_of_le hδ (by linarith [not_le.mp h])
        simp [gMinus, this]
      have : 0 ≤ d * sliceE I X d := mul_nonneg hd0.le (sliceE_nonneg I X d)
      rw [h0]
      linarith
  · by_cases h : 13 / 30 ≤ 1 - primeExponent X d
    · have h1 := (abs_le.mp hest).2
      have h3 : d * sliceE I X d ≤ d * slice I X d :=
        mul_le_mul_of_nonneg_left (sliceE_le_slice I X d) hd0.le
      have hg : gPlus δ (1 - primeExponent X d) = dsF (1 - primeExponent X d) := by
        have : ramp δ (1 - primeExponent X d + δ) = 1 := ramp_of_ge hδ (by linarith)
        simp [gPlus, this, hFs]
      linarith
    · have hz : rcE I X d = 0 := rcE_eq_zero I hd (elig_none hx hd (not_le.mp h))
      have hE : sliceE I X d = 0 := by
        unfold sliceE
        rw [hz]
        simp
      rw [hE]
      have := gPlus_nonneg hF0 δ (1 - primeExponent X d)
      linarith

/-! ### The mark term with cells relative to `X` -/

lemma pe_le_boxTop {X : ℕ} (hX : 1 < X) : ∀ l : List ℕ, (∀ p ∈ l, 0 < p) →
    primeExponent X l.prod ≤ (boxTop (l.map (dsCell X)) : ℝ) / 300
  | [], _ => by simp [primeExponent, boxTop]
  | p :: l, h => by
    have hp := h p List.mem_cons_self
    have hl : ∀ q ∈ l, 0 < q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hprod : 0 < l.prod := List.prod_pos hl
    rw [List.prod_cons, primeExponent_mul hp hprod, List.map_cons, boxTop_cons]
    have ih := pe_le_boxTop hX l hl
    have hcell := ((cell_eq_iff hX hp).mp rfl).2
    push_cast
    linarith

/-- A squarefree `d` whose cells (relative to `X`) form a mark box lies below `x ^ (3/5)`. -/
lemma small_of_marked {X d : ℕ} (hX : 1 < X) (hd : 0 < d)
    (hmem : d.primeFactorsList.map (dsCell X) ∈ dsMarkBoxes) :
    (d : ℝ) ≤ x X ^ (3 / 5 : ℝ) := by
  have h := pe_le_boxTop hX d.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
  rw [Nat.prod_primeFactorsList hd.ne'] at h
  obtain ⟨-, -, -, htop, -⟩ := markBoxes_props hmem
  have htop' : (boxTop (d.primeFactorsList.map (dsCell X)) : ℝ) ≤ 172 := by
    unfold boxTop
    exact_mod_cast htop
  have hx : 1 < x X := x_gt_one hX
  apply (primeExponent_le_iff hx hd).mp
  linarith

lemma dsNum_ne_of_div {τ : DSTable} {l : List ℕ} (h : (dsNum τ l : ℝ) / 10000 ≠ 0) :
    dsNum τ l ≠ 0 := by
  intro h0
  apply h
  simp [h0]

/-- The numerator over `10000` of a cell list. -/
def hcoef (τ : DSTable) (l : List ℕ) : ℝ := (dsNum τ l : ℝ) / 10000

/-- The main mark term with cells relative to `X`; the eligibility still refers to `n`. -/
def markX (τ : DSTable) (I : Iv) (X : ℕ) : ℝ := (1 / 10000) * (Real.log (x X) / I.len X) *
  ∑ n ∈ I.J X, srPhi (sr2Z X dsTheta) n * numSum τ X n

lemma markX_eq (τ : DSTable) (I : Iv) (X : ℕ) :
    markX τ I X = ∑ d ∈ (Icc 1 X).filter Squarefree,
      hcoef τ (d.primeFactorsList.map (dsCell X)) * srPhi (sr2Z X dsTheta) d * sliceE I X d := by
  unfold markX numSum
  rw [divisor_swap_elig I X Squarefree
    (fun d => (dsNum τ (d.primeFactorsList.map (dsCell X)) : ℝ)), mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold sliceE hcoef
  ring

/-- The weighted sum over squarefree `d` of a leaf at `s_d = 1 - log d / log x`. -/
def Dsum (H' : List ℕ → ℝ) (g : ℝ → ℝ) (X : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 X).filter Squarefree,
    H' (d.primeFactorsList.map (dsCell X)) * srPhi (sr2Z X dsTheta) d *
      (g (1 - primeExponent X d) / d)

/-- By the cell identity, `Dsum` is the sum over the mark boxes of the prime boxes. -/
lemma Dsum_tendsto {H' : List ℕ → ℝ}
    (hH' : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → H' l ≠ 0 → l ∈ dsMarkBoxes)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (2 / 5) 1)) :
    Tendsto (Dsum H' g) atTop (𝓝 ((dsMarkBoxes.map fun b =>
      H' b / sr3Sym b * dsIntBox g b 1).sum)) := by
  have hmain : Tendsto (fun X : ℕ => (dsMarkBoxes.map fun b =>
      H' b / sr3Sym b * dsPrimeBox X g b [] 1).sum) atTop (𝓝 ((dsMarkBoxes.map fun b =>
      H' b / sr3Sym b * dsIntBox g b 1).sum)) :=
    tendsto_list_sum _ fun b hb' => (ds_prime_harmonic_of.1 b hb' g hg).const_mul _
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X hX1
  have hcell := cell_identity hX1 H' hH' (fun m => g (1 - primeExponent X m) / m)
  have hPB : ∀ b, dsPrimeBox X g b [] 1 =
      tupleBox X (fun m => g (1 - primeExponent X m) / m) b [] 1 :=
    fun b => primeBox_eq_tupleBox_one X g b
  unfold Dsum
  rw [hcell]
  simp only [hPB]

/-- An abstract approximation criterion: for every `ε` there is a sequence `m` converging to `M`
within `B ≤ ε/4` of the target `T`, which approximates `u` within a sequence `bnd → B`. -/
lemma tendsto_of_approx {u : ℕ → ℝ} {T : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (m bnd : ℕ → ℝ) (M B : ℝ), Tendsto m atTop (𝓝 M) ∧
      Tendsto bnd atTop (𝓝 B) ∧ |M - T| ≤ B ∧ B ≤ ε / 4 ∧
      ∀ᶠ X : ℕ in atTop, |u X - m X| ≤ bnd X) :
    Tendsto u atTop (𝓝 T) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, bnd, M, B, hm, hbnd, hMT, hB, hu⟩ := h ε hε
  have h1 : ∀ᶠ X in atTop, |m X - M| < ε / 4 := by
    have := Metric.tendsto_nhds.mp hm (ε / 4) (by positivity)
    simpa [Real.dist_eq] using this
  have h2 : ∀ᶠ X in atTop, bnd X < B + ε / 4 :=
    hbnd.eventually_lt_const (by linarith)
  filter_upwards [h1, h2, hu] with X h1 h2 h3
  rw [Real.dist_eq]
  have e : u X - T = (u X - m X) + (m X - M) + (M - T) := by ring
  rw [e]
  calc |(u X - m X) + (m X - M) + (M - T)|
      ≤ |(u X - m X) + (m X - M)| + |M - T| := abs_add_le _ _
    _ ≤ |u X - m X| + |m X - M| + |M - T| := by
        linarith [abs_add_le (u X - m X) (m X - M)]
    _ < ε := by linarith

/-- The sandwich for a finite sum of weighted leaves. -/
lemma sandwich_sum {α : Type*} (s : Finset α) (c ca p q t : α → ℝ) (hca : ∀ x, |c x| = ca x)
    (h : ∀ x ∈ s, q x ≤ t x ∧ t x ≤ p x) :
    |((∑ x ∈ s, c x * p x) + ∑ x ∈ s, c x * q x) / 2 - ∑ x ∈ s, c x * t x| ≤
      ((∑ x ∈ s, ca x * p x) - ∑ x ∈ s, ca x * q x) / 2 := by
  have e1 : ((∑ x ∈ s, c x * p x) + ∑ x ∈ s, c x * q x) / 2 - ∑ x ∈ s, c x * t x =
      ∑ x ∈ s, ((c x * p x + c x * q x) / 2 - c x * t x) := by
    rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]
  have e2 : ((∑ x ∈ s, ca x * p x) - ∑ x ∈ s, ca x * q x) / 2 =
      ∑ x ∈ s, (ca x * p x - ca x * q x) / 2 := by
    rw [← sum_sub_distrib, sum_div]
  rw [e1, e2]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  obtain ⟨hq, hp⟩ := h x hx
  have : (c x * p x + c x * q x) / 2 - c x * t x = c x * ((p x + q x) / 2 - t x) := by ring
  rw [this, abs_mul, hca x]
  have h2 : |(p x + q x) / 2 - t x| ≤ (p x - q x) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc ca x * |(p x + q x) / 2 - t x| ≤ ca x * ((p x - q x) / 2) :=
        mul_le_mul_of_nonneg_left h2 (by rw [← hca x]; exact abs_nonneg _)
    _ = (ca x * p x - ca x * q x) / 2 := by ring

lemma term_bound' {A Φ sE gp gm dd C' : ℝ} (hd : 0 < dd) (hΦ : Φ = 0 ∨ Φ = 1)
    (h : A ≠ 0 → Φ = 1 → gm - C' ≤ dd * sE ∧ dd * sE ≤ gp + C') :
    |A * Φ * sE - (A * Φ * (gp / dd) + A * Φ * (gm / dd)) / 2| ≤
      (|A| * Φ * (gp / dd) - |A| * Φ * (gm / dd)) / 2 + C' * (|A| * Φ * (1 / dd)) := by
  rcases hΦ with rfl | rfl
  · simp
  · by_cases hA : A = 0
    · simp [hA]
    · obtain ⟨h1, h2⟩ := h hA rfl
      have hx : |dd * sE - (gp + gm) / 2| ≤ (gp - gm) / 2 + C' :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have heq : A * 1 * sE - (A * 1 * (gp / dd) + A * 1 * (gm / dd)) / 2 =
          A * ((dd * sE - (gp + gm) / 2) / dd) := by
        field_simp
      rw [heq, abs_mul, abs_div, abs_of_pos hd]
      calc |A| * (|dd * sE - (gp + gm) / 2| / dd)
          ≤ |A| * (((gp - gm) / 2 + C') / dd) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hd.le) (abs_nonneg _)
        _ = (|A| * 1 * (gp / dd) - |A| * 1 * (gm / dd)) / 2 + C' * (|A| * 1 * (1 / dd)) := by
            field_simp

/-- The absolute value of the numerator over `10000`. -/
def hcoefAbs (τ : DSTable) (l : List ℕ) : ℝ := |hcoef τ l|

lemma hcoef_supp {τ : DSTable} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (h : hcoef τ l ≠ 0) :
    l ∈ dsMarkBoxes := mem_markBoxes_of_dsNum hl (dsNum_ne_of_div h)

lemma hcoefAbs_supp {τ : DSTable} {l : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (h : hcoefAbs τ l ≠ 0) : l ∈ dsMarkBoxes := hcoef_supp hl (abs_ne_zero.mp h)

lemma sum_comb {ι : Type*} (S : Finset ι) (t u v : ι → ℝ) :
    ∑ d ∈ S, t d - (∑ d ∈ S, u d + ∑ d ∈ S, v d) / 2 =
      ∑ d ∈ S, (t d - (u d + v d) / 2) := by
  rw [sum_sub_distrib, ← sum_div, sum_add_distrib]

lemma sum_comb' {ι : Type*} (S : Finset ι) (a b e : ι → ℝ) (c : ℝ) :
    (∑ d ∈ S, a d - ∑ d ∈ S, b d) / 2 + c * ∑ d ∈ S, e d =
      ∑ d ∈ S, ((a d - b d) / 2 + c * e d) := by
  rw [← sum_sub_distrib, sum_div, mul_sum, ← sum_add_distrib]

/-- The mark term is within `Dsum |H| (gPlus - gMinus) / 2 + (C / L) · Dsum |H| 1` of the average
of the two continuous sandwiches. -/
lemma markX_approx (τ : DSTable) {I : Iv} {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds I C F X₀)
    (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ dsF s) {δ : ℝ} (hδ : 0 < δ) {X : ℕ}
    (hX : X₀ ≤ X) (hlog : 17 / 30 * Real.log 4 ≤ δ * Real.log (x X)) :
    |markX τ I X - (Dsum (hcoef τ) (gPlus δ) X + Dsum (hcoef τ) (gMinus δ) X) / 2| ≤
      (Dsum (hcoefAbs τ) (gPlus δ) X - Dsum (hcoefAbs τ) (gMinus δ) X) / 2 +
        C / L X * Dsum (hcoefAbs τ) (fun _ => 1) X := by
  have hX1 : 1 < X := by have := hb.two_le; omega
  rw [markX_eq]
  unfold Dsum
  rw [sum_comb, sum_comb']
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  exact term_bound' (A := hcoef τ (d.primeFactorsList.map (dsCell X)))
    (Φ := srPhi (sr2Z X dsTheta) d) (sE := sliceE I X d)
    (gp := gPlus δ (1 - primeExponent X d)) (gm := gMinus δ (1 - primeExponent X d))
    (dd := (d : ℝ)) (C' := C / L X) hd0' (phi_cases _ _) (fun hA _ =>
      sliceE_bounds hb hF0 hδ hX hlog hd0
        (small_of_marked hX1 hd0 (hcoef_supp (cells_sorted hX1 d) hA)))

lemma final_ineq {Q ε : ℝ} (hQ : 0 ≤ Q) (hε : 0 < ε) :
    15 / 2 * Q * (ε / (30 * (Q + 1))) ≤ ε / 4 := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The limit of the main mark term: the box sum with the clipped leaf. -/
lemma markX_tendsto (τ : DSTable) {I : Iv} {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds I C F X₀)
    (hdelay : ds_delay) (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ dsF s) :
    Tendsto (markX τ I) atTop (𝓝 ((dsMarkBoxes.map fun b =>
      (dsNum τ b : ℝ) / (10000 * (sr3Sym b : ℝ)) * dsIntBox dsClip b 1).sum)) := by
  have hFb : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, |dsF s| ≤ F := hb.density
  have hFnn : 0 ≤ F := (abs_nonneg _).trans (hFb 1 ⟨by norm_num, le_rfl⟩)
  have hls : ∀ f : List ℕ → ℝ,
      (dsMarkBoxes.map f).sum = ∑ b ∈ dsMarkBoxes.toFinset, f b :=
    fun f => (List.sum_toFinset f markBoxes_nodup).symm
  have hmemBF : ∀ b ∈ dsMarkBoxes.toFinset, b ∈ dsMarkBoxes := fun b hb' =>
    List.mem_toFinset.mp hb'
  have hTeq : (dsMarkBoxes.map fun b =>
      (dsNum τ b : ℝ) / (10000 * (sr3Sym b : ℝ)) * dsIntBox dsClip b 1).sum =
      ∑ b ∈ dsMarkBoxes.toFinset, hcoef τ b / sr3Sym b * dsIntBox dsClip b 1 := by
    rw [hls]
    refine sum_congr rfl fun b _ => ?_
    unfold hcoef
    rw [div_div]
  rw [hTeq]
  set Ssum : ℝ := ∑ b ∈ dsMarkBoxes.toFinset, hcoefAbs τ b / sr3Sym b with hSsum
  have hSnn : 0 ≤ Ssum := sum_nonneg fun b _ => div_nonneg (abs_nonneg _) (sym_pos b).le
  have hQ : 0 ≤ F * Ssum := mul_nonneg hFnn hSnn
  apply tendsto_of_approx
  intro ε hε
  set δ : ℝ := ε / (30 * (F * Ssum + 1)) with hδdef
  have hq : 0 < F * Ssum + 1 := by linarith
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hq)
  have hP := Dsum_tendsto (H' := hcoef τ) (fun l hl h => hcoef_supp hl h)
    (gPlus_continuous hdelay δ).continuousOn
  have hM := Dsum_tendsto (H' := hcoef τ) (fun l hl h => hcoef_supp hl h)
    (gMinus_continuous hdelay δ).continuousOn
  have hPa := Dsum_tendsto (H' := hcoefAbs τ) (fun l hl h => hcoefAbs_supp hl h)
    (gPlus_continuous hdelay δ).continuousOn
  have hMa := Dsum_tendsto (H' := hcoefAbs τ) (fun l hl h => hcoefAbs_supp hl h)
    (gMinus_continuous hdelay δ).continuousOn
  have h1 := Dsum_tendsto (H' := hcoefAbs τ) (fun l hl h => hcoefAbs_supp hl h)
    (g := fun _ => (1 : ℝ)) continuousOn_const
  rw [hls] at hP hM hPa hMa h1
  refine ⟨fun X => (Dsum (hcoef τ) (gPlus δ) X + Dsum (hcoef τ) (gMinus δ) X) / 2,
    fun X => (Dsum (hcoefAbs τ) (gPlus δ) X - Dsum (hcoefAbs τ) (gMinus δ) X) / 2 +
      C / L X * Dsum (hcoefAbs τ) (fun _ => 1) X,
    ((∑ b ∈ dsMarkBoxes.toFinset, hcoef τ b / sr3Sym b * dsIntBox (gPlus δ) b 1) +
      ∑ b ∈ dsMarkBoxes.toFinset, hcoef τ b / sr3Sym b * dsIntBox (gMinus δ) b 1) / 2,
    ((∑ b ∈ dsMarkBoxes.toFinset, hcoefAbs τ b / sr3Sym b * dsIntBox (gPlus δ) b 1) -
      ∑ b ∈ dsMarkBoxes.toFinset, hcoefAbs τ b / sr3Sym b * dsIntBox (gMinus δ) b 1) / 2,
    (hP.add hM).div_const 2, ?_, ?_, ?_, ?_⟩
  · have := ((hPa.sub hMa).div_const 2).add ((tendsto_C_div_L C).mul h1)
    rwa [zero_mul, add_zero] at this
  · have hsand := sandwich_sum dsMarkBoxes.toFinset (fun b => hcoef τ b / sr3Sym b)
      (fun b => hcoefAbs τ b / sr3Sym b) (fun b => dsIntBox (gPlus δ) b 1)
      (fun b => dsIntBox (gMinus δ) b 1) (fun b => dsIntBox dsClip b 1)
      (fun b => by
        unfold hcoefAbs
        rw [abs_div, abs_of_pos (sym_pos b)])
      (fun b hb' => by
        obtain ⟨h1, h2, -⟩ := intBox_sandwich hdelay hF0 hFb hδ (hmemBF b hb')
        exact ⟨h1, h2⟩)
    exact hsand
  · have hdiff : (∑ b ∈ dsMarkBoxes.toFinset, hcoefAbs τ b / sr3Sym b * dsIntBox (gPlus δ) b 1) -
        ∑ b ∈ dsMarkBoxes.toFinset, hcoefAbs τ b / sr3Sym b * dsIntBox (gMinus δ) b 1 ≤
        Ssum * (15 * F * δ) := by
      rw [← sum_sub_distrib, hSsum, sum_mul]
      refine sum_le_sum fun b hb' => ?_
      obtain ⟨-, -, h3⟩ := intBox_sandwich hdelay hF0 hFb hδ (hmemBF b hb')
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left h3 (div_nonneg (abs_nonneg _) (sym_pos b).le)
    have hfin : Ssum * (15 * F * δ) / 2 ≤ ε / 4 := by
      have e : Ssum * (15 * F * δ) / 2 = 15 / 2 * (F * Ssum) * δ := by ring
      rw [e, hδdef]
      exact final_ineq hQ hε
    linarith
  · have hlogev : ∀ᶠ X : ℕ in atTop, 17 / 30 * Real.log 4 ≤ δ * Real.log (x X) := by
      have hlogtop : Tendsto (fun X : ℕ => Real.log (x X)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      exact (hlogtop.const_mul_atTop hδ).eventually_ge_atTop _
    filter_upwards [hlogev, eventually_ge_atTop X₀] with X hlog hX
    exact markX_approx τ hb hF0 hδ hX hlog

/-- The eligible squarefree mark term with cells relative to `n`. -/
def markN (τ : DSTable) (I : Iv) (X : ℕ) : ℝ := (1 / 10000) * (Real.log (x X) / I.len X) *
  ∑ n ∈ I.J X, srPhi (sr2Z X dsTheta) n * numSum τ n n

lemma markN_tendsto (τ : DSTable) (hτ : dsTableOK τ) {I : Iv} {C F : ℝ} {X₀ : ℕ}
    (hb : SliceBounds I C F X₀) (hdelay : ds_delay)
    (hF0 : ∀ s ∈ Set.Icc (2 / 5 : ℝ) 1, 0 ≤ dsF s) :
    Tendsto (markN τ I) atTop (𝓝 ((dsMarkBoxes.map fun b =>
      (dsNum τ b : ℝ) / (10000 * (sr3Sym b : ℝ)) * dsIntBox dsClip b 1).sum)) := by
  have hrep := replacement_tendsto hb
  have hX := markX_tendsto τ hb hdelay hF0
  have hdiff : Tendsto (fun X => markN τ I X - markX τ I X) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hrep.const_mul ((2 : ℝ) ^ 24 / 10000))
    filter_upwards [eventually_ge_atTop 16] with X hX
    rw [Real.norm_eq_abs]
    have hlen : 0 ≤ I.len X := mul_nonneg I.sub_pos'.le (x_nonneg X)
    have hfac : 0 ≤ (1 / 10000 : ℝ) * (Real.log (x X) / I.len X) := by
      have := Real.log_natCast_nonneg X
      positivity
    have heq : markN τ I X - markX τ I X = (1 / 10000) * (Real.log (x X) / I.len X) *
        ∑ n ∈ I.J X, srPhi (sr2Z X dsTheta) n * (numSum τ n n - numSum τ X n) := by
      unfold markN markX
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun n _ => by ring
    rw [heq, abs_mul, abs_of_nonneg hfac]
    calc (1 / 10000) * (Real.log (x X) / I.len X) *
          |∑ n ∈ I.J X, srPhi (sr2Z X dsTheta) n * (numSum τ n n - numSum τ X n)|
        ≤ (1 / 10000) * (Real.log (x X) / I.len X) *
            ∑ n ∈ I.J X, srPhi (sr2Z X dsTheta) n * (2 ^ 24 * badCount X n) := by
          apply mul_le_mul_of_nonneg_left _ hfac
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
          rcases phi_cases (sr2Z X dsTheta) n with h0 | h1
          · simp [h0]
          · rw [h1, one_mul, one_mul]
            exact numSum_diff_le hτ I hX hn h1
      _ = (2 : ℝ) ^ 24 / 10000 * ((Real.log (x X) / I.len X) *
            ∑ n ∈ I.J X, srPhi (sr2Z X dsTheta) n * badCount X n) := by
          rw [mul_sum, mul_sum, mul_sum]
          exact sum_congr rfl fun n _ => by ring
  have h := hdiff.add hX
  rw [zero_add] at h
  exact h.congr fun X => by ring

lemma slice_one_tendsto {I : Iv} {C F : ℝ} {X₀ : ℕ} (hb : SliceBounds I C F X₀) :
    Tendsto (fun X => slice I X 1) atTop (𝓝 (dsF 1)) := by
  have hdiff : Tendsto (fun X => slice I X 1 - dsF 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_C_div_L C)
    filter_upwards [eventually_ge_atTop X₀] with X hX
    have hx1 : 1 ≤ x X := by
      unfold x
      exact_mod_cast (show 1 ≤ X by have := hb.two_le; omega)
    have h := hb.est X hX 1 one_pos (by
      simpa using Real.one_le_rpow hx1 (by norm_num))
    rw [primeExponent_one, sub_zero, Nat.cast_one, one_mul] at h
    simpa [Real.norm_eq_abs] using h
  simpa using hdiff.add_const (dsF 1)

lemma sliceBounds_exist (hrough : ds_rough_count) (hdelay : ds_delay) (I : Iv)
    (H : DirichletLZerosOnLine) : ∃ C F : ℝ, ∃ X₀ : ℕ, SliceBounds I C F X₀ := by
  obtain ⟨C, -, X₀, hX₀, hest⟩ := slice_estimate hrough I H
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn (density_continuous hdelay)
  exact ⟨C, F, X₀, ⟨hX₀, hest, fun s hs => by simpa [Real.norm_eq_abs] using hF s hs⟩⟩

end

end Goldbach.DsM2
