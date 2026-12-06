import Goldbach.DoubleSieveMeanCertAuxRounding

/-! Double sieve, module C: the corner simplices of the clipped boxes (plan §3.2 and the stage-4 Lemma
C3) for an arbitrary table: the term `dsSimplexTerm` of the frozen definitions is a lower bound for
the signed corner-simplex integral.  Parameterized copy of `SieveRange4MeanCertAuxSimplex`
(`1001 → 300`, `143 → 40`, `3/7 → 13/30`, `1/7 → 2/15`, corners `Σ b = 169` (nodes `8352`) and
`Σ b = 168` (nodes `8288`), mesh `19200`, deviation `2/10^5 + 18/600 = 3002/10^5`).

* **A.** Generic facts about the nested interval integral `dsIntBox`: change of variables to the
  unit cube (`u = (b+v)/300`), congruence and positivity on a range of leaf values, measurability
  and boundedness (hence interval integrability of every inner integrand), monotonicity in the leaf
  function, scalar factors, differences.
* **B.** Weighted volumes of the two corner simplices, by induction on the cell list.  The leaf
  indicators are `indLo = 1[s ≥ 13/30]` (low corner, `Σ v ≤ 1`) and `indHi = 1[s < 13/30]` (high corner,
  `Σ (1 - v) < 1`).  The sharp one-sided bounds `∏(b+v) ≤ ∏ b (1 + 1/(k m))^k` (low) and
  `∏(b+1-w) ≥ ∏(b+1) m/(m+1)` (high) are carried through the induction as budget-dependent bounds
  (AM-GM for the low corner, the Weierstrass product inequality for the high corner).
* **C.** Truncated leaf functions (`clipT`, `fullT`, `hiT`: measurable, bounded, equal to the frozen
  leaves on the relevant range), the grid enclosure `leaf_dev` of `dsF` on one mesh cell, and the
  sign bookkeeping `sign_assemble`.
* **D.** The integer term `dsSimplexTerm` unfolded in its four sign cases, and the identification
  of its floor with the real enclosure.
* **E.** The low and high corner theorems and `simplex_lower`. -/

namespace Goldbach.DoubleSieveMeanCert

open Set MeasureTheory
open scoped Interval

noncomputable section

/-! ### A. The nested interval integral -/

lemma cell_bounds {b : ℕ} {u : ℝ} (hu : u ∈ uIcc ((b : ℝ)/300) (((b : ℝ)+1)/300)) :
    (b : ℝ)/300 ≤ u ∧ u ≤ ((b : ℝ)+1)/300 := by
  have hle : (b : ℝ)/300 ≤ ((b : ℝ)+1)/300 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  rw [uIcc_of_le hle] at hu
  exact hu

lemma upperSum_cons (b : ℕ) (bs : List ℕ) :
    upperSum (b :: bs) = ((b : ℝ)+1)/300 + upperSum bs := rfl

/-- Unit-cube coordinates: `u = (b + v)/300`, `du/u = dv/(b+v)`. -/
lemma intBox_cons (g : ℝ → ℝ) (b : ℕ) (bs : List ℕ) (s : ℝ) :
    dsIntBox g (b::bs) s =
      ∫ v in (0:ℝ)..1, dsIntBox g bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v) := by
  have h1 := intervalIntegral.integral_comp_div_add
    (fun u : ℝ => dsIntBox g bs (s - u) / u) (a := 0) (b := 1) (c := 300) (by norm_num)
    ((b : ℝ)/300)
  have h2 : ∀ v : ℝ, dsIntBox g bs (s - (v/300 + (b:ℝ)/300)) / (v/300 + (b:ℝ)/300) =
      300 * (dsIntBox g bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v)) := by
    intro v
    have h : v/300 + (b:ℝ)/300 = ((b:ℝ)+v)/300 := by ring
    rw [h]
    by_cases hv : (b:ℝ) + v = 0
    · simp [hv]
    · field_simp
  have h3 : (∫ x in (0:ℝ)..1, dsIntBox g bs (s - (x/300 + (b:ℝ)/300)) /
        (x/300 + (b:ℝ)/300)) =
      300 * ∫ v in (0:ℝ)..1, dsIntBox g bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun v _ => h2 v)
  have h4 : (0:ℝ)/300 + (b:ℝ)/300 = (b:ℝ)/300 := by ring
  have h5 : (1:ℝ)/300 + (b:ℝ)/300 = ((b:ℝ)+1)/300 := by ring
  rw [h4, h5, smul_eq_mul] at h1
  show (∫ u in (b:ℝ)/300..((b:ℝ)+1)/300, dsIntBox g bs (s-u)/u) = _
  have h6 : 300 * (∫ u in (b:ℝ)/300..((b:ℝ)+1)/300, dsIntBox g bs (s-u)/u) =
      300 * ∫ v in (0:ℝ)..1, dsIntBox g bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v) := by
    rw [← h3]
    exact h1.symm
  linarith only [h6]

/-- Pointwise congruence on a range of leaf values. -/
lemma intBox_congr {g₁ g₂ : ℝ → ℝ} {lo hi : ℝ} (h : ∀ x ∈ Icc lo hi, g₁ x = g₂ x) :
    ∀ (bs : List ℕ) (s : ℝ), lo + upperSum bs ≤ s → s - (bs.sum : ℝ)/300 ≤ hi →
      dsIntBox g₁ bs s = dsIntBox g₂ bs s := by
  intro bs
  induction bs with
  | nil =>
    intro s h1 h2
    simp only [upperSum, add_zero, List.sum_nil, Nat.cast_zero, zero_div, sub_zero] at h1 h2
    exact h s ⟨h1, h2⟩
  | cons b bs ih =>
    intro s h1 h2
    simp only [dsIntBox]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' := cell_bounds hu
    have hs1 : lo + upperSum bs ≤ s - u := by
      rw [upperSum_cons] at h1
      linarith only [h1, hu'.2]
    have hs2 : s - u - (bs.sum : ℝ)/300 ≤ hi := by
      rw [List.sum_cons, Nat.cast_add] at h2
      linarith only [h2, hu'.1]
    exact congrArg (· / u) (ih (s - u) hs1 hs2)

/-- Nonnegativity. -/
lemma intBox_nonneg {g : ℝ → ℝ} {lo hi : ℝ} (h : ∀ x ∈ Icc lo hi, 0 ≤ g x) :
    ∀ (bs : List ℕ) (s : ℝ), lo + upperSum bs ≤ s → s - (bs.sum : ℝ)/300 ≤ hi →
      0 ≤ dsIntBox g bs s := by
  intro bs
  induction bs with
  | nil =>
    intro s h1 h2
    simp only [upperSum, add_zero, List.sum_nil, Nat.cast_zero, zero_div, sub_zero] at h1 h2
    exact h s ⟨h1, h2⟩
  | cons b bs ih =>
    intro s h1 h2
    simp only [dsIntBox]
    have hle : (b : ℝ)/300 ≤ ((b : ℝ)+1)/300 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    refine intervalIntegral.integral_nonneg hle fun u hu => ?_
    have hs1 : lo + upperSum bs ≤ s - u := by
      rw [upperSum_cons] at h1
      linarith only [h1, hu.2]
    have hs2 : s - u - (bs.sum : ℝ)/300 ≤ hi := by
      rw [List.sum_cons, Nat.cast_add] at h2
      linarith only [h2, hu.1]
    have hu0 : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg b) (by norm_num)) hu.1
    exact div_nonneg (ih (s - u) hs1 hs2) hu0

/-- The nested integral of a measurable function is measurable. -/
lemma intBox_measurable {g : ℝ → ℝ} (hg : Measurable g) :
    ∀ bs : List ℕ, Measurable (dsIntBox g bs) := by
  intro bs
  induction bs with
  | nil => exact hg
  | cons b bs ih =>
    have hF : Measurable (fun p : ℝ × ℝ => dsIntBox g bs (p.1 - p.2) / p.2) :=
      (ih.comp (measurable_fst.sub measurable_snd)).div measurable_snd
    have hm := (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc ((b : ℝ)/300) (((b : ℝ)+1)/300)))).measurable
    have hle : (b : ℝ)/300 ≤ ((b : ℝ)+1)/300 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have heq : dsIntBox g (b :: bs) = fun s => ∫ u in Ioc ((b : ℝ)/300) (((b : ℝ)+1)/300),
        dsIntBox g bs (s - u) / u := by
      funext s
      show (∫ u in (b : ℝ)/300..((b : ℝ)+1)/300, dsIntBox g bs (s-u)/u) = _
      rw [intervalIntegral.integral_of_le hle]
    rw [heq]
    exact hm

/-- A global bound on the leaf function bounds the nested integral. -/
lemma intBox_bound {g : ℝ → ℝ} {M : ℝ} (hM : ∀ s, |g s| ≤ M) :
    ∀ bs : List ℕ, (∀ v ∈ bs, 40 ≤ v) → ∀ s, |dsIntBox g bs s| ≤ M * (1/40)^bs.length := by
  intro bs
  induction bs with
  | nil => intro _ s; simpa [dsIntBox] using hM s
  | cons b bs ih =>
    intro hb s
    have hb0 := hb b (by simp)
    have hbs : ∀ v ∈ bs, 40 ≤ v := fun v hv => hb v (by simp [hv])
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hle : (b : ℝ)/300 ≤ ((b : ℝ)+1)/300 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    show |∫ u in (b : ℝ)/300..((b : ℝ)+1)/300, dsIntBox g bs (s-u)/u| ≤ _
    have hb' : (40 : ℝ) ≤ b := by exact_mod_cast hb0
    have hC : ∀ u ∈ Ι ((b : ℝ)/300) (((b : ℝ)+1)/300),
        ‖dsIntBox g bs (s-u)/u‖ ≤ M * (1/40)^bs.length * (15/2) := by
      intro u hu
      rw [uIoc_of_le hle] at hu
      have hu1 : 2/15 ≤ u := by
        have := hu.1
        linarith only [this, hb']
      have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
      calc |dsIntBox g bs (s-u)| ≤ M * (1/40)^bs.length := ih hbs (s-u)
        _ ≤ M * (1/40)^bs.length * (15/2) * u := by
          have : 1 ≤ 15/2 * u := by linarith only [hu1]
          have hp : 0 ≤ M * (1/40)^bs.length := by positivity
          nlinarith only [this, hp]
    have := intervalIntegral.norm_integral_le_of_norm_le_const hC
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith only [hle])]
    simp only [List.length_cons, pow_succ]
    have : ((b : ℝ)+1)/300 - (b : ℝ)/300 = 1/300 := by ring
    rw [this]
    nlinarith only [hM0]

/-- Integrability of the integrand of the unit-cube form of one coordinate. -/
lemma intBox_integrable {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ s, |g s| ≤ M)
    {b : ℕ} (hb : 40 ≤ b) {bs : List ℕ} (hbs : ∀ v ∈ bs, 40 ≤ v) (s : ℝ) :
    IntervalIntegrable (fun v : ℝ => dsIntBox g bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hmeas : Measurable (fun v : ℝ => dsIntBox g bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v)) :=
    ((intBox_measurable hg bs).comp (measurable_const.sub
      ((measurable_const.add measurable_id).div_const 300))).div (measurable_const.add measurable_id)
  refine Measure.integrableOn_of_bounded (M := M * (1/40)^bs.length / 40) (by simp)
    hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun v hv => ?_)
  have hb' : (40 : ℝ) ≤ b := by exact_mod_cast hb
  have hv0 : 0 < (b : ℝ) + v := by linarith only [hb', hv.1]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hv0, div_le_div_iff₀ hv0 (by norm_num)]
  have hI := intBox_bound hM bs hbs (s - ((b:ℝ)+v)/300)
  have hp : 0 ≤ M * (1/40)^bs.length := (abs_nonneg _).trans hI
  nlinarith only [hI, hb', hv.1, hp, abs_nonneg (dsIntBox g bs (s - ((b:ℝ)+v)/300))]

/-- Monotonicity of the nested integral in the leaf function. -/
lemma intBox_mono {g₁ g₂ : ℝ → ℝ} (hm₁ : Measurable g₁) (hm₂ : Measurable g₂) {M₁ M₂ : ℝ}
    (hM₁ : ∀ s, |g₁ s| ≤ M₁) (hM₂ : ∀ s, |g₂ s| ≤ M₂) {lo hi : ℝ}
    (h : ∀ x ∈ Icc lo hi, g₁ x ≤ g₂ x) :
    ∀ (bs : List ℕ), (∀ v ∈ bs, 40 ≤ v) → ∀ s : ℝ, lo + upperSum bs ≤ s →
      s - (bs.sum : ℝ)/300 ≤ hi → dsIntBox g₁ bs s ≤ dsIntBox g₂ bs s := by
  intro bs
  induction bs with
  | nil =>
    intro _ s h1 h2
    simp only [upperSum, add_zero, List.sum_nil, Nat.cast_zero, zero_div, sub_zero] at h1 h2
    exact h s ⟨h1, h2⟩
  | cons b bs ih =>
    intro hb s h1 h2
    have hb0 := hb b (by simp)
    have hbs : ∀ v ∈ bs, 40 ≤ v := fun v hv => hb v (by simp [hv])
    have hb' : (40 : ℝ) ≤ b := by exact_mod_cast hb0
    rw [intBox_cons, intBox_cons]
    refine intervalIntegral.integral_mono_on zero_le_one (intBox_integrable hm₁ hM₁ hb0 hbs s)
      (intBox_integrable hm₂ hM₂ hb0 hbs s) fun v hv => ?_
    have hv0 : 0 < (b : ℝ) + v := by linarith only [hb', hv.1]
    have hs1 : lo + upperSum bs ≤ s - ((b:ℝ)+v)/300 := by
      rw [upperSum_cons] at h1
      linarith only [h1, hv.2]
    have hs2 : s - ((b:ℝ)+v)/300 - (bs.sum : ℝ)/300 ≤ hi := by
      rw [List.sum_cons, Nat.cast_add] at h2
      linarith only [h2, hv.1]
    exact div_le_div_of_nonneg_right (ih hbs _ hs1 hs2) hv0.le

/-- Scalars factor out. -/
lemma intBox_const_mul (c : ℝ) (g : ℝ → ℝ) :
    ∀ (bs : List ℕ) (s : ℝ), dsIntBox (fun x => c * g x) bs s = c * dsIntBox g bs s := by
  intro bs
  induction bs with
  | nil => intro s; rfl
  | cons b bs ih =>
    intro s
    simp only [dsIntBox, ih, mul_div_assoc]
    rw [intervalIntegral.integral_const_mul]

/-- Subtraction of two measurable bounded leaf functions. -/
lemma intBox_sub {g₁ g₂ : ℝ → ℝ} (hm₁ : Measurable g₁) (hm₂ : Measurable g₂) {M₁ M₂ : ℝ}
    (hM₁ : ∀ s, |g₁ s| ≤ M₁) (hM₂ : ∀ s, |g₂ s| ≤ M₂) :
    ∀ (bs : List ℕ), (∀ v ∈ bs, 40 ≤ v) → ∀ s : ℝ,
      dsIntBox (fun x => g₁ x - g₂ x) bs s = dsIntBox g₁ bs s - dsIntBox g₂ bs s := by
  intro bs
  induction bs with
  | nil => intro _ s; rfl
  | cons b bs ih =>
    intro hb s
    have hb0 := hb b (by simp)
    have hbs : ∀ v ∈ bs, 40 ≤ v := fun v hv => hb v (by simp [hv])
    rw [intBox_cons, intBox_cons, intBox_cons, ← intervalIntegral.integral_sub
      (intBox_integrable hm₁ hM₁ hb0 hbs s) (intBox_integrable hm₂ hM₂ hb0 hbs s)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [ih hbs, sub_div]

/-! ### B. Weighted volumes of the corner simplices

Leaf indicators `indLo = 1[s ≥ 13/30]` (low corner) and `indHi = 1[s < 13/30]` (high corner).
The budgets `tL` and `tH` are the number of unit steps by which the leaf can still move:
for the cells `bs` and the current value `s`, the leaf is `≥ 13/30` iff the cell offsets `v_j ∈ [0,1]`
satisfy `Σ v_j ≤ tL s bs`, and `< 13/30` iff `Σ (1 - v_j) < tH s bs`. -/

def indLo (x : ℝ) : ℝ := if 13/30 ≤ x then 1 else 0
def indHi (x : ℝ) : ℝ := if x < 13/30 then 1 else 0

lemma indLo_measurable : Measurable indLo :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma indHi_measurable : Measurable indHi :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma indLo_bdd (x : ℝ) : |indLo x| ≤ 1 := by
  unfold indLo; split_ifs <;> simp

lemma indHi_bdd (x : ℝ) : |indHi x| ≤ 1 := by
  unfold indHi; split_ifs <;> simp

def tL (s : ℝ) (bs : List ℕ) : ℝ := 300 * s - (bs.sum : ℝ) - 130
def tH (s : ℝ) (bs : List ℕ) : ℝ := (bs.length : ℝ) + (bs.sum : ℝ) + 130 - 300 * s

lemma tL_cons (s : ℝ) (b : ℕ) (bs : List ℕ) (v : ℝ) :
    tL (s - ((b:ℝ)+v)/300) bs = tL s (b::bs) - v := by
  simp only [tL, List.sum_cons, Nat.cast_add]; ring

lemma tH_cons (s : ℝ) (b : ℕ) (bs : List ℕ) (v : ℝ) :
    tH (s - ((b:ℝ)+v)/300) bs = tH s (b::bs) - 1 + v := by
  simp only [tH, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; ring

lemma intBox_nonneg_all {g : ℝ → ℝ} (h : ∀ x, 0 ≤ g x) (bs : List ℕ) (s : ℝ) :
    0 ≤ dsIntBox g bs s :=
  intBox_nonneg (lo := s - upperSum bs) (hi := s - (bs.sum : ℝ)/300) (fun x _ => h x) bs s
    (by linarith only) (by linarith only)

lemma integral_sub_pow (t : ℝ) (k : ℕ) :
    ∫ v in (0:ℝ)..t, (t - v)^k = t^(k+1)/(k+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k) t, sub_self, sub_zero,
    integral_pow]
  simp

lemma integral_shift_pow (τ : ℝ) (k : ℕ) :
    ∫ v in (1-τ)..1, (τ - 1 + v)^k = τ^(k+1)/(k+1) := by
  have h : ∀ v : ℝ, τ - 1 + v = v - (1 - τ) := fun v => by ring
  simp only [h]
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^k) (1 - τ), sub_self,
    show (1:ℝ) - (1 - τ) = τ by ring, integral_pow]
  simp

lemma amgm_poly (k : ℕ) {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) :
    (((k:ℝ)+1) * A - k * q) * q^k ≤ A^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 0 ≤ (A - q) * (A^(k+1) - q^(k+1)) := by
      rcases le_total q A with h | h
      · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (pow_le_pow_left₀ hq h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
          (sub_nonpos.2 (pow_le_pow_left₀ hA h _))
    have h1 : 0 ≤ q * (A^(k+1) - (((k:ℝ)+1) * A - k * q) * q^k) :=
      mul_nonneg hq (sub_nonneg.2 ih)
    have key : A^(k+1+1) - (((k:ℝ)+1+1) * A - ((k:ℝ)+1) * q) * q^(k+1) =
        q * (A^(k+1) - (((k:ℝ)+1) * A - k * q) * q^k) + (A - q) * (A^(k+1) - q^(k+1)) := by
      ring
    push_cast
    linarith only [key, h1, h2]

lemma amgm_one_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (1 + x) * (1 + y / k)^k ≤ (1 + (x + y) / ((k:ℝ)+1))^(k+1) := by
  have hk : 0 < (k:ℝ) + 1 := by positivity
  have hA : 0 ≤ 1 + (x + y) / ((k:ℝ)+1) := by positivity
  have hq : 0 ≤ 1 + y / k := by positivity
  have hky : (k:ℝ) * (y / k) ≤ y := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hy
    · rw [mul_div_cancel₀ _ (by exact_mod_cast hk0.ne')]
  have hp : 1 + x ≤ (((k:ℝ)+1) * (1 + (x + y) / ((k:ℝ)+1)) - k * (1 + y / k)) := by
    have : ((k:ℝ)+1) * (1 + (x + y) / ((k:ℝ)+1)) = (k:ℝ) + 1 + (x + y) := by
      field_simp
    rw [this, mul_add, mul_one]
    linarith only [hky]
  calc (1 + x) * (1 + y / k)^k
      ≤ (((k:ℝ)+1) * (1 + (x + y) / ((k:ℝ)+1)) - k * (1 + y / k)) * (1 + y / k)^k :=
        mul_le_mul_of_nonneg_right hp (pow_nonneg hq k)
    _ ≤ _ := amgm_poly k hA hq

lemma low_pointwise {b m t v : ℝ} (k : ℕ) (hm : 0 < m) (hmb : m ≤ b) (hv0 : 0 ≤ v)
    (hvt : v ≤ t) :
    (b + v) * (1 + (t - v) / (k * m))^k ≤ b * (1 + t / (((k:ℝ)+1) * m))^(k+1) := by
  have hb : 0 < b := hm.trans_le hmb
  have hx : 0 ≤ v / m := by positivity
  have hy : 0 ≤ (t - v) / m := div_nonneg (by linarith only [hvt]) hm.le
  have h1 := amgm_one_add hx hy k
  have e1 : (t - v) / (k * m) = ((t - v) / m) / k := by
    rw [div_div, mul_comm]
  have e2 : t / (((k:ℝ)+1) * m) = (v / m + (t - v) / m) / ((k:ℝ)+1) := by
    have hm0 : m ≠ 0 := hm.ne'
    have hk0 : ((k:ℝ)+1) ≠ 0 := by positivity
    field_simp
    ring
  have hbv : b + v ≤ b * (1 + v / m) := by
    have : v ≤ b * (v / m) := by
      rw [← mul_div_assoc, le_div_iff₀ hm]
      nlinarith only [hmb, hv0]
    linarith only [this]
  rw [e1, e2]
  calc (b + v) * (1 + (t - v) / m / k)^k
      ≤ (b * (1 + v / m)) * (1 + (t - v) / m / k)^k :=
        mul_le_mul_of_nonneg_right hbv (by positivity)
    _ = b * ((1 + v / m) * (1 + (t - v) / m / k)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hb.le

lemma uIcc_sub_unit {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uIcc a b ⊆ uIcc (0:ℝ) 1 := by
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

/-- If the leaf cannot reach `13/30`, the indicator integral is zero. -/
lemma low_vanish : ∀ (bs : List ℕ) (s : ℝ), tL s bs < 0 → dsIntBox indLo bs s = 0 := by
  intro bs
  induction bs with
  | nil =>
    intro s h
    have h' : ¬ (13/30 : ℝ) ≤ s := by
      simp only [tL, List.sum_nil, Nat.cast_zero] at h
      exact not_le.2 (by linarith only [h])
    simp [dsIntBox, indLo, h']
  | cons b bs ih =>
    intro s h
    simp only [dsIntBox]
    have hz : ∀ u ∈ uIcc ((b:ℝ)/300) (((b:ℝ)+1)/300),
        dsIntBox indLo bs (s - u) / u = 0 := by
      intro u hu
      have hu' := cell_bounds hu
      rw [ih (s - u) ?_, zero_div]
      simp only [tL, List.sum_cons, Nat.cast_add] at h ⊢
      linarith only [h, hu'.1]
    rw [intervalIntegral.integral_congr hz]
    simp

lemma low_upper : ∀ (bs : List ℕ), (∀ v ∈ bs, 40 ≤ v) → ∀ s : ℝ, 0 ≤ tL s bs → tL s bs ≤ 1 →
    dsIntBox indLo bs s ≤
      (tL s bs)^bs.length / ((bs.length.factorial : ℝ) * (bs.prod : ℝ)) := by
  intro bs
  induction bs with
  | nil =>
    intro _ s h0 _
    have h' : (13:ℝ)/30 ≤ s := by
      simp only [tL, List.sum_nil, Nat.cast_zero] at h0
      linarith only [h0]
    simp [dsIntBox, indLo, h']
  | cons b bs ih =>
    intro hb s h0 h1
    have hb0 := hb b (by simp)
    have hbs : ∀ v ∈ bs, 40 ≤ v := fun v hv => hb v (by simp [hv])
    have hbR : (40:ℝ) ≤ b := by exact_mod_cast hb0
    have hP' : 0 < (bs.prod : ℝ) := Nat.cast_pos.mpr (box_prod_pos hbs)
    have hfac : (0:ℝ) < (bs.length.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hWint := intBox_integrable indLo_measurable indLo_bdd hb0 hbs s
    set t := tL s (b::bs) with ht
    set k := bs.length with hk
    set W : ℝ → ℝ := fun v => dsIntBox indLo bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v) with hW
    rw [intBox_cons]
    have hsplit : ∫ v in (0:ℝ)..1, W v = (∫ v in (0:ℝ)..t, W v) + ∫ v in t..1, W v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hWint.mono_set (uIcc_sub_unit le_rfl h0 h1))
        (hWint.mono_set (uIcc_sub_unit h0 h1 le_rfl))).symm
    have htail : ∫ v in t..1, W v = 0 := by
      rw [intervalIntegral.integral_of_le h1]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
      simp only [hW]
      rw [low_vanish bs _ (by rw [tL_cons]; linarith only [hv.1]), zero_div]
    have hmain : ∫ v in (0:ℝ)..t, W v ≤
        ∫ v in (0:ℝ)..t, (t - v)^k / ((k.factorial:ℝ) * (bs.prod:ℝ) * b) := by
      refine intervalIntegral.integral_mono_on h0 (hWint.mono_set (uIcc_sub_unit le_rfl h0 h1))
        ((((continuous_const.sub continuous_id).pow k).div_const _).intervalIntegrable _ _)
        fun v hv => ?_
      have hih := ih hbs (s - ((b:ℝ)+v)/300) (by rw [tL_cons]; linarith only [hv.2])
        (by rw [tL_cons]; linarith only [hv.1, h1])
      rw [tL_cons] at hih
      have hbv : 0 < (b:ℝ) + v := by linarith only [hbR, hv.1]
      simp only [hW]
      calc dsIntBox indLo bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v)
          ≤ ((t - v)^k / ((k.factorial:ℝ) * (bs.prod:ℝ))) / ((b:ℝ)+v) :=
            div_le_div_of_nonneg_right hih hbv.le
        _ ≤ ((t - v)^k / ((k.factorial:ℝ) * (bs.prod:ℝ))) / b :=
            div_le_div_of_nonneg_left (by have : 0 ≤ t - v := by linarith only [hv.2]
                                          positivity) (by linarith only [hbR]) (by linarith only [hv.1])
        _ = (t - v)^k / ((k.factorial:ℝ) * (bs.prod:ℝ) * b) := by rw [div_div]
    have hclosed : ∫ v in (0:ℝ)..t, (t - v)^k / ((k.factorial:ℝ) * (bs.prod:ℝ) * b) =
        t^(k+1) / (((k+1).factorial : ℝ) * (((b::bs).prod : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_div, integral_sub_pow]
      simp only [List.prod_cons, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [hsplit, htail, add_zero]
    simpa only [List.length_cons] using hmain.trans hclosed.le

lemma indLo_nonneg (x : ℝ) : 0 ≤ indLo x := by
  unfold indLo; split_ifs <;> norm_num

lemma indHi_nonneg (x : ℝ) : 0 ≤ indHi x := by
  unfold indHi; split_ifs <;> norm_num

/-- Lower bound for the low simplex: the weights `1/(b_j+v_j)` are controlled jointly by AM-GM. -/
lemma low_lower {m : ℝ} (hm : 0 < m) :
    ∀ (bs : List ℕ), (∀ v ∈ bs, 40 ≤ v ∧ m ≤ (v : ℝ)) → ∀ s : ℝ, 0 ≤ tL s bs → tL s bs ≤ 1 →
      (tL s bs)^bs.length /
        ((bs.length.factorial : ℝ) * (bs.prod : ℝ) *
          (1 + tL s bs / ((bs.length : ℝ) * m))^bs.length) ≤ dsIntBox indLo bs s := by
  intro bs
  induction bs with
  | nil =>
    intro _ s h0 _
    have h' : (13:ℝ)/30 ≤ s := by
      simp only [tL, List.sum_nil, Nat.cast_zero] at h0
      linarith only [h0]
    simp [dsIntBox, indLo, h']
  | cons b bs ih =>
    intro hb s h0 h1
    have hb0 := (hb b (by simp)).1
    have hmb := (hb b (by simp)).2
    have hbs : ∀ v ∈ bs, 40 ≤ v ∧ m ≤ (v:ℝ) := fun v hv => hb v (by simp [hv])
    have hbs' : ∀ v ∈ bs, 40 ≤ v := fun v hv => (hbs v hv).1
    have hbR : (40:ℝ) ≤ b := by exact_mod_cast hb0
    have hP' : 0 < (bs.prod : ℝ) := Nat.cast_pos.mpr (box_prod_pos hbs')
    have hfac : (0:ℝ) < (bs.length.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hWint := intBox_integrable indLo_measurable indLo_bdd hb0 hbs' s
    set t := tL s (b::bs) with ht
    set k := bs.length with hk
    set W : ℝ → ℝ := fun v => dsIntBox indLo bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v) with hW
    have hkm : 0 ≤ (k:ℝ) * m := by positivity
    have hR : 0 < (1 + t / (((k:ℝ)+1) * m))^(k+1) := by
      have : 0 ≤ t / (((k:ℝ)+1) * m) := div_nonneg h0 (by positivity)
      exact pow_pos (by linarith only [this]) _
    rw [intBox_cons]
    have hsplit : ∫ v in (0:ℝ)..1, W v = (∫ v in (0:ℝ)..t, W v) + ∫ v in t..1, W v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hWint.mono_set (uIcc_sub_unit le_rfl h0 h1))
        (hWint.mono_set (uIcc_sub_unit h0 h1 le_rfl))).symm
    have htail : 0 ≤ ∫ v in t..1, W v := by
      refine intervalIntegral.integral_nonneg h1 fun v hv => ?_
      exact div_nonneg (intBox_nonneg_all indLo_nonneg bs _) (by linarith only [hbR, hv.1, h0])
    have hmain : ∫ v in (0:ℝ)..t, (t - v)^k /
          ((k.factorial:ℝ) * (bs.prod:ℝ) * ((1 + t / (((k:ℝ)+1) * m))^(k+1) * b)) ≤
        ∫ v in (0:ℝ)..t, W v := by
      refine intervalIntegral.integral_mono_on h0
        ((((continuous_const.sub continuous_id).pow k).div_const _).intervalIntegrable _ _)
        (hWint.mono_set (uIcc_sub_unit le_rfl h0 h1)) fun v hv => ?_
      have hih := ih hbs (s - ((b:ℝ)+v)/300) (by rw [tL_cons]; linarith only [hv.2])
        (by rw [tL_cons]; linarith only [hv.1, h1])
      rw [tL_cons] at hih
      have hbv : 0 < (b:ℝ) + v := by linarith only [hbR, hv.1]
      have htv : 0 ≤ t - v := by linarith only [hv.2]
      have hRk : 0 < (1 + (t - v) / ((k:ℝ) * m))^k := by
        have : 0 ≤ (t - v) / ((k:ℝ) * m) := div_nonneg htv hkm
        exact pow_pos (by linarith only [this]) _
      have hpt := low_pointwise (b := (b:ℝ)) (m := m) (t := t) (v := v) k hm hmb hv.1 hv.2
      simp only [hW]
      calc (t - v)^k / ((k.factorial:ℝ) * (bs.prod:ℝ) *
              ((1 + t / (((k:ℝ)+1) * m))^(k+1) * b))
          ≤ (t - v)^k / ((k.factorial:ℝ) * (bs.prod:ℝ) *
              (1 + (t - v) / ((k:ℝ) * m))^k * ((b:ℝ) + v)) := by
            refine div_le_div_of_nonneg_left (pow_nonneg htv _) (by positivity) ?_
            calc (k.factorial:ℝ) * (bs.prod:ℝ) * (1 + (t - v) / ((k:ℝ) * m))^k * ((b:ℝ) + v)
                = (k.factorial:ℝ) * (bs.prod:ℝ) *
                  (((b:ℝ) + v) * (1 + (t - v) / ((k:ℝ) * m))^k) := by ring
              _ ≤ (k.factorial:ℝ) * (bs.prod:ℝ) * ((b:ℝ) * (1 + t / (((k:ℝ)+1) * m))^(k+1)) :=
                mul_le_mul_of_nonneg_left hpt (by positivity)
              _ = _ := by ring
        _ = ((t - v)^k / ((k.factorial:ℝ) * (bs.prod:ℝ) *
              (1 + (t - v) / ((k:ℝ) * m))^k)) / ((b:ℝ) + v) := by rw [div_div]
        _ ≤ _ := div_le_div_of_nonneg_right hih hbv.le
    have hclosed : ∫ v in (0:ℝ)..t, (t - v)^k /
          ((k.factorial:ℝ) * (bs.prod:ℝ) * ((1 + t / (((k:ℝ)+1) * m))^(k+1) * b)) =
        t^(k+1) / (((k+1).factorial : ℝ) * ((b * bs.prod : ℕ) : ℝ) *
          (1 + t / (((k:ℝ)+1) * m))^(k+1)) := by
      rw [intervalIntegral.integral_div, integral_sub_pow]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    have hfinal : t^(k+1) / (((k+1).factorial : ℝ) * ((b * bs.prod : ℕ) : ℝ) *
          (1 + t / (((k:ℝ)+1) * m))^(k+1)) ≤ ∫ v in (0:ℝ)..1, W v := by
      rw [hsplit, ← hclosed]
      linarith only [hmain, htail]
    simpa only [List.length_cons, List.prod_cons, Nat.cast_add, Nat.cast_one] using hfinal

/-- `∏ (b_j + 1)`. -/
def prodSucc (bs : List ℕ) : ℕ := (bs.map (· + 1)).prod

lemma prodSucc_nil : prodSucc [] = 1 := rfl

lemma prodSucc_cons (b : ℕ) (bs : List ℕ) : prodSucc (b :: bs) = (b + 1) * prodSucc bs := rfl

lemma prodSucc_pos (bs : List ℕ) : 0 < prodSucc bs := by
  refine List.prod_pos fun v hv => ?_
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
  omega

/-- If every leaf has `s ≥ 13/30`, the indicator of `s < 13/30` integrates to zero. -/
lemma high_vanish : ∀ (bs : List ℕ) (s : ℝ), tH s bs ≤ 0 → dsIntBox indHi bs s = 0 := by
  intro bs
  induction bs with
  | nil =>
    intro s h
    have h' : ¬ s < 13/30 := by
      simp only [tH, List.length_nil, List.sum_nil, Nat.cast_zero] at h
      exact not_lt.2 (by linarith only [h])
    simp [dsIntBox, indHi, h']
  | cons b bs ih =>
    intro s h
    simp only [dsIntBox]
    have hz : ∀ u ∈ uIcc ((b:ℝ)/300) (((b:ℝ)+1)/300),
        dsIntBox indHi bs (s - u) / u = 0 := by
      intro u hu
      have hu' := cell_bounds hu
      rw [ih (s - u) ?_, zero_div]
      simp only [tH, List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at h ⊢
      linarith only [h, hu'.2]
    rw [intervalIntegral.integral_congr hz]
    simp

/-- Lower bound for the high simplex: here the weights are bounded coordinatewise. -/
lemma high_lower : ∀ (bs : List ℕ), (∀ v ∈ bs, 40 ≤ v) → ∀ s : ℝ, 0 < tH s bs → tH s bs ≤ 1 →
    (tH s bs)^bs.length / ((bs.length.factorial : ℝ) * (prodSucc bs : ℝ)) ≤
      dsIntBox indHi bs s := by
  intro bs
  induction bs with
  | nil =>
    intro _ s h0 _
    have h' : s < 13/30 := by
      simp only [tH, List.length_nil, List.sum_nil, Nat.cast_zero] at h0
      linarith only [h0]
    simp [dsIntBox, indHi, h', prodSucc_nil]
  | cons b bs ih =>
    intro hb s h0 h1
    have hb0 := hb b (by simp)
    have hbs : ∀ v ∈ bs, 40 ≤ v := fun v hv => hb v (by simp [hv])
    have hbR : (40:ℝ) ≤ b := by exact_mod_cast hb0
    have hP' : 0 < (prodSucc bs : ℝ) := Nat.cast_pos.mpr (prodSucc_pos bs)
    have hfac : (0:ℝ) < (bs.length.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hWint := intBox_integrable indHi_measurable indHi_bdd hb0 hbs s
    set τ := tH s (b::bs) with hτ
    set k := bs.length with hk
    set W : ℝ → ℝ := fun v => dsIntBox indHi bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v) with hW
    have hτ1 : 0 ≤ 1 - τ := by linarith only [h1]
    rw [intBox_cons]
    have hsplit : ∫ v in (0:ℝ)..1, W v = (∫ v in (0:ℝ)..(1-τ), W v) + ∫ v in (1-τ)..1, W v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hWint.mono_set (uIcc_sub_unit le_rfl hτ1 (by linarith only [h0])))
        (hWint.mono_set (uIcc_sub_unit hτ1 (by linarith only [h0]) le_rfl))).symm
    have hhead : 0 ≤ ∫ v in (0:ℝ)..(1-τ), W v := by
      refine intervalIntegral.integral_nonneg hτ1 fun v hv => ?_
      exact div_nonneg (intBox_nonneg_all indHi_nonneg bs _) (by linarith only [hbR, hv.1])
    have hmain : ∫ v in (1-τ)..1, (τ - 1 + v)^k /
          ((k.factorial:ℝ) * (prodSucc bs : ℝ) * ((b:ℝ) + 1)) ≤
        ∫ v in (1-τ)..1, W v := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith only [h0])
        ((((continuous_const.add continuous_id).pow k).div_const _).intervalIntegrable _ _)
        (hWint.mono_set (uIcc_sub_unit hτ1 (by linarith only [h0]) le_rfl)) fun v hv => ?_
      have hih := ih hbs (s - ((b:ℝ)+v)/300) (by rw [tH_cons]; linarith only [hv.1])
        (by rw [tH_cons]; linarith only [hv.2, h1])
      rw [tH_cons] at hih
      have hbv : 0 < (b:ℝ) + v := by linarith only [hbR, hv.1, hτ1]
      have hτv : 0 ≤ τ - 1 + v := by linarith only [hv.1]
      simp only [hW]
      calc (τ - 1 + v)^k / ((k.factorial:ℝ) * (prodSucc bs : ℝ) * ((b:ℝ) + 1))
          = ((τ - 1 + v)^k / ((k.factorial:ℝ) * (prodSucc bs : ℝ))) / ((b:ℝ) + 1) := by
            rw [div_div]
        _ ≤ ((τ - 1 + v)^k / ((k.factorial:ℝ) * (prodSucc bs : ℝ))) / ((b:ℝ) + v) :=
            div_le_div_of_nonneg_left (by positivity) hbv (by linarith only [hv.2])
        _ ≤ _ := div_le_div_of_nonneg_right hih hbv.le
    have hclosed : ∫ v in (1-τ)..1, (τ - 1 + v)^k /
          ((k.factorial:ℝ) * (prodSucc bs : ℝ) * ((b:ℝ) + 1)) =
        τ^(k+1) / (((k+1).factorial : ℝ) * ((prodSucc (b :: bs) : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_div, integral_shift_pow]
      simp only [prodSucc_cons, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    have hfinal : τ^(k+1) / (((k+1).factorial : ℝ) *
        ((prodSucc (b :: bs) : ℕ) : ℝ)) ≤ ∫ v in (0:ℝ)..1, W v := by
      rw [hsplit, ← hclosed]
      linarith only [hmain, hhead]
    simpa only [List.length_cons, prodSucc_cons, Nat.cast_add, Nat.cast_one] using hfinal

lemma high_pointwise {b m τ v : ℝ} (hm : 0 < m) (hmb : m ≤ b) (hv1 : v ≤ 1) (hv : 1 - τ ≤ v) :
    (1 - τ / (m+1)) * (b+1) ≤ (1 - (τ - 1 + v) / (m+1)) * (b + v) := by
  have hm1 : 0 < m + 1 := by linarith only [hm]
  have h : (1 - (τ - 1 + v) / (m+1)) * (b + v) - (1 - τ / (m+1)) * (b+1) =
      (1 - v) * (b - m + (τ - 1 + v)) / (m+1) := by
    field_simp
    ring
  have h2 : 0 ≤ (1 - v) * (b - m + (τ - 1 + v)) / (m+1) := by
    refine div_nonneg (mul_nonneg (by linarith only [hv1]) ?_) hm1.le
    linarith only [hmb, hv]
  linarith only [h, h2]

/-- Upper bound for the high simplex: the weights are controlled jointly (Weierstrass). -/
lemma high_upper {m : ℝ} (hm : 0 < m) :
    ∀ (bs : List ℕ), (∀ v ∈ bs, 40 ≤ v ∧ m ≤ (v : ℝ)) → ∀ s : ℝ, 0 ≤ tH s bs → tH s bs ≤ 1 →
      dsIntBox indHi bs s ≤ (tH s bs)^bs.length /
        ((bs.length.factorial : ℝ) * (prodSucc bs : ℝ) * (1 - tH s bs / (m+1))) := by
  intro bs
  induction bs with
  | nil =>
    intro _ s h0 h1
    have hpos : 0 < 1 - tH s [] / (m+1) := by
      have : tH s [] / (m+1) ≤ 1 / (m+1) := div_le_div_of_nonneg_right h1 (by linarith only [hm])
      have h2 : 1 / (m+1) < 1 := by rw [div_lt_one (by linarith only [hm])]; linarith only [hm]
      linarith only [this, h2]
    have hle : 1 - tH s [] / (m+1) ≤ 1 := by
      have : 0 ≤ tH s [] / (m+1) := div_nonneg h0 (by linarith only [hm])
      linarith only [this]
    simp only [List.length_nil, pow_zero, Nat.factorial_zero, Nat.cast_one, prodSucc_nil,
      mul_one, one_mul, dsIntBox]
    calc indHi s ≤ 1 := (le_abs_self _).trans (indHi_bdd s)
      _ ≤ 1 / (1 - tH s [] / (m+1)) := by rw [le_div_iff₀ hpos]; linarith only [hle]
  | cons b bs ih =>
    intro hb s h0 h1
    have hb0 := (hb b (by simp)).1
    have hmb := (hb b (by simp)).2
    have hbs : ∀ v ∈ bs, 40 ≤ v ∧ m ≤ (v:ℝ) := fun v hv => hb v (by simp [hv])
    have hbs' : ∀ v ∈ bs, 40 ≤ v := fun v hv => (hbs v hv).1
    have hbR : (40:ℝ) ≤ b := by exact_mod_cast hb0
    have hP' : 0 < (prodSucc bs : ℝ) := Nat.cast_pos.mpr (prodSucc_pos bs)
    have hfac : (0:ℝ) < (bs.length.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hWint := intBox_integrable indHi_measurable indHi_bdd hb0 hbs' s
    set τ := tH s (b::bs) with hτ
    set k := bs.length with hk
    set W : ℝ → ℝ := fun v => dsIntBox indHi bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v) with hW
    have hτ1 : 0 ≤ 1 - τ := by linarith only [h1]
    have hm1 : 0 < m + 1 := by linarith only [hm]
    have hD : 0 < 1 - τ / (m+1) := by
      have : τ / (m+1) ≤ 1 / (m+1) := div_le_div_of_nonneg_right h1 hm1.le
      have h2 : 1 / (m+1) < 1 := by rw [div_lt_one hm1]; linarith only [hm]
      linarith only [this, h2]
    rw [intBox_cons]
    have hsplit : ∫ v in (0:ℝ)..1, W v = (∫ v in (0:ℝ)..(1-τ), W v) + ∫ v in (1-τ)..1, W v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hWint.mono_set (uIcc_sub_unit le_rfl hτ1 (by linarith only [h0])))
        (hWint.mono_set (uIcc_sub_unit hτ1 (by linarith only [h0]) le_rfl))).symm
    have hhead : ∫ v in (0:ℝ)..(1-τ), W v = 0 := by
      have hz : ∀ v ∈ uIcc (0:ℝ) (1-τ), W v = 0 := by
        intro v hv
        rw [uIcc_of_le hτ1] at hv
        simp only [hW]
        rw [high_vanish bs _ (by rw [tH_cons]; linarith only [hv.2]), zero_div]
      rw [intervalIntegral.integral_congr hz]
      simp
    have hmain : ∫ v in (1-τ)..1, W v ≤ ∫ v in (1-τ)..1, (τ - 1 + v)^k /
          ((k.factorial:ℝ) * (prodSucc bs : ℝ) * ((1 - τ / (m+1)) * ((b:ℝ) + 1))) := by
      refine intervalIntegral.integral_mono_on (by linarith only [h0])
        (hWint.mono_set (uIcc_sub_unit hτ1 (by linarith only [h0]) le_rfl))
        ((((continuous_const.add continuous_id).pow k).div_const _).intervalIntegrable _ _)
        fun v hv => ?_
      have hih := ih hbs (s - ((b:ℝ)+v)/300) (by rw [tH_cons]; linarith only [hv.1])
        (by rw [tH_cons]; linarith only [hv.2, h1])
      rw [tH_cons] at hih
      have hbv : 0 < (b:ℝ) + v := by linarith only [hbR, hv.1, hτ1]
      have hτv : 0 ≤ τ - 1 + v := by linarith only [hv.1]
      have hDv : 0 < 1 - (τ - 1 + v) / (m+1) := by
        have : (τ - 1 + v) / (m+1) ≤ 1 / (m+1) :=
          div_le_div_of_nonneg_right (by linarith only [hv.2, h1]) hm1.le
        have h2 : 1 / (m+1) < 1 := by rw [div_lt_one hm1]; linarith only [hm]
        linarith only [this, h2]
      have hpt := high_pointwise (b := (b:ℝ)) (m := m) (τ := τ) (v := v) hm hmb hv.2 hv.1
      simp only [hW]
      calc dsIntBox indHi bs (s - ((b:ℝ)+v)/300) / ((b:ℝ)+v)
          ≤ ((τ - 1 + v)^k / ((k.factorial:ℝ) * (prodSucc bs : ℝ) *
              (1 - (τ - 1 + v) / (m+1)))) / ((b:ℝ)+v) :=
            div_le_div_of_nonneg_right hih hbv.le
        _ = (τ - 1 + v)^k / ((k.factorial:ℝ) * (prodSucc bs : ℝ) *
              ((1 - (τ - 1 + v) / (m+1)) * ((b:ℝ)+v))) := by rw [div_div]; ring_nf
        _ ≤ _ := by
            refine div_le_div_of_nonneg_left (pow_nonneg hτv _) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left hpt (by positivity)
    have hclosed : ∫ v in (1-τ)..1, (τ - 1 + v)^k /
          ((k.factorial:ℝ) * (prodSucc bs : ℝ) * ((1 - τ / (m+1)) * ((b:ℝ) + 1))) =
        τ^(k+1) / (((k+1).factorial : ℝ) * ((prodSucc (b :: bs) : ℕ) : ℝ) *
          (1 - τ / (m+1))) := by
      rw [intervalIntegral.integral_div, integral_shift_pow]
      simp only [prodSucc_cons, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    have hfinal : ∫ v in (0:ℝ)..1, W v ≤ τ^(k+1) / (((k+1).factorial : ℝ) *
        ((prodSucc (b :: bs) : ℕ) : ℝ) * (1 - τ / (m+1))) := by
      rw [hsplit, hhead, zero_add, ← hclosed]
      exact hmain
    simpa only [List.length_cons, prodSucc_cons, Nat.cast_add, Nat.cast_one] using hfinal

/-! ### C. Truncated leaf functions and the two-sided enclosure of the corner integrals -/

lemma foldr_min_le : ∀ (b : List ℕ), ∀ v ∈ b, b.foldr min 300 ≤ v := by
  intro b
  induction b with
  | nil => intro v hv; simp at hv
  | cons a bs ih =>
    intro v hv
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih v hv)

lemma le_foldr_min : ∀ (b : List ℕ), (∀ v ∈ b, 40 ≤ v) → 40 ≤ b.foldr min 300 := by
  intro b
  induction b with
  | nil => intro _; simp
  | cons a bs ih =>
    intro hb
    simp only [List.foldr_cons]
    exact le_min (hb a (by simp)) (ih fun v hv => hb v (by simp [hv]))

section Truncated

open scoped Classical

/-- `dsClip` restricted to the leaf range `[13/30, 1]` (measurable and globally bounded). -/
def clipT : ℝ → ℝ := (Icc (13/30 : ℝ) 1).piecewise dsF (fun _ => 0)
/-- `dsF` on `[2/15, 1]`. -/
def fullT : ℝ → ℝ := (Icc (2/15 : ℝ) 1).piecewise dsF (fun _ => 0)
/-- The removed part `dsF · 1[s < 13/30]` of the leaf range. -/
def hiT : ℝ → ℝ := (Ico (2/15 : ℝ) (13/30)).piecewise dsF (fun _ => 0)

lemma clipT_measurable (h : ds_delay) : Measurable clipT :=
  ContinuousOn.measurable_piecewise ((density_continuous h).mono
    (Icc_subset_Icc (by norm_num [dsTheta]) le_rfl)) continuousOn_const measurableSet_Icc

lemma fullT_measurable (h : ds_delay) : Measurable fullT :=
  ContinuousOn.measurable_piecewise ((density_continuous h).mono
    (Icc_subset_Icc (by norm_num [dsTheta]) le_rfl)) continuousOn_const measurableSet_Icc

lemma hiT_measurable (h : ds_delay) : Measurable hiT :=
  ContinuousOn.measurable_piecewise ((density_continuous h).mono
    (Ico_subset_Icc_self.trans (Icc_subset_Icc (by norm_num [dsTheta])
      (by norm_num)))) continuousOn_const measurableSet_Ico

lemma clipT_bounds (h : ds_delay) (x : ℝ) : 0 ≤ clipT x ∧ clipT x ≤ 15/2 := by
  unfold clipT
  by_cases hx : x ∈ Icc (13/30 : ℝ) 1
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    exact density_bounds h ⟨(by norm_num [dsTheta] : dsTheta ≤ 13/30).trans hx.1, hx.2⟩
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
    norm_num

lemma fullT_bounds (h : ds_delay) (x : ℝ) : 0 ≤ fullT x ∧ fullT x ≤ 15/2 := by
  unfold fullT
  by_cases hx : x ∈ Icc (2/15 : ℝ) 1
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    exact density_bounds h ⟨by simpa [dsTheta] using hx.1, hx.2⟩
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
    norm_num

lemma hiT_bounds (h : ds_delay) (x : ℝ) : 0 ≤ hiT x ∧ hiT x ≤ 15/2 := by
  unfold hiT
  by_cases hx : x ∈ Ico (2/15 : ℝ) (13/30)
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    exact density_bounds h ⟨by simpa [dsTheta] using hx.1, by linarith only [hx.2]⟩
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
    norm_num

lemma clip_eq_clipT {x : ℝ} (hx : x ≤ 1) : dsClip x = clipT x := by
  unfold dsClip clipT
  by_cases h : (13/30 : ℝ) ≤ x
  · have hm : x ∈ Icc (13/30 : ℝ) 1 := ⟨h, hx⟩
    rw [if_pos h, Set.piecewise_eq_of_mem _ _ _ hm]
  · have hm : x ∉ Icc (13/30 : ℝ) 1 := fun hm => h hm.1
    rw [if_neg h, Set.piecewise_eq_of_notMem _ _ _ hm]

lemma F_eq_fullT {x : ℝ} (hx : x ∈ Icc (2/15 : ℝ) 1) : dsF x = fullT x := by
  unfold fullT
  rw [Set.piecewise_eq_of_mem _ _ _ hx]

lemma fullT_sub_clipT (x : ℝ) : fullT x - clipT x = hiT x := by
  unfold fullT clipT hiT
  by_cases h1 : x ∈ Icc (2/15 : ℝ) 1
  · by_cases h2 : x ∈ Icc (13/30 : ℝ) 1
    · have h3 : x ∉ Ico (2/15 : ℝ) (13/30) := fun hm => by linarith only [hm.2, h2.1]
      rw [Set.piecewise_eq_of_mem _ _ _ h1, Set.piecewise_eq_of_mem _ _ _ h2,
        Set.piecewise_eq_of_notMem _ _ _ h3, sub_self]
    · have h3 : x ∈ Ico (2/15 : ℝ) (13/30) := ⟨h1.1, not_le.1 fun h => h2 ⟨h, h1.2⟩⟩
      rw [Set.piecewise_eq_of_mem _ _ _ h1, Set.piecewise_eq_of_notMem _ _ _ h2,
        Set.piecewise_eq_of_mem _ _ _ h3, sub_zero]
  · have h2 : x ∉ Icc (13/30 : ℝ) 1 := fun hm => h1 ⟨by linarith only [hm.1], hm.2⟩
    have h3 : x ∉ Ico (2/15 : ℝ) (13/30) := fun hm => h1 ⟨hm.1, by linarith only [hm.2]⟩
    rw [Set.piecewise_eq_of_notMem _ _ _ h1, Set.piecewise_eq_of_notMem _ _ _ h2,
      Set.piecewise_eq_of_notMem _ _ _ h3, sub_self]

end Truncated

/-- On the mesh cell of the node `ic`, `dsF` is within `2/10^5 + 3/100` of the grid value. -/
lemma leaf_dev (h : ds_delay) {f : ℕ → ℕ} (hf : dsGridOK f) {ic : ℕ} (hic1 : 2560 ≤ ic)
    (hic2 : ic ≤ 19200) {x : ℝ} (hx : x ∈ Icc residualLo 1)
    (hxc : (ic : ℝ)/19200 ∈ Icc residualLo 1) (hd : |x - (ic : ℝ)/19200| ≤ 1/600) :
    |dsF x - 19200 * (f ic : ℝ)/(10^12 * (ic : ℝ))| ≤ 2/10^5 + 3/100 := by
  have hic0 : (0 : ℝ) < ic := by exact_mod_cast (by omega : 0 < ic)
  have hE := grid_approx_error h hf hic1 hic2
  have hEq : gridApprox f ic = 19200 * (f ic : ℝ) / (10^12 * (ic : ℝ)) := by
    simp only [gridApprox, gridPoint]
    field_simp
  rw [hEq] at hE
  have hL := residual_lip h hx hxc
  have hL' : |dsF x - dsF ((ic : ℝ)/19200)| ≤ 3/100 := by
    refine hL.trans ?_
    calc 18 * |x - (ic : ℝ)/19200| ≤ 18 * (1/600) := by gcongr
      _ = 3/100 := by norm_num
  calc |dsF x - 19200 * (f ic : ℝ)/(10^12 * (ic : ℝ))|
      = |(dsF x - dsF ((ic : ℝ)/19200)) +
          (dsF ((ic : ℝ)/19200) - 19200 * (f ic : ℝ)/(10^12 * (ic : ℝ)))| := by ring_nf
    _ ≤ |dsF x - dsF ((ic : ℝ)/19200)| +
          |dsF ((ic : ℝ)/19200) - 19200 * (f ic : ℝ)/(10^12 * (ic : ℝ))| := abs_add_le _ _
    _ ≤ 3/100 + dsGridErr := add_le_add hL' hE
    _ = _ := by unfold dsGridErr; ring

lemma sign_assemble {Y I Lw Up lo hi cc : ℝ} (hY : 0 ≤ Y) (hLw : 0 ≤ Lw) (hL : Lw ≤ I)
    (hU : I ≤ Up) (h1 : lo * I ≤ Y) (h2 : Y ≤ hi * I) (hhi : 0 ≤ hi) :
    cc * (if 0 ≤ cc then lo * Lw else hi * Up) ≤ cc * Y := by
  by_cases hc : 0 ≤ cc
  · rw [if_pos hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    by_cases hlo : 0 ≤ lo
    · exact (mul_le_mul_of_nonneg_left hL hlo).trans h1
    · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hlo).le hLw).trans hY
  · rw [if_neg hc]
    refine mul_le_mul_of_nonpos_left ?_ (not_le.1 hc).le
    exact h2.trans (mul_le_mul_of_nonneg_left hU hhi)

/-! ### D. The integer term, unfolded -/

private lemma floor_le' (n d : ℤ) (hd : 0 < d) : ((n/d : ℤ) : ℝ) ≤ (n : ℝ)/(d : ℝ) := by
  have h := Int.ediv_mul_le n hd.ne'
  exact (le_div_iff₀ (Int.cast_pos.mpr hd)).2 (by exact_mod_cast h)

lemma simplexTerm_low_pos (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) (hs : b.sum = 169) (hc : 0 ≤ dsNum τ b) :
    dsSimplexTerm τ f b =
      (dsNum τ b * (19200 * (f 8352 : ℤ) - 30020000000 * 8352) *
          (((b.length * b.foldr min 300) ^ b.length : ℕ) : ℤ)) /
        (((10000 * sr3Sym b * b.length.factorial * 8352 *
          (b.prod * (b.length * b.foldr min 300 + 1) ^ b.length) : ℕ)) : ℤ) := by
  unfold dsSimplexTerm
  simp [hs, hc]

lemma simplexTerm_low_neg (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) (hs : b.sum = 169) (hc : dsNum τ b < 0) :
    dsSimplexTerm τ f b =
      (dsNum τ b * (19200 * (f 8352 : ℤ) + 30020000000 * 8352) * ((1 : ℕ) : ℤ)) /
        (((10000 * sr3Sym b * b.length.factorial * 8352 * b.prod : ℕ)) : ℤ) := by
  unfold dsSimplexTerm
  simp [hs, not_le.2 hc]

lemma simplexTerm_high_pos (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) (hs : b.sum = 168) (hc : dsNum τ b ≤ 0) :
    dsSimplexTerm τ f b =
      (-dsNum τ b * (19200 * (f 8288 : ℤ) - 30020000000 * 8288) * ((1 : ℕ) : ℤ)) /
        (((10000 * sr3Sym b * b.length.factorial * 8288 * prodSucc b : ℕ)) : ℤ) := by
  unfold dsSimplexTerm
  simp [hs, hc, prodSucc]

lemma simplexTerm_high_neg (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) (hs : b.sum = 168) (hc : 0 < dsNum τ b) :
    dsSimplexTerm τ f b =
      (-dsNum τ b * (19200 * (f 8288 : ℤ) + 30020000000 * 8288) *
          ((b.foldr min 300 + 1 : ℕ) : ℤ)) /
        (((10000 * sr3Sym b * b.length.factorial * 8288 *
          (prodSucc b * b.foldr min 300) : ℕ)) : ℤ) := by
  unfold dsSimplexTerm
  simp [hs, not_le.2 hc, prodSucc]

/-- The floored rational term, scaled, is below its exact value (all positive denominators). -/
lemma term_le (c nf : ℤ) (pn pd sym kf ic : ℕ) (hsym : 0 < sym) (hkf : 0 < kf) (hic : 0 < ic)
    (hpn : 0 < pn) :
    (((c * nf * (pd : ℤ)) / ((10000 * sym * kf * ic * pn : ℕ) : ℤ) : ℤ) : ℝ) / 10^12 ≤
      ((c : ℝ) / (10000 * (sym : ℝ))) * (((nf : ℝ) / (10^12 * (ic : ℝ))) *
        ((pd : ℝ) / ((kf : ℝ) * (pn : ℝ)))) := by
  have hdN : 0 < 10000 * sym * kf * ic * pn := by positivity
  have hd : (0 : ℤ) < (((10000 * sym * kf * ic * pn : ℕ)) : ℤ) := by exact_mod_cast hdN
  have h1 := floor_le' (c * nf * (pd : ℤ)) _ hd
  have hsym' : (0 : ℝ) < sym := Nat.cast_pos.mpr hsym
  have hkf' : (0 : ℝ) < kf := Nat.cast_pos.mpr hkf
  have hic' : (0 : ℝ) < ic := Nat.cast_pos.mpr hic
  have hpn' : (0 : ℝ) < pn := Nat.cast_pos.mpr hpn
  have h2 : (((c * nf * (pd : ℤ) : ℤ) : ℝ)) /
        ((((10000 * sym * kf * ic * pn : ℕ)) : ℤ) : ℝ) / 10^12 =
      ((c : ℝ) / (10000 * (sym : ℝ))) * (((nf : ℝ) / (10^12 * (ic : ℝ))) *
        ((pd : ℝ) / ((kf : ℝ) * (pn : ℝ)))) := by
    push_cast
    field_simp
  calc _ ≤ (((c * nf * (pd : ℤ) : ℤ) : ℝ)) /
        ((((10000 * sym * kf * ic * pn : ℕ)) : ℤ) : ℝ) / 10^12 :=
        div_le_div_of_nonneg_right h1 (by norm_num)
    _ = _ := h2

lemma pow_form {x P kf : ℝ} (k : ℕ) (hx : 0 < x) (hP : 0 < P) (hkf : 0 < kf) :
    x^k / (kf * (P * (x+1)^k)) = 1 / (kf * P * (1 + 1/x)^k) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : x + 1 ≠ 0 := by positivity
  rw [one_add_div hx0, div_pow]
  have : (x+1)^k ≠ 0 := pow_ne_zero _ hx1
  have : x^k ≠ 0 := pow_ne_zero _ hx0
  field_simp

/-- The low corner: the integer term is a lower bound for the signed weighted enclosure. -/
lemma low_arith (τ : DSTable) (f : ℕ → ℕ) {b : List ℕ} (hb : ∀ v ∈ b, 40 ≤ v) (hk : 1 ≤ b.length)
    (hs : b.sum = 169) :
    (dsSimplexTerm τ f b : ℝ) / 10^12 ≤ dsBoxCoeff τ b *
      (if 0 ≤ dsBoxCoeff τ b then
        (19200 * (f 8352 : ℝ) / (10^12 * 8352) - (2/10^5 + 3/100)) *
          (1 / ((b.length.factorial : ℝ) * (b.prod : ℝ) *
            (1 + 1 / ((b.length : ℝ) * ((b.foldr min 300 : ℕ) : ℝ)))^b.length))
      else
        (19200 * (f 8352 : ℝ) / (10^12 * 8352) + (2/10^5 + 3/100)) *
          (1 / ((b.length.factorial : ℝ) * (b.prod : ℝ)))) := by
  have hP : 0 < b.prod := box_prod_pos hb
  have hsym := sym_pos b
  have hkf : 0 < b.length.factorial := Nat.factorial_pos _
  have hm : 40 ≤ b.foldr min 300 := le_foldr_min b hb
  have hPR : (0 : ℝ) < b.prod := Nat.cast_pos.mpr hP
  have hkfR : (0 : ℝ) < b.length.factorial := Nat.cast_pos.mpr hkf
  have hsymR : (0 : ℝ) < sr3Sym b := Nat.cast_pos.mpr hsym
  have hmR : (40 : ℝ) ≤ ((b.foldr min 300 : ℕ) : ℝ) := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ b.length := by exact_mod_cast hk
  have hx : (0 : ℝ) < (b.length : ℝ) * ((b.foldr min 300 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((b.foldr min 300 : ℕ) : ℝ) := by linarith only [hmR]
    positivity
  by_cases hc : 0 ≤ dsNum τ b
  · have hcc : 0 ≤ dsBoxCoeff τ b := by
      unfold dsBoxCoeff
      exact div_nonneg (by exact_mod_cast hc) (by positivity)
    rw [if_pos hcc, simplexTerm_low_pos τ f b hs hc]
    refine (term_le _ _ _ _ _ _ _ hsym hkf (by norm_num) ?_).trans (le_of_eq ?_)
    · exact Nat.mul_pos hP (by positivity)
    · unfold dsBoxCoeff
      congr 1
      have e1 : (((19200 * (f 8352 : ℤ) - 30020000000 * 8352 : ℤ)) : ℝ) /
          (10^12 * ((8352 : ℕ) : ℝ)) =
          19200 * (f 8352 : ℝ) / (10^12 * 8352) - (2/10^5 + 3/100) := by
        push_cast; ring
      rw [e1]
      congr 1
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have := pow_form (b.length) hx (P := (b.prod : ℝ)) hPR hkfR
      rw [this]
  · have hc' : dsNum τ b < 0 := not_le.1 hc
    have hcc : ¬ 0 ≤ dsBoxCoeff τ b := by
      unfold dsBoxCoeff
      exact not_le.2 (div_neg_of_neg_of_pos (by exact_mod_cast hc') (by positivity))
    rw [if_neg hcc, simplexTerm_low_neg τ f b hs hc']
    refine (term_le _ _ _ _ _ _ _ hsym hkf (by norm_num) hP).trans (le_of_eq ?_)
    unfold dsBoxCoeff
    congr 1
    have e1 : (((19200 * (f 8352 : ℤ) + 30020000000 * 8352 : ℤ)) : ℝ) /
        (10^12 * ((8352 : ℕ) : ℝ)) =
        19200 * (f 8352 : ℝ) / (10^12 * 8352) + (2/10^5 + 3/100) := by
      push_cast; ring
    rw [e1]
    simp only [Nat.cast_one]

/-- The high corner, same statement with the sign flipped (`c = -dsNum τ b`). -/
lemma high_arith (τ : DSTable) (f : ℕ → ℕ) {b : List ℕ} (hb : ∀ v ∈ b, 40 ≤ v) (hs : b.sum = 168) :
    (dsSimplexTerm τ f b : ℝ) / 10^12 ≤ (-dsBoxCoeff τ b) *
      (if 0 ≤ -dsBoxCoeff τ b then
        (19200 * (f 8288 : ℝ) / (10^12 * 8288) - (2/10^5 + 3/100)) *
          (1 / ((b.length.factorial : ℝ) * (prodSucc b : ℝ)))
      else
        (19200 * (f 8288 : ℝ) / (10^12 * 8288) + (2/10^5 + 3/100)) *
          (1 / ((b.length.factorial : ℝ) * (prodSucc b : ℝ) *
            (1 - 1 / (((b.foldr min 300 : ℕ) : ℝ) + 1))))) := by
  have hP : 0 < prodSucc b := prodSucc_pos b
  have hsym := sym_pos b
  have hkf : 0 < b.length.factorial := Nat.factorial_pos _
  have hm : 40 ≤ b.foldr min 300 := le_foldr_min b hb
  have hPR : (0 : ℝ) < prodSucc b := Nat.cast_pos.mpr hP
  have hkfR : (0 : ℝ) < b.length.factorial := Nat.cast_pos.mpr hkf
  have hsymR : (0 : ℝ) < sr3Sym b := Nat.cast_pos.mpr hsym
  have hmR : (40 : ℝ) ≤ ((b.foldr min 300 : ℕ) : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < ((b.foldr min 300 : ℕ) : ℝ) := by linarith only [hmR]
  have hneg : -dsBoxCoeff τ b = ((-dsNum τ b : ℤ) : ℝ) / (10000 * (sr3Sym b : ℝ)) := by
    unfold dsBoxCoeff
    push_cast
    ring
  by_cases hc : dsNum τ b ≤ 0
  · have hcc : 0 ≤ -dsBoxCoeff τ b := by
      rw [hneg]
      exact div_nonneg (by exact_mod_cast neg_nonneg.2 hc) (by positivity)
    rw [if_pos hcc, simplexTerm_high_pos τ f b hs hc]
    refine (term_le _ _ _ _ _ _ _ hsym hkf (by norm_num) hP).trans (le_of_eq ?_)
    rw [hneg]
    congr 1
    have e1 : (((19200 * (f 8288 : ℤ) - 30020000000 * 8288 : ℤ)) : ℝ) /
        (10^12 * ((8288 : ℕ) : ℝ)) =
        19200 * (f 8288 : ℝ) / (10^12 * 8288) - (2/10^5 + 3/100) := by
      push_cast; ring
    rw [e1]
    simp only [Nat.cast_one]
  · have hc' : 0 < dsNum τ b := not_le.1 hc
    have hcc : ¬ 0 ≤ -dsBoxCoeff τ b := by
      rw [hneg]
      exact not_le.2 (div_neg_of_neg_of_pos (by exact_mod_cast (neg_neg_of_pos hc')) (by positivity))
    rw [if_neg hcc, simplexTerm_high_neg τ f b hs hc']
    refine (term_le _ _ _ _ _ _ _ hsym hkf (by norm_num) (Nat.mul_pos hP (by omega))).trans
      (le_of_eq ?_)
    rw [hneg]
    congr 1
    have e1 : (((19200 * (f 8288 : ℤ) + 30020000000 * 8288 : ℤ)) : ℝ) /
        (10^12 * ((8288 : ℕ) : ℝ)) =
        19200 * (f 8288 : ℝ) / (10^12 * 8288) + (2/10^5 + 3/100) := by
      push_cast; ring
    rw [e1]
    congr 1
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : ((b.foldr min 300 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have : (1 : ℝ) - 1 / (((b.foldr min 300 : ℕ) : ℝ) + 1) =
        ((b.foldr min 300 : ℕ) : ℝ) / (((b.foldr min 300 : ℕ) : ℝ) + 1) := by
      field_simp
      ring
    rw [this]
    field_simp

/-! ### E. The two corners -/

/-- Low corner `Σ b = 169`: the clipped integral is the integral over `{Σ v ≤ 1}`. -/
lemma low_corner (h : ds_delay) (τ : DSTable) {f : ℕ → ℕ} (hf : dsGridOK f) {b : List ℕ}
    (hb : ∀ v ∈ b, 40 ≤ v) (hk1 : 1 ≤ b.length) (hk3 : b.length ≤ 3) (hs : b.sum = 169) :
    (dsSimplexTerm τ f b : ℝ) / 10^12 ≤ dsBoxCoeff τ b * dsIntBox dsClip b 1 := by
  have hm40 : 40 ≤ b.foldr min 300 := le_foldr_min b hb
  have hmb : ∀ v ∈ b, b.foldr min 300 ≤ v := foldr_min_le b
  have hmR : (0 : ℝ) < ((b.foldr min 300 : ℕ) : ℝ) := by
    have : (40 : ℝ) ≤ ((b.foldr min 300 : ℕ) : ℝ) := by exact_mod_cast hm40
    linarith only [this]
  have hupper : upperSum b = ((b.sum : ℝ) + (b.length : ℝ)) / 300 := upperSum_eq b
  have hk3R : (b.length : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hsR : (b.sum : ℝ) = 169 := by exact_mod_cast hs
  have hlo : (-2 : ℝ) + upperSum b ≤ 1 := by rw [hupper, hsR]; linarith only [hk3R]
  have hhi1 : (1 : ℝ) - (b.sum : ℝ) / 300 ≤ 1 := by rw [hsR]; norm_num
  have hhi : (1 : ℝ) - (b.sum : ℝ) / 300 ≤ 131 / 300 := by rw [hsR]; norm_num
  -- the sandwich of the leaf function around the grid value at the node `8352`
  have hsand : ∀ x ∈ Icc (-2 : ℝ) (131 / 300),
      (19200 * (f 8352 : ℝ) / (10^12 * 8352) - (2/10^5 + 3/100)) * indLo x ≤ clipT x ∧
      clipT x ≤ (19200 * (f 8352 : ℝ) / (10^12 * 8352) + (2/10^5 + 3/100)) * indLo x := by
    intro x hx
    by_cases hx3 : (13/30 : ℝ) ≤ x
    · have hind : indLo x = 1 := by simp [indLo, hx3]
      have hmem : x ∈ Icc (13/30 : ℝ) 1 := ⟨hx3, by linarith only [hx.2]⟩
      have hclip : clipT x = dsF x := by
        unfold clipT; rw [Set.piecewise_eq_of_mem _ _ _ hmem]
      have hdev := leaf_dev h hf (ic := 8352) (by norm_num) (by norm_num) (x := x)
        ⟨by norm_num [residualLo]; linarith only [hx3], by linarith only [hx.2]⟩
        ⟨by norm_num [residualLo], by norm_num⟩
        (by
          rw [abs_le]
          constructor <;> norm_num <;> linarith only [hx3, hx.2])
      norm_num at hdev
      rw [hind, hclip, mul_one, mul_one]
      have := abs_le.1 hdev
      constructor <;> linarith only [this.1, this.2]
    · have hind : indLo x = 0 := by simp [indLo, hx3]
      have hclip : clipT x = 0 := by
        unfold clipT; rw [Set.piecewise_eq_of_notMem _ _ _ (fun hm => hx3 hm.1)]
      rw [hind, hclip]; simp
  have hfmδ : 0 ≤ 19200 * (f 8352 : ℝ) / (10^12 * 8352) + (2/10^5 + 3/100) := by
    have hxc : ((8352 : ℕ) : ℝ) / 19200 ∈ Icc residualLo 1 := ⟨by norm_num [residualLo], by norm_num⟩
    have hd := leaf_dev h hf (ic := 8352) (by norm_num) (by norm_num) hxc hxc (by simp)
    have hb0 := density_bounds h (s := ((8352 : ℕ) : ℝ) / 19200)
      ⟨by norm_num [dsTheta], by norm_num⟩
    have := abs_le.1 hd
    norm_num at this hb0 ⊢
    linarith only [this.1, this.2, hb0.1]
  have hY : dsIntBox dsClip b 1 = dsIntBox clipT b 1 :=
    intBox_congr (lo := -2) (hi := 1) (fun x hx => clip_eq_clipT hx.2) b 1 hlo hhi1
  have hY0 : 0 ≤ dsIntBox clipT b 1 :=
    intBox_nonneg (lo := -2) (hi := 1) (fun x _ => (clipT_bounds h x).1) b 1 hlo hhi1
  have hclipbd : ∀ x, |clipT x| ≤ 15/2 := fun x => by
    rw [abs_of_nonneg (clipT_bounds h x).1]; exact (clipT_bounds h x).2
  have hindbd : ∀ (c x : ℝ), |c * indLo x| ≤ |c| := fun c x => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (indLo_bdd x)
  have hlow : (19200 * (f 8352 : ℝ) / (10^12 * 8352) - (2/10^5 + 3/100)) * dsIntBox indLo b 1 ≤
      dsIntBox clipT b 1 := by
    rw [← intBox_const_mul _ indLo b 1]
    exact intBox_mono (measurable_const.mul indLo_measurable) (clipT_measurable h)
      (hindbd _) hclipbd (fun x hx => (hsand x hx).1) b hb 1 hlo hhi
  have hhigh : dsIntBox clipT b 1 ≤
      (19200 * (f 8352 : ℝ) / (10^12 * 8352) + (2/10^5 + 3/100)) * dsIntBox indLo b 1 := by
    rw [← intBox_const_mul _ indLo b 1]
    exact intBox_mono (clipT_measurable h) (measurable_const.mul indLo_measurable)
      hclipbd (hindbd _) (fun x hx => (hsand x hx).2) b hb 1 hlo hhi
  -- the weighted volume of the simplex
  have htL : tL 1 b = 1 := by simp only [tL, hsR]; norm_num
  have hbm : ∀ v ∈ b, 40 ≤ v ∧ ((b.foldr min 300 : ℕ) : ℝ) ≤ (v : ℝ) :=
    fun v hv => ⟨hb v hv, by exact_mod_cast hmb v hv⟩
  have hLw := low_lower hmR b hbm 1 (by rw [htL]; norm_num) (by rw [htL])
  have hUp := low_upper b hb 1 (by rw [htL]; norm_num) (by rw [htL])
  rw [htL, one_pow] at hLw hUp
  have hLw0 : 0 ≤ 1 / ((b.length.factorial : ℝ) * (b.prod : ℝ) *
      (1 + 1 / ((b.length : ℝ) * ((b.foldr min 300 : ℕ) : ℝ)))^b.length) := by
    have hP : (0 : ℝ) < b.prod := Nat.cast_pos.mpr (box_prod_pos hb)
    have hk : (0 : ℝ) < b.length := by exact_mod_cast hk1
    positivity
  have hT := low_arith τ f hb hk1 hs
  have hmain := sign_assemble (cc := dsBoxCoeff τ b) hY0 hLw0 hLw hUp hlow hhigh hfmδ
  rw [hY]
  exact hT.trans hmain

/-- High corner `Σ b = 168`, `k = 3`: the removed part of the cube is the integral over
`{Σ (1 - v) < 1}`. -/
lemma high_corner (h : ds_delay) (τ : DSTable) {f : ℕ → ℕ} (hf : dsGridOK f) {b : List ℕ}
    (hb : ∀ v ∈ b, 40 ≤ v) (hk3 : b.length = 3) (hs : b.sum = 168) :
    (dsSimplexTerm τ f b : ℝ) / 10^12 ≤
      dsBoxCoeff τ b * (-1 * (dsIntBox dsF b 1 - dsIntBox dsClip b 1)) := by
  have hm40 : 40 ≤ b.foldr min 300 := le_foldr_min b hb
  have hmb : ∀ v ∈ b, b.foldr min 300 ≤ v := foldr_min_le b
  have hmR : (0 : ℝ) < ((b.foldr min 300 : ℕ) : ℝ) := by
    have : (40 : ℝ) ≤ ((b.foldr min 300 : ℕ) : ℝ) := by exact_mod_cast hm40
    linarith only [this]
  have hupper : upperSum b = ((b.sum : ℝ) + (b.length : ℝ)) / 300 := upperSum_eq b
  have hkR : (b.length : ℝ) = 3 := by exact_mod_cast hk3
  have hsR : (b.sum : ℝ) = 168 := by exact_mod_cast hs
  have hlo : (-2 : ℝ) + upperSum b ≤ 1 := by rw [hupper, hsR, hkR]; norm_num
  have hlo' : (2/15 : ℝ) + upperSum b ≤ 1 := by rw [hupper, hsR, hkR]; norm_num
  have hlo'' : (129/300 : ℝ) + upperSum b ≤ 1 := by rw [hupper, hsR, hkR]; norm_num
  have hhi1 : (1 : ℝ) - (b.sum : ℝ) / 300 ≤ 1 := by rw [hsR]; norm_num
  have hhi : (1 : ℝ) - (b.sum : ℝ) / 300 ≤ 132 / 300 := by rw [hsR]; norm_num
  have hsand : ∀ x ∈ Icc (129/300 : ℝ) (132 / 300),
      (19200 * (f 8288 : ℝ) / (10^12 * 8288) - (2/10^5 + 3/100)) * indHi x ≤ hiT x ∧
      hiT x ≤ (19200 * (f 8288 : ℝ) / (10^12 * 8288) + (2/10^5 + 3/100)) * indHi x := by
    intro x hx
    by_cases hx3 : x < 13/30
    · have hind : indHi x = 1 := by simp [indHi, hx3]
      have hmem : x ∈ Ico (2/15 : ℝ) (13/30) := ⟨by linarith only [hx.1], hx3⟩
      have hhi' : hiT x = dsF x := by
        unfold hiT; rw [Set.piecewise_eq_of_mem _ _ _ hmem]
      have hdev := leaf_dev h hf (ic := 8288) (by norm_num) (by norm_num) (x := x)
        ⟨(by norm_num [residualLo] : residualLo ≤ 129/300).trans hx.1, by linarith only [hx3]⟩
        ⟨by norm_num [residualLo], by norm_num⟩
        (by
          rw [abs_le]
          constructor <;> norm_num <;> linarith only [hx.1, hx3])
      norm_num at hdev
      rw [hind, hhi', mul_one, mul_one]
      have := abs_le.1 hdev
      constructor <;> linarith only [this.1, this.2]
    · have hind : indHi x = 0 := by simp [indHi, hx3]
      have hhi' : hiT x = 0 := by
        unfold hiT; rw [Set.piecewise_eq_of_notMem _ _ _ (fun hm => hx3 hm.2)]
      rw [hind, hhi']; simp
  have hfmδ : 0 ≤ 19200 * (f 8288 : ℝ) / (10^12 * 8288) + (2/10^5 + 3/100) := by
    have hxc : ((8288 : ℕ) : ℝ) / 19200 ∈ Icc residualLo 1 := ⟨by norm_num [residualLo], by norm_num⟩
    have hd := leaf_dev h hf (ic := 8288) (by norm_num) (by norm_num) hxc hxc (by simp)
    have hb0 := density_bounds h (s := ((8288 : ℕ) : ℝ) / 19200)
      ⟨by norm_num [dsTheta], by norm_num⟩
    have := abs_le.1 hd
    norm_num at this hb0 ⊢
    linarith only [this.1, this.2, hb0.1]
  -- the removed part is the integral of `hiT`
  have hF : dsIntBox dsF b 1 = dsIntBox fullT b 1 :=
    intBox_congr (lo := 2/15) (hi := 1) (fun x hx => F_eq_fullT hx) b 1 hlo' hhi1
  have hC : dsIntBox dsClip b 1 = dsIntBox clipT b 1 :=
    intBox_congr (lo := -2) (hi := 1) (fun x hx => clip_eq_clipT hx.2) b 1 hlo hhi1
  have hD : dsIntBox dsF b 1 - dsIntBox dsClip b 1 = dsIntBox hiT b 1 := by
    rw [hF, hC, ← intBox_sub (fullT_measurable h) (clipT_measurable h)
      (fun x => by rw [abs_of_nonneg (fullT_bounds h x).1]; exact (fullT_bounds h x).2)
      (fun x => by rw [abs_of_nonneg (clipT_bounds h x).1]; exact (clipT_bounds h x).2) b hb 1]
    congr 1
    funext x
    exact fullT_sub_clipT x
  have hD0 : 0 ≤ dsIntBox hiT b 1 :=
    intBox_nonneg (lo := 129/300) (hi := 132/300) (fun x _ => (hiT_bounds h x).1) b 1 hlo'' hhi
  have hhibd : ∀ x, |hiT x| ≤ 15/2 := fun x => by
    rw [abs_of_nonneg (hiT_bounds h x).1]; exact (hiT_bounds h x).2
  have hindbd : ∀ (c x : ℝ), |c * indHi x| ≤ |c| := fun c x => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (indHi_bdd x)
  have hlow : (19200 * (f 8288 : ℝ) / (10^12 * 8288) - (2/10^5 + 3/100)) * dsIntBox indHi b 1 ≤
      dsIntBox hiT b 1 := by
    rw [← intBox_const_mul _ indHi b 1]
    exact intBox_mono (measurable_const.mul indHi_measurable) (hiT_measurable h)
      (hindbd _) hhibd (fun x hx => (hsand x hx).1) b hb 1 hlo'' hhi
  have hhigh : dsIntBox hiT b 1 ≤
      (19200 * (f 8288 : ℝ) / (10^12 * 8288) + (2/10^5 + 3/100)) * dsIntBox indHi b 1 := by
    rw [← intBox_const_mul _ indHi b 1]
    exact intBox_mono (hiT_measurable h) (measurable_const.mul indHi_measurable)
      hhibd (hindbd _) (fun x hx => (hsand x hx).2) b hb 1 hlo'' hhi
  -- the weighted volume of the removed simplex
  have htH : tH 1 b = 1 := by simp only [tH, hsR, hkR]; norm_num
  have hbm : ∀ v ∈ b, 40 ≤ v ∧ ((b.foldr min 300 : ℕ) : ℝ) ≤ (v : ℝ) :=
    fun v hv => ⟨hb v hv, by exact_mod_cast hmb v hv⟩
  have hLw := high_lower b hb 1 (by rw [htH]; norm_num) (by rw [htH])
  have hUp := high_upper hmR b hbm 1 (by rw [htH]; norm_num) (by rw [htH])
  rw [htH, one_pow] at hLw hUp
  have hLw0 : 0 ≤ 1 / ((b.length.factorial : ℝ) * (prodSucc b : ℝ)) := by
    have hP : (0 : ℝ) < prodSucc b := Nat.cast_pos.mpr (prodSucc_pos b)
    positivity
  have hT := high_arith τ f hb hs
  have hmain := sign_assemble (cc := -dsBoxCoeff τ b) hD0 hLw0 hLw hUp hlow hhigh hfmδ
  have hgoal : dsBoxCoeff τ b * (-1 * (dsIntBox dsF b 1 - dsIntBox dsClip b 1)) =
      (-dsBoxCoeff τ b) * dsIntBox hiT b 1 := by
    rw [hD]; ring
  rw [hgoal]
  exact hT.trans hmain

/-- The corner-simplex part of a clipped box: for `Σ b = 169` the clipped integral itself (low
simplex `Σ v ≤ 1`), otherwise the removed high simplex `Σ v > 2` of the cube. -/
def clipPart (b : List ℕ) : ℝ :=
  if b.sum = 169 then dsIntBox dsClip b 1 else dsIntBox dsF b 1 - dsIntBox dsClip b 1

/-- The clipped-simplex enclosure: the integer term of `dsSimplexTerm` is below the signed corner
integral, for every table and every simplex box. -/
lemma simplex_lower (h : ds_delay) (τ : DSTable) {f : ℕ → ℕ} (hf : dsGridOK f) {b : List ℕ}
    (hb : b ∈ dsMarkBoxes) (hs : dsSimplexBox b = true) :
    (dsSimplexTerm τ f b : ℝ)/10^12 ≤
      dsBoxCoeff τ b * ((if b.sum = 169 then 1 else -1) * clipPart b) := by
  obtain ⟨hk1, hk3, hlow, hsum⟩ := marked_box_bounds hb
  have hs' : 170 < b.sum + b.length := by
    simp only [dsSimplexBox, decide_eq_true_eq] at hs
    unfold dsU at hs
    exact hs
  have hcase : b.sum = 169 ∨ (b.length = 3 ∧ b.sum = 168) := by omega
  rcases hcase with h169 | ⟨hk, h168⟩
  · rw [if_pos h169, one_mul]
    unfold clipPart
    rw [if_pos h169]
    exact low_corner h τ hf hlow hk1 hk3 h169
  · have hne : ¬ b.sum = 169 := by omega
    rw [if_neg hne]
    unfold clipPart
    rw [if_neg hne]
    exact high_corner h τ hf hlow hk h168

end

end Goldbach.DoubleSieveMeanCert
