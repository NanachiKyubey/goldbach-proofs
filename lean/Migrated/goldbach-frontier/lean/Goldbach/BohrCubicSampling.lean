import Goldbach.BogolyubovAuxPeriods

/-! Exponential-moment tails for the independent empirical sum and diagonal
translation fibres. The elementary moment and counting proofs are local
versions of the private helpers in the Bogolyubov sampling modules. -/

namespace Goldbach.BohrCubic
open Finset Bogolyubov
open scoped Classical BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] [Fintype G] in
private lemma small_mgf (A : Finset G) (hA : A.Nonempty) (v : G → ℝ)
    (hv : ∀ a ∈ A, |v a| ≤ 1) (hmean : (𝔼 a ∈ A, v a) = 0) {η : ℝ} (hη : |η| ≤ 1) :
    (𝔼 a ∈ A, Real.exp (η * v a)) ≤ Real.exp (η ^ 2) := by
  have hp (a) (ha : a ∈ A) : Real.exp (η * v a) ≤ 1 + η * v a + η ^ 2 := by
    have hs : |η * v a| ≤ |η| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hv a ha) (abs_nonneg _)).trans_eq (mul_one _)
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hs.trans hη))).2
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hs 2
    simp only [sq_abs] at hpow
    linarith
  refine (expect_le_expect hp).trans ?_
  simp only [expect_add_distrib, ← mul_expect, hmean, expect_const hA, mul_zero, add_zero]
  linarith [Real.add_one_le_exp (η ^ 2)]

omit [Fintype G] in
private lemma sample_mgf (A : Finset G) (hA : A.Nonempty) (m : ℕ)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : G) {η : ℝ} (hη : |η| ≤ 1) :
    (𝔼 w ∈ tuples A m, Real.exp (η * (sampleSum w f x - m * averageShift A f x))) ≤
      Real.exp (m * η ^ 2) := by
  let v (a : G) := f (x + a) - averageShift A f x
  have h₁ : 0 ≤ averageShift A f x := expect_nonneg (fun a _ => (hf _).1)
  have h₂ : averageShift A f x ≤ 1 := expect_le hA (fun a _ => (hf _).2)
  have hv (a) (_ha : a ∈ A) : |v a| ≤ 1 := abs_le.mpr (by dsimp [v]; constructor <;> linarith [(hf (x+a)).1, (hf (x+a)).2])
  have hmean : (𝔼 a ∈ A, v a) = 0 := by simp [v, averageShift, expect_sub_distrib, hA]
  have hh := small_mgf A hA v hv hmean hη
  have he (w : Fin m → G) :
      η * (sampleSum w f x - m * averageShift A f x) = ∑ i, η * v (w i) := by
    simp [v, sampleSum, ← mul_sum, sum_sub_distrib, nsmul_eq_mul]
  simp_rw [he, Real.exp_sum]
  rw [tuples, ← expect_pow A (fun a => Real.exp (η * v a)) m, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (expect_nonneg fun _ _ => (Real.exp_pos _).le) hh _

theorem half_good {ι : Type*} (V : Finset ι) (q : ι → ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ i, 0 ≤ q i) (h : (𝔼 i ∈ V, q i) ≤ M) :
    V.card ≤ 2 * (V.filter fun i => q i ≤ 2 * M).card := by
  classical
  let bad := V.filter (fun i => ¬ q i ≤ 2 * M)
  have hs : (bad.card : ℝ) * (2 * M) ≤ (V.card : ℝ) * M := calc
    _ = ∑ _i ∈ bad, (2 * M) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ bad, q i := sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
    _ ≤ ∑ i ∈ V, q i := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => hq i)
    _ = _ := (card_mul_expect V q).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg V.card)
  have hb : 2 * bad.card ≤ V.card := by
    exact_mod_cast (le_of_mul_le_mul_right (by linarith : (2 * (bad.card : ℝ)) * M ≤ V.card * M) hM)
  have hc := card_filter_add_card_filter_not (s := V) (p := fun i => q i ≤ 2 * M)
  dsimp only [bad] at hb
  omega

theorem tuple_fibre {m : ℕ} (U : Finset (Fin m → G)) (hU : U.Nonempty) :
    ∃ (T : Finset G) (w : Fin m → G) (t₀ : G), T.Nonempty ∧
      U.card * Fintype.card G ≤ Fintype.card G ^ m * T.card ∧
      (fun i => w i + t₀) ∈ U ∧ ∀ t ∈ T, (fun i => w i + (t₀ + t)) ∈ U := by
  classical
  let V := U ×ˢ (univ : Finset G)
  let shape (a : (Fin m → G) × G) (i : Fin m) := a.1 i - a.2
  let P : Finset (Fin m → G) := univ
  have hc : P.card = Fintype.card G ^ m := by simp [P]
  have hP : P.Nonempty := univ_nonempty
  obtain ⟨w, _, hw⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := V) (t := P) (f := shape) (b := (V.card : ℚ) / P.card)
    (fun _ _ => mem_univ _) hP (by
      rw [nsmul_eq_mul]
      have : (P.card : ℚ) ≠ 0 := by exact_mod_cast hP.card_ne_zero
      field_simp; rfl)
  let W := V.filter (fun v => shape v = w)
  have hW : V.card ≤ P.card * W.card := by
    have h := (div_le_iff₀ (by exact_mod_cast hP.card_pos : (0 : ℚ) < P.card)).mp hw
    exact_mod_cast (by simpa [W, mul_comm] using h : (V.card : ℚ) ≤ P.card * (W.card : ℚ))
  have hW' : W.Nonempty := by
    apply card_pos.mp
    have hh : V.Nonempty := hU.product univ_nonempty
    by_contra! h
    have hz : W.card = 0 := by omega
    rw [hz, mul_zero] at hW
    exact (not_le_of_gt hh.card_pos) hW
  let R := W.image Prod.snd
  have hR : R.card = W.card := by
    apply card_image_iff.mpr
    intro a ha b hb he
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    apply Prod.ext _ he
    funext i
    have e := congrFun (h₁.trans h₂.symm) i
    change a.1 i - a.2 = b.1 i - b.2 at e
    rwa [he, sub_left_inj] at e
  have hgood (r) (hr : r ∈ R) : (fun i => w i + r) ∈ U := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hr
    obtain ⟨hv', he⟩ := mem_filter.mp hv
    have e : (fun i => w i + v.2) = v.1 := by
      funext i
      rw [← he]
      simp [shape]
    exact e ▸ (mem_product.mp hv').1
  obtain ⟨t₀, ht₀⟩ := hW'.image Prod.snd
  let T := R.image (fun r => r - t₀)
  have hT : T.card = R.card := card_image_iff.mpr sub_left_injective.injOn
  refine ⟨T, w, t₀, ⟨0, mem_image.mpr ⟨t₀, ht₀, sub_self _⟩⟩, ?_, hgood _ ht₀, ?_⟩
  · rw [hT, hR, ← hc]
    simpa [V] using hW
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    simpa using hgood r hr


abbrev sampleCount (b : ℕ) := 256 * b ^ 2

noncomputable def bit (p : Prop) : ℝ := if p then 1 else 0

noncomputable abbrev tailWeight (l : ℕ) : ℝ := (1 / 4096) * (1 / 4) ^ l

private theorem numerical_tail (l : ℕ) :
    Real.exp (64 - 128 * ((l : ℝ) + 1)) ≤ tailWeight l := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow (n : ℕ) : Real.exp (-(n : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    have h := pow_le_pow_left₀ (by norm_num) he n
    simpa only [← Real.exp_nat_mul, mul_one] using h
  have h12 : Real.exp (-12) ≤ 1 / 4096 := by have h := hpow 12; norm_num at h ⊢; exact h
  have h2 : Real.exp (-2) ≤ 1 / 4 := by have h := hpow 2; norm_num at h ⊢; exact h
  calc
    _ ≤ Real.exp (-(12 : ℝ) + (l : ℝ) * (-2)) := by
      apply Real.exp_le_exp.mpr
      linarith [Nat.cast_nonneg (α := ℝ) l]
    _ = Real.exp (-12) * Real.exp (-2) ^ l := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul h12
      (pow_le_pow_left₀ (Real.exp_pos _).le h2 l)
      (pow_nonneg (Real.exp_pos _).le _) (by norm_num)

omit [Fintype G] in
private theorem tail_bound (A : Finset G) (hA : A.Nonempty) {m l : ℕ}
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : G) (s : ℝ) (hs : |s| ≤ 1)
    (hsq : (m : ℝ) * s ^ 2 = 64) (P : (Fin m → G) → Prop)
    (hgap : ∀ w, P w → 128 * ((l : ℝ) + 1) ≤ s * (sampleSum w f x - m * averageShift A f x)) :
    (𝔼 w ∈ tuples A m, bit (P w)) ≤ tailWeight l := by
  let a := 128 * ((l : ℝ) + 1)
  have hpt (w) : bit (P w) ≤ Real.exp (-a) * Real.exp (s * (sampleSum w f x - m * averageShift A f x)) := by
    by_cases hw : P w
    · rw [bit, if_pos hw, ← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      linarith only [hgap w hw]
    · rw [bit, if_neg hw]
      positivity
  have h := expect_le_expect (s := tuples A m) (fun w _ => hpt w)
  rw [← mul_expect] at h
  have hm := sample_mgf A hA m f hf x hs
  rw [hsq] at hm
  exact (h.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)).trans (by
    rw [← Real.exp_add, add_comm]
    exact numerical_tail l)

private theorem scale (b : ℕ) (hb : 0 < b) :
    |1 / (2 * (b : ℝ))| ≤ 1 ∧ (sampleCount b : ℝ) * (1 / (2 * (b : ℝ))) ^ 2 = 64 ∧
    (1 / (2 * (b : ℝ))) * ((sampleCount b : ℝ) / b) = 128 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  all_goals push_cast [sampleCount]; field_simp; ring

omit [Fintype G] in
/-- Lower tail on the inner level. -/
theorem lower_tail (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : G) (b : ℕ) (hb : 0 < b) (v : ℝ)
    (hx : v + 1 / b ≤ averageShift A f x) :
    (𝔼 w ∈ tuples A (sampleCount b), bit (sampleSum w f x < (sampleCount b : ℝ) * v)) ≤ tailWeight 0 := by
  obtain ⟨hs, hsq, hm⟩ := scale b hb
  let s := 1 / (2 * (b : ℝ))
  let m := sampleCount b
  refine tail_bound A hA f hf x (-s) (by simpa [s] using hs) (by simpa [s] using hsq) _ ?_
  intro w hw
  have h := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) m)
  have hgap : (m : ℝ) / b ≤ m * averageShift A f x - sampleSum w f x := by
    change sampleSum w f x < (m : ℝ) * v at hw
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h, hw]
  have h' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ s by dsimp [s]; positivity)
  change s * ((m : ℝ) / b) = 128 at hm
  rw [hm] at h'
  simp only [Nat.cast_zero, zero_add, mul_one]
  change 128 ≤ -s * (sampleSum w f x - (m : ℝ) * averageShift A f x)
  linarith only [h']

omit [Fintype G] in
/-- Upper tail on the `l`th outer band. -/
theorem upper_tail (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : G) (b : ℕ) (hb : 0 < b) (l : ℕ) (v : ℝ)
    (hx : averageShift A f x ≤ v - ((l : ℝ) + 1) / b) :
    (𝔼 w ∈ tuples A (sampleCount b), bit ((sampleCount b : ℝ) * v ≤ sampleSum w f x)) ≤ tailWeight l := by
  obtain ⟨hs, hsq, hm⟩ := scale b hb
  let s := 1 / (2 * (b : ℝ))
  let m := sampleCount b
  refine tail_bound A hA f hf x s hs hsq _ ?_
  intro w hw
  have h := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) m)
  have hgap : ((m : ℝ) / b) * ((l : ℝ) + 1) ≤ sampleSum w f x - m * averageShift A f x := by
    change (m : ℝ) * v ≤ sampleSum w f x at hw
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h, hw]
  have h' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ s by dsimp [s]; positivity)
  change s * ((m : ℝ) / b) = 128 at hm
  rw [← mul_assoc, hm] at h'
  exact h'

end Goldbach.BohrCubic
