import Goldbach.BogolyubovAuxChang

/-! Finite exponential-moment form of Croot–Sisask sampling for a bounded test function. -/

namespace Goldbach.Bogolyubov
open Finset
open scoped BigOperators Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

def tuples (A : Finset G) (m : ℕ) : Finset (Fin m → G) := Fintype.piFinset fun _ => A

noncomputable def averageShift (A : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  𝔼 a ∈ A, f (x + a)

/-- The unnormalized empirical sum. This scales exactly under diagonal tuple translations. -/
noncomputable def sampleSum {m : ℕ} (w : Fin m → G) (f : G → ℝ) (x : G) : ℝ :=
  ∑ i, f (x + w i)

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

private lemma half_good {ι : Type*} (V : Finset ι) (q : ι → ℝ) {M : ℝ} (hM : 0 < M)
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

/-- At least half of all tuples approximate the twice-averaged translate, simultaneously
at every point. The loss from restricting the second average to `A` is logarithmic. -/
theorem croot_sisask_samples (A : Finset G) (hA : A.Nonempty) (m : ℕ)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hm : 4 * (Fintype.card G : ℝ) ≤ A.card * Real.exp (m * η ^ 2)) :
    ∃ U ⊆ tuples A m, A.card ^ m ≤ 2 * U.card ∧ ∀ w ∈ U, ∀ z,
      |averageShift A (sampleSum w f) z - m * averageShift A (averageShift A f) z| ≤
        2 * m * η := by
  classical
  let V := tuples A m
  let err (w : Fin m → G) (x : G) := sampleSum w f x - m * averageShift A f x
  let e (v : ℝ) (w : Fin m → G) (x : G) := Real.exp (v * err w x)
  let q (w : Fin m → G) := 𝔼 x, (e η w x + e (-η) w x)
  let M := Real.exp (m * η ^ 2)
  have hM : 0 < M := Real.exp_pos _
  have hcard : V.card = A.card ^ m := Fintype.card_piFinset_const _ _
  have hq (w) : 0 ≤ q w := expect_nonneg fun x _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hmean : (𝔼 w ∈ V, q w) ≤ 2 * M := by
    dsimp only [q]
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro x _
    rw [expect_add_distrib]
    have hp := sample_mgf A hA m f hf x (η := η) (by simpa [abs_of_pos hη])
    have hn := sample_mgf A hA m f hf x (η := -η) (by simpa [abs_of_pos hη])
    simp only [neg_sq] at hn
    change (𝔼 w ∈ V, e η w x) ≤ M at hp
    change (𝔼 w ∈ V, e (-η) w x) ≤ M at hn
    linarith
  let U := V.filter fun w => q w ≤ 2 * (2 * M)
  refine ⟨U, filter_subset .., hcard ▸ half_good V q (by positivity) hq hmean, ?_⟩
  intro w hw z
  have hwq := (mem_filter.mp hw).2
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hg := Fintype.card_mul_expect (fun x => e η w x + e (-η) w x)
  have H (v : ℝ) (hv : v = η ∨ v = -η) :
      v * (𝔼 a ∈ A, err w (z + a)) ≤ (m : ℝ) * η ^ 2 * 2 := by
    have hs : ∑ a ∈ A, e v w (z + a) ≤ ∑ x, (e η w x + e (-η) w x) := calc
      _ ≤ ∑ a, e v w (z + a) := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => (Real.exp_pos _).le)
      _ = ∑ x, e v w x := Fintype.sum_equiv (Equiv.addLeft z) _ _ (fun _ => rfl)
      _ ≤ _ := sum_le_sum fun x _ => by
        rcases hv with h | h
        · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    change (Fintype.card G : ℝ) * q w = _ at hg
    have hh : (𝔼 a ∈ A, e v w (z+a)) ≤ M * M := by
      rw [expect_eq_sum_div_card, div_le_iff₀ hAc]
      have hq' : q w ≤ 2 * (2 * M) := hwq
      have h₁ := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) (Fintype.card G))
      have h₂ := mul_le_mul_of_nonneg_right hm hM.le
      change 4 * (Fintype.card G : ℝ) * M ≤ (A.card * M) * M at h₂
      nlinarith
    rw [mul_expect]
    apply Real.exp_le_exp.mp
    rw [mul_two, Real.exp_add]
    exact (exp_expect_le A hA _).trans hh
  have hp := H η (Or.inl rfl)
  have hn := H (-η) (Or.inr rfl)
  have he : (𝔼 a ∈ A, err w (z+a)) =
      averageShift A (sampleSum w f) z - m * averageShift A (averageShift A f) z := by
    simp only [err, averageShift, expect_sub_distrib, ← mul_expect]
  rw [← he, abs_le]
  constructor
  · apply (mul_le_mul_iff_right₀ hη).mp
    nlinarith only [hn]
  · apply (mul_le_mul_iff_right₀ hη).mp
    nlinarith only [hp]

end Goldbach.Bogolyubov
