import Goldbach.BogolyubovAuxSampling

/-! Extracting a large set of simultaneous almost-periods from good sample tuples. -/

namespace Goldbach.Bogolyubov
open Finset
open scoped Classical BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Pigeonholing diagonal translates of tuples. The members of `T` have the form
`t - t₀`, where all the tuples `w + t` lie in the same good family. -/
private lemma tuple_fibre {m : ℕ} (U : Finset (Fin m → G)) (hU : U.Nonempty) :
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

/-- The bounded-test Croot–Sisask lemma in the form used by the smoothing argument.
Here `2^t` bounds the reciprocal density and `k` is the number of subsequent averages.
The error is uniform in `x`. -/
theorem croot_sisask (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (t k : ℕ) (ht : Fintype.card G ≤ 2 ^ t * A.card) :
    ∃ T : Finset G, T.Nonempty ∧
      Fintype.card G ≤ 2 ^ (1 + t * ((128 * (k + 1)) ^ 2 * (t + 2))) * T.card ∧
      ∀ a ∈ T, ∀ x, |averageShift A (averageShift A f) (x+a) -
        averageShift A (averageShift A f) x| ≤ 1 / (32 * (k + 1 : ℝ)) := by
  classical
  let n := 128 * (k + 1)
  let m := n ^ 2 * (t + 2)
  let η : ℝ := 1 / n
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1 := by dsimp [η]; rw [div_le_iff₀ (by positivity)]; linarith
  have hpower : (m : ℝ) * η ^ 2 = t + 2 := by
    dsimp [m, η]
    push_cast
    field_simp
  have hden : 4 * (Fintype.card G : ℝ) ≤ A.card * Real.exp (m * η ^ 2) := by
    rw [hpower, show (t : ℝ) + 2 = ↑(t + 2 : ℕ) * (1 : ℝ) by push_cast; ring, Real.exp_nat_mul]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hp := pow_le_pow_left₀ (by norm_num) h2 (t + 2)
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
    have ht' : (Fintype.card G : ℝ) ≤ 2 ^ t * A.card := by exact_mod_cast ht
    nlinarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) A.card)]
  obtain ⟨U, _, hUc, hUgood⟩ := croot_sisask_samples A hA m f hf hη hη' hden
  have hU : U.Nonempty := card_pos.mp (by have := pow_pos hA.card_pos m; omega)
  obtain ⟨T, w, t₀, hT, hTc, h₀, hw⟩ := tuple_fibre U hU
  refine ⟨T, hT, ?_, ?_⟩
  · change Fintype.card G ≤ 2 ^ (1 + t * m) * T.card
    have h₁ := Nat.mul_le_mul_right (Fintype.card G) hUc
    have h₂ := Nat.mul_le_mul_left 2 hTc
    have h₃ := Nat.pow_le_pow_left ht m
    rw [mul_pow, ← pow_mul] at h₃
    apply Nat.le_of_mul_le_mul_left (c := A.card ^ m) _ (pow_pos hA.card_pos _)
    rw [pow_add, pow_one]
    nlinarith [Nat.mul_le_mul_right T.card h₃]
  intro a ha x
  let g := averageShift A (averageShift A f)
  have h₁ := hUgood _ h₀ (x + a)
  have h₂ := hUgood _ (hw a ha) x
  have he : averageShift A (sampleSum (fun i => w i + t₀) f) (x+a) =
      averageShift A (sampleSum (fun i => w i + (t₀+a)) f) x := by
    simp only [averageShift, sampleSum]
    apply expect_congr rfl
    intro b _
    apply sum_congr rfl
    intro i _
    congr 1
    abel
  rw [he] at h₁
  have h₃ : |(m : ℝ) * g (x+a) - m * g x| ≤ (2 * m * η) + 2 * m * η := by
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h₃
  change |g (x+a) - g x| ≤ _
  have h₄ : |g (x+a) - g x| ≤ 4 * η := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < m)).mp
    linarith
  refine h₄.trans_eq ?_
  dsimp [η, n]
  push_cast
  field_simp
  ring

end Goldbach.Bogolyubov
