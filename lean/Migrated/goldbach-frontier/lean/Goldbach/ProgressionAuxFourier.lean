import Goldbach.Fourier
import Goldbach.MajorArcGRHAux

namespace Goldbach.Progression

open Finset
open scoped Classical

noncomputable def rowSum (f : ℕ → ℂ) (T : ℕ) (α : ℝ) : ℂ :=
  ∑ t ∈ range T, f t * e ((t : ℝ) * α)

lemma rowSum_sub (f g : ℕ → ℂ) (T : ℕ) (α : ℝ) :
    rowSum f T α - rowSum g T α = rowSum (fun t => f t - g t) T α := by
  unfold rowSum
  simp only [sub_mul, sum_sub_distrib]

lemma rowSum_add_int (f : ℕ → ℂ) (T : ℕ) (α : ℝ) (k : ℤ) :
    rowSum f T (α + k) = rowSum f T α := by
  unfold rowSum
  apply sum_congr rfl
  intro t _
  have h : (t : ℝ) * (α + k) = (t : ℝ) * α + (((t : ℤ) * k : ℤ) : ℝ) := by
    push_cast
    ring
  have he : e ((((t : ℤ) * k : ℤ) : ℝ)) = 1 :=
    (Fourier.e_eq_one_iff _).mpr ⟨_, rfl⟩
  rw [h, e_add, he, mul_one]

lemma parseval_range (f : ℕ → ℂ) {T M : ℕ} (hTM : T ≤ M) (hM : 0 < M) :
    ∑ k ∈ range M, ‖rowSum f T ((k : ℝ) / M)‖ ^ 2 =
      (M : ℝ) * ∑ t ∈ range T, ‖f t‖ ^ 2 := by
  have hsep (s t : ℕ) (hs : s ∈ range T) (ht : t ∈ range T)
      (hdvd : (M : ℤ) ∣ (s : ℤ) - (t : ℤ)) : s = t := by
    have hs' : s < T := mem_range.mp hs
    have ht' : t < T := mem_range.mp ht
    have hst : (s : ℤ) - (t : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd
      rw [abs_lt]
      omega
    omega
  have h := Fourier.parseval_gen M hM (range T) f (fun t : ℕ => (t : ℤ)) (by
    intro s hs t ht hdvd
    exact hsep s t hs ht hdvd)
  refine Eq.trans ?_ h
  refine sum_congr (rfl : range M = range M) fun k _ => ?_
  refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
  unfold rowSum
  refine sum_congr (rfl : range T = range T) fun t _ => ?_
  refine congrArg (fun x : ℝ => f t * e x) ?_
  push_cast <;> ring

/-- A Cauchy–Schwarz estimate for complex products in a finite family. -/
lemma norm_sum_mul_sq_le {ι : Type*} (I : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ I, f i * g i‖ ^ 2 ≤
      (∑ i ∈ I, ‖f i‖ ^ 2) * ∑ i ∈ I, ‖g i‖ ^ 2 := by
  have h : ‖∑ i ∈ I, f i * g i‖ ≤ ∑ i ∈ I, ‖f i‖ * ‖g i‖ := by
    simpa only [norm_mul] using norm_sum_le I (fun i => f i * g i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq I (fun i => ‖f i‖) (fun i => ‖g i‖))

noncomputable def convolution (f g : ℕ → ℂ) (T n : ℕ) : ℂ :=
  ∑ t ∈ (range T).filter (fun t => t ≤ n ∧ n - t < T), f t * g (n - t)

lemma rowSum_convolution (f g : ℕ → ℂ) (T : ℕ) (α : ℝ) :
    rowSum f T α * rowSum g T α = rowSum (convolution f g T) (2 * T) α := by
  classical
  let A := range T ×ˢ range T
  let degree := fun p : ℕ × ℕ => p.1 + p.2
  let term := fun p : ℕ × ℕ => f p.1 * g p.2 * e ((degree p : ℝ) * α)
  have hdegree : ∀ p ∈ A, degree p ∈ range (2 * T) := by
    intro ⟨t, u⟩ hp
    obtain ⟨ht, hu⟩ := mem_product.mp hp
    exact mem_range.mpr (by dsimp [degree]; have := mem_range.mp ht; have := mem_range.mp hu; omega)
  have hterm (n : ℕ) :
      ∑ p ∈ A.filter (fun p => degree p = n), term p = convolution f g T n * e (n * α) := by
    unfold convolution
    rw [sum_mul]
    refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · rintro ⟨t, u⟩ hp
      rcases mem_filter.mp hp with ⟨hp, h⟩
      obtain ⟨ht, hu⟩ := mem_product.mp hp
      change t + u = n at h
      exact mem_filter.mpr ⟨ht, by have := mem_range.mp hu; omega⟩
    · rintro ⟨t, u⟩ hp ⟨t', u'⟩ hp' h
      have h₁ := (mem_filter.mp hp).2
      have h₂ := (mem_filter.mp hp').2
      change t + u = n at h₁
      change t' + u' = n at h₂
      change t = t' at h
      exact Prod.ext h (by omega)
    · intro t ht
      obtain ⟨ht, ht', hu⟩ := mem_filter.mp ht
      exact ⟨(t, n - t), mem_filter.mpr ⟨mem_product.mpr ⟨ht, mem_range.mpr hu⟩,
        by dsimp [degree]; omega⟩, rfl⟩
    · rintro ⟨t, u⟩ hp
      have h := (mem_filter.mp hp).2
      change t + u = n at h
      simp only [term, degree, h, show n - t = u by omega]
  calc
    rowSum f T α * rowSum g T α = ∑ p ∈ A, term p := by
      unfold rowSum
      rw [sum_mul_sum, sum_product]
      refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
      simp only [term, degree, Nat.cast_add, add_mul, e_add]
      ring
    _ = ∑ n ∈ range (2 * T), ∑ p ∈ A.filter (fun p => degree p = n), term p :=
      (sum_fiberwise_of_maps_to hdegree term).symm
    _ = _ := sum_congr rfl fun n _ => hterm n

lemma sum_convolution_transform {ι : Type*} (I : Finset ι) (f g : ι → ℕ → ℂ) (T : ℕ)
    (α : ℝ) :
    rowSum (fun n => ∑ i ∈ I, convolution (f i) (g i) T n) (2 * T) α =
      ∑ i ∈ I, rowSum (f i) T α * rowSum (g i) T α := by
  simp only [rowSum_convolution]
  unfold rowSum
  simp_rw [sum_mul]
  exact sum_comm

/-- Parseval for a sum of bilinear products of row transforms. -/
theorem folded_energy {ι : Type*} (I : Finset ι) (f g f' g' : ι → ℕ → ℂ) (T : ℕ) (A : ℝ)
    (hf : ∀ α, ∑ i ∈ I, ‖rowSum (f i) T α - rowSum (f' i) T α‖ ^ 2 ≤ A)
    (hg : ∀ α, ∑ i ∈ I, ‖rowSum (g i) T α - rowSum (g' i) T α‖ ^ 2 ≤ A) :
    ∑ n ∈ range (2 * T),
      ‖∑ i ∈ I, convolution (f i) (g i) T n - ∑ i ∈ I, convolution (f' i) (g' i) T n‖ ^ 2
      ≤ 2 * A * (∑ i ∈ I, ∑ t ∈ range T, (‖g i t‖ ^ 2 + ‖f' i t‖ ^ 2)) := by
  let M := 2 * T + 1
  have hM : 0 < M := by dsimp [M]; omega
  let a : ℕ → ℂ := fun n => (∑ i ∈ I, convolution (f i) (g i) T n) -
    ∑ i ∈ I, convolution (f' i) (g' i) T n
  have hpoint (α : ℝ) :
      ‖rowSum a (2 * T) α‖ ^ 2 ≤
        2 * A * ∑ i ∈ I, (‖rowSum (g i) T α‖ ^ 2 + ‖rowSum (f' i) T α‖ ^ 2) := by
    let F := fun i => rowSum (f i) T α
    let G := fun i => rowSum (g i) T α
    let F' := fun i => rowSum (f' i) T α
    let G' := fun i => rowSum (g' i) T α
    have h : rowSum a (2 * T) α = (∑ i ∈ I, (F i - F' i) * G i) +
        ∑ i ∈ I, F' i * (G i - G' i) := by
      dsimp [a]
      rw [← rowSum_sub, sum_convolution_transform, sum_convolution_transform, ← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by dsimp [F, F', G, G']; ring
    rw [h]
    have h₁ := (norm_sum_mul_sq_le I (fun i => F i - F' i) G).trans
      (mul_le_mul_of_nonneg_right (hf α) (by positivity : 0 ≤ ∑ i ∈ I, ‖G i‖ ^ 2))
    have h₂ := (norm_sum_mul_sq_le I F' (fun i => G i - G' i)).trans
      (mul_le_mul_of_nonneg_left (hg α) (by positivity : 0 ≤ ∑ i ∈ I, ‖F' i‖ ^ 2))
    refine (Fourier.norm_add_sq_le_two _ _).trans ?_
    change _ ≤ 2 * A * ∑ i ∈ I, (‖G i‖ ^ 2 + ‖F' i‖ ^ 2)
    rw [sum_add_distrib]
    linarith [mul_add A (∑ i ∈ I, ‖G i‖ ^ 2) (∑ i ∈ I, ‖F' i‖ ^ 2)]
  have hrow_sum :
      ∑ k ∈ range M, ∑ i ∈ I,
        (‖rowSum (g i) T ((k : ℝ) / M)‖ ^ 2 + ‖rowSum (f' i) T ((k : ℝ) / M)‖ ^ 2) =
          (M : ℝ) * ∑ i ∈ I, ∑ t ∈ range T, (‖g i t‖ ^ 2 + ‖f' i t‖ ^ 2) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_add_distrib, parseval_range _ (by dsimp [M]; omega) hM,
      parseval_range _ (by dsimp [M]; omega) hM, sum_add_distrib, mul_add]
  have h := sum_le_sum (s := range M) (fun k _ => hpoint ((k : ℝ) / M))
  rw [parseval_range a (by dsimp [M]; omega) hM, ← mul_sum, hrow_sum] at h
  have hscale (z : ℝ) : (2 * A) * ((M : ℝ) * z) = (M : ℝ) * (2 * A * z) := by ring
  rw [hscale] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr hM)

/-- Abel summation in the Euclidean norm of a finite family of row prefixes. -/
theorem abel_rows {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℂ) (T : ℕ) (β B : ℝ)
    (hB : ∀ u ≤ T, ∑ i ∈ I, ‖∑ t ∈ range u, f i t‖ ^ 2 ≤ B) :
    ∑ i ∈ I, ‖rowSum (f i) T β‖ ^ 2 ≤ (1 + 2 * Real.pi * T * |β|) ^ 2 * B := by
  let g : ℕ → EuclideanSpace ℂ I := fun t => WithLp.toLp 2 (fun i : I => f i t)
  let P : ℕ → EuclideanSpace ℂ I := fun u => ∑ t ∈ range u, g t
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ ∑ i ∈ I, ‖∑ t ∈ range 0, f i t‖ ^ 2).trans
    (hB 0 (Nat.zero_le _))
  have hP (u : ℕ) (hu : u ≤ T) : ‖P u‖ ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.norm_sq_eq]
    have h (i : I) : (P u) i = ∑ t ∈ range u, f i t := by simp [P, g]
    simpa only [h, ← sum_attach I, attach_eq_univ] using hB u hu
  let c := fun t : ℕ => e ((t : ℝ) * β)
  have hdiff (t : ℕ) : ‖c (t + 1) - c t‖ ≤ 2 * Real.pi * |β| := by
    have he := norm_e_sub_e_le (((t + 1 : ℕ) : ℝ) * β) ((t : ℝ) * β)
    convert he using 3
    push_cast
    ring
  have hnorm :
      ‖∑ t ∈ range T, c t • g t‖ ≤ (1 + 2 * Real.pi * T * |β|) * Real.sqrt B := by
    rw [sum_range_by_parts c g T]
    change ‖c (T - 1) • P T - ∑ t ∈ range (T - 1), (c (t + 1) - c t) • P (t + 1)‖ ≤ _
    calc
      _ ≤ ‖c (T - 1) • P T‖ + ‖∑ t ∈ range (T - 1), (c (t + 1) - c t) • P (t + 1)‖ :=
        norm_sub_le _ _
      _ ≤ Real.sqrt B + ∑ _t ∈ range (T - 1), (2 * Real.pi * |β|) * Real.sqrt B := by
        refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_))
        · rw [norm_smul, show ‖c (T - 1)‖ = 1 from norm_e _, one_mul]
          exact hP T le_rfl
        · have ht' := mem_range.mp ht
          rw [norm_smul]
          exact mul_le_mul (hdiff t) (hP (t + 1) (by omega)) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have ht : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
        calc
          _ ≤ Real.sqrt B + T * ((2 * Real.pi * |β|) * Real.sqrt B) :=
            add_le_add_right (mul_le_mul_of_nonneg_right ht
              (by positivity : 0 ≤ (2 * Real.pi * |β|) * Real.sqrt B)) _
          _ = _ := by ring
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt hB0, EuclideanSpace.norm_sq_eq] at hs
  have hv (i : I) : (∑ t ∈ range T, c t • g t) i = rowSum (f i) T β := by
    simp [g, c, rowSum, mul_comm]
  simp only [hv] at hs
  simpa only [← sum_attach I, attach_eq_univ] using hs

end Goldbach.Progression
