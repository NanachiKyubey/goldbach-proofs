import Mathlib

private theorem orthInt (T N : ℕ) (v : ℝ) :
    (∫ t in (0 : ℝ)..1, ((v : ℂ) * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (((((T : ℝ)-(N : ℝ))*t) : ℝ) : ℂ))).re) =
    if T = N then v else 0 := by
  by_cases h : T = N
  · subst T
    simp
  · simp only [h, ↓reduceIte]
    let b : ℝ := 2 * Real.pi * ((T : ℝ) - (N : ℝ))
    have hb : b ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (sub_ne_zero.mpr (by exact_mod_cast h))
    have hsin : Real.sin b = 0 := by
      have hfreq : b = ((2 * ((T : ℤ) - (N : ℤ)) : ℤ) : ℝ) * Real.pi := by
        dsimp [b]
        push_cast
        ring
      rw [hfreq, Real.sin_int_mul_pi]
    calc
      _ = ∫ t in (0 : ℝ)..1, v * Real.cos (b*t) := by
        apply intervalIntegral.integral_congr
        intro t _
        have hz : 2 * (Real.pi : ℂ) * Complex.I * (((((T : ℝ)-(N : ℝ))*t) : ℝ) : ℂ) =
            ((b*t : ℝ) : ℂ) * Complex.I := by
          dsimp [b]
          push_cast
          ring
        dsimp only
        rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      _ = 0 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.cos hb]
        simp [integral_cos, hsin]

private theorem orthPairs (N s : ℕ) (a v : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
      if n+k+s=N then a n*v n*(a k*v k) else 0) =
    if s<N then (∑ n ∈ Finset.Ico 1 (N-s), a n*a (N-s-n)*v n*v (N-s-n)) else 0 := by
  have slice (n : ℕ) :
      (∑ k ∈ Finset.Icc 1 N, if n+k+s=N then a n*v n*(a k*v k) else 0) =
      if n<N-s then a n*a (N-s-n)*v n*v (N-s-n) else 0 := by
    by_cases hn : n < N-s
    · rw [ite_eq_left hn]
      have hk : N-s-n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem (N-s-n) hk]
      · rw [ite_eq_left (show n+(N-s-n)+s=N by omega)]
        ring
      · intro k _ hne
        exact ite_eq_right (by omega)
    · rw [ite_eq_right hn]
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨hklo, _⟩ := Finset.mem_Icc.mp hk
      exact ite_eq_right (by omega)
  have indices : (Finset.Icc 1 N).filter (fun n => n < N-s) = Finset.Ico 1 (N-s) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  simp_rw [slice]
  rw [← Finset.sum_filter, indices]
  split_ifs with h
  · rfl
  · have hzero : N-s=0 := by omega
    simp [hzero]

private noncomputable def orthPhase (x : ℝ) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*Complex.I*(x:ℂ))

private theorem orthPhaseAdd (x y : ℝ) :
    orthPhase (x+y) = orthPhase x * orthPhase y := by
  unfold orthPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem orthPhaseProd {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, orthPhase (f i) = orthPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orthPhase]
  | insert i s hi ih => simp [hi, orthPhaseAdd, ih]

private theorem orthPower (L j : ℕ) (q : Fin L → ℕ) (b : Fin L → ℝ) (t : ℝ) :
    (∑ k, (b k : ℂ) * orthPhase ((q k:ℝ)*t))^j =
      ∑ m : Fin j → Fin L, ((∏ i, b (m i) : ℝ):ℂ) *
        orthPhase (((∑ i, q (m i) : ℕ):ℝ)*t) := by
  classical
  rw [Finset.sum_pow']
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.prod_mul_distrib, orthPhaseProd]
  push_cast
  rw [Finset.sum_mul]

private theorem orthSumIntegral {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0:ℝ)..1, f i t :=
  intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable ..)

theorem Conjectures.Cuts.Taskd839aaae20bfc2f1e7917bc3 : (∀ (x1 x2 x3 : ℕ) (x4 x5 : ℕ → ℝ) (x6 : Fin x2 → ℝ),   have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x7);   have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ Finset.Icc (1 : ℕ) x1, ↑(x4 x9 * x5 x9) * x7 (↑x9 * x8);   have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 : Fin x2, ↑(x6 x10) * x7 (↑((2 : ℕ) ^ (↑x10 + (1 : ℕ))) * x9);   have x10 : ℝ → ℂ := fun (x10 : ℝ) => x8 x10 ^ (2 : ℕ) * x7 (-(↑x1 * x10));   have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x4 x12 * x4 (x11 - x12) * x5 x12 * x5 (x11 - x12);   ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x10 x12 * x9 x12 ^ x3).re =     ∑ x12 : Fin x3 → Fin x2,       (∏ x13 : Fin x3, x6 (x12 x13)) *         have x13 : ℕ := ∑ x13 : Fin x3, (2 : ℕ) ^ (↑(x12 x13) + (1 : ℕ));         if x13 < x1 then x11 (x1 - x13) else (0 : ℝ)) := by
  classical
  intro N L j a v b
  let I := Finset.Icc 1 N
  let q (i : Fin L) := 2^(i.val+1)
  let A (n : ℕ) := a n * v n
  let mass (m : Fin j → Fin L) := ∏ i, b (m i)
  let shift (m : Fin j → Fin L) := ∑ i, q (m i)
  let S (t : ℝ) := ∑ n ∈ I, (A n:ℂ) * orthPhase ((n:ℝ)*t)
  let G (t : ℝ) := ∑ i, (b i:ℂ) * orthPhase ((q i:ℝ)*t)
  let tone (m : Fin j → Fin L) (n k : ℕ) (t : ℝ) :=
    ((((mass m * (A n * A k) : ℝ):ℂ)) *
      orthPhase ((((n+k+shift m : ℕ):ℝ)-(N:ℝ))*t)).re
  have continuousTone (m) (n k : ℕ) : Continuous (tone m n k) := by
    dsimp [tone, orthPhase]
    fun_prop
  have hG (t : ℝ) : G t^j =
      ∑ m : Fin j → Fin L, (mass m:ℂ) * orthPhase ((shift m:ℝ)*t) :=
    orthPower L j q b t
  have expand (t : ℝ) : (S t^2 * orthPhase (-((N:ℝ)*t)) * G t^j).re =
      ∑ m : Fin j → Fin L, ∑ n ∈ I, ∑ k ∈ I, tone m n k t := by
    rw [hG, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro m hm
    dsimp only [S]
    rw [pow_two, Finset.sum_mul_sum]
    simp only [Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro k hk
    have phase : orthPhase (((((n+k+shift m : ℕ):ℝ)-(N:ℝ))*t)) =
        orthPhase ((n:ℝ)*t) * orthPhase ((k:ℝ)*t) *
          orthPhase (-((N:ℝ)*t)) * orthPhase ((shift m:ℝ)*t) := by
      rw [← orthPhaseAdd, ← orthPhaseAdd, ← orthPhaseAdd]
      congr 1
      push_cast
      ring
    dsimp only [tone]
    rw [phase]
    push_cast
    ring_nf
  change (∫ t in (0:ℝ)..1, (S t^2 * orthPhase (-((N:ℝ)*t)) * G t^j).re) = _
  simp_rw [expand]
  rw [orthSumIntegral Finset.univ
    (fun m t => ∑ n ∈ I, ∑ k ∈ I, tone m n k t) (fun m => by fun_prop)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [orthSumIntegral I (fun n t => ∑ k ∈ I, tone m n k t) (fun n => by fun_prop)]
  have inner (n : ℕ) :
      (∫ t in (0:ℝ)..1, ∑ k ∈ I, tone m n k t) =
      ∑ k ∈ I, if n+k+shift m=N then mass m * (A n*A k) else 0 := by
    rw [orthSumIntegral I (tone m n) (continuousTone m n)]
    apply Finset.sum_congr rfl
    intro k hk
    exact orthInt (n+k+shift m) N (mass m * (A n*A k))
  simp_rw [inner]
  calc
    _ = mass m * (∑ n ∈ I, ∑ k ∈ I, if n+k+shift m=N then A n*A k else 0) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs <;> simp
    _ = _ := by rw [orthPairs N (shift m) a v]
