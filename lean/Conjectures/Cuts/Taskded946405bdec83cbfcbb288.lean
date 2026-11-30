import Mathlib

private theorem shiftedMomentPoint (d : ℕ) (hd : d ≤ 12) (h z : ℂ) :
    (h * (z ^ (12-d) * ((z - 1/5) / (4/5)) ^ d)).re =
      ∑ r ∈ Finset.range (d+1),
        ((Nat.choose d r : ℝ)*(-1/5:ℝ)^r/(4/5:ℝ)^d) * (h*z^(12-r)).re := by
  let c (r : ℕ) : ℝ := (Nat.choose d r : ℝ) * (-1/5:ℝ)^r / (4/5:ℝ)^d
  have hm : h * (z^(12-d) * ((z - 1/5) / (4/5))^d) =
      ∑ r ∈ Finset.range (d+1), (c r : ℂ) * (h*z^(12-r)) := by
    rw [div_pow, show z - 1/5 = (-1/5:ℂ) + z by ring, add_pow, Finset.sum_div,
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrle := Finset.mem_range.mp hr
    rw [show 12-r = (12-d)+(d-r) by omega, pow_add]
    dsimp [c]
    push_cast
    ring
  rw [hm, Complex.re_sum]
  exact Finset.sum_congr rfl fun r _ => Complex.re_ofReal_mul (c r) (h*z^(12-r))

private theorem modelBinomialFullIntegral : (∀ x1 ≤ (12 : ℕ), ∀ (x3 x4 : ℝ → ℂ), Continuous x3 → Continuous x4 → ∫ (x7 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x7 * (x4 x7 ^ ((12 : ℕ) - x1) * ((x4 x7 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x1)).re = ∑ x7 ∈ Finset.range (x1 + (1 : ℕ)), ↑(x1.choose x7) * (-1 / 5 : ℝ) ^ x7 / (4 / 5 : ℝ) ^ x1 * ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x8 * x4 x8 ^ ((12 : ℕ) - x7)).re) := by
  intro d hd H G hH hG
  let c (r : ℕ) : ℝ := (Nat.choose d r : ℝ) * (-1/5 : ℝ)^r / (4/5 : ℝ)^d
  let moment (r : ℕ) (t : ℝ) : ℝ := (H t * G t ^ (12-r)).re
  have hI (r : ℕ) : IntervalIntegrable (fun t => c r * moment r t)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Complex.continuous_re.comp (hH.mul (hG.pow (12-r))))).intervalIntegrable 0 1
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ r ∈ Finset.range (d+1), c r * moment r t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact shiftedMomentPoint d hd (H t) (G t)
    _ = ∑ r ∈ Finset.range (d+1), ∫ t in (0 : ℝ)..1, c r * moment r t :=
      intervalIntegral.integral_finsetSum (fun r _ => hI r)
    _ = _ := by simp only [c, moment, intervalIntegral.integral_const_mul]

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

private theorem modelUnmixedFullIntegral : (∀ (x1 x2 x3 : ℕ) (x4 x5 : ℕ → ℝ) (x6 : Fin x2 → ℝ),   have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x7);   have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ Finset.Icc (1 : ℕ) x1, ↑(x4 x9 * x5 x9) * x7 (↑x9 * x8);   have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 : Fin x2, ↑(x6 x10) * x7 (↑((2 : ℕ) ^ (↑x10 + (1 : ℕ))) * x9);   have x10 : ℝ → ℂ := fun (x10 : ℝ) => x8 x10 ^ (2 : ℕ) * x7 (-(↑x1 * x10));   have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x4 x12 * x4 (x11 - x12) * x5 x12 * x5 (x11 - x12);   ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x10 x12 * x9 x12 ^ x3).re =     ∑ x12 : Fin x3 → Fin x2,       (∏ x13 : Fin x3, x6 (x12 x13)) *         have x13 : ℕ := ∑ x13 : Fin x3, (2 : ℕ) ^ (↑(x12 x13) + (1 : ℕ));         if x13 < x1 then x11 (x1 - x13) else (0 : ℝ)) := by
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

private theorem modelSignedBudget (N : ℝ) (hN : 0 ≤ N) (d : ℕ) (hd₁ : 7 ≤ d) (hd₂ : d ≤ 10)
    (R : ℕ → ℝ)
    (hR : ∀ r ∈ Finset.range (d+1), 3*N/8 - N/180 ≤ R r ∧ R r ≤ 3*N/8) :
    5*N/24 ≤ ∑ r ∈ Finset.range (d+1),
      ((d.choose r : ℝ)*(-1/5:ℝ)^r/(4/5:ℝ)^d)*R r := by
  let c := fun r : ℕ => (d.choose r : ℝ)*(-1/5:ℝ)^r/(4/5:ℝ)^d
  let U := Finset.range (d+1)
  have coef : (∑ r ∈ U, c r) = 1 ∧ (∑ r ∈ U, max (c r) 0) ≤ 30 := by
    dsimp only [U, c]
    interval_cases d <;> norm_num [Finset.sum_range_succ, Nat.choose]
  have bound : (∑ r ∈ U, c r * (3*N/8-R r)) ≤ 30*(N/180) := by
    calc
      _ ≤ ∑ r ∈ U, max (c r) 0 * (N/180) := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hl,hu⟩ := hR r hr
        exact mul_le_mul (le_max_left _ _) (by linarith) (by linarith) (le_max_right _ _)
      _ = (∑ r ∈ U, max (c r) 0)*(N/180) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right coef.2 (by positivity)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, coef.1, one_mul] at bound
  change 5*N/24 ≤ ∑ r ∈ U, c r * R r
  linarith

private theorem modelAverageInterval {Ω : Type*} [Fintype Ω] (N : ℝ) (hN : 0 < N)
    (p : Ω → ℝ) (s : Ω → ℕ) (C : ℕ → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1)
    (hC : ∀ k, 0 ≤ 3*N/8-C k ∧ 3*N/8-C k ≤ (k:ℝ)^2*(5/(2*N)))
    (hs : ∑ x, p x * (s x:ℝ)^2 ≤ N^2/450) :
    3*N/8-N/180 ≤ ∑ x, p x * C (s x) ∧ ∑ x, p x * C (s x) ≤ 3*N/8 := by
  have hgap : (∑ x, p x * (3*N/8-C (s x))) = 3*N/8 - ∑ x, p x * C (s x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul]
  have lower : 0 ≤ ∑ x, p x * (3*N/8-C (s x)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hC (s x)).1
  have upper : (∑ x, p x * (3*N/8-C (s x))) ≤ N/180 := by
    calc
      _ ≤ ∑ x, p x * ((s x:ℝ)^2*(5/(2*N))) := by
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hC (s x)).2 (hp x)
      _ = (∑ x, p x*(s x:ℝ)^2)*(5/(2*N)) := by simp only [← mul_assoc, Finset.sum_mul]
      _ ≤ (N^2/450)*(5/(2*N)) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by field_simp; ring
  constructor <;> linarith

private theorem modelCircleEstimate (N L d : ℕ) (hN : 0 < (N:ℝ)) (hd₁ : 7 ≤ d) (hd₂ : d ≤ 10)
    (v : ℕ → ℝ) (b : Fin L → ℝ) (C : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hmass : ∑ i, b i = 1)
    (hconv : ∀ s : ℕ, C s = if s < N then ∑ n ∈ Finset.Ico 1 (N-s), v n * v (N-s-n) else 0)
    (hC : ∀ k, 0 ≤ 3*(N:ℝ)/8-C k ∧ 3*(N:ℝ)/8-C k ≤ (k:ℝ)^2*(5/(2*(N:ℝ))))
    (hsecond : ∀ j : ℕ, j ≤ 12 →
      (∑ f : Fin j → Fin L, (∏ i, b (f i)) * (∑ i, (2:ℝ)^((f i).val+1))^2) ≤ (N:ℝ)^2/450) :
    let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
    let S := fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, ((1 * v n : ℝ):ℂ) * e ((n:ℝ)*t)
    let G := fun t : ℝ => ∑ i : Fin L, (b i:ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
    5*(N:ℝ)/24 ≤ ∫ t in (0:ℝ)..1, (S t^2 * e (-((N:ℝ)*t)) *
      (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re := by
  classical
  intro e S G
  let H := fun t : ℝ => S t^2 * e (-((N:ℝ)*t))
  have he : Continuous e := by dsimp [e]; fun_prop
  have hS : Continuous S := by dsimp [S]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hH : Continuous H := by dsimp [H]; fun_prop
  change _ ≤ ∫ t in (0:ℝ)..1, (H t * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re
  rw [modelBinomialFullIntegral d (by omega) H G hH hG]
  apply modelSignedBudget (N:ℝ) hN.le d hd₁ hd₂
  intro r _
  let j := 12-r
  let s : (Fin j → Fin L) → ℕ := fun f => ∑ i, 2^((f i).val+1)
  let p := fun f : Fin j → Fin L => ∏ i, b (f i)
  have hM : (∫ t in (0:ℝ)..1, (H t*G t^j).re) = ∑ f, p f * C (s f) := by
    have hk := modelUnmixedFullIntegral N L j (fun _ => 1) v b
    change (∫ t in (0:ℝ)..1, (H t*G t^j).re) = ∑ f, p f *
      (if s f < N then ∑ n ∈ Finset.Ico 1 (N-s f),
        (1:ℝ)*1*v n*v (N-s f-n) else 0) at hk
    simpa only [hconv, one_mul] using hk
  change _ ≤ (∫ t in (0:ℝ)..1, (H t*G t^j).re) ∧ (∫ t in (0:ℝ)..1, (H t*G t^j).re) ≤ _
  rw [hM]
  have hp : ∑ f, p f = 1 := by
    simpa [p, hmass] using (Finset.sum_pow' (Finset.univ : Finset (Fin L)) b j).symm
  have hs := hsecond j (by dsimp [j]; omega)
  apply modelAverageInterval (N:ℝ) hN p s C (fun f => Finset.prod_nonneg fun i _ => hb (f i)) hp hC
  simpa only [s, p, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using hs

private noncomputable def modelEdge (L m : ℕ) : ℝ :=
  if m = 1 ∨ m = L then 1/3 else if m = 2 ∨ m+1 = L then 2/3 else 1

private theorem modelEdgeGeometric (L : ℕ) (hL : 4 ≤ L) (r : ℝ) (hr : 1 < r) :
    (∑ k : Fin L, modelEdge L (k.val+1) * r^(k.val+1)) ≤
      (r/(r-1) - 2/3 - 1/(3*r)) * r^L := by
  obtain ⟨n,rfl⟩ : ∃ n, L = n+2 := ⟨L-2, by omega⟩
  have hr0 : 0 < r := by linarith
  have htail : modelEdge (n+2) (n+2) = 1/3 := by simp [modelEdge]
  have hprev : modelEdge (n+2) (n+1) = 2/3 := by
    simp [modelEdge, show n ≠ 0 by omega]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, htail, hprev]
  have hupper : (∑ k : Fin n, modelEdge (n+2) (k.val+1)*r^(k.val+1)) ≤
      ∑ k : Fin n, r^(k.val+1) := by
    apply Finset.sum_le_sum
    intro k _
    have h : modelEdge (n+2) (k.val+1) ≤ 1 := by
      unfold modelEdge
      split_ifs <;> norm_num
    exact mul_le_of_le_one_left (by positivity) h
  have g : ∑ k : Fin n, r^(k.val+1) = (r^n-1)*r/(r-1) := by
    simp_rw [pow_succ, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range, eq_div_iff (by linarith)]
    calc
      _ = ((∑ i ∈ Finset.range n, r^i)*(r-1))*r := by ring
      _ = _ := by rw [geom_sum_mul]
  rw [g] at hupper
  calc
    _ ≤ (r^n-1)*r/(r-1) + 2/3*r^(n+1) + 1/3*r^(n+2) := by linarith
    _ ≤ _ := by
      rw [show r^(n+2) = r^n*r*r by simp [pow_succ], pow_succ]
      field_simp
      nlinarith [sq_nonneg r]

private theorem modelDyadicCoordinates (L : ℕ) (hL : 4 ≤ L) :
    let w := fun k : Fin L => modelEdge L (k.val+1)/((L-2:ℕ):ℝ)
    (∑ k, w k * (2:ℝ)^(k.val+1)) ≤ (7/6)*(2:ℝ)^L/((L-2:ℕ):ℝ) ∧
    (∑ k, w k * ((2:ℝ)^(k.val+1))^2) ≤ (7/12)*(4:ℝ)^L/((L-2:ℕ):ℝ) := by
  let D : ℝ := ((L-2:ℕ):ℝ)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (show 0 < L-2 by omega)
  have mono (r : ℝ) (hr : 1 < r) :
      (∑ k : Fin L, modelEdge L (k.val+1)/D*r^(k.val+1)) ≤
        (r/(r-1)-2/3-1/(3*r))*r^L/D := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (modelEdgeGeometric L hL r hr) hD.le
  have h2 := mono 2 (by norm_num)
  have h4 := mono 4 (by norm_num)
  norm_num at h2 h4
  refine ⟨h2, ?_⟩
  convert h4 using 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem modelIIDSquare {Ω : Type*} [Fintype Ω] (w Y : Ω → ℝ) (mass : ∑ a, w a = 1)
    (μ ν : ℝ) (hμ : ∑ a, w a * Y a = μ) (hν : ∑ a, w a * (Y a)^2 = ν)
    (j : ℕ) (x : ℝ) :
    (∑ f : Fin j → Ω, (∏ i, w (f i)) * (x + ∑ i, Y (f i))^2) =
      (x + j*μ)^2 + j*(ν-μ^2) := by
  classical
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    let e := Fin.consEquiv (fun _ : Fin (j+1) => Ω)
    let F (f : Fin (j+1) → Ω) := (∏ i, w (f i)) * (x + ∑ i, Y (f i))^2
    change (∑ f, F f) = _
    calc
      _ = ∑ z : Ω × (Fin j → Ω), F (e z) := (e.sum_comp F).symm
      _ = ∑ a : Ω, ∑ g : Fin j → Ω, F (e (a,g)) := Fintype.sum_prod_type _
      _ = ∑ a : Ω, w a * ((x + Y a + j*μ)^2 + j*(ν-μ^2)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← ih (x + Y a), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        unfold F
        change (∏ i, w (Fin.cons (α := fun _ : Fin (j+1) => Ω) a g i)) *
            (x + ∑ i, Y (Fin.cons (α := fun _ : Fin (j+1) => Ω) a g i))^2 = _
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      _ = ∑ a : Ω, (w a * (Y a)^2 +
            (w a * Y a) * (2*(x+j*μ)) + w a * ((x+j*μ)^2+j*(ν-μ^2))) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, mass, hμ, hν]
        push_cast
        ring

private theorem modelMomentBudget (N L j : ℕ) (hL : 71 ≤ L) (hj : j ≤ 12)
    (hscale : (2:ℝ)^L ≤ 101*(N:ℝ)/800)
    (hmass : (∑ k : Fin L, modelEdge L (k.val+1)/((L-2:ℕ):ℝ)) = 1) :
    let w := fun k : Fin L => modelEdge L (k.val+1)/((L-2:ℕ):ℝ)
    (∑ f : Fin j → Fin L, (∏ i, w (f i)) * (∑ i, (2:ℝ)^((f i).val+1))^2)
      ≤ (N:ℝ)^2/450 := by
  let D : ℝ := ((L-2:ℕ):ℝ)
  let w := fun k : Fin L => modelEdge L (k.val+1)/D
  let Y := fun k : Fin L => (2:ℝ)^(k.val+1)
  let μ := ∑ a, w a * Y a
  let ν := ∑ a, w a * (Y a)^2
  change (∑ f : Fin j → Fin L, (∏ i, w (f i)) * (∑ i, Y (f i))^2) ≤ _
  have ident := modelIIDSquare w Y hmass μ ν rfl rfl j 0
  simp only [zero_add] at ident
  rw [ident]
  have hD : 69 ≤ D := by dsimp [D]; exact_mod_cast (show 69 ≤ L-2 by omega)
  have hDpos : 0 < D := by linarith
  obtain ⟨h1,h2⟩ := modelDyadicCoordinates L (by omega)
  change μ ≤ (7/6)*(2:ℝ)^L/D at h1
  change ν ≤ (7/12)*(4:ℝ)^L/D at h2
  have hμ₀ : 0 ≤ μ := by
    apply Finset.sum_nonneg
    intro k _
    have h : 0 ≤ modelEdge L (k.val+1) := by unfold modelEdge; split_ifs <;> norm_num
    exact mul_nonneg (div_nonneg h hDpos.le) (by dsimp [Y]; positivity)
  have hμ' : μ ≤ (7/6)*(101*(N:ℝ)/800)/69 := by
    exact h1.trans (div_le_div₀ (by positivity) (by linarith) (by norm_num) hD)
  have hν' : ν ≤ (7/12)*(101*(N:ℝ)/800)^2/69 := by
    have h4 : (4:ℝ)^L = ((2:ℝ)^L)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [h4] at h2
    apply h2.trans
    apply div_le_div₀ (by positivity) _ (by norm_num) hD
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by positivity) hscale 2
  have hν₀ : 0 ≤ ν := by
    apply Finset.sum_nonneg
    intro k _
    have h : 0 ≤ modelEdge L (k.val+1) := by unfold modelEdge; split_ifs <;> norm_num
    exact mul_nonneg (div_nonneg h hDpos.le) (sq_nonneg _)
  have hjr : (j:ℝ) ≤ 12 := by exact_mod_cast hj
  have hn₂ : (j:ℝ)*((j:ℝ)-1) ≤ 132 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ j+11 by positivity) (sub_nonneg.mpr hjr)]
  have step1 := mul_le_mul hjr hν' hν₀ (by norm_num : (0:ℝ) ≤ 12)
  have hμ₂ := pow_le_pow_left₀ hμ₀ hμ' 2
  have step2 := mul_le_mul hn₂ hμ₂ (sq_nonneg μ) (by norm_num : (0:ℝ) ≤ 132)
  nlinarith [sq_nonneg (N:ℝ)]


private theorem modelTotalMass (L : ℕ) (hL : 4 ≤ L) :
    let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1/3 else
      if m = 2 ∨ m+1 = L then 2/3 else 1
    (∑ j : Fin L, wf ((j:ℕ)+1)/((L-2:ℕ):ℝ)) = 1 := by
  classical
  let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1/3 else
    if m = 2 ∨ m+1 = L then 2/3 else 1
  let a : Fin L := ⟨0, by omega⟩
  let b : Fin L := ⟨1, by omega⟩
  let c : Fin L := ⟨L-2, by omega⟩
  let d : Fin L := ⟨L-1, by omega⟩
  have point (j : Fin L) : wf (j.val+1) = 1 -
      (if j=a then 2/3 else 0) - (if j=b then 1/3 else 0) -
      (if j=c then 1/3 else 0) - (if j=d then 2/3 else 0) := by
    have hj := j.isLt
    simp only [wf, Fin.ext_iff, a, b, c, d]
    split_ifs <;> norm_num <;> omega
  change (∑ j : Fin L, wf (j.val+1)/((L-2:ℕ):ℝ)) = 1
  rw [← Finset.sum_div]
  have hn : (0:ℝ) < ((L-2:ℕ):ℝ) := by exact_mod_cast (show 0 < L-2 by omega)
  apply (div_eq_iff hn.ne').mpr
  simp_rw [point]
  simp [Finset.sum_sub_distrib, Nat.cast_sub (show 2 ≤ L by omega)]
  ring

private theorem modelHighRangeMoments (N j : ℕ) (hj : j ≤ 12)
    (hN : (2^13-2)*2^61+4*10^18 < N) :
    let L := Nat.log 2 (101*N/800)
    let w := fun k : Fin L => modelEdge L (k.val+1)/((L-2:ℕ):ℝ)
    (∑ f : Fin j → Fin L, (∏ i, w (f i)) * (∑ i, (2:ℝ)^((f i).val+1))^2)
      ≤ (N:ℝ)^2/450 := by
  let L := Nat.log 2 (101*N/800)
  norm_num at hN
  have hL : 71 ≤ L := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hlog : (2:ℕ)^L ≤ 101*N/800 := Nat.pow_log_le_self 2 (by omega)
  have hmul : (2:ℕ)^L * 800 ≤ 101*N := by omega
  apply modelMomentBudget N L j hL hj
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<800)).mpr
    exact_mod_cast hmul
  · exact modelTotalMass L (by omega)

open scoped BigOperators

private theorem modelCorrelationLoss
    (v : ℤ → ℝ) (hv : Function.HasFiniteSupport v) (s : ℕ) :
    let C (h : ℕ) := ∑' k : ℤ, v k * v (k + h)
    0 ≤ C 0 - C s ∧
      C 0 - C s ≤ (s : ℝ)^2 / 2 * ∑' k : ℤ, (v (k+1) - v k)^2 := by
  classical
  let Δ (k : ℤ) := v (k + 1) - v k
  have hshift (u : ℤ → ℝ) (hu : Function.HasFiniteSupport u) (j : ℤ) :
      Function.HasFiniteSupport (fun k => u (k + j)) :=
    hu.comp_of_injective (add_left_injective j)
  have hsquare (u : ℤ → ℝ) (hu : Function.HasFiniteSupport u) :
      Function.HasFiniteSupport (fun k => (u k)^2) :=
    hu.fun_comp (g := fun x : ℝ => x^2) (by norm_num)
  have hΔ : Function.HasFiniteSupport Δ :=
    (hshift v hv 1).sub hv
  have s0 : Summable (fun k : ℤ => v k^2) := summable_of_hasFiniteSupport (hsquare v hv)
  have ss : Summable (fun k : ℤ => v (k+s)^2) := summable_of_hasFiniteSupport (hsquare _ (hshift v hv (s:ℤ)))
  have sc : Summable (fun k : ℤ => v k * v (k + s)) :=
    summable_of_hasFiniteSupport (hv.mul_left _)
  have shiftSum (u : ℤ → ℝ) (j : ℤ) :
      (∑' k : ℤ, u (k+j)) = ∑' k : ℤ, u k :=
    (Equiv.addRight j).tsum_eq u
  have hshiftSq : (∑' k : ℤ, v (k+s)^2) = ∑' k : ℤ, v k^2 :=
    shiftSum (fun k => v k^2) s
  have hid : (∑' k : ℤ, (v (k+s) - v k)^2) =
      2 * ((∑' k : ℤ, v k^2) - ∑' k : ℤ, v k * v (k+s)) := by
    calc
      _ = ∑' k : ℤ, ((v (k+s)^2 + v k^2) - 2 * (v k * v (k+s))) := by
        apply tsum_congr
        intro k
        ring
      _ = _ := by
        rw [Summable.tsum_sub (ss.add s0) (sc.mul_left 2), ss.tsum_add s0,
          tsum_mul_left, hshiftSq]
        ring
  have deltaSum (i : ℕ) : Summable (fun k : ℤ => Δ (k+i)^2) :=
    summable_of_hasFiniteSupport (hsquare _ (hshift Δ hΔ i))
  have normBound : (∑' k : ℤ, (v (k+s) - v k)^2) ≤
      (s : ℝ)^2 * ∑' k : ℤ, Δ k^2 := by
    have sumBound (k : ℤ) : (v (k+s) - v k)^2 ≤
        (s : ℝ) * ∑ i ∈ Finset.range s, Δ (k+i)^2 := by
      have ht : (∑ i ∈ Finset.range s, Δ (k+i)) = v (k+s) - v k := by
        simpa [Δ, Nat.cast_succ, add_assoc] using
          Finset.sum_range_sub (fun i : ℕ => v (k+i)) s
      simpa [ht] using
        sq_sum_le_card_mul_sum_sq (s := Finset.range s) (f := fun i : ℕ => Δ (k+i))
    calc
      _ ≤ ∑' k : ℤ, (s : ℝ) * ∑ i ∈ Finset.range s, Δ (k+i)^2 := by
        apply Summable.tsum_le_tsum sumBound
        · exact summable_of_hasFiniteSupport (hsquare _ ((hshift v hv s).sub hv))
        · exact (summable_sum (s := Finset.range s) (fun i _ => deltaSum i)).mul_left _
      _ = _ := by
        rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => deltaSum i)]
        simp only [show ∀ i : ℕ, (∑' k : ℤ, Δ (k+i)^2) = ∑' k : ℤ, Δ k^2 from
          fun i => shiftSum (fun k => Δ k^2) i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  dsimp only
  simp only [Nat.cast_zero, add_zero, ← sq] 
  have hnonneg : 0 ≤ ∑' k : ℤ, (v (k+s) - v k)^2 := tsum_nonneg fun _ => sq_nonneg _
  change _ ≤ (s : ℝ)^2 * ∑' k : ℤ, Δ k^2 at normBound
  change _ ∧ _ ≤ (s : ℝ)^2 / 2 * ∑' k : ℤ, Δ k^2
  constructor <;> nlinarith only [hid, hnonneg, normBound]

private theorem modelCorrelationAsConvolution (N s : ℕ) (v : ℤ → ℝ)
    (zeroOutside : ∀ k : ℤ, k ≤ 0 ∨ (N:ℤ) ≤ k → v k = 0)
    (reflect : ∀ k : ℤ, v ((N:ℤ) - k) = v k) :
    (∑' k : ℤ, v k * v (k+s)) =
      if s < N then
        ∑ i ∈ Finset.Ico 1 (N-s), v (i:ℤ) * v ((N-s-i : ℕ) : ℤ)
      else 0 := by
  let indices := (Finset.Ico 1 (N-s)).image (fun i : ℕ => (i:ℤ))
  have outside (k : ℤ) (hk : k ∉ indices) : v k * v (k+s) = 0 := by
    by_cases hneg : k ≤ 0
    · rw [zeroOutside k (Or.inl hneg), zero_mul]
    by_cases htop : (N:ℤ) ≤ k+s
    · rw [zeroOutside (k+s) (Or.inr htop), mul_zero]
    exfalso
    apply hk
    exact Finset.mem_image.mpr ⟨k.toNat, Finset.mem_Ico.mpr (by omega), by omega⟩
  rw [tsum_eq_sum (s := indices) outside]
  change (∑ k ∈ (Finset.Ico 1 (N-s)).image (fun i : ℕ => (i:ℤ)), _) = _
  rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.mp h)]
  split_ifs with h
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨_, hit⟩ := Finset.mem_Ico.mp hi
    have heq : ((N-s-i : ℕ) : ℤ) = (N:ℤ) - ((i:ℤ)+s) := by omega
    rw [heq, reflect]
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]

private theorem modelCosCycle (N m : ℕ) (hm : 0 < m) (h : m < N) (b : ℝ) :
    ∑ k ∈ Finset.range N, Real.cos ((2 * (m:ℝ) * (Real.pi / N)) * k + b) = 0 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (hm.trans h)
  have hmr : (m:ℝ) < N := by exact_mod_cast h
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm
  let a := 2 * (m:ℝ) * (Real.pi / N)
  have ha : 0 < a/2 := by dsimp [a]; positivity
  have hb : a / 2 < Real.pi := by
    dsimp [a]
    field_simp
    exact hmr
  have hf : (N:ℝ)*a/2 = (m:ℝ)*Real.pi := by dsimp [a]; field_simp
  have ht := Real.sin_mul_sum_cos N a b
  rw [hf, Real.sin_nat_mul_pi, zero_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Real.sin_pos_of_pos_of_lt_pi ha hb).ne'

private theorem modelWindowMass (N : ℕ) (hN : 2 < N) :
    ∑ k ∈ Finset.range N, (Real.sin (Real.pi / N * k)^2)^2 = 3*(N:ℝ)/8 := by
  let u := Real.pi / N
  have h1 := modelCosCycle N 1 (by decide) (by omega) 0
  have h2 := modelCosCycle N 2 (by decide) hN 0
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one, add_zero] at h1 h2
  change ∑ k ∈ Finset.range N, (Real.sin (u*k)^2)^2 = _
  calc
    _ = ∑ k ∈ Finset.range N, ((3:ℝ)/8 - (1/2)*Real.cos (2*u*k) +
        (1/8)*Real.cos (2*2*u*k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have ha := Real.cos_two_mul_eq_one_sub (u*k)
      have hb := Real.cos_two_mul (2*(u*k))
      rw [show 2 * u * (k:ℝ) = 2*(u*k) by ring,
          show 2 * 2 * u * (k:ℝ) = 2*(2*(u*k)) by ring, hb, ha]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [u]
      norm_num only [show (2:ℝ)*2=4 by norm_num]
      rw [h1,h2]
      simp only [mul_zero, sub_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

private theorem modelWindowGradient (N : ℕ) (hN : 2 < N) :
    ∑ k ∈ Finset.range N,
      (Real.sin (Real.pi / N * ((k:ℝ)+1))^2 - Real.sin (Real.pi / N * k)^2)^2 =
      (N:ℝ)/2 * Real.sin (Real.pi / N)^2 := by
  let u := Real.pi / N
  have h2 := modelCosCycle N 2 (by decide) hN (2*u)
  norm_num only [Nat.cast_ofNat] at h2
  change ∑ k ∈ Finset.range N, (Real.sin (u*((k:ℝ)+1))^2 - Real.sin (u*k)^2)^2 = _
  calc
    _ = ∑ k ∈ Finset.range N, ((1:ℝ)/2 - (1/2) * Real.cos (2*2*u*k+2*u)) *
        Real.sin u^2 := by
      apply Finset.sum_congr rfl
      intro k _
      have hsub := Real.cos_sub_cos (2*(u*k)) (2*(u*((k:ℝ)+1)))
      rw [show (2 * (u * (k:ℝ)) + 2 * (u * (k + 1))) / 2 = 2*u*k+u by ring,
          show (2 * (u * (k:ℝ)) - 2 * (u * (k + 1))) / 2 = -u by ring,
          Real.sin_neg, Real.cos_two_mul_eq_one_sub, Real.cos_two_mul_eq_one_sub] at hsub
      have hs : Real.sin (u*((k:ℝ)+1))^2 - Real.sin (u*k)^2 =
          Real.sin (2*u*k+u)*Real.sin u := by linarith only [hsub]
      rw [hs, mul_pow, show 2*2*u*(k:ℝ)+2*u = 2*(2*u*k+u) by ring,
          Real.cos_two_mul_eq_one_sub]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      norm_num only [show (2:ℝ)*2=4 by norm_num]
      rw [h2]
      simp only [mul_zero, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [u]
      ring

private noncomputable def modelTaper (N : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k ≤ (N:ℤ) then Real.sin (Real.pi / N * (k:ℝ))^2 else 0

private theorem modelTaperFinite (N : ℕ) : Function.HasFiniteSupport (modelTaper N) := by
  apply (Set.finite_Icc (0:ℤ) N).subset
  intro k hk
  by_contra hp
  exact hk (by simp [modelTaper, show ¬ (0 ≤ k ∧ k ≤ (N:ℤ)) from hp])

private theorem modelTaperEnd (N : ℕ) (hN : 2 < N) :
    Real.sin (Real.pi / N * (N:ℝ)) = 0 := by
  rw [div_mul_cancel₀ _ (by exact_mod_cast (show N ≠ 0 by omega)), Real.sin_pi]

private theorem modelTaperOutside (N : ℕ) (hN : 2 < N) (k : ℤ)
    (hk : k ≤ 0 ∨ (N:ℤ) ≤ k) : modelTaper N k = 0 := by
  unfold modelTaper
  split_ifs with hm
  · rcases hk with hn | hn
    · have : k = 0 := by omega
      simp [this]
    · have : k = (N:ℤ) := by omega
      simp [this, modelTaperEnd N hN]
  · rfl

private theorem modelTaperReflect (N : ℕ) (hN : 2 < N) (k : ℤ) :
    modelTaper N ((N:ℤ)-k) = modelTaper N k := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  by_cases hk : 0 ≤ k ∧ k ≤ (N:ℤ)
  · simp only [modelTaper, if_pos hk, if_pos (show 0 ≤ (N:ℤ) - k ∧ (N:ℤ) - k ≤ N by omega),
      Int.cast_sub, Int.cast_natCast]
    rw [show Real.pi / N * ((N:ℝ)-k) = Real.pi - Real.pi / N * k by field_simp]
    rw [Real.sin_pi_sub]
  · rw [modelTaperOutside N hN _ (by omega), modelTaperOutside N hN _ (by omega)]

private theorem modelTaperTsums {N : ℕ} (F : ℤ → ℝ)
    (outside : ∀ k : ℤ, k < 0 ∨ (N:ℤ) ≤ k → F k = 0) :
    ∑' k : ℤ, F k = ∑ i ∈ Finset.range N, F (i:ℤ) := by
  classical
  let I := (Finset.range N).image (fun i : ℕ => (i:ℤ))
  rw [tsum_eq_sum (s := I) (fun k hk => ?_)]
  · exact Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.mp h)
  · apply outside
    by_contra! h
    apply hk
    exact Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩

private theorem modelTaperMass (N : ℕ) (hN : 2 < N) :
    ∑' k : ℤ, modelTaper N k ^ 2 = 3*(N:ℝ)/8 := by
  rw [modelTaperTsums (N:=N) _ (fun k hk => by
    rw [modelTaperOutside N hN k (by omega), zero_pow (by decide)])]
  convert modelWindowMass N hN using 1
  apply Finset.sum_congr rfl
  intro k hk
  have hi := Finset.mem_range.mp hk
  simp [modelTaper, show (k:ℤ) ≤ N by omega]

private theorem modelTaperStep (N : ℕ) (hN : 2 < N) :
    (∑' k : ℤ, (modelTaper N (k+1) - modelTaper N k)^2) ≤ Real.pi^2/(2*N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [modelTaperTsums (N:=N) _ (fun k hk => by
    rw [modelTaperOutside N hN (k+1) (by omega), modelTaperOutside N hN k (by omega)]; norm_num)]
  calc
    _ = ∑ k ∈ Finset.range N, (Real.sin (Real.pi / N * ((k:ℝ)+1))^2 -
        Real.sin (Real.pi / N * k)^2)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp [modelTaper, show 0 ≤ (i:ℤ)+1 by omega, show (i:ℤ)+1 ≤ N by omega,
        show (i:ℤ) ≤ N by omega]
    _ = _ := modelWindowGradient N hN
    _ ≤ Real.pi^2/(2*N) := by
      have hu : 0 < Real.pi / (N:ℝ) := div_pos Real.pi_pos hn
      have hu2 : Real.pi / (N:ℝ) < Real.pi := (div_lt_iff₀ hn).mpr (by
        nlinarith only [mul_lt_mul_of_pos_left (show (1:ℝ)<N by exact_mod_cast (show 1<N by omega)) Real.pi_pos])
      have hs := Real.sin_le hu.le
      have habs := Real.sin_pos_of_pos_of_lt_pi hu hu2
      calc
        _ ≤ (N:ℝ)/2 * (Real.pi / N)^2 := by gcongr
        _ = _ := by field_simp

theorem Conjectures.Cuts.Taskded946405bdec83cbfcbb288 : (∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     Even x1 →       have x4 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));       have x5 : ℕ → ℝ := fun (x5 : ℕ) => if x5 = (1 : ℕ) ∨ x5 = x4 then (1 / 3 : ℝ) else if x5 = (2 : ℕ) ∨ x5 + (1 : ℕ) = x4 then (2 / 3 : ℝ) else (1 : ℝ);       have x6 : Fin x4 → ℝ := fun (x6 : Fin x4) => x5 (↑x6 + (1 : ℕ)) / ↑(x4 - (2 : ℕ));       have x7 : ℕ → ℝ := fun (x7 : ℕ) => Real.sin (Real.pi * ↑x7 / ↑x1) ^ (2 : ℕ);       have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x8);       have x9 : (ℕ → ℝ) → ℝ → ℂ := fun (x9 : ℕ → ℝ) (x10 : ℝ) => ∑ x11 ∈ Finset.Icc (1 : ℕ) x1, ↑(x9 x11 * x7 x11) * x8 (↑x11 * x10);       have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 : Fin x4, ↑(x6 x11) * x8 (↑((2 : ℕ) ^ (↑x11 + (1 : ℕ))) * x10);       have x11 : (ℕ → ℝ) → ℕ → ℝ := fun (x11 : ℕ → ℝ) (x12 : ℕ) => ∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x9 x11 x13 ^ (2 : ℕ) * x8 (-(↑x1 * x13)) * (x10 x13 ^ ((12 : ℕ) - x12) * ((x10 x13 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x12)).re;       ∀ (x12 : ℕ), (7 : ℕ) ≤ x12 → x12 ≤ (10 : ℕ) → (5 : ℝ) * ↑x1 / (24 : ℝ) ≤ x11 (fun (x15 : ℕ) => (1 : ℝ)) x12) := by
  intro N hN _ L w b v e S G J d hd₁ hd₂
  have hNnat : 2 < N := by omega
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 4 ≤ L := by
    dsimp only [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  let u := modelTaper N
  let C := fun s : ℕ => ∑' k : ℤ, u k * u (k+s)
  have val (n : ℕ) (hn : n ≤ N) : u (n:ℤ) = v n := by
    simp only [u, modelTaper, Int.natCast_nonneg, Int.ofNat_le, hn, and_self, ite_true,
      Int.cast_natCast, v]
    congr 2
    ring
  have hconv (s : ℕ) : C s =
      if s < N then ∑ n ∈ Finset.Ico 1 (N-s), v n * v (N-s-n) else 0 := by
    rw [show C s = _ from modelCorrelationAsConvolution N s u
      (modelTaperOutside N hNnat) (modelTaperReflect N hNnat)]
    split_ifs
    · apply Finset.sum_congr rfl
      intro n hn
      have hi := Finset.mem_Ico.mp hn
      rw [val n (by omega), val (N-s-n) (by omega)]
    · rfl
  have corr (s : ℕ) : 0 ≤ 3*(N:ℝ)/8-C s ∧
      3*(N:ℝ)/8-C s ≤ (s:ℝ)^2 * (5/(2*(N:ℝ))) := by
    obtain ⟨hlo, hup⟩ := modelCorrelationLoss u (modelTaperFinite N) s
    have atZero : (∑' k : ℤ, u k * u (k+(0:ℕ))) = 3*(N:ℝ)/8 := by
      simpa [u, pow_two] using modelTaperMass N hNnat
    change 0 ≤ (∑' k : ℤ, u k * u (k+(0:ℕ))) - C s at hlo
    change (∑' k : ℤ, u k * u (k+(0:ℕ))) - C s ≤ _ at hup
    rw [atZero] at hlo hup
    refine ⟨hlo, hup.trans ?_⟩
    calc
      _ ≤ (s:ℝ)^2/2 * (Real.pi^2/(2*(N:ℝ))) :=
        mul_le_mul_of_nonneg_left (modelTaperStep N hNnat) (by positivity)
      _ ≤ (s:ℝ)^2/2 * (10/(2*(N:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [Real.pi_lt_d2, Real.pi_pos,
          mul_pos (sub_pos.mpr Real.pi_lt_d2) (add_pos Real.pi_pos (by norm_num : (0:ℝ)<3.15))]
      _ = _ := by ring
  refine modelCircleEstimate N L d hn hd₁ hd₂ v b C ?_ ?_ hconv corr ?_
  · intro i
    dsimp only [b, w]
    split_ifs <;> positivity
  · exact modelTotalMass L hL
  · intro j hj
    exact modelHighRangeMoments N j hj hN
