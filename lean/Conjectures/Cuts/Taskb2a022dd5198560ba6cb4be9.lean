import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

private theorem sqSinLip (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ |x-y| := by
  have hc := Real.abs_cos_sub_cos_le (2*y) (2*x)
  rw [Real.cos_two_mul_eq_one_sub, Real.cos_two_mul_eq_one_sub] at hc
  have e : 1 - 2 * Real.sin y ^ 2 - (1 - 2 * Real.sin x ^ 2) =
      2 * (Real.sin x ^ 2 - Real.sin y ^ 2) := by ring
  rw [e, abs_mul, show 2*y-2*x = -(2*(x-y)) by ring, abs_neg, abs_mul] at hc
  norm_num at hc
  linarith

private noncomputable def window (N : ℕ) (x : ℝ) : ℝ :=
  Real.sin (Real.pi*x/N)^2

private theorem window_abs (N : ℕ) (x : ℝ) : |window N x| ≤ 1 := by
  rw [window, abs_of_nonneg (sq_nonneg _)]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi*x/N), sq_nonneg (Real.cos (Real.pi*x/N))]

private theorem window_step (N : ℕ) (x : ℝ) :
    |window N (x+1) - window N x| ≤ Real.pi / N := by
  apply (sqSinLip _ _).trans
  rw [show Real.pi * (x+1) / N - Real.pi*x/N = Real.pi/N by ring,
    abs_of_nonneg (by positivity)]

private theorem prod_step (a b c d k : ℝ) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (ha : |a-c| ≤ k) (hd : |b-d| ≤ k) :
    |a*b-c*d| ≤ 2*k := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  calc
    _ ≤ |(a-c)*b| + |c*(b-d)| := abs_add_le _ _
    _ ≤ k*1 + 1*k := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha))
        (mul_le_mul hc hd (abs_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem weightedAbel (g f : ℕ → ℝ) (n N : ℕ) (hn : n ≤ N) (hN : 0 < N)
    (B : ℝ) (hB : 0 ≤ B) (hG : ∀ j ≤ n, |∑ i ∈ range j, g i| ≤ B)
    (hf : ∀ i, |f i| ≤ 1)
    (hd : ∀ i, |f (i+1) - f i| ≤ 2*Real.pi/N) :
    |∑ i ∈ range n, f i * g i| ≤ 8*B := by
  have parts := Finset.sum_range_by_parts f g n
  simp only [smul_eq_mul] at parts
  rw [parts]
  have hn' : ((n-1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show n-1 ≤ N by omega)
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ |f (n-1) * ∑ i ∈ range n, g i| +
        |∑ i ∈ range (n-1), (f (i+1)-f i) * ∑ j ∈ range (i+1), g j| := abs_sub _ _
    _ ≤ 1*B + ∑ i ∈ range (n-1), (2*Real.pi/N)*B := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul (hf _) (hG _ le_rfl) (abs_nonneg _) zero_le_one
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul (hd _) (hG _ (by have := mem_range.mp hi; omega)) (abs_nonneg _)
          (by positivity)
    _ ≤ 1*B + (N:ℝ)*((2*Real.pi/N)*B) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn' (by positivity))
    _ ≤ 8*B := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ 7-2*Real.pi by linarith [Real.pi_lt_d2]) hB,
        mul_nonneg (show 0 ≤ (7-2*Real.pi)*B by
          exact mul_nonneg (by linarith [Real.pi_lt_d2]) hB) hNR.le]


private noncomputable def chi (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))

private theorem continuous_chi (k : ℤ) : Continuous (chi k) := by unfold chi; fun_prop

private theorem chi_add (k l : ℤ) (t : ℝ) : chi (k+l) t = chi k t * chi l t := by
  unfold chi
  rw [← Complex.exp_add, Int.cast_add]
  congr 1
  ring

private theorem integral_chi (k : ℤ) :
    (∫ t in (0:ℝ)..1, chi k t) = if k=0 then 1 else 0 := by
  split_ifs with hk
  · subst k; simp [chi]
  · unfold chi
    rw [integral_exp_mul_complex]
    · simp [Complex.exp_int_mul_two_pi_mul_I]
    · exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)

private noncomputable def moment (F : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ t in (0:ℝ)..1, F t * chi k t

private theorem moment_shift (F : ℝ → ℂ) (s k : ℤ) :
    moment (fun t => F t * chi s t) k = moment F (s+k) := by
  simp only [moment, chi_add, mul_assoc]

private theorem moment_scale (F : ℝ → ℂ) (a : ℂ) (k : ℤ) :
    moment (fun t => a * F t) k = a * moment F k := by
  simp only [moment, mul_assoc, intervalIntegral.integral_const_mul]

private theorem moment_sum {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ S, Continuous (F i)) (k : ℤ) :
    moment (fun t => ∑ i ∈ S, F i t) k = ∑ i ∈ S, moment (F i) k := by
  simp only [moment, sum_mul]
  apply intervalIntegral.integral_finsetSum
  exact fun i hi => ((hF i hi).mul (continuous_chi k)).intervalIntegrable _ _

private theorem moment_sub (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) (k : ℤ) :
    moment (fun t => F t - G t) k = moment F k - moment G k := by
  simp only [moment, sub_mul]
  exact intervalIntegral.integral_sub ((hF.mul (continuous_chi k)).intervalIntegrable _ _)
    ((hG.mul (continuous_chi k)).intervalIntegrable _ _)

private noncomputable def wave {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (q : ι → ℕ) (t : ℝ) : ℂ := ∑ i ∈ S, (a i : ℂ) * chi (q i) t

private theorem continuous_wave {ι : Type*} (S : Finset ι) (a : ι → ℝ) (q : ι → ℕ) :
    Continuous (wave S a q) := by
  unfold wave
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_chi _))

private theorem moment_wave {ι : Type*} (S : Finset ι) (a : ι → ℝ) (q : ι → ℕ)
    (F : ℝ → ℂ) (hF : Continuous F) (k : ℤ) :
    moment (fun t => F t * wave S a q t) k =
      ∑ i ∈ S, (a i : ℂ) * moment F ((q i : ℤ)+k) := by
  have expd : (fun t => F t * wave S a q t) =
      (fun t => ∑ i ∈ S, (a i : ℂ) * (F t * chi (q i) t)) := by
    funext t
    simp only [wave, mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [expd, moment_sum]
  · simp only [moment_scale, moment_shift]
  · exact fun i _ => continuous_const.mul (hF.mul (continuous_chi _))

private theorem moment_single_wave {ι : Type*} (S : Finset ι) (a : ι → ℝ) (q : ι → ℕ) (k : ℤ) :
    moment (wave S a q) k =
      ∑ i ∈ S, if (q i : ℤ)+k=0 then (a i : ℂ) else 0 := by
  unfold wave
  rw [moment_sum]
  · apply sum_congr rfl
    intro i hi
    rw [moment_scale]
    simp only [moment, ← chi_add, integral_chi, mul_ite, mul_one, mul_zero]
  · exact fun i _ => continuous_const.mul (continuous_chi _)

private theorem extract_pair (N s i : ℕ) (b : ℕ → ℝ) :
    (∑ j ∈ range N, if ((j+1:ℕ):ℤ)+(((i+1:ℕ):ℤ)+((s:ℤ)-N))=0
      then (b j : ℂ) else 0) =
    if i < N-s-1 then (b (N-s-i-2) : ℂ) else 0 := by
  split_ifs with hi
  · rw [sum_eq_single (N-s-i-2)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  · apply sum_eq_zero
    intro j hj
    rw [ite_eq_right (by omega)]

private theorem moment_pair (N s : ℕ) (a b : ℕ → ℝ) :
    moment (fun t => wave (range N) b (fun i => i+1) t *
      wave (range N) a (fun i => i+1) t) ((s:ℤ)-N) =
      ↑(∑ i ∈ range (N-s-1), a i * b (N-s-i-2)) := by
  rw [moment_wave _ _ _ _ (continuous_wave _ _ _)]
  simp only [moment_single_wave, extract_pair]
  push_cast
  symm
  calc
    _ = ∑ i ∈ range (N-s-1), (a i : ℂ) *
        (if i < N-s-1 then (b (N-s-i-2) : ℂ) else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [ite_eq_left (mem_range.mp hi)]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      rw [ite_eq_right (fun h => hi (mem_range.mpr h)), mul_zero]

private theorem sum_from_one {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

private theorem base_bound (N s : ℕ) (hN : 0 < N) (g : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hg : ∀ j ≤ N, |∑ i ∈ range j, g i| ≤ B) :
    ‖moment (fun t =>
      wave (range N) (fun i => window N (i+1)) (fun i => i+1) t *
      wave (range N) (fun i => g i * window N (i+1)) (fun i => i+1) t) ((s:ℤ)-N)‖ ≤ 8*B := by
  rw [moment_pair, Complex.norm_real, Real.norm_eq_abs]
  let n := N-s-1
  let f (i : ℕ) := window N (i+1) * window N ((N:ℝ)-s-(i:ℝ)-1)
  have eqn : (∑ i ∈ range n, g i * window N (i+1) * window N ((N-s-i-2:ℕ)+1)) =
      ∑ i ∈ range n, f i * g i := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    dsimp [n] at hi'
    have hr : ((N-s-i-2:ℕ):ℝ)+1 = (N:ℝ)-s-(i:ℝ)-1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hr]
    dsimp [f]
    ring
  rw [eqn]
  apply weightedAbel g f n N (by dsimp [n]; omega) hN B hB
  · exact fun j hj => hg j (by dsimp [n] at hj; omega)
  · intro i
    dsimp [f]
    rw [abs_mul]
    exact (mul_le_mul (window_abs ..) (window_abs ..) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro i
    dsimp [f]
    push_cast
    let y : ℝ := (N:ℝ)-s-((i:ℝ)+1)-1
    have hy : y+1 = (N:ℝ)-s-(i:ℝ)-1 := by dsimp [y]; ring
    have hs : |window N y - window N ((N:ℝ)-s-(i:ℝ)-1)| ≤ Real.pi/N := by
      rw [abs_sub_comm, ← hy]
      exact window_step N y
    calc
      _ ≤ 2*(Real.pi/N) := prod_step _ _ _ _ _ (window_abs ..) (window_abs ..)
        (window_step N ((i:ℝ)+1)) hs
      _ = _ := by ring

private def boundedMom (F : ℝ → ℂ) (N : ℕ) (C : ℝ) : Prop :=
  ∀ s : ℕ, ‖moment F ((s:ℤ)-N)‖ ≤ C

private theorem boundedWave {ι : Type*} (S : Finset ι) (a : ι → ℝ) (q : ι → ℕ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hs : ∑ i ∈ S, a i = 1)
    (F : ℝ → ℂ) (hF : Continuous F) (N : ℕ) (C : ℝ) (h : boundedMom F N C) :
    boundedMom (fun t => F t * wave S a q t) N C := by
  intro s
  rw [moment_wave _ _ _ _ hF]
  calc
    _ ≤ ∑ i ∈ S, ‖(a i : ℂ) * moment F ((q i:ℤ)+((s:ℤ)-N))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, a i * C := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _ hi)]
      apply mul_le_mul_of_nonneg_left _ (ha _ hi)
      simpa only [Nat.cast_add, ← add_sub_assoc] using h (q i+s)
    _ = C := by rw [← sum_mul, hs, one_mul]

private theorem boundedAffine (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (N : ℕ) (C : ℝ) (hf : boundedMom F N C) (hg : boundedMom (fun t => F t*G t) N C) :
    boundedMom (fun t => F t*((G t-1/5)/(4/5))) N (3/2*C) := by
  have eqn : (fun t => F t*((G t-1/5)/(4/5))) =
      (fun t => ((5/4:ℝ):ℂ)*(F t*G t) - ((1/4:ℝ):ℂ)*F t) := by
    funext t; push_cast; ring
  intro s
  rw [eqn, moment_sub, moment_scale, moment_scale]
  · calc
      _ ≤ ‖((5/4:ℝ):ℂ)*moment (fun t => F t*G t) ((s:ℤ)-N)‖ +
          ‖((1/4:ℝ):ℂ)*moment F ((s:ℤ)-N)‖ := norm_sub_le _ _
      _ ≤ (5/4)*C+(1/4)*C := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        norm_num
        nlinarith [hg s, hf s]
      _ = _ := by ring
  · exact continuous_const.mul (hF.mul hG)
  · exact continuous_const.mul hF

private theorem iterBound (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (N : ℕ) (C K : ℝ)
    (step : ∀ (H : ℝ → ℂ) (D : ℝ), Continuous H → boundedMom H N D →
      boundedMom (fun t => H t * G t) N (K*D))
    (hf : boundedMom F N C) (d : ℕ) :
    boundedMom (fun t => F t * G t ^ d) N (K^d*C) := by
  induction d with
  | zero => simpa using hf
  | succ d ih =>
    have h := step (fun t => F t * G t ^ d) (K^d*C) (hF.mul (hG.pow d)) ih
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

private noncomputable def taper (L j : ℕ) : ℝ :=
  if j=1 ∨ j=L then 1/3 else if j=2 ∨ j+1=L then 2/3 else 1

private theorem taperMass (L : ℕ) (hL : 4 ≤ L) :
    ∑ i : Fin L, taper L (i.val+1) / (L-2:ℕ) = 1 := by
  let a : Fin L := ⟨0, by omega⟩
  let b : Fin L := ⟨1, by omega⟩
  let c : Fin L := ⟨L-2, by omega⟩
  let d : Fin L := ⟨L-1, by omega⟩
  have descr (i : Fin L) : taper L (i.val+1) =
      1 - (if i=a then 2/3 else 0) - (if i=b then 1/3 else 0) -
        (if i=c then 1/3 else 0) - (if i=d then 2/3 else 0) := by
    have hi := i.isLt
    simp only [taper, Fin.ext_iff, a, b, c, d]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hn : (0:ℝ) < (L-2:ℕ) := by exact_mod_cast (show 0 < L-2 by omega)
  rw [← sum_div, div_eq_iff hn.ne', one_mul]
  simp only [descr, sum_sub_distrib]
  simp [Nat.cast_sub (by omega : 2 ≤ L)]
  ring

private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x:ℂ))

private theorem phase_nat (n : ℕ) (t : ℝ) : phase (n*t) = chi n t := by
  unfold phase chi
  push_cast
  congr 1
  ring

private theorem phase_neg (n : ℕ) (t : ℝ) : phase (-(n*t)) = chi (-(n:ℤ)) t := by
  unfold phase chi
  push_cast
  congr 1
  ring

private noncomputable def weightedSpectrum (N : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N, ((a j * window N j : ℝ):ℂ) * phase (j*t)

private theorem weightedSpectrum_eq (N : ℕ) (a : ℕ → ℝ) :
    weightedSpectrum N a = wave (range N) (fun i => a (i+1)*window N (i+1)) (fun i => i+1) := by
  funext t
  unfold weightedSpectrum wave
  rw [sum_from_one]
  apply sum_congr rfl
  intro i _
  rw [phase_nat]
  push_cast
  rfl

private theorem integral_real_part (F : ℝ → ℂ) (hf : Continuous F) :
    (∫ t in (0:ℝ)..1, (F t).re) = (∫ t in (0:ℝ)..1, F t).re := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact integral_re ((hf.intervalIntegrable (μ := MeasureTheory.volume) 0 1).1)

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Taskb2a022dd5198560ba6cb4be9 : (∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     Even x1 →       have x4 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));       have x5 : ℕ → ℝ := fun (x5 : ℕ) => if x5 = (1 : ℕ) ∨ x5 = x4 then (1 / 3 : ℝ) else if x5 = (2 : ℕ) ∨ x5 + (1 : ℕ) = x4 then (2 / 3 : ℝ) else (1 : ℝ);       have x6 : ℕ → ℝ := fun (x6 : ℕ) => Real.sin (Real.pi * ↑x6 / ↑x1) ^ (2 : ℕ);       have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x7);       have x8 : (ℕ → ℝ) → ℝ → ℂ := fun (x8 : ℕ → ℝ) (x9 : ℝ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) x1, ↑(x8 x10 * x6 x10) * x7 (↑x10 * x9);       have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 : Fin x4, ↑(x5 (↑x10 + (1 : ℕ)) / ↑(x4 - (2 : ℕ))) * x7 (↑((2 : ℕ) ^ (↑x10 + (1 : ℕ))) * x9);       have x10 : ℕ → ℝ → ℂ := fun (x10 : ℕ) (x11 : ℝ) => x7 (-(↑x1 * x11)) * (x9 x11 ^ ((12 : ℕ) - x10) * ((x9 x11 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x10);       have x11 : ℝ → ℂ := x8 fun (x11 : ℕ) => ArithmeticFunction.vonMangoldt x11;       have x12 : ℝ → ℂ := x8 fun (x12 : ℕ) => (1 : ℝ);       ∀ (x13 : ℝ), (0 : ℝ) ≤ x13 → (∀ x15 ≤ x1, |∑ x17 ∈ Finset.Icc (1 : ℕ) x15, ArithmeticFunction.vonMangoldt x17 - ↑x15| ≤ x13) → ∀ (x16 : ℕ), (7 : ℕ) ≤ x16 → x16 ≤ (10 : ℕ) → (-1000 : ℝ) * x13 ≤ ∫ (x19 : ℝ) in (0 : ℝ)..(1 : ℝ), ((2 : ℂ) * (x11 x19 - x12 x19) * x12 x19 * x10 x16 x19).re) := by
  intro N hlarge _
  dsimp only
  intro B hB hprefix d _ hd
  let L := Nat.log 2 (101*N/800)
  have hN : 0 < N := by omega
  have hL : 4 ≤ L := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num at hlarge ⊢
    omega
  let a (i : Fin L) := taper L (i.val+1) / (L-2:ℕ)
  let q (i : Fin L) := 2^(i.val+1)
  let G := wave univ a q
  let T (t : ℝ) := (G t - 1/5)/(4/5)
  let v (i : ℕ) := ArithmeticFunction.vonMangoldt (i+1) - 1
  let U := wave (range N) (fun i => window N (i+1)) (fun i => i+1)
  let D := wave (range N) (fun i => v i*window N (i+1)) (fun i => i+1)
  let F (t : ℝ) := U t*D t
  have hG : Continuous G := continuous_wave ..
  have hT : Continuous T := by dsimp [T]; fun_prop
  have hF : Continuous F := (continuous_wave ..).mul (continuous_wave ..)
  have ha (i : Fin L) : 0 ≤ a i := by
    dsimp [a, taper]
    split_ifs <;> positivity
  have hmass : ∑ i, a i = 1 := taperMass L hL
  have step (H : ℝ → ℂ) (C : ℝ) (hH : Continuous H) (h : boundedMom H N C) :
      boundedMom (fun t => H t * G t) N C :=
    boundedWave univ a q (fun i _ => ha i) hmass H hH N C h
  have bound : boundedMom F N (8*B) := by
    intro s
    apply base_bound N s hN v B hB
    intro j hj
    have hh := hprefix j hj
    rw [sum_from_one] at hh
    simpa [v, sum_sub_distrib] using hh
  have hp := iterBound F G hF hG N (8*B) 1
    (fun H C hH h => by simpa using step H C hH h) bound (12-d)
  simp only [one_pow, one_mul] at hp
  have hpow := iterBound (fun t => F t * G t ^ (12-d)) T
    (hF.mul (hG.pow _)) hT N (8*B) (3/2)
    (fun H C hH h => boundedAffine H G hH hG N C h (step H C hH h)) hp d
  have hh := hpow 0
  simp only [Nat.cast_zero, zero_sub] at hh
  have hc : (3/2:ℝ)^d ≤ 58 :=
    (pow_le_pow_right₀ (by norm_num) hd).trans (by norm_num)
  let J (t : ℝ) := (F t * G t ^ (12-d) * T t ^ d) * chi (-(N:ℤ)) t
  have hJ : Continuous J := (((hF.mul (hG.pow _)).mul (hT.pow _)).mul (continuous_chi _))
  have hj : -(58*(8*B)) ≤ (∫ t in (0:ℝ)..1, J t).re := by
    have hl := Complex.abs_re_le_norm (moment (fun t => F t*G t^(12-d)*T t^d) (-(N:ℤ)))
    have h := (abs_le.mp (hl.trans (hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))))).1
    exact h
  have hU : weightedSpectrum N (fun _ => 1) = U := by
    rw [weightedSpectrum_eq]
    simp only [one_mul, U]
  have hD (t : ℝ) :
      weightedSpectrum N ArithmeticFunction.vonMangoldt t - weightedSpectrum N (fun _ => 1) t = D t := by
    rw [hU, weightedSpectrum_eq]
    dsimp [D, U, v, wave]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    push_cast; ring
  let G' (t : ℝ) := ∑ i : Fin L, (a i : ℂ)*phase ((q i : ℝ)*t)
  have hGG : G' = G := by funext t; simp only [G', G, wave, phase_nat]
  change -1000 * B ≤ ∫ t in (0:ℝ)..1,
    (2 * (weightedSpectrum N ArithmeticFunction.vonMangoldt t-weightedSpectrum N (fun _ => 1) t) *
      weightedSpectrum N (fun _ => 1) t *
      (phase (-(N*t)) * (G' t ^ (12-d)*((G' t - 1/5)/(4/5))^d))).re
  simp_rw [hD, hU, hGG, phase_neg]
  have he (t : ℝ) : (2 * D t * U t *
      (chi (-(N:ℤ)) t * (G t ^ (12-d)*((G t - 1/5)/(4/5))^d))).re = 2*(J t).re := by
    have e : (2:ℂ) * D t * U t *
        (chi (-(N:ℤ)) t * (G t ^ (12-d)*((G t - 1/5)/(4/5))^d)) = 2*J t := by
      dsimp only [J, F, T]
      ring
    rw [e, two_mul, Complex.add_re, two_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_real_part J hJ]
  linarith
