import Mathlib

open MeasureTheory
noncomputable section
namespace Conjectures.Cuts.FourierFbda

private def phase (u : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))
private def tone (k : ℤ) (t : ℝ) := phase ((k : ℝ)*t)

private lemma tone_add (k l : ℤ) (t : ℝ) :
    tone (k+l) t = tone k t * tone l t := by
  unfold tone phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma continuous_tone (k : ℤ) : Continuous (tone k) := by
  unfold tone phase
  fun_prop

-- Integration over one period picks out precisely the zero frequency.
private lemma mean_tone (k : ℤ) :
    (∫ t in (0:ℝ)..1, tone k t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k; simp [tone, phase]
  let c : ℂ := (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)
  have h (t : ℝ) : tone k t = Complex.exp (c * (t:ℂ)) := by
    unfold tone phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hk)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [h]
  rw [integral_exp_mul_complex hc]
  simp [hk, c, Complex.exp_int_mul_two_pi_mul_I]

private def pairSum (N : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ Finset.Icc 1 N, (w i : ℂ) * tone i t

private def conv (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 n, w i * w (n-i)

-- For a fixed i, the unique possible partner is N-L-i, and it must be positive.
private lemma diagonal (N L : ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
      if i+j+L=N then w i * w j else 0) =
       if L < N then conv w (N-L) else 0 := by
  let I := Finset.Icc 1 N
  have row (i : ℕ) (hi : i ∈ I) :
      (∑ j ∈ I, if i+j+L=N then w i * w j else 0) =
        if i < N-L then w i * w (N-L-i) else 0 := by
    have hi' := Finset.mem_Icc.mp hi
    by_cases hr : i < N-L
    · rw [ite_eq_left hr, Finset.sum_eq_single_of_mem (N-L-i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : N-L-i ∈ I)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hj
        rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hr]
      apply Finset.sum_eq_zero
      intro j hj
      have := Finset.mem_Icc.mp hj
      rw [ite_eq_right (by omega)]
  change (∑ i ∈ I, ∑ j ∈ I, _) = _
  rw [Finset.sum_congr rfl row, ← Finset.sum_filter]
  have seteq : I.filter (fun i => i < N-L) = Finset.Ico 1 (N-L) := by
    ext i; simp [I]; omega
  rw [seteq]
  by_cases h : L < N
  · simp [h, conv]
  · simp [h, Nat.sub_eq_zero_of_le (by omega : N ≤ L)]

private lemma pair_coeff (N L : ℕ) (w : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, pairSum N w t ^ 2 * tone (-(N:ℤ)) t * tone L t) =
      ((if L < N then conv w (N-L) else 0 : ℝ) : ℂ) := by
  let I := Finset.Icc 1 N
  let term := fun (i j : ℕ) (t : ℝ) =>
    ((w i : ℂ) * (w j : ℂ)) * tone ((i:ℤ)+j-N+L) t
  have ct (i j : ℕ) : Continuous (term i j) :=
    continuous_const.mul (continuous_tone _)
  have pt (t : ℝ) : pairSum N w t ^ 2 * tone (-(N:ℤ)) t * tone L t =
      ∑ i ∈ I, ∑ j ∈ I, term i j t := by
    simp only [pairSum, I, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term]
    simp only [sub_eq_add_neg, tone_add]
    ring
  simp_rw [pt]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum I (fun j _ => ct i j)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => (ct _ j).intervalIntegrable _ _)]
  rw [← diagonal N L w]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [term]
  rw [intervalIntegral.integral_const_mul, mean_tone]
  by_cases h : i+j+L=N
  · simp [h, show (i:ℤ)+j-N+L=0 by omega]
  · simp [h, show (i:ℤ)+j-N+L≠0 by omega]

private def packet {K : ℕ} (v : Fin K → ℝ) (q : Fin K → ℕ) (t : ℝ) : ℂ :=
  ∑ i, (v i : ℂ) * tone (q i) t

private def shift {K m : ℕ} (q : Fin K → ℕ) (f : Fin m → Fin K) : ℕ := ∑ i, q (f i)
private def weight {K m : ℕ} (v : Fin K → ℝ) (f : Fin m → Fin K) : ℝ := ∏ i, v (f i)

private lemma prod_tone {ι : Type*} (s : Finset ι) (q : ι → ℕ) (t : ℝ) :
    (∏ i ∈ s, tone (q i) t) = tone ((∑ i ∈ s, q i : ℕ) : ℤ) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tone, phase]
  | insert i s hi ih => simp [hi, ih, tone_add]

-- Each ordered tuple gives one term, including the empty tuple when m = 0.
private lemma packet_pow {K : ℕ} (v : Fin K → ℝ) (q : Fin K → ℕ) (m : ℕ) (t : ℝ) :
    packet v q t ^ m =
    ∑ f : Fin m → Fin K, (weight v f : ℂ) * tone (shift q f) t := by
  unfold packet
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, prod_tone]
  simp [weight, shift]

private def binCoeff (d j : ℕ) : ℝ :=
  (d.choose j : ℝ) * (-1/5 : ℝ)^j / (4/5 : ℝ)^d

-- Choosing j constant factors leaves (12-d)+(d-j) copies of z.
private lemma bin_expand (z : ℂ) (d : ℕ) (hd : d ≤ 12) :
    z^(12-d) * ((z-1/5)/(4/5))^d =
      ∑ j ∈ Finset.range (d+1), (binCoeff d j : ℂ) * z^(12-j) := by
  rw [div_pow, show z - 1/5 = (-1/5)+z by ring, add_pow, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [show 12-j = (12-d)+(d-j) by omega, pow_add]
  unfold binCoeff
  push_cast
  ring

private def base (N : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  pairSum N w t ^ 2 * tone (-(N:ℤ)) t

private lemma continuous_base (N : ℕ) (w : ℕ → ℝ) : Continuous (base N w) := by
  unfold base pairSum
  exact ((continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_tone _))).pow 2).mul
    (continuous_tone _)

private lemma continuous_packet {K : ℕ} (v : Fin K → ℝ) (q : Fin K → ℕ) :
    Continuous (packet v q) := by
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_tone _))

private def shifted {K : ℕ} (N m : ℕ) (w : ℕ → ℝ) (v : Fin K → ℝ) (q : Fin K → ℕ) : ℝ :=
  ∑ f : Fin m → Fin K, weight v f * if shift q f < N then conv w (N-shift q f) else 0

private lemma shifted_coeff {K : ℕ} (N m : ℕ) (w : ℕ → ℝ) (v : Fin K → ℝ) (q : Fin K → ℕ) :
    (∫ t in (0:ℝ)..1, base N w t * packet v q t ^ m) = (shifted N m w v q : ℂ) := by
  simp_rw [packet_pow, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (f := fun (f : Fin m → Fin K) t => base N w t * ((weight v f : ℂ) * tone (shift q f) t)) (fun f _ =>
    ((continuous_base N w).mul (continuous_const.mul (continuous_tone _))).intervalIntegrable _ _)]
  unfold shifted
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [show (fun t => base N w t * ((weight v f : ℂ) * tone (shift q f) t)) =
      fun t => (weight v f : ℂ) * (base N w t * tone (shift q f) t) by funext t; ring]
  rw [intervalIntegral.integral_const_mul]
  change (weight v f : ℂ) * (∫ t in (0:ℝ)..1,
    pairSum N w t ^ 2 * tone (-(N:ℤ)) t * tone (shift q f) t) = _
  rw [pair_coeff]

private lemma full {K : ℕ} (N d : ℕ) (hd : d ≤ 12)
    (w : ℕ → ℝ) (v : Fin K → ℝ) (q : Fin K → ℕ) :
    (∑ j ∈ Finset.range (d+1), binCoeff d j * shifted N (12-j) w v q) =
    ∫ t in (0:ℝ)..1, (base N w t * (packet v q t ^ (12-d) *
      ((packet v q t-1/5)/(4/5))^d)).re := by
  let g (t : ℝ) := base N w t * (packet v q t ^ (12-d) * ((packet v q t-1/5)/(4/5))^d)
  have hg : Continuous g := (continuous_base N w).mul (((continuous_packet v q).pow _).mul
    ((((continuous_packet v q).sub continuous_const).div_const _).pow _))
  have hC : (∫ t in (0:ℝ)..1, g t) =
      ((∑ j ∈ Finset.range (d+1), binCoeff d j * shifted N (12-j) w v q : ℝ) : ℂ) := by
    dsimp only [g]
    simp_rw [bin_expand _ d hd, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum
      (f := fun j t => base N w t * ((binCoeff d j : ℂ) * packet v q t ^ (12-j))) (fun j _ => ((continuous_base N w).mul
      (continuous_const.mul ((continuous_packet v q).pow _))).intervalIntegrable _ _)]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun t => base N w t * ((binCoeff d j : ℂ) * packet v q t ^ (12-j))) =
        fun t => (binCoeff d j : ℂ) * (base N w t * packet v q t ^ (12-j)) by funext t; ring]
    rw [intervalIntegral.integral_const_mul, shifted_coeff]
  change _ = ∫ t in (0:ℝ)..1, (g t).re
  have realPart := Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume) 0 1)
  exact ((by simpa using congrArg Complex.re hC.symm) : _ = (∫ t in (0:ℝ)..1, g t).re).trans realPart.symm

end Conjectures.Cuts.FourierFbda

open Conjectures.Cuts.FourierFbda in
theorem Conjectures.Cuts.Taskfbda245b3cb3fdbb79eaf1d4 : (∀ (x1 x2 : ℕ),   x2 ≤ (12 : ℕ) →     have x4 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));     have x5 : ℝ := ↑(x4 - (2 : ℕ));     have x6 : ℕ → ℝ := fun (x6 : ℕ) => if x6 = (1 : ℕ) ∨ x6 = x4 then (1 / 3 : ℝ) else if x6 = (2 : ℕ) ∨ x6 + (1 : ℕ) = x4 then (2 / 3 : ℝ) else (1 : ℝ);     have x7 : ℕ → ℝ := fun (x7 : ℕ) => ArithmeticFunction.vonMangoldt x7;     have x8 : ℕ → ℝ := fun (x8 : ℕ) => Real.sin (Real.pi * ↑x8 / ↑x1) ^ (2 : ℕ);     have x9 : ℕ → ℝ := fun (x9 : ℕ) => ∑ x10 ∈ Finset.Ico (1 : ℕ) x9, x7 x10 * x7 (x9 - x10) * x8 x10 * x8 (x9 - x10);     have x10 : ℕ → ℝ := fun (x10 : ℕ) => ↑(x2.choose x10) * (-1 / 5 : ℝ) ^ x10 / (4 / 5 : ℝ) ^ x2;     have x11 : ℝ := ∑ x11 ∈ Finset.range (x2 + (1 : ℕ)), x10 x11 * ∑ x12 : Fin ((12 : ℕ) - x11) → Fin x4, (∏ x13 : Fin ((12 : ℕ) - x11), x6 (↑(x12 x13) + (1 : ℕ)) / x5) * if ∑ x13 : Fin ((12 : ℕ) - x11), (2 : ℕ) ^ (↑(x12 x13) + (1 : ℕ)) < x1 then x9 (x1 - ∑ x13 : Fin ((12 : ℕ) - x11), (2 : ℕ) ^ (↑(x12 x13) + (1 : ℕ))) else (0 : ℝ);     have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x12);     have x13 : ℝ → ℂ := fun (x13 : ℝ) => ∑ x14 ∈ Finset.Icc (1 : ℕ) x1, ↑(x7 x14 * x8 x14) * x12 (↑x14 * x13);     have x14 : ℝ → ℂ := fun (x14 : ℝ) => ∑ x15 : Fin x4, ↑(x6 (↑x15 + (1 : ℕ)) / x5) * x12 (↑((2 : ℕ) ^ (↑x15 + (1 : ℕ))) * x14);     x11 = ∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x13 x15 ^ (2 : ℕ) * x12 (-(↑x1 * x15)) * (x14 x15 ^ ((12 : ℕ) - x2) * ((x14 x15 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x2)).re) := by
  intro N d hd K denom raw Λ s originalConv coeff total E S G
  let w (i : ℕ) := Λ i * s i
  let v (i : Fin K) := raw (i.val+1)/denom
  let q (i : Fin K) := 2^(i.val+1)
  have hc (n : ℕ) : originalConv n = conv w n := by
    dsimp only [originalConv, conv, w]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hS (t : ℝ) : S t = pairSum N w t := by
    simp only [S, pairSum, w, tone, E, phase, Int.cast_natCast]
  have hG (t : ℝ) : G t = packet v q t := by
    simp only [G, packet, v, q, tone, E, phase, Int.cast_natCast]
  have hn (t : ℝ) : E (-(↑N*t)) = tone (-(N:ℤ)) t := by
    simp [E, phase, tone]
  dsimp only [total]
  simp_rw [hc, hS, hG, hn]
  exact full N d hd w v q
