import Mathlib
import Conjectures.Goldbach.ReciprocalChordSum

namespace GoldbachRationalProgressionCap

open Finset
open scoped Classical

noncomputable def phase (y : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)

noncomputable def cap (H y : ℝ) : ℝ :=
  if phase y = 1 then H else min H (2 / ‖1 - phase y‖)

private theorem phase_mul_nat (y : ℝ) (k : ℕ) :
    phase ((k : ℝ) * y) = phase y ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem norm_phase (y : ℝ) : ‖phase y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)

private theorem primitive_phase {q r : ℕ} (hq : 0 < q) (hr : r.Coprime q) :
    IsPrimitiveRoot (phase ((r : ℝ) / q)) q := by
  unfold phase
  push_cast
  rw [show 2 * (Real.pi : ℂ) * ((r : ℂ) / q) * Complex.I =
    2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) / q) by ring]
  exact Complex.isPrimitiveRoot_exp_of_coprime r q hq.ne' hr

-- Reindex nonzero multiples as in the accepted prime-modulus progression bound.
private theorem progression_reindex {N d : ℕ} (hN : 2 ≤ N) (hd : 0 < d)
    (f : ℕ → ℂ) :
    (∑ k ∈ range ((N - 1) / d), f (d * (k + 1))) =
      ∑ m ∈ (range N).filter (fun m => d ∈ m.divisors), f m := by
  apply sum_bij (fun k _ => d * (k + 1))
  · intro k hk
    have hk' : k + 1 ≤ (N - 1) / d := mem_range.mp hk
    have hb := (Nat.le_div_iff_mul_le hd).mp hk'
    have hp : 0 < d * (k + 1) := Nat.mul_pos hd (by omega)
    refine mem_filter.mpr ⟨mem_range.mpr ?_,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hp.ne'⟩⟩
    rw [Nat.mul_comm] at hb
    omega
  · intro k _ j _ he
    have := Nat.eq_of_mul_eq_mul_left hd he
    omega
  · intro m hm
    obtain ⟨hmN, hmD⟩ := mem_filter.mp hm
    obtain ⟨⟨v, rfl⟩, hm0⟩ := Nat.mem_divisors.mp hmD
    cases v with
    | zero => simp at hm0
    | succ k =>
      refine ⟨k, mem_range.mpr ?_, rfl⟩
      change k + 1 ≤ (N - 1) / d
      apply (Nat.le_div_iff_mul_le hd).mpr
      have hb := mem_range.mp hmN
      rw [Nat.mul_comm] at hb
      omega
  · intro k _
    rfl

private theorem norm_geometric_shift {z : ℂ} (hu : ‖z‖ = 1) (L : ℕ) :
    ‖∑ k ∈ range L, z ^ (k + 1)‖ = ‖∑ k ∈ range L, z ^ k‖ := by
  have hshift :
      (∑ k ∈ range L, z ^ (k + 1)) = (∑ k ∈ range L, z ^ k) * z := by
    simp only [sum_mul, pow_succ]
  rw [hshift, norm_mul, hu, mul_one]

private theorem geometric_period_bound {z : ℂ} {q : ℕ} (hq : 0 < q) (hz : z ^ q = 1)
    (hne : z ≠ 1) (hu : ‖z‖ = 1) (L : ℕ) :
    ‖∑ k ∈ range L, z ^ (k + 1)‖ ≤ (q : ℝ) := by
  let R := Nat.mod L q
  have hp : z ^ L = z ^ R := by
    calc
      z ^ L = z ^ (R + q * (L / q)) := congrArg (z ^ ·) (Nat.mod_add_div L q).symm
      _ = z ^ R := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
  have heq : (∑ k ∈ range L, z ^ k) = ∑ k ∈ range R, z ^ k := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, geom_sum_mul, hp]
  calc
    _ = ‖∑ k ∈ range R, z ^ k‖ := by rw [norm_geometric_shift hu, heq]
    _ ≤ ∑ k ∈ range R, ‖z ^ k‖ := norm_sum_le _ _
    _ = (R : ℝ) := by simp [norm_pow, hu]
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt L hq).le

private theorem geometric_denominator_bound {z : ℂ} (hne : z ≠ 1) (hu : ‖z‖ = 1)
    (L : ℕ) : ‖∑ k ∈ range L, z ^ (k + 1)‖ ≤ 2 / ‖1 - z‖ := by
  have hden : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  apply (le_div_iff₀ hden).2
  rw [norm_geometric_shift hu, ← norm_mul, geom_sum_mul_neg]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖z ^ L‖ := norm_sub_le _ _
    _ = (2 : ℝ) := by simp [norm_pow, hu]; norm_num

/-- At a reduced rational frequency the progression is bounded by the geometric cap. -/
theorem norm_progression_le_cap {N d q r : ℕ} (hN : 2 ≤ N) (hd : 0 < d) (hq : 0 < q)
    (hsize : N ≤ 4 * q ^ 2) (hr : r.Coprime q) :
    ‖∑ m ∈ range N with d ∈ m.divisors, phase ((m : ℝ) * ((r : ℝ) / q))‖ ≤
      cap (4 * (q : ℝ)) ((d : ℝ) * ((r : ℝ) / q)) := by
  let y : ℝ := (d : ℝ) * ((r : ℝ) / q)
  let z := phase y
  let L := (N - 1) / d
  have hphase (k : ℕ) :
      phase (((d * k : ℕ) : ℝ) * ((r : ℝ) / q)) = z ^ k := by
    rw [show (((d * k : ℕ) : ℝ) * ((r : ℝ) / q)) = (k : ℝ) * y by
      dsimp [y]
      push_cast
      ring]
    exact phase_mul_nat y k
  have hsum :
      (∑ m ∈ (range N).filter (fun m => d ∈ m.divisors), phase ((m : ℝ) * ((r : ℝ) / q))) =
        ∑ k ∈ range L, z ^ (k + 1) := by
    rw [← progression_reindex hN hd]
    simp only [hphase, L]
  change ‖∑ m ∈ (range N).filter (fun m => d ∈ m.divisors),
    phase ((m : ℝ) * ((r : ℝ) / q))‖ ≤ cap (4 * (q : ℝ)) y
  rw [hsum]
  have hzEq : z = (phase ((r : ℝ) / q)) ^ d := phase_mul_nat _ d
  have hBase := primitive_phase hq hr
  have hu : ‖z‖ = 1 := norm_phase y
  by_cases hOne : z = 1
  · have hdvd : q ∣ d := hBase.dvd_of_pow_eq_one d (by rwa [← hzEq])
    have hL : L ≤ 4 * q := by
      apply Nat.le_of_mul_le_mul_right _ hq
      calc
        L * q ≤ L * d := Nat.mul_le_mul_left L (Nat.le_of_dvd hd hdvd)
        _ ≤ N - 1 := Nat.div_mul_le_self _ _
        _ ≤ N := Nat.sub_le _ _
        _ ≤ 4 * q ^ 2 := hsize
        _ = (4 * q) * q := by ring
    have hLreal : (L : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast hL
    rw [cap, ite_eq_left (show phase y = 1 from hOne)]
    simpa [hOne] using hLreal
  · have hz : z ^ q = 1 := by
      rw [hzEq, ← pow_mul, Nat.mul_comm d q, pow_mul, hBase.pow_eq_one, one_pow]
    rw [cap, ite_eq_right (show phase y ≠ 1 from hOne)]
    refine le_min ?_ (geometric_denominator_bound hOne hu L)
    have hqReal : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    exact (geometric_period_bound hq hz hOne hu L).trans (by linarith)

end GoldbachRationalProgressionCap

namespace GoldbachReciprocalChordBlocks

noncomputable def E (y : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)

noncomputable def cap (H y : ℝ) : ℝ :=
  if E y = 1 then H else min H (2 / ‖1 - E y‖)

private lemma cap_nonneg {H : ℝ} (hH : 0 ≤ H) (y : ℝ) : 0 ≤ cap H y := by
  unfold cap
  split
  · exact hH
  · exact le_min hH (div_nonneg (by norm_num) (norm_nonneg _))

/-- A bound on every block of length q extends to the whole initial interval. -/
theorem sum_Icc_cap_le {q : ℕ} (hq : 0 < q) {t H C : ℝ} (hH : 0 ≤ H)
    (hBlocks : ∀ u : ℝ, (∑ r ∈ Finset.range q, cap H (u + (r : ℝ) * t)) ≤ C)
    (D : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, cap H ((d : ℝ) * t)) ≤ ((D / q + 1 : ℕ) : ℝ) * C := by
  let A := Finset.Icc 1 D
  let K := Finset.range (D / q + 1)
  let R := Finset.range q
  let index (d : ℕ) : ℕ × ℕ := (d / q, Nat.mod d q)
  let W (p : ℕ × ℕ) : ℝ := cap H ((q : ℝ) * (p.1 : ℝ) * t + (p.2 : ℝ) * t)
  have hinj : Set.InjOn index (A : Set ℕ) := by
    intro d _ e _ h
    have hQ : d / q = e / q := congrArg Prod.fst h
    have hR : Nat.mod d q = Nat.mod e q := congrArg Prod.snd h
    calc
      d = q * (d / q) + Nat.mod d q := (Nat.div_add_mod d q).symm
      _ = q * (e / q) + Nat.mod e q := by rw [hQ, hR]
      _ = e := Nat.div_add_mod e q
  have hindex : A.image index ⊆ K ×ˢ R := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
    have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdD)),
      Finset.mem_range.mpr (Nat.mod_lt d hq)⟩
  have hvalue (d : ℕ) : cap H ((d : ℝ) * t) = W (index d) := by
    have hd := Nat.div_add_mod d q
    have hdR : (q : ℝ) * ((d / q : ℕ) : ℝ) + (Nat.mod d q : ℝ) = (d : ℝ) := by
      exact_mod_cast hd
    change _ = cap H ((q : ℝ) * ((d / q : ℕ) : ℝ) * t + (Nat.mod d q : ℝ) * t)
    rw [← add_mul, hdR]
  change (∑ d ∈ A, cap H ((d : ℝ) * t)) ≤ _
  calc
    _ ≤ ∑ p ∈ K ×ˢ R, W p :=
      Finset.sum_le_sum_of_injOn index hinj hindex (fun d _ => (hvalue d).le)
        (fun _ _ _ => cap_nonneg hH _)
    _ = ∑ k ∈ K, ∑ r ∈ R, cap H ((q : ℝ) * (k : ℝ) * t + (r : ℝ) * t) :=
      Finset.sum_product K R W
    _ ≤ ∑ _ ∈ K, C := Finset.sum_le_sum (fun k _ => hBlocks ((q : ℝ) * (k : ℝ) * t))
    _ = _ := by simp [K]

end GoldbachReciprocalChordBlocks

namespace GoldbachDivisorTypeI

open Finset

noncomputable def phase (y : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)

noncomputable def cap (H y : ℝ) : ℝ :=
  if phase y = 1 then H else min H (2 / ‖1 - phase y‖)

noncomputable def weight (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)

/-- The divisor expansion restricted to an arbitrary part of the first D divisors. -/
noncomputable def divisorPart (N D : ℕ) (keep : ℕ → Prop) [DecidablePred keep]
    (x : ℝ) : ℂ :=
  ∑ m ∈ range N,
    ((∑ d ∈ m.divisors.filter (fun d => d ≤ D ∧ keep d), weight d : ℝ) : ℂ) *
      phase ((m : ℝ) * x)

/-- Swap the divisor sum and the original sum without altering the cutoff. -/
theorem divisorPart_eq_progressions (N D : ℕ) (keep : ℕ → Prop) [DecidablePred keep]
    (x : ℝ) :
    divisorPart N D keep x =
      ∑ d ∈ (Icc 1 D).filter keep,
        (weight d : ℂ) * ∑ m ∈ (range N).filter (fun m => d ∈ m.divisors),
          phase ((m : ℝ) * x) := by
  classical
  let support := (Icc 1 D).filter keep
  unfold divisorPart
  calc
    _ = ∑ m ∈ range N, ∑ d ∈ support,
        if d ∈ m.divisors then (weight d : ℂ) * phase ((m : ℝ) * x) else 0 := by
      apply sum_congr rfl
      intro m _
      have sets : (m.divisors.filter (fun d => d ≤ D ∧ keep d)) =
          support.filter (fun d => d ∈ m.divisors) := by
        ext d
        simp only [support, mem_filter, mem_Icc]
        constructor
        · rintro ⟨hd, hD, hk⟩
          exact ⟨⟨⟨Nat.pos_of_mem_divisors hd, hD⟩, hk⟩, hd⟩
        · rintro ⟨⟨⟨_, hD⟩, hk⟩, hd⟩
          exact ⟨hd, hD, hk⟩
      rw [sets, Complex.ofReal_sum, sum_mul, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      simp only [mul_sum, sum_filter, mul_ite, mul_zero]

/-- Pointwise geometric caps and their block average control the divisor
part uniformly in the divisor cutoff and in any additional restriction. -/
theorem divisorPart_le_of_chord_bounds {N D q r : ℕ}
    (hN : 2 ≤ N) (hD : D ≤ N) (hq : 0 < q)
    (keep : ℕ → Prop) [DecidablePred keep]
    (hGeom : ∀ d ∈ Icc 1 D,
      ‖∑ m ∈ (range N).filter (fun m => d ∈ m.divisors),
        phase ((m : ℝ) * ((r : ℝ) / q))‖
        ≤ cap (4 * (q : ℝ)) ((d : ℝ) * ((r : ℝ) / q)))
    (hBlocks : (∑ d ∈ Icc 1 D, cap (4 * (q : ℝ)) ((d : ℝ) * ((r : ℝ) / q))) ≤
      ((D / q + 1 : ℕ) : ℝ) * (6 * (4 * (q : ℝ) + (q : ℝ) * Real.log (2 * (q : ℝ))))) :
    ‖divisorPart N D keep ((r : ℝ) / q)‖ ≤
      6 * ((D : ℝ) + (q : ℝ)) * (4 + Real.log (2 * (q : ℝ))) * Real.log (N : ℝ) := by
  classical
  let x := (r : ℝ) / q
  let support := (Icc 1 D).filter keep
  let G (d : ℕ) := ∑ m ∈ (range N).filter (fun m => d ∈ m.divisors),
    phase ((m : ℝ) * x)
  let C (d : ℕ) := cap (4 * (q : ℝ)) ((d : ℝ) * x)
  have hLogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hLogQ : 0 ≤ Real.log (2 * (q : ℝ)) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact Real.log_nonneg (by linarith)
  have hC (d : ℕ) : 0 ≤ C d := by
    dsimp [C, cap]
    split
    · positivity
    · exact le_min (by positivity) (by positivity)
  have hWeight (d : ℕ) (hd : d ∈ Icc 1 D) : ‖(weight d : ℂ)‖ ≤ Real.log (N : ℝ) := by
    obtain ⟨hd1, hdD⟩ := mem_Icc.mp hd
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hMu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    dsimp only [weight]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hd1R)]
    calc
      _ ≤ 1 * Real.log (d : ℝ) := mul_le_mul_of_nonneg_right hMu (Real.log_nonneg hd1R)
      _ ≤ _ := by
        rw [one_mul]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hdD.trans hD)
  have hCard : ((D / q + 1 : ℕ) : ℝ) * (q : ℝ) ≤ (D : ℝ) + (q : ℝ) := by
    have hNat : (D / q + 1) * q ≤ D + q := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self D q) q
    exact_mod_cast hNat
  change ‖divisorPart N D keep x‖ ≤ _
  rw [divisorPart_eq_progressions]
  change ‖∑ d ∈ support, (weight d : ℂ) * G d‖ ≤ _
  calc
    _ ≤ ∑ d ∈ support, ‖(weight d : ℂ) * G d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ support, Real.log (N : ℝ) * C d := by
      apply sum_le_sum
      intro d hd
      have hd' := (mem_filter.mp hd).1
      rw [norm_mul]
      exact mul_le_mul (hWeight d hd') (hGeom d hd') (norm_nonneg _) hLogN
    _ ≤ ∑ d ∈ Icc 1 D, Real.log (N : ℝ) * C d := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro d _ _
      exact mul_nonneg hLogN (hC d)
    _ = Real.log (N : ℝ) * ∑ d ∈ Icc 1 D, C d := by rw [mul_sum]
    _ ≤ Real.log (N : ℝ) * (((D / q + 1 : ℕ) : ℝ) *
        (6 * (4 * (q : ℝ) + (q : ℝ) * Real.log (2 * (q : ℝ))))) :=
      mul_le_mul_of_nonneg_left hBlocks hLogN
    _ = 6 * (((D / q + 1 : ℕ) : ℝ) * (q : ℝ)) *
        (4 + Real.log (2 * (q : ℝ))) * Real.log (N : ℝ) := by ring
    _ ≤ _ := by gcongr

end GoldbachDivisorTypeI

namespace GoldbachTypeILogBudget

open Filter

/-- The two logarithmic factors fit within the exponent difference between
the enlarged Type I divisor cutoff and its pointwise norm budget. -/
theorem eventually_log_budget :
    ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N → ∀ D q : ℕ,
      D ≤ ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊ → 0 < q → q ≤ N.sqrt →
        6 * ((D : ℝ) + q) * (4 + Real.log (2 * (q : ℝ))) * Real.log N ≤
          (N : ℝ) ^ (17 / 24 : ℝ) := by
  have hLittle : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ)‖ ≤ (1 / 9 : ℝ) * ‖(N : ℝ) ^ (1 / 48 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 48)).bound
        (by norm_num : (0 : ℝ) < 1 / 9))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hLittle
  refine ⟨max 3 T, ?_⟩
  intro N hNT hN D q hD hq hqN
  let x : ℝ := N
  let L := Real.log x
  let A := x ^ (2 / 3 : ℝ)
  change 6 * ((D : ℝ) + q) * (4 + Real.log (2 * (q : ℝ))) * L ≤ x ^ (17 / 24 : ℝ)
  have hx1 : 1 ≤ x := by
    change (1 : ℝ) ≤ (N : ℝ)
    exact_mod_cast (show 1 ≤ N by omega)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hA0 : 0 ≤ A := Real.rpow_nonneg hx0.le _
  have hx3 : 3 ≤ x := by
    change (3 : ℝ) ≤ (N : ℝ)
    exact_mod_cast ((le_max_left 3 T).trans hNT)
  have hL1 : 1 ≤ L := by
    have he : Real.exp 1 ≤ x := Real.exp_one_lt_three.le.trans hx3
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hL0 : 0 ≤ L := by linarith only [hL1]
  have hD' : (D : ℝ) ≤ A := by
    have hd : (D : ℝ) ≤ (⌊A⌋₊ : ℝ) := by exact_mod_cast hD
    exact hd.trans (Nat.floor_le hA0)
  have hqA : (q : ℝ) ≤ A := by
    have h1 : (q : ℝ) ≤ (N.sqrt : ℝ) := by exact_mod_cast hqN
    have h2 : (N.sqrt : ℝ) ≤ Real.sqrt x := Real.nat_sqrt_le_real_sqrt
    calc
      _ ≤ Real.sqrt x := h1.trans h2
      _ = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hqX : (q : ℝ) ≤ x := by
    change (q : ℝ) ≤ (N : ℝ)
    exact_mod_cast (hqN.trans (Nat.sqrt_le_self N))
  have hL2 : Real.log (2 : ℝ) ≤ 1 := by
    simpa only [Real.log_exp] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two.le
  have hfactor : 4 + Real.log (2 * (q : ℝ)) ≤ 6 * L := by
    rw [Real.log_mul (by norm_num) hq0.ne']
    have hl : Real.log (q : ℝ) ≤ L := Real.log_le_log hq0 hqX
    linarith only [hL1, hL2, hl]
  have hfactor0 : 0 ≤ 4 + Real.log (2 * (q : ℝ)) := by
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (q : ℝ) by linarith only [hq1])
    linarith only [hl]
  have hLbound : L ≤ (1 / 9 : ℝ) * x ^ (1 / 48 : ℝ) := by
    have hT' : T ≤ N := (le_max_right 3 T).trans hNT
    have hLog : 0 ≤ Real.log (N : ℝ) := hL0
    have hPow : 0 ≤ (N : ℝ) ^ (1 / 48 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hLog, abs_of_nonneg hPow] using hT N hT'
  have hLsq : L ^ 2 ≤ (1 / 81 : ℝ) * x ^ (1 / 24 : ℝ) := by
    have hp : (x ^ (1 / 48 : ℝ)) ^ 2 = x ^ (1 / 24 : ℝ) := by
      rw [sq, ← Real.rpow_add hx0]
      congr 1
      norm_num
    calc
      _ ≤ ((1 / 9 : ℝ) * x ^ (1 / 48 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hL0 hLbound 2
      _ = _ := by rw [mul_pow, hp]; norm_num
  calc
    _ ≤ 6 * (2 * A) * (6 * L) * L := by
      have hadd : (D : ℝ) + q ≤ 2 * A := by linarith only [hD', hqA]
      have hadd' : 6 * ((D : ℝ) + q) ≤ 6 * (2 * A) :=
        mul_le_mul_of_nonneg_left hadd (by norm_num)
      have hmul : 6 * ((D : ℝ) + q) * (4 + Real.log (2 * (q : ℝ))) ≤
          6 * (2 * A) * (6 * L) :=
        mul_le_mul hadd' hfactor hfactor0 (by positivity)
      exact mul_le_mul_of_nonneg_right hmul hL0
    _ = 72 * A * L ^ 2 := by ring
    _ ≤ 72 * A * ((1 / 81 : ℝ) * x ^ (1 / 24 : ℝ)) :=
      mul_le_mul_of_nonneg_left hLsq (by positivity)
    _ = (72 / 81 : ℝ) * x ^ (17 / 24 : ℝ) := by
      change 72 * x ^ (2 / 3 : ℝ) * ((1 / 81 : ℝ) * x ^ (1 / 24 : ℝ)) = _
      have hp : x ^ (2 / 3 : ℝ) * x ^ (1 / 24 : ℝ) = x ^ (17 / 24 : ℝ) := by
        rw [← Real.rpow_add hx0]
        congr 1
        norm_num
      rw [← hp]
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) (by norm_num)

end GoldbachTypeILogBudget

namespace GoldbachTypeIApplication

/-- Uniform Type I estimate at an exact reduced rational point. -/
theorem uniform_bound {N D q r : ℕ} (hN : 2 ≤ N) (hD : D ≤ N)
    (hq : 0 < q) (hSize : N ≤ 4 * q ^ 2) (hr : r.Coprime q)
    (keep : ℕ → Prop) [DecidablePred keep] :
    ‖GoldbachDivisorTypeI.divisorPart N D keep ((r : ℝ) / q)‖ ≤
      6 * ((D : ℝ) + (q : ℝ)) * (4 + Real.log (2 * (q : ℝ))) * Real.log (N : ℝ) := by
  let t : ℝ := (r : ℝ) / q
  have hH : 0 ≤ (4 * (q : ℝ)) := by positivity
  have hApprox : |t - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    dsimp [t]
    rw [sub_self, abs_zero]
    positivity
  have hBlock (u : ℝ) :
      (∑ d ∈ Finset.range q, GoldbachReciprocalChordBlocks.cap (4 * (q : ℝ))
        (u + (d : ℝ) * t)) ≤ 6 * (4 * (q : ℝ) + (q : ℝ) * Real.log (2 * (q : ℝ))) :=
    Conjectures.Goldbach.ReciprocalChordSum r q t u (4 * (q : ℝ)) hq hr hH hApprox
  apply GoldbachDivisorTypeI.divisorPart_le_of_chord_bounds hN hD hq keep
  · intro d hd
    exact GoldbachRationalProgressionCap.norm_progression_le_cap hN
      (Finset.mem_Icc.mp hd).1 hq hSize hr
  · exact GoldbachReciprocalChordBlocks.sum_Icc_cap_le hq hH hBlock D

/-- The middle divisor band fits the existing pointwise Type I budget. -/
theorem eventual_middle :
    ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N →
      ∀ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2),
      ∀ r : ℕ, r < q → r.Coprime q →
        ‖GoldbachDivisorTypeI.divisorPart N ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊
          (fun d => ¬ d ^ 6 ≤ N) ((r : ℝ) / q)‖ ≤ (N : ℝ) ^ (17 / 24 : ℝ) := by
  obtain ⟨T, hT⟩ := GoldbachTypeILogBudget.eventually_log_budget
  refine ⟨T, ?_⟩
  intro N hNT hN q hq r _ hr
  obtain ⟨hqRange, _, hSize⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq2, hqN⟩ := Finset.mem_Icc.mp hqRange
  have hqPos : 0 < q := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let D := ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊
  have hPower : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hDR : (D : ℝ) ≤ (N : ℝ) := (Nat.floor_le (by positivity)).trans hPower
  have hD : D ≤ N := by exact_mod_cast hDR
  exact (uniform_bound hN hD hqPos hSize hr (fun d => ¬ d ^ 6 ≤ N)).trans
    (hT N hNT hN D q le_rfl hqPos hqN)

end GoldbachTypeIApplication

theorem Conjectures.Cuts.Task7172186e6ab10256c37f547f : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x1 : ℝ) * x2) : ℂ) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x2) : ℝ) * Real.log (↑x2 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (2 / 3 : ℝ)⌋₊; have x4 : ℕ → ℝ → ℂ := fun (x4 : ℕ) (x5 : ℝ) => ∑ x6 ∈ Finset.range x4, (↑(∑ x7 ∈ x6.divisors with x7 ≤ x3 x4 ∧ ¬x7 ^ (6 : ℕ) ≤ x4, x2 x7) : ℂ) * x1 x6 x5; ∃ (x5 : ℕ), ∀ x6 ≥ x5, (2 : ℕ) ≤ x6 → ∀ x9 ∈ {x10 ∈ Finset.Icc (2 : ℕ) x6.sqrt | Nat.Prime x10 ∧ x6 ≤ (4 : ℕ) * x10 ^ (2 : ℕ)}, ∀ x11 < x9, x11.Coprime x9 → ‖x4 x6 ((↑x11 : ℝ) / (↑x9 : ℝ))‖ ≤ (↑x6 : ℝ) ^ (17 / 24 : ℝ)) := by
  simpa only [GoldbachDivisorTypeI.divisorPart, GoldbachDivisorTypeI.weight,
    GoldbachDivisorTypeI.phase, mul_assoc] using GoldbachTypeIApplication.eventual_middle
