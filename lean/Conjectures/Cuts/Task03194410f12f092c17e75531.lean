import Conjectures.Goldbach.UnconditionalMinorFiveSixths

open Finset
open OAI.Problem337
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace RationalVaughanRemainder

noncomputable def S (N : ℕ) (r : ℚ) (f : ℕ → ℝ) : ℂ :=
  ∑ j ∈ range N, (f j : ℂ) *
    Complex.exp (((2 * Real.pi * (j : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def W (N q : ℕ) : ℝ := (N : ℝ) / Real.sqrt q + Real.sqrt ((N : ℝ) * q)

noncomputable def B (u n : ℕ) : ℝ :=
  ∑ xy ∈ n.divisorsAntidiagonal,
    (∑ d ∈ xy.1.divisors, if u < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) *
      (if u < xy.2 then ArithmeticFunction.vonMangoldt xy.2 else 0)

private theorem long_coeff (u : ℕ) :
    (fun n => (Vaughan.typeIICoefficient u * Vaughan.longPart u ArithmeticFunction.vonMangoldt) n) = B u := by
  funext n
  rw [ArithmeticFunction.mul_apply]
  simp only [B, Vaughan.typeIICoefficient, ArithmeticFunction.coe_mul_zeta_apply, Vaughan.longPart_apply]
  rfl

private theorem as_interval (N : ℕ) (hn : 0 < N) (r : ℚ) (f : ArithmeticFunction ℝ) :
    S N r f = Vaughan.weightedSum (Ioc 0 (N - 1)) (fun n => RealPhase.phase ((r : ℝ) * n)) f := by
  have hset : range N = insert 0 (Ioc 0 (N - 1)) := by
    ext n
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  unfold S Vaughan.weightedSum
  rw [hset, sum_insert (by simp)]
  simp only [f.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
  apply sum_congr rfl
  intro n _
  congr 1
  unfold RealPhase.phase
  push_cast
  ring_nf

private theorem exact_approx (r : ℚ) :
    |(r : ℝ) - (r.num : ℝ) / r.den| ≤ 1 / (r.den : ℝ) ^ 2 := by
  rw [Rat.cast_def, sub_self, abs_zero]
  positivity

private theorem mass (N : ℕ) (r : ℚ) : ‖S N r ArithmeticFunction.vonMangoldt‖ ≤ 8 * N := by
  unfold S
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  apply (Chebyshev.sum_range_vonMangoldt_le N).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private theorem q_le_width {N q : ℕ} (h : q ≤ N) : (q : ℝ) ≤ W N q := by
  have hq : (q : ℝ) ≤ N := by exact_mod_cast h
  have hs : (q : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg q)
  exact hs.trans (le_add_of_nonneg_left (by positivity))

/-- A uniform finite estimate for discarding all short terms at once.
The choice of cutoff may vary with the rational denominator. -/
theorem short_typeI_bound (N : ℕ) (hn : 2 ≤ N) (r : ℚ) (hq : r.den < N) (u : ℕ)
    (hu : (u : ℝ) ^ 2 ≤ W N r.den) :
    ‖S N r ArithmeticFunction.vonMangoldt - S N r (B u)‖ ≤
      73 * (1 + Real.log (2 * (N : ℝ))) ^ 2 * W N r.den := by
  let H := N - 1
  let w := W N r.den
  let L := 1 + Real.log (2 * (N : ℝ))
  let a (n : ℕ) := RealPhase.phase ((r : ℝ) * n)
  let sumF := Vaughan.weightedSum (Ioc 0 H) a
  have hp := Nat.pos_of_ne_zero r.den_nz
  have hH : 1 ≤ H := by dsimp [H]; omega
  have hqH : r.den ≤ H := by dsimp [H]; omega
  have hHN : (H : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr r.reduced
  have hshort := Vaughan.norm_short_vonMangoldt_sum_le H u a (fun n _ => (RealPhase.norm_phase _).le)
  have hI := VaughanHyperbolic.first_typeI_normalized_bound (r : ℝ) r.num r.den hp hcop
    (exact_approx r) H u hH hqH
  have hII := VaughanHyperbolic.second_typeI_normalized_bound (r : ℝ) r.num r.den hp hcop
    (exact_approx r) H u u hH hqH
  have hw : 0 ≤ w := by dsimp [w,W]; positivity
  have hq' : (r.den : ℝ) ≤ w := q_le_width hq.le
  have hq1 : (1 : ℝ) ≤ r.den := by exact_mod_cast hp
  have hdiv : (H : ℝ) / r.den ≤ w := by
    apply (div_le_div_of_nonneg_right hHN (Nat.cast_nonneg _)).trans
    apply le_trans _ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp))
      (Real.sqrt_le_self_iff.mpr (Or.inr hq1))
  have hu' : (u : ℝ) ≤ w :=
    (by exact_mod_cast Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) u : (u : ℝ) ≤ (u : ℝ) ^ 2).trans hu
  have hL0 : 0 ≤ 1 + Real.log (2 * (H : ℝ)) := by
    have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith [Real.log_nonneg (show 1 ≤ 2 * (H : ℝ) by linarith)]
  have hL1 : 1 ≤ L := by
    have hh : (2 : ℝ) ≤ N := by exact_mod_cast hn
    dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ 2 * (N : ℝ) by linarith)]
  have hL : 1 + Real.log (2 * (H : ℝ)) ≤ L := by
    dsimp [L]
    gcongr
  have hx : (u : ℝ) * Real.log u ≤ w := by
    rcases eq_or_ne u 0 with rfl | hpos
    · simpa using hw
    have hh := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg u), show (u : ℝ)^2 ≤ w from hu]
  have short : ‖sumF (Vaughan.shortPart u ArithmeticFunction.vonMangoldt)‖ ≤ L ^ 2 * w :=
    (hshort.trans hx).trans (le_mul_of_one_le_left hw (one_le_pow₀ hL1))
  have first : ‖sumF (Vaughan.shortPart u (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤
      48 * L ^ 2 * w := by
    apply hI.trans
    calc
      _ ≤ 16 * L ^ 2 * (3 * w) := by gcongr; linarith
      _ = _ := by ring
  have second : ‖sumF (Vaughan.typeICoefficient u u * ζ)‖ ≤ 24 * L ^ 2 * w := by
    apply hII.trans
    calc
      _ ≤ 8 * L ^ 2 * (3 * w) := by gcongr; linarith [show (u : ℝ) ^ 2 ≤ w from hu, sq (u : ℝ)]
      _ = _ := by ring
  rw [as_interval N (by omega) r, ← long_coeff u, as_interval N (by omega) r]
  rw [Vaughan.weighted_identity _ _ u u, add_sub_cancel_right]
  apply (norm_sub_le _ _).trans
  have h := norm_add_le (sumF (Vaughan.shortPart u ArithmeticFunction.vonMangoldt))
    (sumF (Vaughan.shortPart u (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log))
  change _ ≤ 73 * L ^ 2 * w
  change ‖sumF _ + sumF _‖ + ‖sumF _‖ ≤ _
  linarith

/-- No exceptional-set or primorial hypothesis is needed for removal of the
short terms. Outside the central range even the full sum fits the same budget. -/
theorem remainder_log_bound :
    ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ r : ℚ,
      let w := W N r.den
      let t := if w < (N : ℝ) ^ (4 / 5 : ℝ) then S N r (B ⌊Real.sqrt w⌋₊) else 0
      ‖S N r ArithmeticFunction.vonMangoldt - t‖ ≤ 32400 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * w := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp Vaughan.eventually_vonMangoldt_sum_log_bound
  refine ⟨K + 1, ?_⟩
  intro N hN hn r
  let H := N - 1
  let w := W N r.den
  let L := 1 + Real.log (2 * (N : ℝ))
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hH1 : 1 ≤ H := by dsimp [H]; omega
  have hHN : (H : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have hw : 0 ≤ w := by dsimp [w,W]; positivity
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ 2 * (N : ℝ) by linarith)]
  have hL4 := one_le_pow₀ hL (n := 4)
  by_cases hc : w < (N : ℝ) ^ (4 / 5 : ℝ)
  · change ‖_ - (if w < _ then _ else 0)‖ ≤ 32400 * L ^ 4 * w
    rw [ite_eq_left hc]
    have hNpow : (N : ℝ) ^ (4 / 5 : ℝ) ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (4/5 : ℝ) ≤ 1)
    have hq : r.den < N := by
      by_contra! h
      have hroot : (N : ℝ) ≤ Real.sqrt ((N : ℝ) * r.den) := by
        apply Real.le_sqrt_of_sq_le
        simpa only [pow_two] using mul_le_mul_of_nonneg_left (by exact_mod_cast h : (N : ℝ) ≤ r.den) (Nat.cast_nonneg N)
      have hwidth : Real.sqrt ((N : ℝ) * r.den) ≤ w := le_add_of_nonneg_left (by positivity)
      linarith
    have hcut : ((⌊Real.sqrt w⌋₊ : ℕ) : ℝ) ^ 2 ≤ w :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg w)) 2).trans_eq (Real.sq_sqrt hw)
    apply (short_typeI_bound N hn r hq _ hcut).trans
    apply mul_le_mul_of_nonneg_right _ hw
    change 73 * L ^ 2 ≤ 32400 * L ^ 4
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hL (by decide)) (by positivity) (by norm_num)
  · change ‖_ - (if w < _ then _ else 0)‖ ≤ 32400 * L ^ 4 * w
    rw [ite_eq_right hc, sub_zero]
    by_cases hq : r.den ≤ H
    · have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr r.reduced
      have h := hK H (by dsimp [H]; omega) r r.num r.den r.pos hcop (exact_approx r) hq
      rw [as_interval N (by omega) r]
      simp only [Vaughan.realPhase_eq_bilinear_phase]
      apply h.trans
      have hlog : Real.log H ≤ L := by
        dsimp [L]
        have h := Real.log_le_log (Nat.cast_pos.mpr hH1) (show (H : ℝ) ≤ 2 * N by linarith)
        linarith
      have wh : (H : ℝ) / Real.sqrt r.den + Real.sqrt ((H : ℝ) * r.den) ≤ w := by
        dsimp [w,W]
        gcongr
      have hpow : (H : ℝ) ^ (4 / 5 : ℝ) ≤ w :=
        (Real.rpow_le_rpow (Nat.cast_nonneg H) hHN (by norm_num)).trans (le_of_not_gt hc)
      have hE : Vaughan.approximationEnvelope H r.den ≤ 2 * w := by
        unfold Vaughan.approximationEnvelope
        linarith
      calc
        _ ≤ 16200 * L ^ 4 * (2 * w) := by
          apply mul_le_mul _ hE (Vaughan.approximationEnvelope_nonneg H r.den (Nat.cast_nonneg H)) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg H) hlog _) (by norm_num)
        _ = _ := by ring
    · have hden : (N : ℝ) ≤ r.den := by exact_mod_cast (show N ≤ r.den by dsimp [H] at hq; omega)
      have hs : (N : ℝ) ≤ Real.sqrt ((N : ℝ) * r.den) := by
        apply Real.le_sqrt_of_sq_le
        simpa only [pow_two] using mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg N)
      have hnW : (N : ℝ) ≤ w := hs.trans (le_add_of_nonneg_left (by positivity))
      apply (mass N r).trans
      apply (mul_le_mul_of_nonneg_left hnW (by norm_num : (0 : ℝ) ≤ 8)).trans
      exact mul_le_mul_of_nonneg_right (by linarith : 8 ≤ 32400 * L ^ 4) hw

theorem absorbed_remainder (η : ℝ) (hη : 0 < η) :
    ∃ K : ℕ, ∀ N ≥ K, 2 ≤ N → ∀ r : ℚ,
      let w := W N r.den
      let t := if w < (N : ℝ) ^ (4 / 5 : ℝ) then S N r (B ⌊Real.sqrt w⌋₊) else 0
      2 * ‖S N r ArithmeticFunction.vonMangoldt - t‖ ≤ (N : ℝ) ^ η * w := by
  obtain ⟨K, hK⟩ := remainder_log_bound
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 1)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hlog
  let C : ℝ := 64800 * 3 ^ 4
  have hC : 0 < C := by norm_num [C]
  have little := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hη).comp_tendsto tendsto_natCast_atTop_atTop
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (little.bound (show 0 < 1 / C by positivity))
  refine ⟨max K (max L R), ?_⟩
  intro N hN hn r
  let w := W N r.den
  let t := if w < (N : ℝ) ^ (4 / 5 : ℝ) then S N r (B ⌊Real.sqrt w⌋₊) else 0
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hw : 0 ≤ w := by dsimp [w,W]; positivity
  have h1 := hL N (by omega)
  have hh := hR N (by omega)
  change ‖(Real.log (N : ℝ)) ^ (4 : ℝ)‖ ≤ 1 / C * ‖(N : ℝ) ^ η‖ at hh
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log N) _), abs_of_nonneg (Real.rpow_nonneg hn0.le η)] at hh
  have h3 : 1 + Real.log (2 * (N : ℝ)) ≤ 3 * Real.log N := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hpos : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
    have hz : (2 : ℝ) ≤ N := by exact_mod_cast hn
    linarith [Real.log_nonneg (show 1 ≤ 2 * (N : ℝ) by linarith)]
  have budget : 64800 * (1 + Real.log (2 * (N : ℝ))) ^ 4 ≤ (N : ℝ) ^ η := calc
    _ ≤ 64800 * (3 * Real.log N) ^ 4 := by gcongr
    _ = C * Real.log N ^ 4 := by dsimp [C]; ring
    _ ≤ _ := by
      have hz := mul_le_mul_of_nonneg_left hh hC.le
      simpa only [← mul_assoc, mul_one_div_cancel hC.ne', one_mul] using hz
  have h : ‖S N r ArithmeticFunction.vonMangoldt - t‖ ≤ 32400 * (1 + Real.log (2 * (N : ℝ))) ^ 4 * w :=
    hK N (by omega) hn r
  change 2 * ‖S N r ArithmeticFunction.vonMangoldt - t‖ ≤ (N : ℝ) ^ η * w
  linarith only [h, mul_le_mul_of_nonneg_right budget hw]

/-- Both factors of the surviving hyperbolic sum exceed the chosen cutoff.
The outer range ends at the last row that can contain an admissible inner factor. -/
theorem long_sum_window (N u : ℕ) (hN : 0 < N) (r : ℚ) :
    S N r (B u) =
      ∑ a ∈ Ioc u ((N - 1) / (u + 1)),
        ((∑ d ∈ a.divisors, if u < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 : ℝ) : ℂ) *
        ∑ b ∈ Ioc u ((N - 1) / a), ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
          RealPhase.phase ((r : ℝ) * ((a * b : ℕ) : ℝ)) := by
  let H := N - 1
  let c := Vaughan.typeIICoefficient u
  let h (a b : ℕ) := ((ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
    RealPhase.phase ((r : ℝ) * ((a * b : ℕ) : ℝ))
  have hc (a : ℕ) : c a = ∑ d ∈ a.divisors, if u < d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
    simp only [c, Vaughan.typeIICoefficient, ArithmeticFunction.coe_mul_zeta_apply, Vaughan.longPart_apply]
    rfl
  have inner (a : ℕ) :
      (∑ b ∈ Ioc 0 (H / a), ((Vaughan.longPart u ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
        RealPhase.phase ((r : ℝ) * ((a * b : ℕ) : ℝ))) = ∑ b ∈ Ioc u (H / a), h a b := by
    simp only [Vaughan.longPart_apply, apply_ite, Complex.ofReal_zero, ite_mul, zero_mul]
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext b
    simp only [mem_filter, mem_Ioc]
    omega
  rw [← long_coeff u, as_interval N hN r, Vaughan.weightedSum_mul]
  trans ∑ a ∈ Ioc 0 H, (c a : ℂ) * ∑ b ∈ Ioc u (H / a), h a b
  · apply sum_congr rfl
    intro a _
    exact congrArg ((c a : ℂ) * ·) (inner a)
  simp_rw [← hc]
  symm
  apply sum_subset
  · intro a ha
    obtain ⟨hl,hr⟩ := mem_Ioc.mp ha
    exact mem_Ioc.mpr ⟨by omega, hr.trans (Nat.div_le_self ..)⟩
  intro a ha hbad
  obtain ⟨ha, _⟩ := mem_Ioc.mp ha
  by_cases hlow : a ≤ u
  · simp [c, Vaughan.typeIICoefficient_eq_zero u a hlow]
  have htail : H / (u + 1) < a := by
    by_contra! he
    exact hbad (mem_Ioc.mpr ⟨by omega, he⟩)
  have hprod : H < a * (u + 1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < u + 1)).mp htail
  have hsmall : H / a < u + 1 :=
    (Nat.div_lt_iff_lt_mul ha).mpr (by simpa only [Nat.mul_comm] using hprod)
  have he : Ioc u (H / a) = ∅ := by
    ext b
    simp only [mem_Ioc, notMem_empty, iff_false]
    omega
  change (c a : ℂ) * (∑ b ∈ Ioc u (H / a), h a b) = 0
  rw [he, sum_empty, mul_zero]

end RationalVaughanRemainder

theorem Conjectures.Cuts.Task03194410f12f092c17e75531 : (have x1 : ℕ → ℚ → (ℕ → ℝ) → ℂ := fun (x1 : ℕ) (x2 : ℚ) (x3 : ℕ → ℝ) => ∑ x4 ∈ Finset.range x1, ↑(x3 x4) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x4 * ↑x2) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => ↑x2 / √↑x3 + √(↑x2 * ↑x3); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => ∑ x5 ∈ x4.divisorsAntidiagonal, (∑ x6 ∈ x5.1.divisors, if x3 < x6 then ↑(ArithmeticFunction.moebius x6) else (0 : ℝ)) * if x3 < x5.2 then ArithmeticFunction.vonMangoldt x5.2 else (0 : ℝ); ∀ (x4 : ℝ),   (0 : ℝ) < x4 →     ∃ (x6 : ℕ),       ∀ x7 ≥ x6,         (2 : ℕ) ≤ x7 →           ∀ (x10 : ℚ),             have x11 : ℝ := x2 x7 x10.den;             have x12 : ℂ := if x11 < ↑x7 ^ (4 / 5 : ℝ) then x1 x7 x10 (x3 ⌊√x11⌋₊) else (0 : ℂ);             (2 : ℝ) * ‖x1 x7 x10 ⇑ArithmeticFunction.vonMangoldt - x12‖ ≤ ↑x7 ^ x4 * x11) := by
  dsimp only
  exact RationalVaughanRemainder.absorbed_remainder
