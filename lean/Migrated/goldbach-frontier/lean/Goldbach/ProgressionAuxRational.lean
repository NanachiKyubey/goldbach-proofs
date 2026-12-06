import Goldbach.ProgressionAuxCongruence
import Goldbach.ProgressionAuxApprox

namespace Goldbach.Progression

open Finset
open scoped Classical

private lemma rational_phase_step (a q l v k : ℕ) :
    e (((v + l * k : ℕ) : ℝ) * ((a : ℝ) / q)) =
      e ((v : ℝ) * ((a : ℝ) / q)) * e ((k : ℝ) * ((l * a : ℕ) : ℝ) / q) := by
  rw [← e_add]
  congr 1
  push_cast
  ring

private lemma complete_exponentials (a q : ℕ) (hq : 0 < q) :
    ∑ k ∈ range q, e ((k : ℝ) * (a : ℝ) / q) =
      if q ∣ a then (q : ℂ) else 0 := by
  simpa only [Int.cast_natCast, ← Int.natCast_dvd_natCast, mul_comm (a : ℝ)] using
    Fourier.sum_e_range q hq (a : ℤ)

private lemma rational_period (a q k n : ℕ) (hq : 0 < q) :
    e (((k + q * n : ℕ) : ℝ) * (a : ℝ) / q) = e ((k : ℝ) * (a : ℝ) / q) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have he : ((k + q * n : ℕ) : ℝ) * (a : ℝ) / q =
      (k : ℝ) * (a : ℝ) / q + (((n * a : ℕ) : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [he, e_add, (Fourier.e_eq_one_iff _).mpr ⟨_, rfl⟩, mul_one]

private lemma partial_exponentials (a q N : ℕ) (hq : 0 < q) (ha : ¬ q ∣ a) :
    ‖∑ k ∈ range N, e ((k : ℝ) * (a : ℝ) / q)‖ ≤ q := by
  let f := fun k : ℕ => e ((k : ℝ) * (a : ℝ) / q)
  have hzero : ∑ k ∈ range q, f k = 0 := by rw [complete_exponentials a q hq, if_neg ha]
  have hperiod (k n : ℕ) : f (q * n + k) = f k := by
    rw [Nat.add_comm]
    exact rational_period a q k n hq
  have hblock (n : ℕ) : ∑ k ∈ range (q * n), f k = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add, sum_congr rfl (fun k _ => hperiod k n), hzero]
  have hdecomp : ∑ k ∈ range N, f k = ∑ k ∈ range (N % q), f k := by
    conv_lhs => rw [← Nat.mod_add_div N q, Nat.add_comm]
    rw [sum_range_add, hblock, zero_add]
    exact sum_congr rfl fun k _ => hperiod k (N / q)
  change ‖∑ k ∈ range N, f k‖ ≤ _
  rw [hdecomp]
  exact (norm_sum_le _ _).trans (by
    simp only [f, norm_e, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (Nat.mod_lt N hq).le)

private lemma class_phase_partial {l v a q u : ℕ} (hl : 0 < l) (hv : v < l) (hq : 0 < q)
    (ha : a.Coprime q) :
    ‖∑ t ∈ (range u).filter (fun t => t ≡ v [MOD l]), e ((t : ℝ) * ((a : ℝ) / q)) -
      if q ∣ l then ((u : ℂ) / (l : ℂ)) * e ((v : ℝ) * ((a : ℝ) / q)) else 0‖ ≤ q := by
  rw [sum_residue_class hl hv, sum_congr rfl (fun k _ => rational_phase_step a q l v k), ← mul_sum]
  by_cases hq' : q ∣ l
  · have hz (k : ℕ) : e ((k : ℝ) * ((l * a : ℕ) : ℝ) / q) = 1 := by
      obtain ⟨n, rfl⟩ := hq'
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      apply (Fourier.e_eq_one_iff _).mpr
      refine ⟨(↑(k * n * a) : ℤ), ?_⟩
      push_cast
      field_simp
    rw [if_pos hq', sum_congr rfl (fun k _ => hz k)]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    have he : e ((v : ℝ) * ((a : ℝ) / q)) * (classLength l v u : ℂ) -
        (u : ℂ) / l * e ((v : ℝ) * ((a : ℝ) / q)) =
        e ((v : ℝ) * ((a : ℝ) / q)) * (((classLength l v u : ℝ) - (u : ℝ) / l : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (class_length_approx hl hv).trans (by exact_mod_cast hq)
  · rw [if_neg hq', sub_zero, norm_mul, norm_e, one_mul]
    exact partial_exponentials (l * a) q _ hq (mt ha.symm.dvd_mul_right.mp hq')

private lemma class_phase_complete {l v a q : ℕ} (hl : 0 < l) (hv : v < l) (hq : 0 < q)
    (ha : a.Coprime q) (hlq : l ∣ q) :
    ∑ t ∈ (range q).filter (fun t => t ≡ v [MOD l]), e ((t : ℝ) * ((a : ℝ) / q)) =
      if q = l then e ((v : ℝ) * ((a : ℝ) / q)) else 0 := by
  rw [sum_residue_class hl hv, class_length_full hl hv hlq,
    sum_congr rfl (fun k _ => rational_phase_step a q l v k), ← mul_sum]
  obtain ⟨p, rfl⟩ := hlq
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have ha' : a.Coprime p := ha.coprime_dvd_right (dvd_mul_left _ _)
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he (k : ℕ) : (k : ℝ) * ((l * a : ℕ) : ℝ) / (l * p : ℕ) = (k : ℝ) * (a : ℝ) / p := by
    push_cast
    field_simp
  rw [Nat.mul_div_cancel_left _ hl]
  simp_rw [he]
  rw [complete_exponentials a p hp]
  have hc : p ∣ a ↔ p = 1 := ⟨fun h => Nat.dvd_one.mp (ha'.symm.dvd_of_dvd_mul_right (by simpa using h)),
    fun h => h ▸ one_dvd a⟩
  have hmul : l * p = l ↔ p = 1 := by
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hl (h.trans (Nat.mul_one l).symm)
    · rintro rfl
      simp
  by_cases h : p = 1
  · subst p; simp
  · simp only [if_neg (mt hc.mp h), if_neg (mt hmul.mp h), mul_zero]

private lemma mobius_coprime_indicator (q n : ℕ) (hq : 0 < q) :
    ∑ l ∈ q.divisors.filter (fun l => l ∣ n), ((ArithmeticFunction.moebius l : ℤ) : ℂ) =
      if n.Coprime q then 1 else 0 := by
  have hset : q.divisors.filter (fun l => l ∣ n) = (Nat.gcd n q).divisors := by
    ext l
    rw [mem_filter]
    simp only [Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hg := Nat.gcd_pos_of_pos_right n hq
    simp [hq.ne', hg.ne', and_comm]
  rw [hset, ← Int.cast_sum, ModelCount.sum_moebius_divisors]
  simp [Nat.Coprime]

private lemma coprime_row_iff (c d t : ℕ) : (c + d * t).Coprime d ↔ c.Coprime d :=
  Nat.coprime_add_mul_left_left c d t

private lemma no_division_of_unit_row {l d c t : ℕ} (hc : c.Coprime d) (hl : ¬ l.Coprime d) :
    ¬ l ∣ c + d * t := fun h =>
  hl (Nat.Coprime.coprime_dvd_left h ((coprime_row_iff c d t).mpr hc))

private lemma rational_unit_sum (d q a c : ℕ) (hq : 0 < q) (ha : a.Coprime q) (hc : c.Coprime d) :
    ∑ t ∈ range q, (if (c + d * t).Coprime q then e ((t : ℝ) * ((a : ℝ) / q)) else 0) =
      if q.Coprime d then ((ArithmeticFunction.moebius q : ℤ) : ℂ) *
        e ((residueOffset q d c 0 : ℝ) * ((a : ℝ) / q)) else 0 := by
  let f := fun t => e ((t : ℝ) * ((a : ℝ) / q))
  let μ := fun l => ((ArithmeticFunction.moebius l : ℤ) : ℂ)
  have hterm (t : ℕ) :
      (if (c + d * t).Coprime q then f t else 0) =
        ∑ l ∈ q.divisors, if l ∣ c + d * t then μ l * f t else 0 := by
    rw [← sum_filter, ← sum_mul, mobius_coprime_indicator q _ hq]
    split_ifs <;> simp
  have hinner (l : ℕ) (hl : l ∈ q.divisors) :
      (∑ t ∈ range q, if l ∣ c + d * t then μ l * f t else 0) =
        if l = q then
          (if q.Coprime d then μ q * f (residueOffset q d c 0) else 0) else 0 := by
    have hld : l ∣ q := (Nat.mem_divisors.mp hl).1
    have hl0 := Nat.pos_of_dvd_of_pos hld hq
    rw [← sum_filter, ← mul_sum]
    by_cases hcop : l.Coprime d
    · have hset : (range q).filter (fun t => l ∣ c + d * t) =
          (range q).filter (fun t => t ≡ residueOffset l d c 0 [MOD l]) :=
        filter_congr fun t _ => linear_dvd hl0 hcop.symm c t
      rw [hset, class_phase_complete hl0 (residueOffset_lt hl0 d c 0) hq ha hld]
      by_cases he : l = q
      · subst l
        simp [hcop, f]
      · simp [he, Ne.symm he]
    · have hset : (range q).filter (fun t => l ∣ c + d * t) = ∅ :=
        filter_eq_empty_iff.mpr fun t _ => no_division_of_unit_row (t := t) hc hcop
      rw [hset, sum_empty, mul_zero]
      by_cases he : l = q
      · subst l
        simp [hcop]
      · simp [he]
  change (∑ t ∈ range q, if (c + d * t).Coprime q then f t else 0) =
    if q.Coprime d then μ q * f (residueOffset q d c 0) else 0
  rw [sum_congr rfl (fun t _ => hterm t), sum_comm, sum_congr rfl hinner, sum_ite_eq',
    if_pos (Nat.mem_divisors.mpr ⟨dvd_refl q, hq.ne'⟩)]

lemma rational_main_formula (d q a c : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    rationalMain d q a c = if c.Coprime d ∧ q.Coprime d then
      (rowScale d : ℂ) * muOverPhi q * e ((residueOffset q d c 0 : ℝ) * ((a : ℝ) / q)) else 0 := by
  unfold rationalMain
  by_cases hc : c.Coprime d
  · have he (t : ℕ) : (c + d * t).Coprime (d * q) ↔ (c + d * t).Coprime q :=
      Nat.coprime_mul_iff_right.trans (and_iff_right ((coprime_row_iff c d t).mpr hc))
    have hs :
        (∑ t ∈ range q, if (c + d * t).Coprime (d * q) then e ((t : ℝ) * ((a : ℝ) / q)) else 0) =
        ∑ t ∈ range q, if (c + d * t).Coprime q then e ((t : ℝ) * ((a : ℝ) / q)) else 0 := by
      refine sum_congr rfl fun t _ => ?_
      exact ite_congr (propext (he t)) (fun _ => rfl) (fun _ => rfl)
    rw [hs, rational_unit_sum d q a c hq ha hc]
    by_cases hq' : q.Coprime d
    · rw [if_pos hq', if_pos ⟨hc, hq'⟩, Nat.totient_mul hq'.symm, rowScale, muOverPhi]
      push_cast
      ring
    · simp [hq']
  · have he (t : ℕ) : ¬ (c + d * t).Coprime (d * q) := fun h =>
      hc ((coprime_row_iff c d t).mp (Nat.coprime_mul_iff_right.mp h).1)
    have hn : ¬ (c.Coprime d ∧ q.Coprime d) := fun h => hc h.1
    simp only [he, hn, if_false, sum_const_zero, mul_zero]

theorem model_rational_bound : ModelRationalBound := by
  constructor
  · intro d q a c hd hq ha
    rw [rational_main_formula d q a c hq ha]
    split_ifs
    · rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (rowScale_nonneg d)]
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left (Exc.norm_muOverPhi_le q) (rowScale_nonneg _)
    · simpa using (div_nonneg (rowScale_nonneg d) (Nat.cast_nonneg q.totient))
  · intro R d q a c u hd hq ha
    rw [rational_main_formula d q a c hq ha]
    by_cases hc : c.Coprime d
    · let D := modelDivisors R d
      let phase := fun t => e ((t : ℝ) * ((a : ℝ) / q))
      let P := fun l => ∑ t ∈ (range u).filter (fun t => l ∣ c + d * t), phase t
      let M := fun l => if q ∣ l then ((u : ℂ) / (l : ℂ)) *
        phase (residueOffset q d c 0) else 0
      let w := fun l => (progressionWeight R d l : ℂ)
      have hprefix : rowSum (fun t => (rowModel R d (c + d * t) : ℂ)) u ((a : ℝ) / q) =
          (rowScale d : ℂ) * ∑ l ∈ D, w l * P l := by
        unfold rowSum
        simp only [rowModel, coprime_row_iff, if_pos hc, Complex.ofReal_mul, progressionModel,
          Complex.ofReal_sum]
        simp_rw [mul_assoc, ← mul_sum]
        congr 1
        simp_rw [sum_filter, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        simp only [P, mul_sum, sum_filter, apply_ite, mul_zero, w, phase]
        refine sum_congr rfl fun t _ => ?_
        by_cases h : l ∣ c + d * t <;> simp [h]
      have hM (l : ℕ) (hl : l ∈ D) : ‖P l - M l‖ ≤ (q : ℝ) := by
        obtain ⟨hl0, _, hlc⟩ := mem_modelDivisors.mp hl
        have hset : (range u).filter (fun t => l ∣ c + d * t) =
            (range u).filter (fun t => t ≡ residueOffset l d c 0 [MOD l]) :=
          filter_congr fun t _ => linear_dvd hl0 hlc.symm c t
        rw [show P l = ∑ t ∈ (range u).filter (fun t => l ∣ c + d * t), phase t from rfl, hset]
        have he := class_phase_partial hl0 (residueOffset_lt hl0 d c 0) hq ha (u := u)
        by_cases hq' : q ∣ l
        · have hqd := Nat.Coprime.coprime_dvd_left hq' hlc
          have hz : residueOffset l d c 0 ≡ residueOffset q d c 0 [MOD q] := by
            have h := (linear_dvd hl0 hlc.symm c (residueOffset l d c 0)).mpr Nat.ModEq.rfl
            exact (linear_dvd hq hqd.symm c _).mp (hq'.trans h)
          have hphase : phase (residueOffset l d c 0) = phase (residueOffset q d c 0) := by
            let : NeZero q := ⟨hq.ne'⟩
            dsimp [phase]
            rw [← stdAddChar_mul_natCast, ← stdAddChar_mul_natCast,
              (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz]
          simpa only [M, if_pos hq', ← hphase, phase] using he
        · simpa only [M, if_neg hq', phase] using he
      have htarget : (rowScale d : ℂ) * (∑ l ∈ D, w l * M l) =
          (u : ℂ) * (if q ≤ R then
            if c.Coprime d ∧ q.Coprime d then
              (rowScale d : ℂ) * muOverPhi q * phase (residueOffset q d c 0) else 0 else 0) := by
        have hdeep :
            ∑ l ∈ D, w l * M l =
              (u : ℂ) * phase (residueOffset q d c 0) *
                ∑ l ∈ D.filter (fun l => q ∣ l), (progressionWeight R d l : ℂ) / (l : ℂ) := by
          rw [mul_sum, sum_filter]
          refine sum_congr rfl fun l _ => ?_
          by_cases h : q ∣ l
          · simp only [M, w, if_pos h]
            ring
          · simp [M, h]
        have hkey := progression_weight_key R d q hq
        rw [hdeep]
        by_cases hmem : q ∈ D
        · obtain ⟨_, hqR, hqd⟩ := mem_modelDivisors.mp hmem
          rw [if_pos (show q ∈ modelDivisors R d from hmem)] at hkey
          have hk := congrArg Complex.ofReal hkey
          simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
            Complex.ofReal_intCast, muR] at hk
          rw [hk, if_pos hqR, if_pos (And.intro hc hqd), muOverPhi]
          ring
        · have he : ¬ (q ≤ R ∧ c.Coprime d ∧ q.Coprime d) := fun h =>
            hmem (mem_modelDivisors.mpr ⟨hq, h.1, h.2.2⟩)
          rw [if_neg (show q ∉ modelDivisors R d from hmem)] at hkey
          have hk := congrArg Complex.ofReal hkey
          simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
            Complex.ofReal_zero] at hk
          rw [hk]
          by_cases hqR : q ≤ R
          · have he' : ¬ (c.Coprime d ∧ q.Coprime d) := fun h => he ⟨hqR,h⟩
            simp [hqR, he']
          · simp [hqR]
      rw [hprefix, ← htarget, ← mul_sub, ← sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (rowScale_nonneg _)]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (rowScale_nonneg _)
      calc
        _ = ‖∑ l ∈ D, w l * (P l - M l)‖ := by simp only [mul_sub]
        _ ≤ ∑ l ∈ D, ‖w l * (P l - M l)‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ D, |progressionWeight R d l| * (q : ℝ) := by
          refine sum_le_sum fun l hl => ?_
          change ‖(progressionWeight R d l : ℂ) * (P l - M l)‖ ≤ _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM l hl) (abs_nonneg _)
        _ = _ := by rw [← sum_mul, weightMass, mul_comm]
    · have he : ¬ (c.Coprime d ∧ q.Coprime d) := fun h => hc h.1
      simp only [rowModel, coprime_row_iff, if_neg hc, Complex.ofReal_zero, rowSum,
        zero_mul, sum_const_zero, if_neg he, ite_self, mul_zero, sub_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (rowScale_nonneg _) (Nat.cast_nonneg _)) (weightMass_nonneg _ _)

end Goldbach.Progression
