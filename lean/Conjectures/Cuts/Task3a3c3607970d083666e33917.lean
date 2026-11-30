import Mathlib
import Conjectures.Cuts.Task474580c269b155c270797611

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
open GoldbachBeaumontParameters GoldbachBeaumontMainArc
open Conjectures.Cuts.Task474580c269b155c270797611_aux

namespace Conjectures.Cuts.Task3a3c3607970d083666e33917_aux

noncomputable section

/-! ### Section 1: Additive Fourier filter modulo d and norm bounds -/

theorem phase_zero_eq : phase 0 = 1 := by
  simp [phase]

theorem phase_int_eq (z : ℤ) : phase (z : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring

theorem phase_nat_eq (k : ℕ) : phase (k : ℝ) = 1 := by
  simpa using phase_int_eq (k : ℤ)

theorem S_periodic (L D : ℕ) : Function.Periodic (BulkCircle.S L D) 1 := by
  intro t
  rw [BulkCircle.as_mask (L + D + 1) L D le_rfl (t + 1),
    BulkCircle.as_mask (L + D + 1) L D le_rfl t]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [mul_add, mul_one, BulkCircle.phase_add, phase_nat_eq k, mul_one]

theorem S_fract_eq (L D : ℕ) (x : ℝ) : BulkCircle.S L D (Int.fract x) = BulkCircle.S L D x := by
  rw [Int.fract]
  have h := (S_periodic L D).int_mul (-⌊x⌋) x
  simpa [sub_eq_add_neg] using h

theorem sum_phase_int_div {d : ℕ} (hd : 0 < d) (m : ℤ) :
    (∑ u ∈ range d, phase ((m : ℝ) * (u : ℝ) / (d : ℝ))) =
      if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hbij : (∑ u ∈ range d, phase ((m : ℝ) * (u : ℝ) / (d : ℝ))) =
      ∑ x : ZMod d, ZMod.stdAddChar ((m : ZMod d) * x) := by
    apply Finset.sum_bij (fun (u : ℕ) _ => (u : ZMod d))
    · intro u _; exact mem_univ _
    · intro u hu v hv huv
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hu),
        ZMod.val_natCast_of_lt (mem_range.mp hv)] using congrArg ZMod.val huv
    · intro x _; exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro u _
      have cast_eq : (m : ZMod d) * (u : ZMod d) = ((m * (u : ℤ) : ℤ) : ZMod d) := by
        push_cast; rfl
      rw [cast_eq, ZMod.stdAddChar_coe]
      unfold phase
      congr 1
      push_cast
      ring
  rw [hbij]
  by_cases hdiv : (d : ℤ) ∣ m
  · have hz : (m : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m d).mpr hdiv
    simp [hdiv, hz, ZMod.card]
  · have hz : (m : ZMod d) ≠ 0 := fun h => hdiv ((ZMod.intCast_zmod_eq_zero_iff_dvd m d).mp h)
    rw [ite_eq_right hdiv]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d hz)

theorem sum_phase_res {d c : ℕ} (hd : 0 < d) (hc : c < d) (j : ℕ) :
    (∑ u ∈ range d, phase ((((j : ℝ) - (c : ℝ)) * (u : ℝ)) / (d : ℝ))) =
      if Nat.mod j d = c then (d : ℂ) else 0 := by
  have heq : (((j : ℝ) - (c : ℝ)) : ℝ) = (((j : ℤ) - (c : ℤ) : ℤ) : ℝ) := by push_cast; ring
  simp_rw [heq, sum_phase_int_div hd ((j : ℤ) - (c : ℤ))]
  have hiff : ((d : ℤ) ∣ ((j : ℤ) - (c : ℤ))) ↔ Nat.mod j d = c := by
    let _ : NeZero d := ⟨hd.ne'⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    change j % d = c % d ↔ Nat.mod j d = c
    rw [Nat.mod_eq_of_lt hc]
    rfl
  by_cases hm : Nat.mod j d = c <;> simp [hiff, hm]

theorem sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ u ∈ s, f u) ^ 2 ≤ (s.card : ℝ) * ∑ u ∈ s, (f u) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    have hdiff : 0 ≤ ∑ u ∈ s, (f a - f u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ u ∈ s, (f a - f u) ^ 2) =
        (s.card : ℝ) * (f a) ^ 2 - 2 * f a * (∑ u ∈ s, f u) + ∑ u ∈ s, (f u) ^ 2 := by
      have h1 : ∀ u : α, (f a - f u) ^ 2 = (f a) ^ 2 - 2 * f a * f u + (f u) ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const, nsmul_eq_mul]
    nlinarith [ih, hdiff, hexp]

def wwRes (d c L D k : ℕ) : ℝ :=
  if Nat.mod k d = c then BulkCircle.ww L D k else 0

def SRes (d c L D : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (L + D + 2), (wwRes d c L D k : ℂ) * phase ((k : ℝ) * t)

def FRes (d a b L D : ℕ) (t : ℝ) : ℂ :=
  SRes d a L D t * SRes d b L D t

def integrandRes (d a b L D n : ℕ) (t : ℝ) : ℂ :=
  FRes d a b L D t * phase (-(n : ℝ) * t)

theorem SRes_cont (d c L D : ℕ) : Continuous (SRes d c L D) := by
  unfold SRes phase
  fun_prop

theorem FRes_cont (d a b L D : ℕ) : Continuous (FRes d a b L D) :=
  (SRes_cont d a L D).mul (SRes_cont d b L D)

theorem integrandRes_cont (d a b L D n : ℕ) : Continuous (integrandRes d a b L D n) := by
  unfold integrandRes
  exact (FRes_cont d a b L D).mul (by unfold phase; fun_prop)

theorem SRes_eq_shift_sum {d c : ℕ} (hd : 0 < d) (hc : c < d) (L D : ℕ) (t : ℝ) :
    SRes d c L D t =
      (1 / (d : ℂ)) * ∑ u ∈ range d,
        phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) * BulkCircle.S L D (t + (u : ℝ) / (d : ℝ)) := by
  have hdnz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp_rw [BulkCircle.as_mask (L + D + 1) L D le_rfl]
  have hinner (u : ℕ) :
      phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
          (∑ k ∈ range (L + D + 2), (BulkCircle.ww L D k : ℂ) * phase ((k : ℝ) * (t + (u : ℝ) / (d : ℝ)))) =
        ∑ k ∈ range (L + D + 2),
          ((BulkCircle.ww L D k : ℂ) * phase ((k : ℝ) * t)) *
            phase ((((k : ℝ) - (c : ℝ)) * (u : ℝ)) / (d : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) * phase ((k : ℝ) * (t + (u : ℝ) / (d : ℝ))) =
        phase ((k : ℝ) * t) * phase ((((k : ℝ) - (c : ℝ)) * (u : ℝ)) / (d : ℝ)) := by
      rw [← BulkCircle.phase_add, ← BulkCircle.phase_add]
      congr 1
      ring
    calc
      phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
          ((BulkCircle.ww L D k : ℂ) * phase ((k : ℝ) * (t + (u : ℝ) / (d : ℝ)))) =
        (BulkCircle.ww L D k : ℂ) *
          (phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) * phase ((k : ℝ) * (t + (u : ℝ) / (d : ℝ)))) := by ring
      _ = _ := by rw [hp]; ring
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold SRes wwRes
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, sum_phase_res hd hc k]
  by_cases hm : Nat.mod k d = c
  · simp only [hm, ite_true]
    field_simp
  · simp [hm]

theorem norm_SRes_sq_le {d c : ℕ} (hd : 0 < d) (hc : c < d) (L D : ℕ) (t : ℝ) :
    ‖SRes d c L D t‖ ^ 2 ≤
      (1 / (d : ℝ)) * ∑ u ∈ range d, ‖BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ ^ 2 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [SRes_eq_shift_sum hd hc L D t, norm_mul, mul_pow]
  have h1 : ‖(1 / (d : ℂ))‖ = 1 / (d : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_natCast, one_div]
  rw [h1]
  have htri : ‖∑ u ∈ range d,
      phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) * BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ ≤
      ∑ u ∈ range d, ‖BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul, BulkCircle.norm_phase, one_mul]
  have hcs : (∑ u ∈ range d, ‖BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖) ^ 2 ≤
      (d : ℝ) * ∑ u ∈ range d, ‖BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ ^ 2 := by
    simpa [Finset.card_range] using
      sq_sum_le_card_mul_sum_sq_real (range d)
        (fun u => ‖BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖)
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  calc
    (1 / (d : ℝ)) ^ 2 * ‖∑ u ∈ range d,
        phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) * BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ ^ 2 ≤
      (1 / (d : ℝ)) ^ 2 * ((d : ℝ) * ∑ u ∈ range d, ‖BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (1 / (d : ℝ)) * ∑ u ∈ range d, ‖BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ ^ 2 := by
        field_simp

theorem norm_FRes_le {d a b : ℕ} (hd : 0 < d) (ha : a < d) (hb : b < d) (L D : ℕ) (t : ℝ) :
    ‖FRes d a b L D t‖ ≤
      (1 / (d : ℝ)) * ∑ u ∈ range d, ‖BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ ^ 2 := by
  unfold FRes
  rw [norm_mul]
  have ha2 := norm_SRes_sq_le hd ha L D t
  have hb2 := norm_SRes_sq_le hd hb L D t
  nlinarith [sq_nonneg (‖SRes d a L D t‖ - ‖SRes d b L D t‖),
    norm_nonneg (SRes d a L D t), norm_nonneg (SRes d b L D t)]

/-! ### Section 2: Minor-arc shift geometry and cell/global energy bounds -/

theorem shift_notMem_arcs {d Qs Qb D u : ℕ} {t : ℝ}
    (hd : 0 < d) (hQ : d * Qs ≤ Qb) (hsep : 2 * Qb < D)
    (ht01 : t ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∉ GoldbachBlockGeometry.arcs Qb D) :
    Int.fract (t + (u : ℝ) / (d : ℝ)) ∉ GoldbachBlockGeometry.arcs Qs D := by
  rintro ⟨q, r, hq1, hqQs, _hrq, _hcop, habs⟩
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hqd_pos : 0 < q * d := Nat.mul_pos hq1 hd
  let z : ℤ := ⌊t + (u : ℝ) / (d : ℝ)⌋
  let numZ : ℤ := (r : ℤ) * (d : ℤ) - (u : ℤ) * (q : ℤ) + z * ((q * d : ℕ) : ℤ)
  let s : ℚ := Rat.divInt numZ ((q * d : ℕ) : ℤ)
  have hdvd : s.den ∣ q * d := Int.ofNat_dvd.mp (Rat.den_dvd numZ (q * d))
  have hsden_le_qd : s.den ≤ q * d := Nat.le_of_dvd hqd_pos hdvd
  have hsden_le_Qb : s.den ≤ Qb := by
    calc s.den ≤ q * d := hsden_le_qd
      _ ≤ Qs * d := Nat.mul_le_mul_right d hqQs
      _ = d * Qs := Nat.mul_comm _ _
      _ ≤ Qb := hQ
  have hscast : (s : ℝ) = (r : ℝ) / (q : ℝ) - (u : ℝ) / (d : ℝ) + (z : ℝ) := by
    have hs_eq : s = (numZ : ℚ) / ((q * d : ℕ) : ℚ) := Rat.divInt_eq_div numZ ((q * d : ℕ) : ℤ)
    have hqnz : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hdnz : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [hs_eq]
    dsimp [numZ]
    push_cast
    field_simp
  have hdiff : t - (s : ℝ) = Int.fract (t + (u : ℝ) / (d : ℝ)) - (r : ℝ) / (q : ℝ) := by
    rw [hscast, Int.fract]
    change t - ((r : ℝ) / (q : ℝ) - (u : ℝ) / (d : ℝ) + (z : ℝ)) =
      t + (u : ℝ) / (d : ℝ) - (z : ℝ) - (r : ℝ) / (q : ℝ)
    ring
  have hdist_small : |t - (s : ℝ)| ≤ (Qs : ℝ) / ((q : ℝ) * (D : ℝ)) := by
    rw [hdiff]
    exact habs
  have hdist_big : |t - (s : ℝ)| ≤ (Qb : ℝ) / ((s.den : ℝ) * (D : ℝ)) := by
    refine hdist_small.trans ?_
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    have hsdr : (0 : ℝ) < s.den := by exact_mod_cast s.pos
    have h1 : (Qs : ℝ) / ((q : ℝ) * (D : ℝ)) = ((d * Qs : ℕ) : ℝ) / (((q * d : ℕ) : ℝ) * (D : ℝ)) := by
      push_cast; field_simp
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ((d * Qs : ℕ) : ℝ) ≤ Qb := by exact_mod_cast hQ
    have h3 : (s.den : ℝ) ≤ ((q * d : ℕ) : ℝ) := by exact_mod_cast hsden_le_qd
    have h23 : ((d * Qs : ℕ) : ℝ) * (s.den : ℝ) ≤ (Qb : ℝ) * ((q * d : ℕ) : ℝ) :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    have h23D := mul_le_mul_of_nonneg_right h23 hDpos.le
    linarith
  have hdpos : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hs_rat : (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := Rat.cast_def s
  have hclose : |t * (s.den : ℝ) - (s.num : ℝ)| < 1 := by
    have hmul := mul_le_mul_of_nonneg_right hdist_big hdpos.le
    rw [hs_rat, ← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos, sub_mul,
      div_mul_cancel₀ _ hdpos.ne'] at hmul
    refine hmul.trans_lt ?_
    have h1 : (Qb : ℝ) / ((s.den : ℝ) * (D : ℝ)) * (s.den : ℝ) = (Qb : ℝ) / (D : ℝ) := by
      field_simp
    rw [h1, div_lt_one hDpos]
    exact_mod_cast (by omega : Qb < D)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hclose
  have ht0 : 0 ≤ t * (s.den : ℝ) := mul_nonneg ht01.1 hdpos.le
  have ht1 : t * (s.den : ℝ) ≤ s.den := by simpa using mul_le_mul_of_nonneg_right ht01.2 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < s.num by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by exact_mod_cast (show (s.num : ℝ) < s.den + 1 by linarith)
  have hnat : (s.num.natAbs : ℤ) = s.num := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hnatR : (s.num.natAbs : ℝ) = (s.num : ℝ) := by
    calc (s.num.natAbs : ℝ) = ((s.num.natAbs : ℤ) : ℝ) := by simp
      _ = (s.num : ℝ) := congrArg Int.cast hnat
  have hle_den : s.num.natAbs ≤ s.den := by omega
  apply ht
  refine ⟨s.den, s.num.natAbs, s.pos, hsden_le_Qb, hle_den, s.reduced, ?_⟩
  change |t - (s.num.natAbs : ℝ) / (s.den : ℝ)| ≤ (Qb : ℝ) / ((s.den : ℝ) * (D : ℝ))
  rw [hnatR, ← hs_rat]
  exact hdist_big

def gMinor0 (Qs L D : ℕ) (x : ℝ) : ℝ :=
  (GoldbachBlockGeometry.arcs Qs D)ᶜ.indicator (fun v => ‖BulkCircle.S L D v‖ ^ 2) x

def gMinorPer (Qs L D : ℕ) (x : ℝ) : ℝ :=
  gMinor0 Qs L D (Int.fract x)

theorem gMinorPer_nonneg (Qs L D : ℕ) (x : ℝ) : 0 ≤ gMinorPer Qs L D x := by
  unfold gMinorPer gMinor0
  by_cases h : Int.fract x ∈ (GoldbachBlockGeometry.arcs Qs D)ᶜ <;> simp [h]

theorem gMinorPer_periodic (Qs L D : ℕ) : Function.Periodic (gMinorPer Qs L D) 1 := by
  intro x
  simp [gMinorPer, Int.fract_add_one]

theorem gMinorPer_le_bound (Qs L D : ℕ) (x : ℝ) :
    gMinorPer Qs L D x ≤ (4 * ((L + D + 1 : ℕ) : ℝ)) ^ 2 := by
  unfold gMinorPer gMinor0
  by_cases h : Int.fract x ∈ (GoldbachBlockGeometry.arcs Qs D)ᶜ
  · simp only [Set.indicator_of_mem h]
    have hS : ‖BulkCircle.S L D (Int.fract x)‖ ≤ 4 * ((L + D + 1 : ℕ) : ℝ) := by
      unfold BulkCircle.S
      refine (norm_sub_le _ _).trans ?_
      have h1 := BulkCircle.norm_primeSum_le (L + D + 1) (Int.fract x)
      have h2 := BulkCircle.norm_primeSum_le L (Int.fract x)
      have hL : (L : ℝ) ≤ ((L + D + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ L + D + 1)
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hS 2
  · simp [h]; positivity

theorem gMinorPer_measurable (Qs L D : ℕ) : Measurable (gMinorPer Qs L D) := by
  have hc : Continuous (BulkCircle.S L D) := by
    unfold BulkCircle.S primeSum phase; fun_prop
  have hm0 : Measurable (gMinor0 Qs L D) :=
    (hc.norm.pow 2).measurable.indicator (GoldbachEstermann.measurable_block_arcs Qs D).compl
  exact hm0.comp measurable_fract

theorem gMinorPer_integrable (Qs L D : ℕ) (l r : ℝ) :
    IntervalIntegrable (gMinorPer Qs L D) volume l r := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (4 * ((L + D + 1 : ℕ) : ℝ)) ^ 2)
    measure_Ioc_lt_top.ne (gMinorPer_measurable Qs L D).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (gMinorPer_nonneg Qs L D x)]
  exact gMinorPer_le_bound Qs L D x

theorem gMinorPer_shift_integrable (Qs L D : ℕ) (c l r : ℝ) :
    IntervalIntegrable (fun t => gMinorPer Qs L D (t + c)) volume l r := by
  have hm : Measurable (fun t => gMinorPer Qs L D (t + c)) :=
    (gMinorPer_measurable Qs L D).comp (measurable_id.add_const c)
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (4 * ((L + D + 1 : ℕ) : ℝ)) ^ 2)
    measure_Ioc_lt_top.ne hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (gMinorPer_nonneg Qs L D (x + c))]
  exact gMinorPer_le_bound Qs L D (x + c)

theorem gMinorPer_sum_integrable (Qs L D d : ℕ) (l r : ℝ) :
    IntervalIntegrable (fun t => ∑ u ∈ range d, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ))) volume l r := by
  have hm : Measurable (fun t => ∑ u ∈ range d, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ))) :=
    Finset.measurable_sum (range d) fun u _ =>
      (gMinorPer_measurable Qs L D).comp (measurable_id.add_const _)
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (d : ℝ) * (4 * ((L + D + 1 : ℕ) : ℝ)) ^ 2)
    measure_Ioc_lt_top.ne hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hnn : 0 ≤ ∑ u ∈ range d, gMinorPer Qs L D (x + (u : ℝ) / (d : ℝ)) :=
    Finset.sum_nonneg fun u _ => gMinorPer_nonneg Qs L D _
  rw [Real.norm_of_nonneg hnn]
  calc
    (∑ u ∈ range d, gMinorPer Qs L D (x + (u : ℝ) / (d : ℝ))) ≤
      ∑ _u ∈ range d, (4 * ((L + D + 1 : ℕ) : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun u _ => gMinorPer_le_bound Qs L D _
    _ = (d : ℝ) * (4 * ((L + D + 1 : ℕ) : ℝ)) ^ 2 := by simp

theorem gMinorPer_integral_unit_sub {Qs L D : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, gMinorPer Qs L D x) = ∫ x in a..b, gMinor0 Qs L D x := by
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))) fun x hx => ?_
  intro hxI
  rw [Set.uIoc_of_le hab] at hxI
  have hx0 : 0 ≤ x := ha.trans hxI.1.le
  have hx1 : x < 1 := lt_of_le_of_ne (hxI.2.trans hb) hx
  unfold gMinorPer
  rw [Int.fract_eq_self.mpr ⟨hx0, hx1⟩]

theorem minor_FRes_le_gMinorPer {d a b Qs Qb L D : ℕ} {t : ℝ}
    (hd : 0 < d) (ha : a < d) (hb : b < d) (hQ : d * Qs ≤ Qb) (hsep : 2 * Qb < D)
    (ht01 : t ∈ Set.Icc (0 : ℝ) 1) :
    (GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator (fun v => ‖FRes d a b L D v‖) t ≤
      (1 / (d : ℝ)) * ∑ u ∈ range d, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ)) := by
  by_cases ht : t ∈ (GoldbachBlockGeometry.arcs Qb D)ᶜ
  · rw [Set.indicator_of_mem ht]
    refine (norm_FRes_le hd ha hb L D t).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hnot : Int.fract (t + (u : ℝ) / (d : ℝ)) ∈ (GoldbachBlockGeometry.arcs Qs D)ᶜ :=
      shift_notMem_arcs hd hQ hsep ht01 ht
    unfold gMinorPer gMinor0
    rw [Set.indicator_of_mem hnot, S_fract_eq]
  · rw [Set.indicator_of_notMem ht]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => gMinorPer_nonneg Qs L D _)

theorem gMinorPer_shifted_cell_le {Qs L D H : ℕ} {E : ℝ} (hH : 0 < H)
    (hcell : ∀ r < H, (∫ x in ((r : ℝ) / (H : ℝ))..(((r : ℝ) + 1) / (H : ℝ)), gMinor0 Qs L D x) ≤ E)
    (m : ℤ) :
    (∫ x in ((m : ℝ) / (H : ℝ))..(((m : ℝ) + 1) / (H : ℝ)), gMinorPer Qs L D x) ≤ E := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hHz : (0 : ℤ) < (H : ℤ) := by exact_mod_cast hH
  let qz : ℤ := m / (H : ℤ)
  let rn : ℕ := (m % (H : ℤ)).toNat
  have hr_nonneg : 0 ≤ m % (H : ℤ) := Int.emod_nonneg m hHz.ne'
  have hr_ltZ : m % (H : ℤ) < (H : ℤ) := Int.emod_lt_of_pos m hHz
  have hr_eq : (rn : ℤ) = m % (H : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : rn < H := by omega
  have hm_eq : m = (H : ℤ) * qz + (rn : ℤ) := by
    rw [hr_eq]
    exact (Int.mul_ediv_add_emod m (H : ℤ)).symm
  have hmr : (m : ℝ) = (H : ℝ) * (qz : ℝ) + (rn : ℝ) := by exact_mod_cast hm_eq
  have hl_eq : (m : ℝ) / (H : ℝ) = (rn : ℝ) / (H : ℝ) + (qz : ℝ) := by
    rw [hmr]; field_simp; ring
  have hu_eq : ((m : ℝ) + 1) / (H : ℝ) = ((rn : ℝ) + 1) / (H : ℝ) + (qz : ℝ) := by
    rw [hmr]; field_simp; ring
  rw [hl_eq, hu_eq]
  have hper : Function.Periodic (gMinorPer Qs L D) (qz : ℝ) := by
    simpa using (gMinorPer_periodic Qs L D).int_mul qz
  have hshift : (∫ x in ((rn : ℝ) / (H : ℝ) + (qz : ℝ))..(((rn : ℝ) + 1) / (H : ℝ) + (qz : ℝ)),
      gMinorPer Qs L D x) =
      ∫ x in ((rn : ℝ) / (H : ℝ))..(((rn : ℝ) + 1) / (H : ℝ)), gMinorPer Qs L D x := by
    rw [← intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_congr fun x _ => hper x
  rw [hshift, gMinorPer_integral_unit_sub (by positivity)
    (div_le_div_of_nonneg_right (by linarith) hHr.le)
    ((div_le_one hHr).mpr (by exact_mod_cast hr_lt))]
  exact hcell rn hr_lt

theorem cell_FRes_minor_le {d a b Qs Qb L D H j : ℕ} {E : ℝ}
    (hd : 0 < d) (ha : a < d) (hb : b < d) (hQ : d * Qs ≤ Qb) (hsep : 2 * Qb < D)
    (hH : 0 < H) (hj : j < H)
    (hcell : ∀ r < H, (∫ x in ((r : ℝ) / (H : ℝ))..(((r : ℝ) + 1) / (H : ℝ)), gMinor0 Qs L D x) ≤ E) :
    (∫ t in ((j : ℝ) / (H : ℝ))..(((j : ℝ) + 1) / (H : ℝ)),
      (GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator (fun v => ‖FRes d a b L D v‖) t) ≤ 2 * E := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  let l : ℝ := (j : ℝ) / (H : ℝ)
  let r : ℝ := ((j : ℝ) + 1) / (H : ℝ)
  have hlr : l ≤ r := div_le_div_of_nonneg_right (by linarith) hHr.le
  have hr1 : r ≤ 1 := (div_le_one hHr).mpr (by exact_mod_cast hj)
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hIntL : IntervalIntegrable
      ((GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator (fun v => ‖FRes d a b L D v‖)) volume l r := by
    have hc := ((FRes_cont d a b L D).norm).intervalIntegrable (μ := volume) l r
    exact ⟨hc.1.indicator (GoldbachEstermann.measurable_block_arcs Qb D).compl,
      hc.2.indicator (GoldbachEstermann.measurable_block_arcs Qb D).compl⟩
  have hIntR : IntervalIntegrable
      (fun t => (1 / (d : ℝ)) * ∑ u ∈ range d, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ))) volume l r :=
    (gMinorPer_sum_integrable Qs L D d l r).const_mul _
  have hmono : (∫ t in l..r,
      (GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator (fun v => ‖FRes d a b L D v‖) t) ≤
      ∫ t in l..r, (1 / (d : ℝ)) * ∑ u ∈ range d, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ)) :=
    intervalIntegral.integral_mono_on hlr hIntL hIntR fun t ht =>
      minor_FRes_le_gMinorPer hd ha hb hQ hsep ⟨hl0.trans ht.1, ht.2.trans hr1⟩
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun u _ => gMinorPer_shift_integrable Qs L D _ l r)]
  have hsingle (u : ℕ) : (∫ t in l..r, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ))) ≤ 2 * E := by
    let α : ℝ := l + (u : ℝ) / (d : ℝ)
    have hcomp : (∫ t in l..r, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ))) =
        ∫ x in α..(α + 1 / (H : ℝ)), gMinorPer Qs L D x := by
      have hr_eq : r + (u : ℝ) / (d : ℝ) = α + 1 / (H : ℝ) := by dsimp [α, l, r]; ring
      rw [intervalIntegral.integral_comp_add_right, hr_eq]
    rw [hcomp]
    let k : ℤ := ⌊α * (H : ℝ)⌋
    have hk_le : (k : ℝ) / (H : ℝ) ≤ α := (div_le_iff₀ hHr).mpr (Int.floor_le _)
    have hk_hi : α + 1 / (H : ℝ) ≤ ((k : ℝ) + 2) / (H : ℝ) := by
      rw [le_div_iff₀ hHr, add_mul, div_mul_cancel₀ _ hHr.ne']
      linarith [Int.lt_floor_add_one (α * (H : ℝ))]
    have hab : α ≤ α + 1 / (H : ℝ) := by linarith [one_div_pos.mpr hHr]
    have hcov := intervalIntegral.integral_mono_interval hk_le hab hk_hi
      (Eventually.of_forall (gMinorPer_nonneg Qs L D))
      (gMinorPer_integrable Qs L D _ _)
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (gMinorPer_integrable Qs L D ((k : ℝ) / (H : ℝ)) (((k : ℝ) + 1) / (H : ℝ)))
      (gMinorPer_integrable Qs L D (((k : ℝ) + 1) / (H : ℝ)) (((k : ℝ) + 2) / (H : ℝ)))).symm
    rw [hadj] at hcov
    have hc1 := gMinorPer_shifted_cell_le hH hcell k
    have hc2 : (∫ x in (((k : ℝ) + 1) / (H : ℝ))..(((k : ℝ) + 2) / (H : ℝ)), gMinorPer Qs L D x) ≤ E := by
      simpa [Int.cast_add, Int.cast_one, add_assoc, one_add_one_eq_two] using
        gMinorPer_shifted_cell_le hH hcell (k + 1)
    linarith
  calc
    (1 / (d : ℝ)) * ∑ u ∈ range d, ∫ t in l..r, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ)) ≤
      (1 / (d : ℝ)) * ∑ _u ∈ range d, (2 * E) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hsingle u) (by positivity)
    _ = 2 * E := by simp [Finset.card_range, hdr.ne']

theorem global_FRes_minor_le {d a b Qs Qb L D : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d) (hQ : d * Qs ≤ Qb) (hsep : 2 * Qb < D) :
    (∫ t in (0 : ℝ)..1,
      (GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator (fun v => ‖FRes d a b L D v‖) t) ≤
      ∫ x in (0 : ℝ)..1, gMinor0 Qs L D x := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hIntL : IntervalIntegrable
      ((GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator (fun v => ‖FRes d a b L D v‖)) volume 0 1 := by
    have hc := ((FRes_cont d a b L D).norm).intervalIntegrable (μ := volume) 0 1
    exact ⟨hc.1.indicator (GoldbachEstermann.measurable_block_arcs Qb D).compl,
      hc.2.indicator (GoldbachEstermann.measurable_block_arcs Qb D).compl⟩
  have hIntR : IntervalIntegrable
      (fun t => (1 / (d : ℝ)) * ∑ u ∈ range d, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ))) volume 0 1 :=
    (gMinorPer_sum_integrable Qs L D d 0 1).const_mul _
  refine (intervalIntegral.integral_mono_on zero_le_one hIntL hIntR fun t ht =>
    minor_FRes_le_gMinorPer hd ha hb hQ hsep ht).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun u _ => gMinorPer_shift_integrable Qs L D _ 0 1)]
  have hperU (u : ℕ) : (∫ t in (0 : ℝ)..1, gMinorPer Qs L D (t + (u : ℝ) / (d : ℝ))) =
      ∫ x in (0 : ℝ)..1, gMinor0 Qs L D x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1]
    rw [(gMinorPer_periodic Qs L D).intervalIntegral_add_eq ((u : ℝ) / (d : ℝ)) 0, zero_add]
    exact gMinorPer_integral_unit_sub le_rfl zero_le_one le_rfl
  simp_rw [hperU]
  simp [Finset.card_range, hdr.ne']

/-! ### Section 3: Major-arc rational approximation and arithmetic floor modulo d -/

def meanRes (d c q r : ℕ) : ℂ :=
  (1 / (d : ℂ)) * ∑ u ∈ range d,
    phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) * unitMean (q * d) (r * d + u * q)

def centerTermRes (d a b n q r : ℕ) : ℂ :=
  meanRes d a q r * meanRes d b q r * phase (-(n : ℝ) * GoldbachBlockGeometry.center q r)

def coeffRes (d a b n q : ℕ) : ℂ :=
  ∑ r ∈ (range q).filter (fun r => r.Coprime q), centerTermRes d a b n q r

theorem meanRes_norm {d c q : ℕ} (hd : 0 < d) (hq : 0 < q) (r : ℕ) :
    ‖meanRes d c q r‖ ≤ 1 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  unfold meanRes
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hdr, mul_one]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ u ∈ range d, ‖phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) * unitMean (q * d) (r * d + u * q)‖) ≤
      ∑ _u ∈ range d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [norm_mul, BulkCircle.norm_phase, one_mul]
        exact BulkCircle.unitMean_norm (q * d) (r * d + u * q) (Nat.mul_pos hq hd)
    _ = (d : ℝ) := by simp

theorem norm_SRes_le {d c : ℕ} (hd : 0 < d) (hc : c < d) {x L D : ℕ}
    (hux : L + D + 1 ≤ x) (t : ℝ) :
    ‖SRes d c L D t‖ ≤ 4 * (x : ℝ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [SRes_eq_shift_sum hd hc L D t, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  have hxU : ((L + D + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hux
  have hxL : (L : ℝ) ≤ x := by exact_mod_cast (show L ≤ x by omega)
  have htri : ‖∑ u ∈ range d,
      phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) * BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ ≤
      (d : ℝ) * (4 * (x : ℝ)) := by
    calc
      _ ≤ ∑ u ∈ range d, ‖BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [norm_mul, BulkCircle.norm_phase, one_mul]
      _ ≤ ∑ _u ∈ range d, (4 * (x : ℝ)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        unfold BulkCircle.S
        refine (norm_sub_le _ _).trans ?_
        linarith [BulkCircle.norm_primeSum_le (L + D + 1) (t + (u : ℝ) / (d : ℝ)),
          BulkCircle.norm_primeSum_le L (t + (u : ℝ) / (d : ℝ)), hxU, hxL]
      _ = (d : ℝ) * (4 * (x : ℝ)) := by simp
  calc
    (d : ℝ)⁻¹ * ‖∑ u ∈ range d,
        phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) * BulkCircle.S L D (t + (u : ℝ) / (d : ℝ))‖ ≤
      (d : ℝ)⁻¹ * ((d : ℝ) * (4 * (x : ℝ))) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = 4 * (x : ℝ) := by field_simp

theorem SRes_point_approx {d c x Qb Qtot q r L D : ℕ} {β E : ℝ}
    (hd : 0 < d) (hc : c < d) (hx : x ≤ 64 * D) (hL : 0 < L) (hux : L + D + 1 ≤ x)
    (hq : 0 < q) (hqQb : q ≤ Qb) (hQtot : Qb * d ≤ Qtot)
    (hβ : |β| ≤ blockWidth D Qb q) (hE0 : 0 ≤ E)
    (hE : ∀ m a : ℕ, 0 < m → m ≤ Qtot → prefixError x ((a : ℝ) / m) (unitMean m a) ≤ m * E) :
    ‖SRes d c L D ((r : ℝ) / (q : ℝ) + β) - meanRes d c q r * BulkCircle.U L D β‖ ≤
      1000 * (Qtot : ℝ) * E := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hqd_le : q * d ≤ Qtot := (Nat.mul_le_mul_right d hqQb).trans hQtot
  have hβ_tot : |β| ≤ blockWidth D Qtot (q * d) := by
    refine hβ.trans ?_
    have hD : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    unfold blockWidth
    have h1 : (Qb : ℝ) / ((q : ℝ) * (D : ℝ)) =
        ((Qb * d : ℕ) : ℝ) / (((q * d : ℕ) : ℝ) * (D : ℝ)) := by
      push_cast; field_simp
    rw [h1]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hQtot) (by positivity)
  have hdiff : SRes d c L D ((r : ℝ) / (q : ℝ) + β) - meanRes d c q r * BulkCircle.U L D β =
      (1 / (d : ℂ)) * ∑ u ∈ range d,
        phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
          (BulkCircle.S L D (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ) + β) -
            unitMean (q * d) (r * d + u * q) * BulkCircle.U L D β) := by
    rw [SRes_eq_shift_sum hd hc L D ((r : ℝ) / (q : ℝ) + β)]
    unfold meanRes
    rw [mul_assoc, Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcenter : (r : ℝ) / (q : ℝ) + β + (u : ℝ) / (d : ℝ) =
        ((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ) + β := by
      have hqnz : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hdnz : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast; field_simp; ring
    rw [hcenter, mul_assoc, ← mul_sub]
  rw [hdiff, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  have heach (u : ℕ) :
      ‖BulkCircle.S L D (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ) + β) -
          unitMean (q * d) (r * d + u * q) * BulkCircle.U L D β‖ ≤
        1000 * (Qtot : ℝ) * E := by
    let θ := ((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ) + β
    let A := unitMean (q * d) (r * d + u * q)
    have hsplit : BulkCircle.S L D θ - A * BulkCircle.U L D β =
        (primeSum (L + D + 1) θ - A * kernel (L + D + 1) β) -
          (primeSum L θ - A * kernel L β) := by
      unfold BulkCircle.S BulkCircle.U; ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    have h1 := BulkCircle.point_approx (a := r * d + u * q) hx (by omega : 0 < L + D + 1) hux
      (Nat.mul_pos hq hd) hqd_le hβ_tot hE0 (hE (q * d) (r * d + u * q) (Nat.mul_pos hq hd) hqd_le)
    have h2 := BulkCircle.point_approx (a := r * d + u * q) hx hL (by omega : L ≤ x)
      (Nat.mul_pos hq hd) hqd_le hβ_tot hE0 (hE (q * d) (r * d + u * q) (Nat.mul_pos hq hd) hqd_le)
    linarith
  have hsum : ‖∑ u ∈ range d,
      phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
        (BulkCircle.S L D (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ) + β) -
          unitMean (q * d) (r * d + u * q) * BulkCircle.U L D β)‖ ≤
      (d : ℝ) * (1000 * (Qtot : ℝ) * E) := by
    calc
      _ ≤ ∑ u ∈ range d,
          ‖BulkCircle.S L D (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ) + β) -
            unitMean (q * d) (r * d + u * q) * BulkCircle.U L D β‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [norm_mul, BulkCircle.norm_phase, one_mul]
      _ ≤ ∑ _u ∈ range d, (1000 * (Qtot : ℝ) * E) := Finset.sum_le_sum fun u _ => heach u
      _ = (d : ℝ) * (1000 * (Qtot : ℝ) * E) := by simp
  calc
    (d : ℝ)⁻¹ * ‖∑ u ∈ range d, _‖ ≤ (d : ℝ)⁻¹ * ((d : ℝ) * (1000 * (Qtot : ℝ) * E)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1000 * (Qtot : ℝ) * E := by field_simp

theorem FRes_point_approx {d a b x Qb Qtot q r L D : ℕ} {β E : ℝ}
    (hd : 0 < d) (ha : a < d) (hb : b < d) (hx : x ≤ 64 * D) (hL : 0 < L) (hux : L + D + 1 ≤ x)
    (hq : 0 < q) (hqQb : q ≤ Qb) (hQtot : Qb * d ≤ Qtot)
    (hβ : |β| ≤ blockWidth D Qb q) (hE0 : 0 ≤ E)
    (hE : ∀ m k : ℕ, 0 < m → m ≤ Qtot → prefixError x ((k : ℝ) / m) (unitMean m k) ≤ m * E) :
    ‖FRes d a b L D ((r : ℝ) / (q : ℝ) + β) -
        (meanRes d a q r * meanRes d b q r) * (BulkCircle.U L D β) ^ 2‖ ≤
      8000 * (x : ℝ) * (Qtot : ℝ) * E := by
  let θ := (r : ℝ) / (q : ℝ) + β
  let Sa := SRes d a L D θ
  let Sb := SRes d b L D θ
  let Ma := meanRes d a q r * BulkCircle.U L D β
  let Mb := meanRes d b q r * BulkCircle.U L D β
  have hsplit : FRes d a b L D θ - (meanRes d a q r * meanRes d b q r) * (BulkCircle.U L D β) ^ 2 =
      (Sa - Ma) * Sb + Ma * (Sb - Mb) := by
    dsimp [FRes, θ, Sa, Sb, Ma, Mb]; ring
  rw [hsplit]
  have hEa := SRes_point_approx (r := r) hd ha hx hL hux hq hqQb hQtot hβ hE0 hE
  have hEb := SRes_point_approx (r := r) hd hb hx hL hux hq hqQb hQtot hβ hE0 hE
  have hSb : ‖Sb‖ ≤ 4 * (x : ℝ) := norm_SRes_le hd hb hux θ
  have hxU : ((L + D + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hux
  have hxL : (L : ℝ) ≤ x := by exact_mod_cast (show L ≤ x by omega)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hU : ‖BulkCircle.U L D β‖ ≤ 4 * (x : ℝ) := by
    unfold BulkCircle.U
    refine (norm_sub_le _ _).trans ?_
    linarith [BulkCircle.norm_kernel_le (L + D + 1) β, BulkCircle.norm_kernel_le L β, hxU, hxL, hx1]
  have hMa : ‖Ma‖ ≤ 4 * (x : ℝ) := by
    dsimp [Ma]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (meanRes_norm hd hq r)).trans hU
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hp1 : ‖Sa - Ma‖ * ‖Sb‖ ≤ (1000 * (Qtot : ℝ) * E) * (4 * (x : ℝ)) :=
    mul_le_mul hEa hSb (norm_nonneg _) (by positivity)
  have hp2 : ‖Ma‖ * ‖Sb - Mb‖ ≤ (4 * (x : ℝ)) * (1000 * (Qtot : ℝ) * E) :=
    mul_le_mul hMa hEb (norm_nonneg _) (by positivity)
  linarith

theorem remove_phase_res (d a b q r L D n m : ℕ) (hn : n = m + 2 * (L + 1)) (t : ℝ) :
    ‖integrandRes d a b L D n (GoldbachBlockGeometry.center q r + t) -
        centerTermRes d a b n q r * GoldbachEstermannKernel.twisted D m t‖ =
      ‖FRes d a b L D (GoldbachBlockGeometry.center q r + t) -
        (meanRes d a q r * meanRes d b q r) * (BulkCircle.U L D t) ^ 2‖ := by
  let c := GoldbachBlockGeometry.center q r
  have hR : (n : ℝ) = (m : ℝ) + 2 * ((L : ℝ) + 1) := by exact_mod_cast hn
  have he : phase (((L : ℝ) + 1) * t) ^ 2 * phase (-(n : ℝ) * (c + t)) =
      phase (-(n : ℝ) * c) * phase (-(m : ℝ) * t) := by
    rw [pow_two, ← BulkCircle.phase_add, ← BulkCircle.phase_add, ← BulkCircle.phase_add]
    congr 1; rw [hR]; ring
  have hmodel : ((meanRes d a q r * meanRes d b q r) * (BulkCircle.U L D t) ^ 2) *
      phase (-(n : ℝ) * (c + t)) =
      centerTermRes d a b n q r * GoldbachEstermannKernel.twisted D m t := by
    rw [BulkCircle.shifted_kernel, mul_pow]
    unfold centerTermRes GoldbachEstermannKernel.twisted
    change _ = _ * ((kernel D t) ^ 2 * phase (-(m : ℝ) * t))
    calc
      ((meanRes d a q r * meanRes d b q r) * (phase (((L : ℝ) + 1) * t) ^ 2 * kernel D t ^ 2)) *
          phase (-(n : ℝ) * (c + t)) =
        (meanRes d a q r * meanRes d b q r) * kernel D t ^ 2 *
          (phase (((L : ℝ) + 1) * t) ^ 2 * phase (-(n : ℝ) * (c + t))) := by ring
      _ = _ := by rw [he]; dsimp [c]; ring
  unfold integrandRes
  change ‖FRes d a b L D (c + t) * phase (-(n : ℝ) * (c + t)) - _‖ = _
  rw [← hmodel, ← sub_mul, norm_mul, BulkCircle.norm_phase, mul_one]

theorem meanRes_eq_filter {d c q : ℕ} (hd : 0 < d) (hc : c < d) (hq : 0 < q) (r : ℕ) :
    meanRes d c q r =
      (1 / ((q * d).totient : ℂ)) *
        ∑ s ∈ (range (q * d)).filter (fun s => s.Coprime (q * d) ∧ Nat.mod s d = c),
          phase ((s : ℝ) * (r : ℝ) / (q : ℝ)) := by
  have hdnz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hqnz : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdnzR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold meanRes unitMean
  have hlhs : (1 / (d : ℂ)) * (∑ u ∈ range d,
      phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
        ((∑ s ∈ (range (q * d)).filter (fun r => r.Coprime (q * d)),
          phase ((s : ℝ) * (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ)))) /
          ((q * d).totient : ℂ))) =
      ∑ s ∈ (range (q * d)).filter (fun r => r.Coprime (q * d)),
        ∑ u ∈ range d,
          (d : ℂ)⁻¹ *
            (phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
              (phase ((s : ℝ) * (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ))) *
                (((q * d).totient : ℂ))⁻¹)) := by
    rw [one_div, Finset.mul_sum]
    have hinner_u (u : ℕ) :
        (d : ℂ)⁻¹ *
          (phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
            ((∑ s ∈ (range (q * d)).filter (fun r => r.Coprime (q * d)),
              phase ((s : ℝ) * (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ)))) /
              ((q * d).totient : ℂ))) =
        ∑ s ∈ (range (q * d)).filter (fun r => r.Coprime (q * d)),
          (d : ℂ)⁻¹ *
            (phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
              (phase ((s : ℝ) * (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ))) *
                (((q * d).totient : ℂ))⁻¹)) := by
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [div_eq_mul_inv (phase _) (((q * d).totient : ℂ))]
    simp_rw [hinner_u]
    exact Finset.sum_comm
  rw [hlhs]
  have hterm (s : ℕ) :
      (∑ u ∈ range d,
          (d : ℂ)⁻¹ *
            (phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
              (phase ((s : ℝ) * (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ))) *
                (((q * d).totient : ℂ))⁻¹))) =
        if Nat.mod s d = c then
          (((q * d).totient : ℂ))⁻¹ * phase ((s : ℝ) * (r : ℝ) / (q : ℝ))
        else 0 := by
    have hrew (u : ℕ) :
        (d : ℂ)⁻¹ *
          (phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
            (phase ((s : ℝ) * (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ))) *
              (((q * d).totient : ℂ))⁻¹)) =
        ((d : ℂ)⁻¹ * (((q * d).totient : ℂ))⁻¹ * phase ((s : ℝ) * (r : ℝ) / (q : ℝ))) *
          phase ((((s : ℝ) - (c : ℝ)) * (u : ℝ)) / (d : ℝ)) := by
      have hp : phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
          phase ((s : ℝ) * (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ))) =
          phase ((s : ℝ) * (r : ℝ) / (q : ℝ)) *
            phase ((((s : ℝ) - (c : ℝ)) * (u : ℝ)) / (d : ℝ)) := by
        rw [← BulkCircle.phase_add, ← BulkCircle.phase_add]
        congr 1
        push_cast
        field_simp
        ring
      calc
        _ = (d : ℂ)⁻¹ * (((q * d).totient : ℂ))⁻¹ *
            (phase (-((c : ℝ) * (u : ℝ) / (d : ℝ))) *
              phase ((s : ℝ) * (((r * d + u * q : ℕ) : ℝ) / ((q * d : ℕ) : ℝ)))) := by ring
        _ = _ := by rw [hp]; ring
    simp_rw [hrew, ← Finset.mul_sum, sum_phase_res hd hc s]
    by_cases hm : Nat.mod s d = c
    · simp only [hm, ite_true]
      field_simp [hdnz]
    · simp [hm]
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  rw [← Finset.sum_filter, Finset.filter_filter, one_div, ← Finset.mul_sum]

theorem centerTermRes_one {d a b : ℕ} (hd : 0 < d) (_ha : a < d) (_hb : b < d) (n : ℕ) :
    centerTermRes d a b n 1 0 = centerTermRes d a b n 1 1 := by
  have hunit (u : ℕ) : unitMean (1 * d) (0 * d + u * 1) = unitMean (1 * d) (1 * d + u * 1) := by
    have hdnz : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold unitMean
    refine congrArg (· / ((1 * d).totient : ℂ)) (Finset.sum_congr rfl fun s _ => ?_)
    have heq : (s : ℝ) * (((1 * d + u * 1 : ℕ) : ℝ) / ((1 * d : ℕ) : ℝ)) =
        (s : ℝ) * (((0 * d + u * 1 : ℕ) : ℝ) / ((1 * d : ℕ) : ℝ)) + (s : ℝ) := by
      push_cast; field_simp; ring
    rw [heq, BulkCircle.phase_add, phase_nat_eq, mul_one (phase _)]
  have hm (c : ℕ) : meanRes d c 1 0 = meanRes d c 1 1 := by
    unfold meanRes
    refine congrArg ((1 / (d : ℂ)) * ·) (Finset.sum_congr rfl fun u _ => ?_)
    rw [hunit u]
  unfold centerTermRes GoldbachBlockGeometry.center
  rw [hm a, hm b]
  refine congrArg ((meanRes d a 1 1 * meanRes d b 1 1) * ·) ?_
  have hn0 : -(n : ℝ) * (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 0 := by norm_num
  have hn1 : -(n : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hn0, hn1, phase_zero_eq, phase_int_eq]

theorem phase_mod_nat (m h a : ℕ) (hm : 0 < m) :
    phase ((h : ℝ) * ((a % m : ℕ) : ℝ) / (m : ℝ)) = phase ((h : ℝ) * (a : ℝ) / (m : ℝ)) := by
  have hmnz : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hdiv := (Nat.div_add_mod a m).symm
  have ha_eq : (a : ℝ) = (m : ℝ) * ((a / m : ℕ) : ℝ) + ((a % m : ℕ) : ℝ) := by exact_mod_cast hdiv
  have hsplit : (h : ℝ) * (a : ℝ) / (m : ℝ) =
      (h : ℝ) * ((a % m : ℕ) : ℝ) / (m : ℝ) + ((h * (a / m) : ℕ) : ℝ) := by
    rw [ha_eq]; push_cast; field_simp; ring
  rw [hsplit, BulkCircle.phase_add, phase_nat_eq, mul_one]

theorem meanRes_mul_coprime {d c u v : ℕ} (hd : 0 < d) (hc : c < d)
    (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v) (hvd : v.Coprime d) (r1 r2 : ℕ) :
    meanRes d c (u * v) ((v * r1 + u * r2) % (u * v)) =
      meanRes d c u r1 * unitMean v r2 := by
  have huv_pos : 0 < u * v := Nat.mul_pos hu hv
  have hud_pos : 0 < u * d := Nat.mul_pos hu hd
  have hud_cop_v : (u * d).Coprime v := Nat.Coprime.mul_left huv hvd.symm
  rw [meanRes_eq_filter hd hc huv_pos, meanRes_eq_filter hd hc hu]
  unfold unitMean
  have hmul_uvd : u * v * d = u * d * v := by ring
  rw [hmul_uvd, Nat.totient_mul hud_cop_v, Nat.cast_mul]
  let S_big := (range (u * d * v)).filter (fun s => s.Coprime (u * d * v) ∧ Nat.mod s d = c)
  let S_left := (range (u * d)).filter (fun s1 => s1.Coprime (u * d) ∧ Nat.mod s1 d = c)
  let S_right := (range v).filter (fun s2 => s2.Coprime v)
  let splitS (s : ℕ) : ℕ × ℕ := (s % (u * d), s % v)
  have hmaps : S_big.image splitS ⊆ S_left ×ˢ S_right := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hcop, hmod⟩ := Finset.mem_filter.mp hs
    obtain ⟨hc1, hc2⟩ := Nat.coprime_mul_iff_right.mp hcop
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt s hud_pos), ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt s hv), ?_⟩⟩
    · rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hc1.gcd_eq_one
    · change (s % (u * d)) % d = c
      rw [Nat.mod_mod_of_dvd s (dvd_mul_left d u)]
      exact hmod
    · rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hc2.gcd_eq_one
  have hinj : Set.InjOn splitS (↑S_big) := by
    intro x hx y hy hxy
    have hx_lt : x < u * d * v := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hy_lt : y < u * d * v := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have h1 : x ≡ y [MOD u * d] := congrArg Prod.fst hxy
    have h2 : x ≡ y [MOD v] := congrArg Prod.snd hxy
    have h12 : x ≡ y [MOD u * d * v] := by
      rw [Nat.modEq_iff_dvd] at h1 h2 ⊢
      exact Int.natCast_dvd.mpr (hud_cop_v.mul_dvd_of_dvd_of_dvd
        (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2))
    exact h12.eq_of_lt_of_lt hx_lt hy_lt
  have hsurj : S_left ×ˢ S_right ⊆ S_big.image splitS := by
    intro p hp
    obtain ⟨s1, s2⟩ := p
    obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hp
    obtain ⟨hs1_lt, hs1_cop, hs1_mod⟩ := Finset.mem_filter.mp hs1
    obtain ⟨hs2_lt, hs2_cop⟩ := Finset.mem_filter.mp hs2
    let crt := Nat.chineseRemainder hud_cop_v s1 s2
    let s := crt.val % (u * d * v)
    have hs_mod1 : s ≡ s1 [MOD u * d] :=
      (Nat.mod_modEq crt.val (u * d * v)).of_dvd (dvd_mul_right (u * d) v) |>.trans crt.property.1
    have hs_mod2 : s ≡ s2 [MOD v] :=
      (Nat.mod_modEq crt.val (u * d * v)).of_dvd (dvd_mul_left v (u * d)) |>.trans crt.property.2
    have heq1 : s % (u * d) = s1 := by
      rw [Nat.ModEq] at hs_mod1
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hs1_lt)] at hs_mod1
    have heq2 : s % v = s2 := by
      rw [Nat.ModEq] at hs_mod2
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hs2_lt)] at hs_mod2
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hud_pos hv)), ?_, ?_⟩,
      Prod.ext heq1 heq2⟩
    · refine Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, heq1]
        exact hs1_cop.gcd_eq_one
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, heq2]
        exact hs2_cop.gcd_eq_one
    · change s % d = c
      rw [← Nat.mod_mod_of_dvd s (dvd_mul_left d u), heq1]
      exact hs1_mod
  have himg : S_big.image splitS = S_left ×ˢ S_right := Finset.Subset.antisymm hmaps hsurj
  have hsum_eq : (∑ s ∈ S_big, phase ((s : ℝ) * (((v * r1 + u * r2) % (u * v) : ℕ) : ℝ) / ((u * v : ℕ) : ℝ))) =
      (∑ s1 ∈ S_left, phase ((s1 : ℝ) * (r1 : ℝ) / (u : ℝ))) *
        (∑ s2 ∈ S_right, phase ((s2 : ℝ) * ((r2 : ℝ) / (v : ℝ)))) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', ← himg, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [phase_mod_nat (u * v) s (v * r1 + u * r2) huv_pos]
    have hunz : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hvnz : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    have hsplit_arg : (s : ℝ) * ((v * r1 + u * r2 : ℕ) : ℝ) / ((u * v : ℕ) : ℝ) =
        (r1 : ℝ) * (s : ℝ) / (u : ℝ) + (r2 : ℝ) * (s : ℝ) / (v : ℝ) := by
      push_cast; field_simp
    rw [hsplit_arg, BulkCircle.phase_add]
    have hleft_mod : phase ((r1 : ℝ) * (s : ℝ) / (u : ℝ)) =
        phase (((s % (u * d) : ℕ) : ℝ) * (r1 : ℝ) / (u : ℝ)) := by
      rw [← phase_mod_nat u r1 s hu]
      have hm : s % u = (s % (u * d)) % u := (Nat.mod_mod_of_dvd s (dvd_mul_right u d)).symm
      rw [hm, phase_mod_nat u r1 (s % (u * d)) hu]
      congr 1; ring
    have hright_mod : phase ((r2 : ℝ) * (s : ℝ) / (v : ℝ)) =
        phase (((s % v : ℕ) : ℝ) * ((r2 : ℝ) / (v : ℝ))) := by
      rw [← phase_mod_nat v r2 s hv]
      congr 1; ring
    rw [hleft_mod, hright_mod]
  change (1 / (((u * d).totient : ℂ) * (v.totient : ℂ))) * (∑ s ∈ S_big, _) =
    ((1 / ((u * d).totient : ℂ)) * (∑ s1 ∈ S_left, _)) * ((∑ s2 ∈ S_right, _) / (v.totient : ℂ))
  rw [hsum_eq]
  ring

theorem coeffRes_mul_coprime {d a b n u v : ℕ} (hd : 0 < d) (ha : a < d) (hb : b < d)
    (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v) (hvd : v.Coprime d) :
    coeffRes d a b n (u * v) = coeffRes d a b n u * coefficient v n := by
  have huv_pos : 0 < u * v := Nat.mul_pos hu hv
  let U_u := (range u).filter (fun r => r.Coprime u)
  let U_v := (range v).filter (fun r => r.Coprime v)
  let U_uv := (range (u * v)).filter (fun r => r.Coprime (u * v))
  let combine (x : ℕ × ℕ) : ℕ := (v * x.1 + u * x.2) % (u * v)
  have hmaps : (U_u ×ˢ U_v).image combine ⊆ U_uv := by
    intro z hz
    obtain ⟨⟨r1, r2⟩, hr12, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hr12
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ huv_pos), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, ← Nat.coprime_iff_gcd_eq_one]
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    · rw [Nat.coprime_add_mul_left_right]
      exact huv.mul_right (Finset.mem_filter.mp hr1).2.symm
    · rw [add_comm, Nat.coprime_add_mul_left_right]
      exact huv.symm.mul_right (Finset.mem_filter.mp hr2).2.symm
  have hinj : Set.InjOn combine (↑(U_u ×ˢ U_v)) := by
    rintro ⟨r1, r2⟩ hr12 ⟨s1, s2⟩ hs12 he
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hr12
    obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hs12
    have hcong : v * r1 + u * r2 ≡ v * s1 + u * s2 [MOD u * v] := he
    apply Prod.ext
    · have hm := hcong.of_dvd (dvd_mul_right u v)
      have hred : v * r1 ≡ v * s1 [MOD u] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hm
      exact (Nat.ModEq.cancel_left_of_coprime huv hred).eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hs1).1)
    · have hm := hcong.of_dvd (dvd_mul_left v u)
      have hred : u * r2 ≡ u * s2 [MOD v] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hm
      exact (Nat.ModEq.cancel_left_of_coprime huv.symm hred).eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hs2).1)
  have hcard_tot (m : ℕ) : ((range m).filter (fun r => r.Coprime m)).card = m.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext r; simp [Nat.coprime_comm]
  have hcovers : (U_u ×ˢ U_v).image combine = U_uv := by
    apply Finset.eq_of_subset_of_card_le hmaps
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    dsimp [U_u, U_v, U_uv]
    rw [hcard_tot, hcard_tot, hcard_tot, Nat.totient_mul huv]
  unfold coeffRes
  rw [← sum_centers_eq_coefficient v n]
  change (∑ r ∈ U_uv, centerTermRes d a b n (u * v) r) =
    (∑ r1 ∈ U_u, centerTermRes d a b n u r1) *
      (∑ r2 ∈ U_v, (unitMean v r2) ^ 2 * phase (-(n : ℝ) * ((r2 : ℝ) / (v : ℝ))))
  rw [← hcovers, Finset.sum_image hinj, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp [combine, centerTermRes, GoldbachBlockGeometry.center]
  rw [meanRes_mul_coprime hd ha hu hv huv hvd p.1 p.2,
    meanRes_mul_coprime hd hb hu hv huv hvd p.1 p.2]
  have hphase : phase (-(n : ℝ) * (((v * p.1 + u * p.2) % (u * v) : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) =
      phase (-(n : ℝ) * ((p.1 : ℝ) / (u : ℝ))) * phase (-(n : ℝ) * ((p.2 : ℝ) / (v : ℝ))) := by
    have hp_neg (m k : ℕ) (hm : 0 < m) :
        phase (-(n : ℝ) * ((k % m : ℕ) : ℝ) / (m : ℝ)) = phase (-(n : ℝ) * (k : ℝ) / (m : ℝ)) := by
      have hmnz : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      let q_km : ℕ := k / m
      let r_km : ℕ := k % m
      have hdiv : k = m * q_km + r_km := (Nat.div_add_mod k m).symm
      have hk_eq : (k : ℝ) = (m : ℝ) * (q_km : ℝ) + (r_km : ℝ) := by exact_mod_cast hdiv
      let z : ℤ := -(n : ℤ) * (q_km : ℤ)
      have hs : -(n : ℝ) * (k : ℝ) / (m : ℝ) =
          -(n : ℝ) * (r_km : ℝ) / (m : ℝ) + (z : ℝ) := by
        dsimp [z]; rw [hk_eq]; simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]; field_simp; ring
      rw [hs, BulkCircle.phase_add, phase_int_eq z, mul_one]
    rw [hp_neg (u * v) (v * p.1 + u * p.2) huv_pos]
    have hunz : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hvnz : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    rw [← BulkCircle.phase_add]
    congr 1
    push_cast; field_simp; ring
  have hrew : -(n : ℝ) * ((((v * p.1 + u * p.2) % (u * v) : ℕ) : ℝ) / ((u * v : ℕ) : ℝ)) =
      -(n : ℝ) * (((v * p.1 + u * p.2) % (u * v) : ℕ) : ℝ) / ((u * v : ℕ) : ℝ) := by ring
  rw [hrew, hphase]
  ring

theorem totient_mul_of_prime_factors_dvd {d u : ℕ} (hu : 0 < u)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ d) :
    (u * d).totient = u * d.totient := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rcases eq_or_lt_of_le (show 1 ≤ u by omega) with rfl | hu1
    · simp
    · let p := u.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpu : p ∣ u := Nat.minFac_dvd u
      obtain ⟨u', hu'⟩ := hpu
      have hu'_pos : 0 < u' := by
        by_contra h0
        simp [show u' = 0 by omega] at hu'
        omega
      have hu'_lt : u' < u := by nlinarith [hp.two_le, hu']
      have hpd : p ∣ d := hrad p hp (hu'.symm ▸ dvd_mul_right p u')
      have hp_ud : p ∣ u' * d := dvd_mul_of_dvd_right hpd u'
      have hrad' : ∀ q : ℕ, q.Prime → q ∣ u' → q ∣ d :=
        fun q hq hqu => hrad q hq (hu' ▸ dvd_mul_of_dvd_right hqu p)
      calc
        (u * d).totient = (p * (u' * d)).totient := by rw [hu', mul_assoc]
        _ = p * (u' * d).totient := Nat.totient_mul_of_dvd hp_ud
        _ = p * (u' * d.totient) := by rw [ih u' hu'_lt hu'_pos hrad']
        _ = u * d.totient := by rw [← mul_assoc, ← hu']

theorem coprime_mul_of_prime_factors_dvd {d u s : ℕ}
    (hrad : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ d) :
    s.Coprime (u * d) ↔ s.Coprime d := by
  rw [Nat.coprime_mul_iff_right]
  refine ⟨fun h => h.2, fun hsd => ⟨?_, hsd⟩⟩
  by_contra hnot
  have hne1 : Nat.gcd s u ≠ 1 := hnot
  let p := (Nat.gcd s u).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hp_gcd : p ∣ Nat.gcd s u := Nat.minFac_dvd _
  have hps : p ∣ s := hp_gcd.trans (Nat.gcd_dvd_left s u)
  have hpu : p ∣ u := hp_gcd.trans (Nat.gcd_dvd_right s u)
  have hpd : p ∣ d := hrad p hp hpu
  have hp1 : p ∣ 1 := hsd.gcd_eq_one ▸ Nat.dvd_gcd hps hpd
  exact hp.not_dvd_one hp1

theorem coeffRes_of_prime_factors_dvd {d a b n u : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d)
    (ha_cop : a.Coprime d) (hb_cop : b.Coprime d)
    (hn_mod : Nat.mod n d = Nat.mod (a + b) d)
    (hu : 0 < u) (hrad : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ d) :
    coeffRes d a b n u =
      if u ∣ d then (((u.totient : ℝ) / (d.totient : ℝ) ^ 2 : ℝ) : ℂ) else 0 := by
  have hmean (c : ℕ) (hc : c < d) (hc_cop : c.Coprime d) (r : ℕ) (hr_cop : r.Coprime u) :
      meanRes d c u r =
        if u ∣ d then (1 / (d.totient : ℂ)) * phase ((c : ℝ) * (r : ℝ) / (u : ℝ)) else 0 := by
    rw [meanRes_eq_filter hd hc hu r, totient_mul_of_prime_factors_dvd hu hrad]
    let img := (range u).image (fun j => c + j * d)
    have hset : (range (u * d)).filter (fun s => s.Coprime (u * d) ∧ Nat.mod s d = c) = img := by
      ext s
      simp only [img, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hs_lt, _, hs_mod⟩
        refine ⟨s / d, (Nat.div_lt_iff_lt_mul hd).mpr hs_lt, ?_⟩
        change s % d = c at hs_mod
        rw [← hs_mod, mul_comm (s / d) d, add_comm, Nat.div_add_mod]
      · rintro ⟨j, hj_lt, rfl⟩
        refine ⟨by nlinarith, ?_, ?_⟩
        · rw [coprime_mul_of_prime_factors_dvd hrad, Nat.coprime_add_mul_right_left]
          exact hc_cop
        · change (c + j * d) % d = c
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have hinj : Set.InjOn (fun j => c + j * d) (↑(range u)) := by
      intro i _ j _ hij
      dsimp only at hij
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    rw [hset, Finset.sum_image hinj]
    have hunz : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hunzC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hrew (j : ℕ) : phase (((c + j * d : ℕ) : ℝ) * (r : ℝ) / (u : ℝ)) =
        phase ((c : ℝ) * (r : ℝ) / (u : ℝ)) * phase ((((d * r : ℕ) : ℤ) : ℝ) * (j : ℝ) / (u : ℝ)) := by
      rw [← BulkCircle.phase_add]
      congr 1; push_cast; field_simp
    simp_rw [hrew, ← Finset.mul_sum, sum_phase_int_div hu ((d * r : ℕ) : ℤ)]
    have hdvd_iff : ((u : ℤ) ∣ ((d * r : ℕ) : ℤ)) ↔ u ∣ d := by
      rw [Int.ofNat_dvd]
      exact ⟨fun h => hr_cop.symm.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h r⟩
    by_cases hud : u ∣ d
    · rw [ite_eq_left (hdvd_iff.mpr hud), ite_eq_left hud]
      push_cast; field_simp [hunzC]
    · rw [ite_eq_right (mt hdvd_iff.mp hud), ite_eq_right hud]
      simp
  unfold coeffRes
  by_cases hud : u ∣ d
  · rw [ite_eq_left hud]
    have hterm (r : ℕ) (hr : r ∈ (range u).filter (fun r => r.Coprime u)) :
        centerTermRes d a b n u r = (1 / (d.totient : ℂ)) ^ 2 := by
      have hr_cop := (Finset.mem_filter.mp hr).2
      unfold centerTermRes GoldbachBlockGeometry.center
      rw [hmean a ha ha_cop r hr_cop, hmean b hb hb_cop r hr_cop, ite_eq_left hud, ite_eq_left hud]
      have hdvd_d : (d : ℤ) ∣ ((a : ℤ) + (b : ℤ) - (n : ℤ)) := by
        let _ : NeZero d := ⟨hd.ne'⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add,
          Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
        simpa [Nat.cast_add] using (ZMod.natCast_eq_natCast_iff' (a + b) n d).mpr hn_mod.symm
      have hdvd_u : (u : ℤ) ∣ ((a : ℤ) + (b : ℤ) - (n : ℤ)) :=
        (Int.ofNat_dvd.mpr hud).trans hdvd_d
      obtain ⟨kz, hkz⟩ := hdvd_u
      have hunz : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
      have hph : phase ((a : ℝ) * (r : ℝ) / (u : ℝ)) * phase ((b : ℝ) * (r : ℝ) / (u : ℝ)) *
          phase (-(n : ℝ) * ((r : ℝ) / (u : ℝ))) = 1 := by
        rw [← BulkCircle.phase_add, ← BulkCircle.phase_add]
        have hkzR : (a : ℝ) + (b : ℝ) - (n : ℝ) = (u : ℝ) * (kz : ℝ) := by exact_mod_cast hkz
        have he : (a : ℝ) * (r : ℝ) / (u : ℝ) + (b : ℝ) * (r : ℝ) / (u : ℝ) +
            -(n : ℝ) * ((r : ℝ) / (u : ℝ)) = ((kz * (r : ℤ) : ℤ) : ℝ) := by
          calc
            _ = ((a : ℝ) + (b : ℝ) - (n : ℝ)) * (r : ℝ) / (u : ℝ) := by ring
            _ = ((u : ℝ) * (kz : ℝ)) * (r : ℝ) / (u : ℝ) := by rw [hkzR]
            _ = ((kz * (r : ℤ) : ℤ) : ℝ) := by push_cast; field_simp
        rw [he, phase_int_eq]
      calc
        ((1 / (d.totient : ℂ)) * phase ((a : ℝ) * (r : ℝ) / (u : ℝ))) *
            ((1 / (d.totient : ℂ)) * phase ((b : ℝ) * (r : ℝ) / (u : ℝ))) *
            phase (-(n : ℝ) * ((r : ℝ) / (u : ℝ))) =
          (1 / (d.totient : ℂ)) ^ 2 *
            (phase ((a : ℝ) * (r : ℝ) / (u : ℝ)) * phase ((b : ℝ) * (r : ℝ) / (u : ℝ)) *
              phase (-(n : ℝ) * ((r : ℝ) / (u : ℝ)))) := by ring
        _ = (1 / (d.totient : ℂ)) ^ 2 := by rw [hph, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((range u).filter (fun r => r.Coprime u)).card = u.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext r; simp [Nat.coprime_comm]
    rw [hcard]
    push_cast
    ring
  · rw [ite_eq_right hud]
    refine Finset.sum_eq_zero fun r hr => ?_
    unfold centerTermRes
    rw [hmean a ha ha_cop r (Finset.mem_filter.mp hr).2, ite_eq_right hud, zero_mul, zero_mul]

theorem exists_rad_coprime_split (d q : ℕ) (hq : 0 < q) :
    ∃ u v : ℕ, q = u * v ∧ 0 < u ∧ 0 < v ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p ∣ d) ∧ v.Coprime d := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨1, 1, by simp, zero_lt_one, zero_lt_one, fun p hp h1 => (hp.not_dvd_one h1).elim, Nat.coprime_one_left d⟩
  | prime_pow p k hp _hk =>
    by_cases hpd : p ∣ d
    · refine ⟨p ^ k, 1, by simp, pow_pos hp.pos k, zero_lt_one, ?_, Nat.coprime_one_left d⟩
      intro r hr hr_dvd
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hr_dvd)
      exact hrp ▸ hpd
    · refine ⟨1, p ^ k, by simp, zero_lt_one, pow_pos hp.pos k,
        fun r hr h1 => (hr.not_dvd_one h1).elim, ?_⟩
      exact ((hp.coprime_iff_not_dvd).mpr hpd).pow_left k
  | coprime a b ha hb _hab ia ib =>
    obtain ⟨u1, v1, rfl, hu1, hv1, hrad1, hcop1⟩ := ia (by omega)
    obtain ⟨u2, v2, rfl, hu2, hv2, hrad2, hcop2⟩ := ib (by omega)
    refine ⟨u1 * u2, v1 * v2, by ring, Nat.mul_pos hu1 hu2, Nat.mul_pos hv1 hv2, ?_, hcop1.mul_left hcop2⟩
    intro p hp hp_mul
    rcases hp.dvd_mul.mp hp_mul with h1 | h2
    · exact hrad1 p hp h1
    · exact hrad2 p hp h2

theorem coeffRes_im_zero {d a b n q : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d)
    (ha_cop : a.Coprime d) (hb_cop : b.Coprime d)
    (hn_mod : Nat.mod n d = Nat.mod (a + b) d) (hq : 0 < q) :
    (coeffRes d a b n q).im = 0 := by
  obtain ⟨u, v, rfl, hu, hv, hrad, hvd⟩ := exists_rad_coprime_split d q hq
  have huv : u.Coprime v := by
    by_contra hnot
    let p := (Nat.gcd u v).minFac
    have hp : p.Prime := Nat.minFac_prime hnot
    have hpu : p ∣ u := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left u v)
    have hpv : p ∣ v := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right u v)
    have hpd : p ∣ d := hrad p hp hpu
    exact hp.not_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd hpv hpd)
  rw [coeffRes_mul_coprime hd ha hb hu hv huv hvd,
    coeffRes_of_prime_factors_dvd hd ha hb ha_cop hb_cop hn_mod hu hrad]
  by_cases hud : u ∣ d
  · rw [ite_eq_left hud, Complex.mul_im, Complex.ofReal_im, zero_mul,
      coefficient_im_zero n hv, mul_zero, add_zero]
  · rw [ite_eq_right hud, zero_mul, Complex.zero_im]

theorem sum_coeffRes_weighted {d a b n Q : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d)
    (ha_cop : a.Coprime d) (hb_cop : b.Coprime d)
    (hn_mod : Nat.mod n d = Nat.mod (a + b) d)
    (W : ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, (coeffRes d a b n q).re * W q) =
      ∑ u ∈ d.divisors, ((u.totient : ℝ) / (d.totient : ℝ) ^ 2) *
        ∑ v ∈ (Icc 1 (Q / u)).filter (fun v => v.Coprime d),
          (coefficient v n).re * W (u * v) := by
  simp_rw [Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_sigma d.divisors
    (fun u => (Icc 1 (Q / u)).filter (fun v => v.Coprime d))
    (fun p => ((p.1.totient : ℝ) / (d.totient : ℝ) ^ 2) * ((coefficient p.2 n).re * W (p.1 * p.2))))
  symm
  apply Finset.sum_bij_ne_zero (fun (p : Σ _ : ℕ, ℕ) _ _ => p.1 * p.2)
  · intro p hp _
    rcases Finset.mem_sigma.mp hp with ⟨hu_div, hv_mem⟩
    have hu_pos : 0 < p.1 := Nat.pos_of_mem_divisors hu_div
    obtain ⟨hv_icc, _⟩ := Finset.mem_filter.mp hv_mem
    obtain ⟨hv1, hvhi⟩ := Finset.mem_Icc.mp hv_icc
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hu_pos hv1,
      (mul_comm p.1 p.2).trans_le ((Nat.le_div_iff_mul_le hu_pos).mp hvhi)⟩
  · intro p1 hp1 _ p2 hp2 _ heq
    rcases Finset.mem_sigma.mp hp1 with ⟨hu1, hv1⟩
    rcases Finset.mem_sigma.mp hp2 with ⟨hu2, hv2⟩
    have hu1_dvd : p1.1 ∣ d := (Nat.mem_divisors.mp hu1).1
    have hu2_dvd : p2.1 ∣ d := (Nat.mem_divisors.mp hu2).1
    have hv1_cop : p1.2.Coprime d := (Finset.mem_filter.mp hv1).2
    have hv2_cop : p2.2.Coprime d := (Finset.mem_filter.mp hv2).2
    have hcop12 : p1.1.Coprime p2.2 := hv2_cop.symm.coprime_dvd_left hu1_dvd
    have hcop21 : p2.1.Coprime p1.2 := hv1_cop.symm.coprime_dvd_left hu2_dvd
    have hd12 : p1.1 ∣ p2.1 := hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p1.1 p1.2)
    have hd21 : p2.1 ∣ p1.1 := hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p2.1 p2.2)
    have hu_eq : p1.1 = p2.1 := Nat.dvd_antisymm hd12 hd21
    have hv_eq : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hu1) (hu_eq ▸ heq)
    cases p1; cases p2; dsimp only at hu_eq hv_eq; subst hu_eq; subst hv_eq; rfl
  · intro q hq hnz
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨u, v, hquv, hu, hv, hrad, hvd⟩ := exists_rad_coprime_split d q hq1
    have huv : u.Coprime v := by
      by_contra hnot
      let p := (Nat.gcd u v).minFac
      have hp : p.Prime := Nat.minFac_prime hnot
      exact hp.not_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd
        ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right u v))
        (hrad p hp ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left u v))))
    have hc_eq : coeffRes d a b n q =
        (if u ∣ d then (((u.totient : ℝ) / (d.totient : ℝ) ^ 2 : ℝ) : ℂ) else 0) * coefficient v n := by
      rw [hquv, coeffRes_mul_coprime hd ha hb hu hv huv hvd,
        coeffRes_of_prime_factors_dvd hd ha hb ha_cop hb_cop hn_mod hu hrad]
    have hud : u ∣ d := by
      by_contra hnd
      apply hnz
      rw [hc_eq, ite_eq_right hnd, zero_mul, Complex.zero_re, zero_mul]
    have hv_le : v ≤ Q / u := (Nat.le_div_iff_mul_le hu).mpr (mul_comm u v ▸ hquv ▸ hqQ)
    refine ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hud, hd.ne'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv, hv_le⟩, hvd⟩⟩, ?_, hquv.symm⟩
    intro hzero
    dsimp only at hzero
    apply hnz
    rw [hc_eq, ite_eq_left hud, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hquv]
    linarith [hzero]
  · intro p hp _
    rcases Finset.mem_sigma.mp hp with ⟨hu_div, hv_mem⟩
    have hu_pos : 0 < p.1 := Nat.pos_of_mem_divisors hu_div
    have hu_dvd : p.1 ∣ d := (Nat.mem_divisors.mp hu_div).1
    obtain ⟨hv_icc, hv_cop⟩ := Finset.mem_filter.mp hv_mem
    have hv_pos : 0 < p.2 := (Finset.mem_Icc.mp hv_icc).1
    have huv : p.1.Coprime p.2 := hv_cop.symm.coprime_dvd_left hu_dvd
    have hrad : ∀ r : ℕ, r.Prime → r ∣ p.1 → r ∣ d := fun _ _ hr => hr.trans hu_dvd
    rw [coeffRes_mul_coprime hd ha hb hu_pos hv_pos huv hv_cop,
      coeffRes_of_prime_factors_dvd hd ha hb ha_cop hb_cop hn_mod hu_pos hrad,
      ite_eq_left hu_dvd, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

theorem sum_norm_coeffRes_le {d a b n Q : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d)
    (ha_cop : a.Coprime d) (hb_cop : b.Coprime d)
    (hn_mod : Nat.mod n d = Nat.mod (a + b) d) :
    (∑ q ∈ Icc 1 Q, ‖coeffRes d a b n q‖) ≤ 4 * (d : ℝ) * Real.sqrt Q := by
  have hterm (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ‖coeffRes d a b n q‖ ≤
        ∑ u ∈ d.divisors, ((u.totient : ℝ) / (d.totient : ℝ) ^ 2) *
          if u ∣ q ∧ (q / u).Coprime d then ‖coefficient (q / u) n‖ else 0 := by
    obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq
    obtain ⟨u, v, hquv, hu, hv, hrad, hvd⟩ := exists_rad_coprime_split d q hq1
    have huv : u.Coprime v := by
      by_contra hnot
      let p := (Nat.gcd u v).minFac
      have hp : p.Prime := Nat.minFac_prime hnot
      exact hp.not_dvd_one (hvd.gcd_eq_one ▸ Nat.dvd_gcd
        ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right u v))
        (hrad p hp ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left u v))))
    rw [hquv, coeffRes_mul_coprime hd ha hb hu hv huv hvd,
      coeffRes_of_prime_factors_dvd hd ha hb ha_cop hb_cop hn_mod hu hrad]
    by_cases hud : u ∣ d
    · rw [ite_eq_left hud, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hdiv_eq : u * v / u = v := Nat.mul_div_right v hu
      have hmem : u ∈ d.divisors := Nat.mem_divisors.mpr ⟨hud, hd.ne'⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun u' => ((u'.totient : ℝ) / (d.totient : ℝ) ^ 2) *
        if u' ∣ u * v ∧ (u * v / u').Coprime d then ‖coefficient (u * v / u') n‖ else 0)
        (fun u' _ => by split_ifs <;> positivity) hmem)
      rw [ite_eq_left ⟨dvd_mul_right u v, hdiv_eq.symm ▸ hvd⟩, hdiv_eq]
    · rw [ite_eq_right hud, zero_mul, norm_zero]
      exact Finset.sum_nonneg fun u' _ => by split_ifs <;> positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_comm]
  have hinner (u : ℕ) (hu_div : u ∈ d.divisors) :
      (∑ q ∈ Icc 1 Q, ((u.totient : ℝ) / (d.totient : ℝ) ^ 2) *
        if u ∣ q ∧ (q / u).Coprime d then ‖coefficient (q / u) n‖ else 0) ≤
      ((u.totient : ℝ) / (d.totient : ℝ) ^ 2) * (4 * Real.sqrt Q) := by
    have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu_div
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let Su := (Icc 1 Q).filter (fun q => u ∣ q ∧ (q / u).Coprime d)
    have hinj : Set.InjOn (fun q => q / u) (↑Su) := by
      intro q1 hq1 q2 hq2 heq
      obtain ⟨_, ⟨v1, rfl⟩, _⟩ := Finset.mem_filter.mp hq1
      obtain ⟨_, ⟨v2, rfl⟩, _⟩ := Finset.mem_filter.mp hq2
      dsimp only at heq
      rw [Nat.mul_div_right v1 hu_pos, Nat.mul_div_right v2 hu_pos] at heq
      rw [heq]
    have hsub : Su.image (fun q => q / u) ⊆ Icc 1 Q := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hq_icc, ⟨w, rfl⟩, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq_icc
      have hw1 : 1 ≤ w := by
        by_contra hw0
        simp [show w = 0 by omega] at hq1
      rw [Nat.mul_div_right w hu_pos]
      exact Finset.mem_Icc.mpr ⟨hw1, le_trans (Nat.le_mul_of_pos_left w hu_pos) hqQ⟩
    rw [← Finset.sum_filter]
    change (∑ q ∈ Su, ‖coefficient (q / u) n‖) ≤ 4 * Real.sqrt Q
    rw [← Finset.sum_image (f := fun v => ‖coefficient v n‖) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans
      (sum_norm_coefficient_le_sqrt Q n)
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.sum_mul]
  have hphi_sum : (∑ u ∈ d.divisors, (u.totient : ℝ) / (d.totient : ℝ) ^ 2) ≤ (d : ℝ) := by
    rw [← Finset.sum_div]
    have hst : (∑ u ∈ d.divisors, (u.totient : ℝ)) = (d : ℝ) := by
      exact_mod_cast Nat.sum_totient d
    rw [hst]
    have hphi1 : (1 : ℝ) ≤ (d.totient : ℝ) ^ 2 := by
      have hp : 1 ≤ d.totient := Nat.totient_pos.mpr hd
      have hpR : (1 : ℝ) ≤ d.totient := by exact_mod_cast hp
      nlinarith
    exact div_le_self (Nat.cast_nonneg d) hphi1
  calc
    (∑ u ∈ d.divisors, (u.totient : ℝ) / (d.totient : ℝ) ^ 2) * (4 * Real.sqrt Q) ≤
      (d : ℝ) * (4 * Real.sqrt Q) := mul_le_mul_of_nonneg_right hphi_sum (by positivity)
    _ = 4 * (d : ℝ) * Real.sqrt Q := by ring

theorem arithmetic_floor_coprime {Q d n : ℕ} (hn : Even n) (W : ℕ → ℝ)
    (hnonneg : ∀ k, 0 ≤ W k)
    (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (hcut : ∀ v, Q < v → W v = 0) :
    W 1 / 3 ≤ ∑ v ∈ (Icc 1 Q).filter (fun v => v.Coprime d), (coefficient v n).re * W v := by
  let P := (range (Q + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ d)
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬ p ∣ n)
  have hGB : G ∪ B = P := by ext p; simp [G, B]; tauto
  have hB (p : ℕ) (hp : p ∈ B) : (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    have hp' := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hp'.1).2.1
    have hne : p ≠ 2 := fun e => hp'.2 (e ▸ even_iff_two_dvd.mp hn)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ∣ n :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩
  have hsigned : ∀ (G0 : Finset ℕ), (∀ p ∈ G0, p.Prime ∧ p ∣ n) → ∀ (m : ℕ), 0 < m →
      W m / 3 ≤ ∑ t ∈ (G0 ∪ B).powerset, (∏ p ∈ t, localCoefficient p n) * W (m * ∏ p ∈ t, p) := by
    intro G0
    induction G0 using Finset.induction_on with
    | empty =>
      intro _ m hm
      rw [empty_union]
      refine (negative_factors_lower (fun p hp => (hB p hp).1) W hnonneg hmono hm).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun t ht => ?_
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      simp [localCoefficient, badFactor, (hB p (Finset.mem_powerset.mp ht hp)).2]
    | @insert p G0 hp ih =>
      intro hG0 m hm
      have hp' := hG0 p (Finset.mem_insert_self _ _)
      have hG0' : ∀ r ∈ G0, r.Prime ∧ r ∣ n := fun r hr => hG0 _ (Finset.mem_insert_of_mem hr)
      have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
      have hpGB : p ∉ G0 ∪ B := by simp [hp, hpB]
      have hsign : 0 ≤ localCoefficient p n := by
        have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
        simp [localCoefficient, hp'.2, le_of_lt h1]
      rw [insert_union, Finset.sum_powerset_insert hpGB]
      have hsec : 0 ≤ ∑ t ∈ (G0 ∪ B).powerset, (∏ r ∈ insert p t, localCoefficient r n) *
          W (m * ∏ r ∈ insert p t, r) := by
        calc
          0 ≤ localCoefficient p n * (∑ t ∈ (G0 ∪ B).powerset, (∏ r ∈ t, localCoefficient r n) *
              W (m * p * ∏ r ∈ t, r)) :=
            mul_nonneg hsign ((div_nonneg (hnonneg _) (by norm_num)).trans
              (ih hG0' (m * p) (Nat.mul_pos hm hp'.1.pos)))
          _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t ht => ?_
            have hpt : p ∉ t := fun h => hpGB (Finset.mem_powerset.mp ht h)
            rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ← mul_assoc m, mul_assoc (localCoefficient p n)]
      linarith [ih hG0' m hm]
  have hfloor := hsigned G hG 1 zero_lt_one
  rw [hGB] at hfloor
  have hprimeP {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime ∧ ¬ p ∣ d :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  have hprod_coeff (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
      coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp [coefficient_one]
    | @insert p s hp ih =>
      have hpr := hs p (Finset.mem_insert_self _ _)
      have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
      have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
        (Nat.coprime_primes hpr (hs' r hr)).mpr fun he => hp (he ▸ hr)
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        coefficient_mul hpr.pos (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
        coefficient_prime hpr, ih hs', Complex.ofReal_mul]
  have hnot_sqfree (v : ℕ) (hv : 0 < v) (hns : ¬ Squarefree v) : coefficient v n = 0 := by
    induction v using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => exact (hns squarefree_one).elim
    | prime_pow p k hp _hk =>
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => exact (hns (by simpa using hp.squarefree)).elim
        | succ j => exact coefficient_higher_power hp j n
    | coprime x y hx hy hxy ix iy =>
      rw [coefficient_mul (by omega) (by omega) hxy]
      by_cases hsx : Squarefree x
      · rw [iy (by omega) (fun hy' => hns ((Nat.squarefree_mul hxy).mpr ⟨hsx, hy'⟩)), mul_zero]
      · rw [ix (by omega) hsx, zero_mul]
  have hreidx : (∑ v ∈ (Icc 1 Q).filter (fun v => v.Coprime d), (coefficient v n).re * W v) =
      ∑ t ∈ P.powerset, (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) := by
    symm
    apply Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
    · intro t ht hnz
      have hpos : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p hp => (hprimeP ht p hp).1.pos
      have hle : ∏ p ∈ t, p ≤ Q := le_of_not_gt fun hgt => hnz (by rw [hcut _ hgt, mul_zero])
      have hcop : (∏ p ∈ t, p).Coprime d := Nat.coprime_prod_left_iff.mpr fun p hp =>
        ((hprimeP ht p hp).1.coprime_iff_not_dvd).mpr (hprimeP ht p hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hcop⟩
    · intro s hs _ t ht _ he
      exact (Nat.primeFactors_prod (fun p hp => (hprimeP hs p hp).1)).symm.trans
        ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (fun p hp => (hprimeP ht p hp).1)))
    · intro v hv hnz
      obtain ⟨hv_icc, hv_cop⟩ := Finset.mem_filter.mp hv
      obtain ⟨hv1, hvQ⟩ := Finset.mem_Icc.mp hv_icc
      have hsq : Squarefree v := by
        by_contra hns
        exact hnz (by rw [hnot_sqfree v hv1 hns]; simp)
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      have hsub : v.primeFactors ∈ P.powerset := by
        refine Finset.mem_powerset.mpr fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd : ¬ p ∣ d := fun hdvd =>
          hpr.not_dvd_one (hv_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdvd)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_of_mem_primeFactors hp).trans hvQ)), hpr, hpd⟩
      have hc := hprod_coeff v.primeFactors (fun p hp => (hprimeP hsub p hp).1)
      rw [hprod] at hc
      refine ⟨v.primeFactors, hsub, ?_, hprod⟩
      intro hh
      rw [hprod] at hh
      rw [hc, Complex.ofReal_re] at hnz
      exact hnz hh
    · intro t ht _
      rw [hprod_coeff t (fun p hp => (hprimeP ht p hp).1), Complex.ofReal_re]
  rw [hreidx]
  simpa only [one_mul] using hfloor

def anchoredModelRes (d a b M Q n m : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, (coeffRes d a b n q).re *
    ∫ t in -(blockWidth M Q q)..blockWidth M Q q, (GoldbachEstermannKernel.twisted M m t).re

theorem anchoredModelRes_real {d a b n : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d)
    (ha_cop : a.Coprime d) (hb_cop : b.Coprime d)
    (hn_mod : Nat.mod n d = Nat.mod (a + b) d) (M Q m : ℕ) :
    (∑ q ∈ Icc 1 Q, coeffRes d a b n q *
      ∫ t in -(blockWidth M Q q)..blockWidth M Q q, GoldbachEstermannKernel.twisted M m t).re =
      anchoredModelRes d a b M Q n m := by
  rw [Complex.re_sum]
  unfold anchoredModelRes
  refine Finset.sum_congr rfl fun q hq => ?_
  have hc : Continuous (GoldbachEstermannKernel.twisted M m) := by
    unfold GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  rw [Complex.mul_re, coeffRes_im_zero hd ha hb ha_cop hb_cop hn_mod (Finset.mem_Icc.mp hq).1,
    zero_mul, sub_zero]
  exact congrArg ((coeffRes d a b n q).re * ·)
    (intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (hc.intervalIntegrable _ _)).symm

theorem anchoredModelRes_floor {d a b M Q n m : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d)
    (ha_cop : a.Coprime d) (hb_cop : b.Coprime d)
    (hn_mod : Nat.mod n d = Nat.mod (a + b) d)
    (hM : 0 < M) (hQ : 1 ≤ Q) (hdis : 2 * Q ≤ M) (hmode : m ≤ M) (heven : Even n) :
    (M : ℝ) / (72 * (d : ℝ) ^ 2) - 4 * (d : ℝ) * Real.sqrt Q * ((M : ℝ) - m) ≤
      anchoredModelRes d a b M Q n m := by
  let W (q : ℕ) : ℝ := if q ≤ Q then kernelMass M (blockWidth M Q q) else 0
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hwr (q : ℕ) : 0 ≤ blockWidth M Q q := by unfold blockWidth; positivity
  have hn' : 0 ≤ (M : ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hmode)
  have hnon (q : ℕ) : 0 ≤ W q := by
    dsimp only [W]; split_ifs
    · exact intervalIntegral.integral_nonneg (by linarith [hwr q]) fun _ _ => sq_nonneg _
    · rfl
  have hmono (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) : W j ≤ W i := by
    by_cases hj : j ≤ Q
    · simp only [W, ite_eq_left hj, ite_eq_left (hij.trans hj)]
      apply kernelMass_mono (hwr j)
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by exact_mod_cast hi) hMr)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hMr.le
    · simp only [W, ite_eq_right hj]; exact hnon i
  have hinner_floor (u : ℕ) (hu_div : u ∈ d.divisors) :
      W u / 3 ≤ ∑ v ∈ (Icc 1 (Q / u)).filter (fun v => v.Coprime d),
        (coefficient v n).re * W (u * v) := by
    have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu_div
    have hfl := arithmetic_floor_coprime (Q := Q / u) (d := d) heven (fun v => W (u * v))
      (fun k => hnon (u * k))
      (fun i j hi hij => hmono (u * i) (u * j) (Nat.mul_pos hu_pos hi) (Nat.mul_le_mul_left u hij))
      (fun v hv => by
        have hgt : Q < u * v := mul_comm v u ▸ (Nat.div_lt_iff_lt_mul hu_pos).mp hv
        simp [W, not_le.mpr hgt])
    simpa [mul_one] using hfl
  have h1_mem : 1 ∈ d.divisors := Nat.one_mem_divisors.mpr hd.ne'
  have hmain_sum : (M : ℝ) / (72 * (d : ℝ) ^ 2) ≤ ∑ q ∈ Icc 1 Q, (coeffRes d a b n q).re * W q := by
    rw [sum_coeffRes_weighted hd ha hb ha_cop hb_cop hn_mod W]
    have hnon_u (u : ℕ) (hu_div : u ∈ d.divisors) :
        0 ≤ ((u.totient : ℝ) / (d.totient : ℝ) ^ 2) *
          ∑ v ∈ (Icc 1 (Q / u)).filter (fun v => v.Coprime d), (coefficient v n).re * W (u * v) :=
      mul_nonneg (by positivity) ((div_nonneg (hnon u) (by norm_num)).trans (hinner_floor u hu_div))
    have h1_bw : 1 / (6 * (M : ℝ)) ≤ blockWidth M Q 1 := by
      unfold blockWidth; simp only [Nat.cast_one, one_mul]
      rw [div_le_div_iff₀ (by positivity) hMr]; nlinarith [mul_le_mul_of_nonneg_right hQr hMr.le]
    have hW1 : (M : ℝ) / 72 ≤ W 1 / 3 := by
      have hk := kernelMass_floor hM h1_bw
      have hw1 : W 1 = kernelMass M (blockWidth M Q 1) := by simp [W, hQ]
      linarith
    have hphi_le : (d.totient : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.totient_le d) 2
    have hphi_pos : (0 : ℝ) < (d.totient : ℝ) ^ 2 := by
      have hp : 0 < d.totient := Nat.totient_pos.mpr hd
      have hpR : (0 : ℝ) < d.totient := by exact_mod_cast hp
      positivity
    calc
      (M : ℝ) / (72 * (d : ℝ) ^ 2) ≤ (M : ℝ) / (72 * (d.totient : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = (1 / (d.totient : ℝ) ^ 2) * ((M : ℝ) / 72) := by ring
      _ ≤ ((1 : ℕ).totient : ℝ) / (d.totient : ℝ) ^ 2 * (W 1 / 3) := by
        simp only [Nat.totient_one, Nat.cast_one]
        exact mul_le_mul_of_nonneg_left hW1 (by positivity)
      _ ≤ ((1 : ℕ).totient : ℝ) / (d.totient : ℝ) ^ 2 *
          ∑ v ∈ (Icc 1 (Q / 1)).filter (fun v => v.Coprime d), (coefficient v n).re * W (1 * v) :=
        mul_le_mul_of_nonneg_left (hinner_floor 1 h1_mem) (by positivity)
      _ ≤ _ := Finset.single_le_sum hnon_u h1_mem
  have hdiff (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (coeffRes d a b n q).re * W q - (coeffRes d a b n q).re *
        (∫ t in -(blockWidth M Q q)..blockWidth M Q q, (GoldbachEstermannKernel.twisted M m t).re) ≤
      ‖coeffRes d a b n q‖ * ((M : ℝ) - m) := by
    have hle : blockWidth M Q q ≤ 1 / 2 := by
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hdis' : 2 * (Q : ℝ) ≤ M := by exact_mod_cast hdis
      unfold blockWidth
      apply (div_le_iff₀ (mul_pos (by linarith) hMr)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hq' hMr.le]
    obtain ⟨hpos, hloss⟩ := GoldbachEstermannKernel.loss_on_interval M m hmode
      (neg_le_neg hle) (by linarith [hwr q] : -(blockWidth M Q q) ≤ blockWidth M Q q) hle
    rw [← mul_sub, show W q = kernelMass M (blockWidth M Q q) by simp [W, (Finset.mem_Icc.mp hq).2]]
    exact mul_le_mul (Complex.re_le_norm _) hloss hpos (norm_nonneg _)
  have htot := Finset.sum_le_sum hdiff
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at htot
  have hcoef := mul_le_mul_of_nonneg_right (sum_norm_coeffRes_le hd ha hb ha_cop hb_cop hn_mod (Q := Q)) hn'
  unfold anchoredModelRes
  linarith

theorem total_FRes_error {d a b x Qb Qtot L D : ℕ} {E : ℝ}
    (hd : 0 < d) (ha : a < d) (hb : b < d)
    (hx : x ≤ 64 * D) (hL : 0 < L) (hux : L + D + 1 ≤ x)
    (hQb : 1 ≤ Qb) (hQtot : Qb * d ≤ Qtot) (hE0 : 0 ≤ E)
    (hE : ∀ m k : ℕ, 0 < m → m ≤ Qtot → prefixError x ((k : ℝ) / m) (unitMean m k) ≤ m * E) :
    (∑ q ∈ Icc 1 Qb, ∑ r ∈ range (q + 1),
      ∫ β in -(blockWidth D Qb q)..blockWidth D Qb q,
        ‖FRes d a b L D ((r : ℝ) / (q : ℝ) + β) -
          (meanRes d a q r * meanRes d b q r) * (BulkCircle.U L D β) ^ 2‖) ≤
      2048000 * (Qb : ℝ) ^ 3 * (Qtot : ℝ) * E := by
  let B : ℝ := 1024000 * (Qb : ℝ) * (Qtot : ℝ) * E
  have hQbr : (1 : ℝ) ≤ Qb := by exact_mod_cast hQb
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hD : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hxr : (x : ℝ) ≤ 64 * D := by exact_mod_cast hx
  have hf (q r : ℕ) : Continuous (fun β =>
      ‖FRes d a b L D ((r : ℝ) / (q : ℝ) + β) -
        (meanRes d a q r * meanRes d b q r) * (BulkCircle.U L D β) ^ 2‖) := by
    have hc1 : Continuous (fun β => FRes d a b L D ((r : ℝ) / (q : ℝ) + β)) :=
      (FRes_cont d a b L D).comp (continuous_const.add continuous_id)
    have hc2 : Continuous (fun β => (meanRes d a q r * meanRes d b q r) * (BulkCircle.U L D β) ^ 2) := by
      unfold BulkCircle.U kernel phase; fun_prop
    exact (hc1.sub hc2).norm
  have heach (q r : ℕ) (hq : 0 < q) (hqQb : q ≤ Qb) :
      (∫ β in -(blockWidth D Qb q)..blockWidth D Qb q,
        ‖FRes d a b L D ((r : ℝ) / (q : ℝ) + β) -
          (meanRes d a q r * meanRes d b q r) * (BulkCircle.U L D β) ^ 2‖) ≤ B := by
    let W := blockWidth D Qb q
    let K := 8000 * (x : ℝ) * (Qtot : ℝ) * E
    have hw : 0 ≤ W := by unfold W blockWidth; positivity
    have hsmall : W ≤ (Qb : ℝ) / (D : ℝ) := by
      unfold W blockWidth
      apply div_le_div_of_nonneg_left (by positivity) hD
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (1 : ℝ) ≤ q) hD.le
    calc
      _ ≤ ∫ _ in -W..W, K := intervalIntegral.integral_mono_on (by linarith)
        ((hf q r).intervalIntegrable _ _) intervalIntegrable_const
        (fun β hβ => FRes_point_approx hd ha hb hx hL hux hq hqQb hQtot (abs_le.mpr hβ) hE0 hE)
      _ = 2 * W * K := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 2 * ((Qb : ℝ) / (D : ℝ)) * K :=
        mul_le_mul_of_nonneg_right (by linarith) (by dsimp [K]; positivity)
      _ ≤ B := by
        dsimp [K, B]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hxr hE0]
  calc
    _ ≤ ∑ _q ∈ Icc 1 Qb, ((Qb : ℝ) + 1) * B := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hq
      calc
        _ ≤ ∑ _r ∈ range (q + 1), B := Finset.sum_le_sum fun r _ => heach q r hl hr
        _ = ((q : ℝ) + 1) * B := by simp
        _ ≤ ((Qb : ℝ) + 1) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : q + 1 ≤ Qb + 1)) hB0
    _ = (Qb : ℝ) * (((Qb : ℝ) + 1) * B) := by simp
    _ ≤ (Qb : ℝ) * ((2 * (Qb : ℝ)) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hB0) (by positivity)
    _ = 2048000 * (Qb : ℝ) ^ 3 * (Qtot : ℝ) * E := by dsimp [B]; ring

theorem major_error_res {d a b x Qb Qtot L D n m : ℕ} {E : ℝ}
    (hd : 0 < d) (ha : a < d) (hb : b < d)
    (ha_cop : a.Coprime d) (hb_cop : b.Coprime d)
    (hn_mod : Nat.mod n d = Nat.mod (a + b) d)
    (hx : x ≤ 64 * D) (hL : 0 < L) (hux : L + D + 1 ≤ x)
    (hn : n = m + 2 * (L + 1)) (hsep : 2 * Qb ^ 2 < D)
    (hQb : 1 ≤ Qb) (hQtot : Qb * d ≤ Qtot) (hE0 : 0 ≤ E)
    (hE : ∀ q k : ℕ, 0 < q → q ≤ Qtot → prefixError x ((k : ℝ) / q) (unitMean q k) ≤ q * E) :
    anchoredModelRes d a b D Qb n m -
      (GoldbachBlockGeometry.majorContribution Qb D (integrandRes d a b L D n)).re ≤
      2048000 * (Qb : ℝ) ^ 3 * (Qtot : ℝ) * E := by
  let K := GoldbachEstermannKernel.twisted D m
  have hK : Continuous K := by
    unfold K GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  have h := GoldbachBlockGeometry.major_error (integrandRes d a b L D n) K
    (integrandRes_cont d a b L D n) hK (centerTermRes d a b n)
    (centerTermRes_one hd ha hb n) hsep
  change ‖GoldbachBlockGeometry.majorContribution Qb D (integrandRes d a b L D n) -
      ∑ q ∈ Icc 1 Qb, coeffRes d a b n q *
        ∫ β in -(GoldbachBlockGeometry.width Qb D q)..GoldbachBlockGeometry.width Qb D q, K β‖ ≤ _ at h
  have ht (q r : ℕ) (t : ℝ) :
      ‖integrandRes d a b L D n (GoldbachBlockGeometry.center q r + t) - centerTermRes d a b n q r * K t‖ =
        ‖FRes d a b L D ((r : ℝ) / (q : ℝ) + t) -
          (meanRes d a q r * meanRes d b q r) * (BulkCircle.U L D t) ^ 2‖ :=
    remove_phase_res d a b q r L D n m hn t
  simp_rw [ht] at h
  let model := ∑ q ∈ Icc 1 Qb, coeffRes d a b n q *
    ∫ β in -(blockWidth D Qb q)..blockWidth D Qb q, K β
  have hr := Complex.re_le_norm (model - GoldbachBlockGeometry.majorContribution Qb D (integrandRes d a b L D n))
  rw [Complex.sub_re, norm_sub_rev] at hr
  rw [← anchoredModelRes_real hd ha hb ha_cop hb_cop hn_mod D Qb m]
  exact hr.trans (h.trans (total_FRes_error hd ha hb hx hL hux hQb hQtot hE0 hE))

theorem eventually_major_floor_res (k_mod m_big : ℕ) (hm_big : 1 ≤ m_big) :
    ∀ᶠ M : ℕ in atTop, ∀ y : ℕ, M ≤ y → y ≤ 2 * M →
      ∀ d a b : ℕ, 1 ≤ d → (d : ℝ) ≤ (logScale M : ℝ) ^ (2 * k_mod) →
      a < d → b < d → a.Coprime d → b.Coprime d →
      ∀ n ∈ Icc y (y + Nat.sqrt M), Even n → Nat.mod n d = Nat.mod (a + b) d →
      (M : ℝ) / (4096 * (d : ℝ) ^ 2) ≤
        (GoldbachBlockGeometry.majorContribution (majCutM m_big M) (centralWidth M)
          (integrandRes d a b (centralStart M y) (centralWidth M) n)).re := by
  let B_big := 18 * m_big
  let B_tot := B_big + 2 * k_mod
  let K_tot := 6 * B_tot
  have hB_tot_pos : 0 < B_tot := by dsimp [B_tot, B_big]; omega
  obtain ⟨M_env, _hM_env, hpre_raw⟩ := Polylog.uniform_prefix_error B_tot K_tot hB_tot_pos
  have ht3 : Tendsto (fun M : ℕ => 3 * M) atTop atTop :=
    tendsto_atTop_mono (fun M => by change M ≤ 3 * M; omega) tendsto_id
  let C_env : ℝ := 2048000 * (4 : ℝ) ^ (6 * B_tot)
  have hlim := ((Polylog.envelope_saving B_tot K_tot M_env).const_mul C_env).comp ht3
  simp only [mul_zero] at hlim
  have hsep_ev : ∀ᶠ M : ℕ in atTop, 2 * (majCutM m_big M) ^ 2 < centralWidth M := by
    filter_upwards [eventually_mul_logScale_power_le_rpow 128 (by norm_num) (36 * m_big) 1 (by norm_num),
      eventually_ge_atTop (1024 : ℕ)] with M hM hM1024
    norm_num only [Real.rpow_one] at hM
    have hMN : 128 * logScale M ^ (36 * m_big) ≤ M := by exact_mod_cast hM
    have hsq : (majCutM m_big M) ^ 2 = logScale M ^ (36 * m_big) := by
      dsimp [majCutM]; rw [← pow_mul]; congr 1; omega
    rw [hsq]
    dsimp [centralWidth, BulkCircle.length]
    omega
  filter_upwards [GoldbachBeaumontMainArc.eventually_sqrt_small,
    ht3.eventually hpre_raw,
    hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / (64 * 576)),
    hsep_ev,
    eventually_mul_logScale_power_le_rpow (64 * 576 * 12) (by norm_num)
      (6 * k_mod + 18 * m_big) (1 / 2) (by norm_num),
    eventually_ge_atTop (1024 : ℕ)]
    with M hsmall hpre herr hsep hloss_pow hM1024
  intro y hy hy2 d a b hd1 hd_bound ha hb ha_cop hb_cop n hnwin heven hn_mod
  obtain ⟨hL, hux, hxD, _hcentral, hfreq⟩ :=
    GoldbachBeaumontMainArc.fixed_window_geometry hsmall.1 hsmall.2 hy hy2
  obtain ⟨m, hnm, hmD, hDm⟩ := hfreq n hnwin
  let D := centralWidth M
  let L := centralStart M y
  let Qb := majCutM m_big M
  let Qtot := Polylog.cutoff B_tot (3 * M)
  have hQb1 : 1 ≤ Qb := pow_pos (logScale_pos M) _
  have hDpos : 0 < D := by dsimp [D]; omega
  have hdis : 2 * Qb ≤ D := by
    have hQb_sq : Qb ≤ Qb ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) Qb
    dsimp [Qb, D] at hsep hQb_sq ⊢
    omega
  have hd_nat_le : d ≤ logScale M ^ (2 * k_mod) := by
    exact_mod_cast (show (d : ℝ) ≤ ((logScale M ^ (2 * k_mod) : ℕ) : ℝ) by simpa using hd_bound)
  have hQtot_eq : Qtot = logScale M ^ B_tot := by
    dsimp [Qtot, Polylog.cutoff, logScale]
  have hQb_d_le : Qb * d ≤ Qtot := by
    rw [hQtot_eq]
    dsimp [Qb, majCutM, B_tot, B_big]
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hd_nat_le
  let env := Polylog.errorEnvelope B_tot K_tot M_env (3 * M)
  have hE0 : 0 ≤ env := by unfold env Polylog.errorEnvelope; positivity
  have hact := major_error_res (x := 3 * M) (Qb := Qb) (Qtot := Qtot) (L := L) (D := D)
    hd1 ha hb ha_cop hb_cop hn_mod hxD hL hux hnm hsep hQb1 hQb_d_le hE0 hpre
  have hmodel := anchoredModelRes_floor (M := D) (Q := Qb)
    hd1 ha hb ha_cop hb_cop hn_mod hDpos hQb1 hdis hmD heven
  have hdr_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  -- Bound Error 1: 2048000 * Qb^3 * Qtot * env <= D / (576 * d^2)
  have herr1 : 2048000 * (Qb : ℝ) ^ 3 * (Qtot : ℝ) * env ≤ (D : ℝ) / (576 * (d : ℝ) ^ 2) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hdr_pos)]
    have hQb_le_Qtot : (Qb : ℝ) ≤ Qtot := by
      have h1 : Qb ≤ Qb * d := Nat.le_mul_of_pos_right Qb hd1
      exact_mod_cast h1.trans hQb_d_le
    have hd_le_Qtot : (d : ℝ) ≤ Qtot := by
      have h1 : d ≤ Qb * d := Nat.le_mul_of_pos_left d hQb1
      exact_mod_cast h1.trans hQb_d_le
    have hprod6 : (Qb : ℝ) ^ 3 * (Qtot : ℝ) * (d : ℝ) ^ 2 ≤ (Qtot : ℝ) ^ 6 := by
      have h3 : (Qb : ℝ) ^ 3 ≤ (Qtot : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hQb_le_Qtot 3
      have h2 : (d : ℝ) ^ 2 ≤ (Qtot : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_Qtot 2
      have h31 : (Qb : ℝ) ^ 3 * (Qtot : ℝ) ≤ (Qtot : ℝ) ^ 4 := by
        calc (Qb : ℝ) ^ 3 * (Qtot : ℝ) ≤ (Qtot : ℝ) ^ 3 * (Qtot : ℝ) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = (Qtot : ℝ) ^ 4 := by ring
      calc (Qb : ℝ) ^ 3 * (Qtot : ℝ) * (d : ℝ) ^ 2 ≤ (Qtot : ℝ) ^ 4 * (Qtot : ℝ) ^ 2 :=
            mul_le_mul h31 h2 (by positivity) (by positivity)
        _ = (Qtot : ℝ) ^ 6 := by ring
    have hQtot_log : (Qtot : ℝ) ^ 6 ≤ (4 : ℝ) ^ (6 * B_tot) * (Real.log ((3 * M : ℕ) : ℝ)) ^ K_tot := by
      have hc := pow_le_pow_left₀ (Nat.cast_nonneg Qtot)
        (Polylog.cutoff_le_log B_tot (n := 3 * M) (by omega)) 6
      dsimp [K_tot]
      simpa only [mul_pow, ← pow_mul, Nat.mul_comm B_tot 6] using hc
    have hx_pos : (0 : ℝ) < ((3 * M : ℕ) : ℝ) := by positivity
    change C_env * ((Real.log ((3 * M : ℕ) : ℝ)) ^ K_tot * env / ((3 * M : ℕ) : ℝ)) <
      1 / (64 * 576) at herr
    rw [← mul_div_assoc, div_lt_iff₀ hx_pos] at herr
    have hxD_R : ((3 * M : ℕ) : ℝ) ≤ 64 * (D : ℝ) := by exact_mod_cast hxD
    have hchain : 2048000 * ((Qb : ℝ) ^ 3 * (Qtot : ℝ) * (d : ℝ) ^ 2) * env ≤
        C_env * ((Real.log ((3 * M : ℕ) : ℝ)) ^ K_tot * env) := by
      dsimp [C_env]
      have h6 := hprod6.trans hQtot_log
      have h6e := mul_le_mul_of_nonneg_right h6 hE0
      linarith
    nlinarith [herr, hxD_R, hchain]
  -- Bound Error 2: 4 * d * sqrt(Qb) * (D - m) <= D / (576 * d^2)
  have herr2 : 4 * (d : ℝ) * Real.sqrt Qb * ((D : ℝ) - m) ≤ (D : ℝ) / (576 * (d : ℝ) ^ 2) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hdr_pos)]
    have hsqrt_le : Real.sqrt Qb ≤ (Qb : ℝ) :=
      Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hQb1))
    have hDm_nonneg : 0 ≤ (D : ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hmD)
    have hM_pos : (0 : ℝ) < M := by positivity
    have hsqrtM_ge : (32 : ℝ) ≤ Nat.sqrt M := by
      exact_mod_cast (Nat.le_sqrt'.mpr (by omega : 32 * 32 ≤ M))
    have hDm_le : (D : ℝ) - m ≤ 3 * (M : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (D : ℝ) - m ≤ (Nat.sqrt M : ℝ) + 2 := by
        have h2 : D ≤ m + (Nat.sqrt M + 2) := by dsimp [D, centralWidth] at *; omega
        have h2R : (D : ℝ) ≤ (m : ℝ) + ((Nat.sqrt M : ℝ) + 2) := by exact_mod_cast h2
        linarith
      have hroot : (Nat.sqrt M : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
        (BeaumontLowScales.window_root_bounds (by omega : 1 ≤ M)).1
      linarith
    have hd3_Qb : (d : ℝ) ^ 3 * (Qb : ℝ) ≤ (logScale M : ℝ) ^ (6 * k_mod + 18 * m_big) := by
      have hd3 : (d : ℝ) ^ 3 ≤ ((logScale M : ℝ) ^ (2 * k_mod)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hd_bound 3
      have hd3' : ((logScale M : ℝ) ^ (2 * k_mod)) ^ 3 = (logScale M : ℝ) ^ (6 * k_mod) := by
        rw [← pow_mul, show (2 * k_mod) * 3 = 6 * k_mod by ring]
      rw [hd3'] at hd3
      have hQb_eq : (Qb : ℝ) = (logScale M : ℝ) ^ (18 * m_big) := by simp [Qb, majCutM]
      rw [hQb_eq, pow_add]
      exact mul_le_mul_of_nonneg_right hd3 (by positivity)
    have hcap := mul_le_mul_of_nonneg_right hloss_pow (Real.rpow_nonneg hM_pos.le (1 / 2 : ℝ))
    have hsq_rpow : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    rw [mul_assoc, hsq_rpow] at hcap
    have hxD_R : 3 * (M : ℝ) ≤ 64 * (D : ℝ) := by exact_mod_cast hxD
    have hprod_le : 4 * (d : ℝ) * Real.sqrt Qb * ((D : ℝ) - m) * (576 * (d : ℝ) ^ 2) ≤
        576 * 12 * ((d : ℝ) ^ 3 * (Qb : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      have ha1 : Real.sqrt Qb * ((D : ℝ) - m) ≤ (Qb : ℝ) * (3 * (M : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hsqrt_le hDm_le hDm_nonneg (by positivity)
      have ha2 := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ 4 * 576 * (d : ℝ) ^ 3 by positivity)
      linarith
    have hprod_le2 : 576 * 12 * ((d : ℝ) ^ 3 * (Qb : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ) ≤
        576 * 12 * (logScale M : ℝ) ^ (6 * k_mod + 18 * m_big) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      gcongr
    nlinarith [hprod_le, hprod_le2, hcap, hxD_R]
  have hD_floor : (M : ℝ) / (4096 * (d : ℝ) ^ 2) ≤ (D : ℝ) / (288 * (d : ℝ) ^ 2) := by
    have hcw := GoldbachBeaumontMainArc.centralWidth_floor hM1024
    have h1 : (M : ℝ) / (4096 * (d : ℝ) ^ 2) = ((M : ℝ) / 4096) / (d : ℝ) ^ 2 := by ring
    have h2 : (D : ℝ) / (288 * (d : ℝ) ^ 2) = ((D : ℝ) / 288) / (d : ℝ) ^ 2 := by ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hcw hdr_pos.le
  have hcomb : (D : ℝ) / (288 * (d : ℝ) ^ 2) ≤
      (GoldbachBlockGeometry.majorContribution Qb D (integrandRes d a b L D n)).re := by
    have h72 : (D : ℝ) / (72 * (d : ℝ) ^ 2) - (D : ℝ) / (576 * (d : ℝ) ^ 2) -
        (D : ℝ) / (576 * (d : ℝ) ^ 2) = 3 * ((D : ℝ) / (288 * (d : ℝ) ^ 2)) := by ring
    have hpos_d : 0 ≤ (D : ℝ) / (288 * (d : ℝ) ^ 2) := by positivity
    linarith [hact, hmodel, herr1, herr2, h72, hpos_d]
  exact hD_floor.trans hcomb

/-! ### Section 4: Full Fourier vanishing, window bound, and long-window covering -/

def excPred (d a b n : ℕ) : Prop :=
  Even n ∧ Nat.mod n d = Nat.mod (a + b) d ∧
    ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ Nat.mod p d = a ∧ Nat.mod q d = b

def excFinset (d a b : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (excPred d a b)

theorem fourier_mode_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [phase]
  · let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
    have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
      unfold phase c; congr 1; push_cast; ring
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

theorem full_coefficient_res_zero {d a b L D n : ℕ}
    (hno : ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ Nat.mod p d = a ∧ Nat.mod q d = b) :
    (∫ t in (0 : ℝ)..1, integrandRes d a b L D n t) = 0 := by
  have hpairs (k j : ℕ) (hkj : k + j = n) : wwRes d a L D k * wwRes d b L D j = 0 := by
    by_contra hnz
    have hk_nz : wwRes d a L D k ≠ 0 := left_ne_zero_of_mul hnz
    have hj_nz : wwRes d b L D j ≠ 0 := right_ne_zero_of_mul hnz
    unfold wwRes BulkCircle.ww primeWeight at hk_nz hj_nz
    by_cases hka : Nat.mod k d = a
    · rw [ite_eq_left hka] at hk_nz
      by_cases hkI : L < k ∧ k ≤ L + D + 1
      · rw [ite_eq_left hkI] at hk_nz
        by_cases hkp : k.Prime
        · by_cases hjb : Nat.mod j d = b
          · rw [ite_eq_left hjb] at hj_nz
            by_cases hjI : L < j ∧ j ≤ L + D + 1
            · rw [ite_eq_left hjI] at hj_nz
              by_cases hjp : j.Prime
              · exact hno ⟨k, j, hkp, hjp, hkj, hka, hjb⟩
              · simp [hjp] at hj_nz
            · simp [hjI] at hj_nz
          · simp [hjb] at hj_nz
        · simp [hkp] at hk_nz
      · simp [hkI] at hk_nz
    · simp [hka] at hk_nz
  let I := range (L + D + 2)
  let term (k j : ℕ) (t : ℝ) : ℂ :=
    ((wwRes d a L D k : ℂ) * (wwRes d b L D j : ℂ)) * phase (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by dsimp [term]; unfold phase; fun_prop
  have hpoint (t : ℝ) : integrandRes d a b L D n t = ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    unfold integrandRes FRes SRes
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      BulkCircle.phase_add, BulkCircle.phase_add]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I fun j _ => hcont k j).intervalIntegrable _ _)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [term, intervalIntegral.integral_const_mul, fourier_mode_int]
  by_cases heq : (k : ℤ) + j - n = 0
  · have hz := hpairs k j (by omega)
    simp only [heq, ite_true, mul_one]
    exact_mod_cast hz
  · simp [heq]

theorem window_boundRes (k_mod m_goal : ℕ) (hm_goal : 1 ≤ m_goal) :
    ∃ C_win : ℝ, 0 < C_win ∧ ∀ᶠ M : ℕ in atTop, ∀ y : ℕ, M ≤ y → y ≤ 2 * M →
      ∀ d a b : ℕ, 1 ≤ d → (d : ℝ) ≤ (logScale M : ℝ) ^ (2 * k_mod) →
      a < d → b < d → a.Coprime d → b.Coprime d →
      ((excFinset d a b (Icc y (y + Nat.sqrt M))).card : ℝ) ≤
        C_win * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m_goal := by
  let m_small := m_goal + 3 * k_mod + 1
  let m_big := m_small + k_mod + 1
  have hm_small : 1 ≤ m_small := by dsimp [m_small]; omega
  have hm_big : 1 ≤ m_big := by dsimp [m_big]; omega
  have hcell_small : cellBound m_small :=
    local_minorM m_small hm_small
      (high_cells m_small hm_small
        (all_box_cells m_small hm_small (typeII_cells m_small hm_small) (residual_cells m_small hm_small)))
      (low_denominator_cellM m_small hm_small (prefix_errorM m_small hm_small) (pktRadM_bounds m_small))
  refine ⟨48 * (1 + 4 * Real.pi) * 4096 ^ 2, by positivity, ?_⟩
  filter_upwards [hcell_small,
    eventual_global_band_energyM m_small,
    eventually_major_floor_res k_mod m_big hm_big,
    geometryM m_big hm_big,
    logScale_tendsto.eventually_ge_atTop 4,
    eventually_ge_atTop (1024 : ℕ)]
    with M hlocal hglobal hmajor hgeom hg4 hM1024
  intro y hy hy2 d a b hd1 hd_bound ha hb ha_cop hb_cop
  let L := centralStart M y
  let D := centralWidth M
  let Qs := majCutM m_small M
  let Qb := majCutM m_big M
  let H := Nat.sqrt M
  have hH : 0 < H := Nat.sqrt_pos.mpr (by omega)
  have hg1 : (1 : ℝ) ≤ logScale M := by exact_mod_cast (by omega : 1 ≤ logScale M)
  have hd_nat : d ≤ logScale M ^ (2 * k_mod) := by
    exact_mod_cast (show (d : ℝ) ≤ ((logScale M ^ (2 * k_mod) : ℕ) : ℝ) by simpa using hd_bound)
  have hdQs_le : d * Qs ≤ Qb := by
    dsimp [Qs, Qb, majCutM, m_big]
    calc d * logScale M ^ (18 * m_small)
        ≤ logScale M ^ (2 * k_mod) * logScale M ^ (18 * m_small) := Nat.mul_le_mul_right _ hd_nat
      _ = logScale M ^ (2 * k_mod + 18 * m_small) := (pow_add _ _ _).symm
      _ ≤ logScale M ^ (18 * (m_small + k_mod + 1)) :=
          pow_le_pow_right₀ (by omega : 1 ≤ logScale M) (by omega)
  have hsep : 2 * Qb < D := by
    have h4 := hgeom.2.2.2.1
    have hQb1 : 1 ≤ Qb := pow_pos (logScale_pos M) _
    dsimp [Qb, D] at h4 hQb1 ⊢
    omega
  let E_cell : ℝ := ((3 * M : ℕ) : ℝ) / (logScale M : ℝ) ^ (3 * m_small)
  have hE_pos : 0 < 2 * E_cell := by dsimp [E_cell]; positivity
  have hloc_res (j : ℕ) (hj : j < H) :
      (∫ t in ((j : ℝ) / (H : ℝ))..(((j : ℝ) + 1) / (H : ℝ)),
        (GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator (fun v => ‖FRes d a b L D v‖) t) ≤ 2 * E_cell :=
    cell_FRes_minor_le hd1 ha hb hdQs_le hsep hH hj (hlocal y hy hy2)
  have hglob_res : (∫ t in (0 : ℝ)..1,
      (GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator (fun v => ‖FRes d a b L D v‖) t) ≤
      (4 * (M : ℝ)) * (logScale M : ℝ) ^ 2 :=
    (global_FRes_minor_le hd1 ha hb hdQs_le hsep).trans (hglobal y hy hy2)
  have hbessel := GoldbachBeaumontLocalBessel.masked_window_bessel H y hH
    (GoldbachBlockGeometry.arcs Qb D)ᶜ (GoldbachEstermann.measurable_block_arcs Qb D).compl
    (FRes d a b L D) (FRes_cont d a b L D) (2 * E_cell) hE_pos hloc_res
  let L_maj : ℝ := (M : ℝ) / (4096 * (d : ℝ) ^ 2)
  have hLmaj_pos : 0 < L_maj := by dsimp [L_maj]; positivity
  have hpt (n : ℕ) (hn : n ∈ excFinset d a b (Icc y (y + H))) :
      L_maj ^ 2 ≤ ‖GoldbachBeaumontLocalBessel.maskedCoeff
        (GoldbachBlockGeometry.arcs Qb D)ᶜ (FRes d a b L D) n‖ ^ 2 := by
    obtain ⟨hn_icc, heven, hn_mod, hno⟩ := Finset.mem_filter.mp hn
    have hfull := full_coefficient_res_zero (L := L) (D := D) hno
    have hsplit := (WindowBessel.ExceptionalCoefficients.indicator_integral_split
      (GoldbachEstermann.measurable_block_arcs Qb D)
      ((integrandRes_cont d a b L D n).intervalIntegrable 0 1)).trans hfull
    have hmask_eq : (∫ t in (0 : ℝ)..1, (GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator
        (integrandRes d a b L D n) t) =
        GoldbachBeaumontLocalBessel.maskedCoeff (GoldbachBlockGeometry.arcs Qb D)ᶜ (FRes d a b L D) n := by
      unfold GoldbachBeaumontLocalBessel.maskedCoeff integrandRes phase
      simp_rw [GoldbachBeaumontLocalBessel.conj_wave]
    change GoldbachBlockGeometry.majorContribution Qb D (integrandRes d a b L D n) +
      (∫ t in (0 : ℝ)..1, (GoldbachBlockGeometry.arcs Qb D)ᶜ.indicator (integrandRes d a b L D n) t) = 0 at hsplit
    rw [hmask_eq] at hsplit
    have hre := congrArg Complex.re hsplit
    rw [Complex.add_re, Complex.zero_re] at hre
    have hmaj_n := hmajor y hy hy2 d a b hd1 hd_bound ha hb ha_cop hb_cop n hn_icc heven hn_mod
    have hmin_norm : L_maj ≤ ‖GoldbachBeaumontLocalBessel.maskedCoeff
        (GoldbachBlockGeometry.arcs Qb D)ᶜ (FRes d a b L D) n‖ := by
      have habs := (abs_le.mp (Complex.abs_re_le_norm (GoldbachBeaumontLocalBessel.maskedCoeff
        (GoldbachBlockGeometry.arcs Qb D)ᶜ (FRes d a b L D) n))).1
      linarith
    exact pow_le_pow_left₀ hLmaj_pos.le hmin_norm 2
  have hsum_holes : ((excFinset d a b (Icc y (y + H))).card : ℝ) * L_maj ^ 2 ≤
      (48 * (1 + 4 * Real.pi) * 4096 ^ 2 * (H : ℝ) / (logScale M : ℝ) ^ m_goal) * L_maj ^ 2 := by
    calc
      ((excFinset d a b (Icc y (y + H))).card : ℝ) * L_maj ^ 2
        = ∑ _n ∈ excFinset d a b (Icc y (y + H)), L_maj ^ 2 := by simp
      _ ≤ ∑ n ∈ excFinset d a b (Icc y (y + H)),
            ‖GoldbachBeaumontLocalBessel.maskedCoeff
              (GoldbachBlockGeometry.arcs Qb D)ᶜ (FRes d a b L D) n‖ ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ Icc y (y + H),
            ‖GoldbachBeaumontLocalBessel.maskedCoeff
              (GoldbachBlockGeometry.arcs Qb D)ᶜ (FRes d a b L D) n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ (2 * (1 + 4 * Real.pi) * (H : ℝ) * (2 * E_cell)) *
            ((4 * (M : ℝ)) * (logScale M : ℝ) ^ 2) :=
          hbessel.trans (mul_le_mul_of_nonneg_left hglob_res (by positivity))
      _ = (48 * (1 + 4 * Real.pi) * 4096 ^ 2 * (H : ℝ) *
            ((logScale M : ℝ) ^ 2 * (d : ℝ) ^ 4 / (logScale M : ℝ) ^ (3 * m_small))) * L_maj ^ 2 := by
          dsimp [E_cell, L_maj]
          have hdnz : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          push_cast; field_simp; ring
      _ ≤ (48 * (1 + 4 * Real.pi) * 4096 ^ 2 * (H : ℝ) *
            (1 / (logScale M : ℝ) ^ m_goal)) * L_maj ^ 2 := by
          have hd4 : (d : ℝ) ^ 4 ≤ (logScale M : ℝ) ^ (8 * k_mod) := by
            have hp := pow_le_pow_left₀ (by positivity) hd_bound 4
            simpa only [← pow_mul, show (2 * k_mod) * 4 = 8 * k_mod by ring] using hp
          have hpow_le : (logScale M : ℝ) ^ 2 * (d : ℝ) ^ 4 / (logScale M : ℝ) ^ (3 * m_small) ≤
              1 / (logScale M : ℝ) ^ m_goal := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc
              (logScale M : ℝ) ^ 2 * (d : ℝ) ^ 4 * (logScale M : ℝ) ^ m_goal
                ≤ (logScale M : ℝ) ^ 2 * (logScale M : ℝ) ^ (8 * k_mod) * (logScale M : ℝ) ^ m_goal := by gcongr
              _ = (logScale M : ℝ) ^ (2 + 8 * k_mod + m_goal) := by rw [← pow_add, ← pow_add]
              _ ≤ 1 * (logScale M : ℝ) ^ (3 * m_small) := by
                  rw [one_mul]
                  exact pow_le_pow_right₀ hg1 (by dsimp [m_small]; omega)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hLmaj_pos)).mp hsum_holes

theorem cover_excFinset (d a b u v s : ℕ) (hs : 0 < s) :
    (excFinset d a b (Icc u v)).card ≤
      ∑ i ∈ range ((v - u) / s + 1),
        (excFinset d a b (Icc (u + i * s) (u + i * s + (s - 1)))).card := by
  have hsub : excFinset d a b (Icc u v) ⊆
      (range ((v - u) / s + 1)).biUnion
        (fun i => excFinset d a b (Icc (u + i * s) (u + i * s + (s - 1)))) := by
    intro n hn
    obtain ⟨hnIcc, hP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hu, hv⟩ := Finset.mem_Icc.mp hnIcc
    refine Finset.mem_biUnion.mpr ⟨(n - u) / s, Finset.mem_range.mpr ?_, ?_⟩
    · have hdiv : (n - u) / s ≤ (v - u) / s := Nat.div_le_div_right (by omega)
      omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hP⟩
      · have h1 := Nat.div_mul_le_self (n - u) s
        omega
      · have h1 : (n - u) / s * s + (n - u) % s = n - u := by
          rw [mul_comm]; exact Nat.div_add_mod (n - u) s
        have h2 := Nat.mod_lt (n - u) hs
        omega
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem dyadic_block_bound (k_mod m_goal : ℕ) (hm_goal : 1 ≤ m_goal) :
    ∃ C_win : ℝ, 0 < C_win ∧ ∃ M0 : ℕ, ∀ M B_hi : ℕ,
      M0 ≤ M → M ≤ B_hi → B_hi ≤ 2 * M →
      ∀ d a b : ℕ, 1 ≤ d → (d : ℝ) ≤ (logScale M : ℝ) ^ (2 * k_mod) →
      a < d → b < d → a.Coprime d → b.Coprime d →
      ((excFinset d a b (Icc M B_hi)).card : ℝ) ≤
        C_win * (((B_hi - M : ℕ) : ℝ) + (Nat.sqrt M : ℝ)) / (logScale M : ℝ) ^ m_goal := by
  obtain ⟨C_win, hC_win, hwin_ev⟩ := window_boundRes k_mod m_goal hm_goal
  obtain ⟨M0, hwin⟩ := eventually_atTop.mp hwin_ev
  refine ⟨C_win, hC_win, max M0 4, ?_⟩
  intro M B_hi hM0 hMB hB2M d a b hd1 hd_bound ha hb ha_cop hb_cop
  have hcov := cover_excFinset d a b M B_hi (Nat.sqrt M + 1) (by omega)
  let K := (B_hi - M) / (Nat.sqrt M + 1)
  have hterm (i : ℕ) (hi : i ∈ range (K + 1)) :
      ((excFinset d a b (Icc (M + i * (Nat.sqrt M + 1))
        (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1)))).card : ℝ) ≤
      C_win * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m_goal := by
    have hi' : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have his : i * (Nat.sqrt M + 1) ≤ B_hi - M :=
      (Nat.mul_le_mul_right _ hi').trans (Nat.div_mul_le_self (B_hi - M) _)
    have hy1 : M ≤ M + i * (Nat.sqrt M + 1) := Nat.le_add_right _ _
    have hy2 : M + i * (Nat.sqrt M + 1) ≤ 2 * M := by omega
    simpa only [Nat.add_sub_cancel] using
      hwin M ((le_max_left _ _).trans hM0) (M + i * (Nat.sqrt M + 1)) hy1 hy2 d a b hd1 hd_bound ha hb ha_cop hb_cop
  have hKN : (K + 1) * Nat.sqrt M ≤ (B_hi - M) + Nat.sqrt M := by
    have h1 : K * Nat.sqrt M ≤ B_hi - M :=
      (Nat.mul_le_mul_left K (Nat.le_succ _)).trans (Nat.div_mul_le_self (B_hi - M) _)
    nlinarith
  have hKN_R : ((K + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ) ≤ ((B_hi - M : ℕ) : ℝ) + (Nat.sqrt M : ℝ) := by
    exact_mod_cast hKN
  calc
    ((excFinset d a b (Icc M B_hi)).card : ℝ)
      ≤ ∑ i ∈ range (K + 1),
          ((excFinset d a b (Icc (M + i * (Nat.sqrt M + 1))
            (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1)))).card : ℝ) := by exact_mod_cast hcov
    _ ≤ ∑ _i ∈ range (K + 1), (C_win * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m_goal) :=
        Finset.sum_le_sum hterm
    _ = C_win * (((K + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ)) / (logScale M : ℝ) ^ m_goal := by
        simp; ring
    _ ≤ C_win * (((B_hi - M : ℕ) : ℝ) + (Nat.sqrt M : ℝ)) / (logScale M : ℝ) ^ m_goal :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKN_R hC_win.le) (by positivity)

theorem sum_two_pow_le (k : ℕ) : (∑ r ∈ range (k + 1), (2 : ℝ) ^ r) ≤ 2 * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hp : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    linarith

theorem one_add_log_le_three_logScale {X M : ℕ} (hX : 4 ≤ X) (hM : 1 ≤ M)
    (hg : 4 ≤ logScale M) (hXM : Nat.sqrt X ≤ 2 * M) :
    1 + Real.log (X : ℝ) ≤ 3 * (logScale M : ℝ) := by
  have hsuc : X < (Nat.sqrt X + 1) ^ 2 := Nat.lt_succ_sqrt' X
  have hX_le : X ≤ (3 * M) ^ 2 := by nlinarith [hsuc, hXM, hM]
  have hX_pos : (0 : ℝ) < X := by positivity
  have h3M_pos : (0 : ℝ) < ((3 * M : ℕ) : ℝ) := by positivity
  have hlog1 : Real.log (X : ℝ) ≤ 2 * Real.log ((3 * M : ℕ) : ℝ) := by
    have hl := Real.log_le_log hX_pos (by exact_mod_cast hX_le : (X : ℝ) ≤ ((3 * M : ℕ) : ℝ) ^ 2)
    simpa [Real.log_pow] using hl
  have hlt : 3 * M + 2 < 2 ^ (logScale M + 1) := by
    dsimp [logScale]
    exact Nat.lt_pow_succ_log_self (by decide) (3 * M + 2)
  have hlog2_step : Real.log ((3 * M : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (logScale M + 1)) := by
    apply Real.log_le_log h3M_pos
    have h1 : ((3 * M : ℕ) : ℝ) ≤ ((3 * M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * M ≤ 3 * M + 2)
    have h2 : ((3 * M + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (logScale M + 1) := by exact_mod_cast hlt.le
    exact h1.trans h2
  rw [Real.log_pow] at hlog2_step
  have hln2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hgR : (4 : ℝ) ≤ logScale M := by exact_mod_cast hg
  have hpush : ((logScale M + 1 : ℕ) : ℝ) = (logScale M : ℝ) + 1 := by push_cast; ring
  rw [hpush] at hlog2_step
  nlinarith

theorem main_proof :
    ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧
      ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 →
      (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ≤ (↑x8 : ℝ) ^ (2 : ℕ) →
      ∀ (x13 x14 x15 : ℕ), (1 : ℕ) ≤ x15 → (↑x15 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 →
      x13 < x15 → x14 < x15 → x13.Coprime x15 → x14.Coprime x15 →
      (↑{x22 : ℕ | x22 ∈ (↑(Finset.Icc (x7 - x8) x7) : Set ℕ) ∧ Even x22 ∧
        x22 % x15 = (x13 + x14) % x15 ∧
        ¬∃ (x23 : ℕ) (x24 : ℕ), Nat.Prime x23 ∧ Nat.Prime x24 ∧ x23 + x24 = x22 ∧
          x23 % x15 = x13 ∧ x24 % x15 = x14}.ncard : ℝ) ≤
      x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4 := by
  intro k_mod _x2 _hx2 A
  let m_goal := A + 1
  have hm_goal : 1 ≤ m_goal := by dsimp [m_goal]; omega
  obtain ⟨C_win, hC_win, M0, hblk⟩ := dyadic_block_bound k_mod m_goal hm_goal
  obtain ⟨T_lg, hT_lg⟩ := eventually_atTop.mp (logScale_tendsto.eventually_ge_atTop 4)
  have hsqrt_ev : ∀ᶠ X : ℕ in atTop,
      ((Nat.sqrt X + 1 : ℕ) : ℝ) * (1 + Real.log (X : ℝ)) ^ A ≤ (X : ℝ) := by
    have hlim := ((isLittleO_log_rpow_rpow_atTop (A : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show (0 : ℝ) < 1 / ((2 : ℝ) ^ A * 4) by positivity)
    filter_upwards [hlim, eventually_ge_atTop (16 : ℕ)] with X hX hX16
    have hX_pos : (0 : ℝ) < X := by positivity
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
      have h3 : (3 : ℝ) ≤ X := by exact_mod_cast (by omega : 3 ≤ X)
      have hl := Real.log_le_log (by norm_num) h3
      linarith [Real.log_three_gt_d9]
    have h1log : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
    have hpow : (1 + Real.log (X : ℝ)) ^ A ≤ (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ A := by
      calc (1 + Real.log (X : ℝ)) ^ A ≤ (2 * Real.log (X : ℝ)) ^ A :=
            pow_le_pow_left₀ (by positivity) h1log A
        _ = (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ A := mul_pow _ _ _
    change ‖(Real.log (X : ℝ)) ^ (A : ℝ)‖ ≤ (1 / ((2 : ℝ) ^ A * 4)) * ‖(X : ℝ) ^ (1 / 2 : ℝ)‖ at hX
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := by linarith
    simp only [Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hlog_nn A),
      abs_of_nonneg (Real.rpow_nonneg hX_pos.le _)] at hX
    have hpow2 : (1 + Real.log (X : ℝ)) ^ A ≤ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ (2 : ℝ) ^ A by positivity)
      have hc : (2 : ℝ) ^ A * (1 / ((2 : ℝ) ^ A * 4) * (X : ℝ) ^ (1 / 2 : ℝ)) =
          (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by field_simp
      rw [hc] at hm
      exact hpow.trans hm
    have hsqrt_le : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hr := (BeaumontLowScales.window_root_bounds (by omega : 1 ≤ X)).1
      dsimp [window] at hr
      have hs4 : (4 : ℝ) ≤ Nat.sqrt X := by exact_mod_cast (Nat.le_sqrt'.mpr (by omega : 16 ≤ X))
      push_cast; linarith
    have hmul := mul_le_mul hsqrt_le hpow2 (by positivity) (by positivity)
    have hsq : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    nlinarith [hmul, hsq]
  obtain ⟨X_sq, hX_sq⟩ := eventually_atTop.mp hsqrt_ev
  let B_base := max (max M0 T_lg) 4
  let X0 := max (max (2 * B_base) X_sq) ((2 * B_base + 2) ^ 2)
  let C_final : ℝ := 8 * C_win * (3 : ℝ) ^ m_goal + 4
  refine ⟨C_final, by dsimp [C_final]; positivity, X0, ?_⟩
  intro X H hXX0 hHX _hside hHsq a b d hd1 hd_log ha hb ha_cop hb_cop
  have hX4 : 4 ≤ X := le_trans (by dsimp [X0, B_base]; omega) hXX0
  have hH_sq_nat : X ≤ H ^ 2 := by exact_mod_cast hHsq
  have hH_pos : 0 < H := by
    by_contra h0
    have hH0 : H = 0 := by omega
    subst hH0; simp at hH_sq_nat; omega
  have hden_pos : 0 < (1 + Real.log (X : ℝ)) ^ A := by
    have hlog0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    positivity
  have hset_eq : {n : ℕ | n ∈ (↑(Icc (X - H) X) : Set ℕ) ∧ Even n ∧
      n % d = (a + b) % d ∧
      ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p % d = a ∧ q % d = b} =
      ↑(excFinset d a b (Icc (X - H) X)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, excFinset, Finset.mem_filter, excPred]
    rfl
  rw [hset_eq, Set.ncard_coe_finset]
  by_cases hcase : 2 * H ≤ X
  · let M := X - H
    have hM_B : B_base ≤ M := by dsimp [M, X0] at *; omega
    have hM_M0 : M0 ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM_B)
    have hM_T : T_lg ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM_B)
    have hgM : 4 ≤ logScale M := hT_lg M hM_T
    have hM1 : 1 ≤ M := by omega
    have hsqrt_2M : Nat.sqrt X ≤ 2 * M := by
      have hs : Nat.sqrt X ≤ X := Nat.sqrt_le_self X
      omega
    have h1log : 1 + Real.log (X : ℝ) ≤ 3 * (logScale M : ℝ) :=
      one_add_log_le_three_logScale hX4 hM1 hgM hsqrt_2M
    have hd_M : (d : ℝ) ≤ (logScale M : ℝ) ^ (2 * k_mod) := by
      have hg3 : (3 : ℝ) ≤ logScale M := by exact_mod_cast (by omega : 3 ≤ logScale M)
      have h3g : 3 * (logScale M : ℝ) ≤ (logScale M : ℝ) ^ 2 := by nlinarith
      calc (d : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ k_mod := hd_log
        _ ≤ ((logScale M : ℝ) ^ 2) ^ k_mod :=
            pow_le_pow_left₀ (by positivity) (h1log.trans h3g) k_mod
        _ = (logScale M : ℝ) ^ (2 * k_mod) := by rw [← pow_mul]
    have hXM : M ≤ X := by omega
    have hX2M : X ≤ 2 * M := by omega
    have hb_res := hblk M X hM_M0 hXM hX2M d a b hd1 hd_M ha hb ha_cop hb_cop
    have hsub_eq : X - M = H := by omega
    have hsqrtM_H : Nat.sqrt M ≤ H := by
      have hM_H2 : M ≤ H ^ 2 := hXM.trans hH_sq_nat
      simpa [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hM_H2
    have hnum_le : ((X - M : ℕ) : ℝ) + (Nat.sqrt M : ℝ) ≤ 2 * (H : ℝ) := by
      rw [hsub_eq]
      have hsR : (Nat.sqrt M : ℝ) ≤ H := by exact_mod_cast hsqrtM_H
      linarith
    have hpow_log : (1 + Real.log (X : ℝ)) ^ A ≤ (3 : ℝ) ^ m_goal * (logScale M : ℝ) ^ m_goal := by
      have hA_le : (1 + Real.log (X : ℝ)) ^ A ≤ (1 + Real.log (X : ℝ)) ^ m_goal := by
        have h1 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by
          linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ X)]
        exact pow_le_pow_right₀ h1 (by dsimp [m_goal]; omega)
      calc (1 + Real.log (X : ℝ)) ^ A ≤ (3 * (logScale M : ℝ)) ^ m_goal :=
            hA_le.trans (pow_le_pow_left₀ (by positivity) h1log m_goal)
        _ = (3 : ℝ) ^ m_goal * (logScale M : ℝ) ^ m_goal := mul_pow _ _ _
    calc
      ((excFinset d a b (Icc M X)).card : ℝ)
        ≤ C_win * (2 * (H : ℝ)) / (logScale M : ℝ) ^ m_goal :=
          hb_res.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum_le hC_win.le) (by positivity))
      _ = (2 * C_win * (3 : ℝ) ^ m_goal) * (H : ℝ) / ((3 : ℝ) ^ m_goal * (logScale M : ℝ) ^ m_goal) := by
          field_simp
      _ ≤ (2 * C_win * (3 : ℝ) ^ m_goal) * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hpow_log
      _ ≤ C_final * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          dsimp [C_final]; nlinarith [show (0 : ℝ) ≤ C_win * (3 : ℝ) ^ m_goal * H by positivity,
            show (0 : ℝ) ≤ H by positivity]
  · -- Case X < 2 * H: cover Icc 0 (sqrt X) trivially and Icc (sqrt X) X by dyadic blocks 2^r
    have h2H : X ≤ 2 * H := by omega
    have h2H_R : (X : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast h2H
    let r_min := Nat.log 2 (Nat.sqrt X)
    let r_max := Nat.log 2 X
    have hcov_dyad : excFinset d a b (Icc (X - H) X) ⊆
        Icc 0 (Nat.sqrt X) ∪ (Icc r_min r_max).biUnion (fun r => excFinset d a b (Icc (2 ^ r) (2 * 2 ^ r))) := by
      intro n hn
      obtain ⟨hn_icc, hP⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hnX⟩ := Finset.mem_Icc.mp hn_icc
      by_cases hnsq : n ≤ Nat.sqrt X
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hnsq⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Nat.log 2 n, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
        · exact Nat.log_mono_right (by omega)
        · exact Nat.log_mono_right hnX
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hP⟩
          · exact Nat.pow_log_le_self 2 (by omega)
          · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
            rw [pow_succ'] at hlt
            omega
    have hcard_split : ((excFinset d a b (Icc (X - H) X)).card : ℝ) ≤
        ((Nat.sqrt X + 1 : ℕ) : ℝ) +
          ∑ r ∈ Icc r_min r_max, ((excFinset d a b (Icc (2 ^ r) (2 * 2 ^ r))).card : ℝ) := by
      have hc1 := (Finset.card_le_card hcov_dyad).trans (Finset.card_union_le _ _)
      have hc2 : (Icc 0 (Nat.sqrt X)).card = Nat.sqrt X + 1 := by simp
      have hc3 : ((Icc r_min r_max).biUnion (fun r => excFinset d a b (Icc (2 ^ r) (2 * 2 ^ r)))).card ≤
          ∑ r ∈ Icc r_min r_max, (excFinset d a b (Icc (2 ^ r) (2 * 2 ^ r))).card := Finset.card_biUnion_le
      exact_mod_cast (hc1.trans (by omega))
    have hhead_le : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ hden_pos]
      have hsq_X := hX_sq X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hXX0))
      linarith
    have hr_bound (r : ℕ) (hr : r ∈ Icc r_min r_max) :
        ((excFinset d a b (Icc (2 ^ r) (2 * 2 ^ r))).card : ℝ) ≤
          (2 * C_win * (3 : ℝ) ^ m_goal / (1 + Real.log (X : ℝ)) ^ A) * ((2 : ℝ) ^ r) := by
      obtain ⟨hr_lo, _hr_hi⟩ := Finset.mem_Icc.mp hr
      let M := 2 ^ r
      have hsqrt_gt : 2 * B_base < Nat.sqrt X := by
        have h1 : (2 * B_base + 2) ^ 2 ≤ X := le_trans (le_max_right _ _) hXX0
        have h2 := Nat.sqrt_le_sqrt h1
        rw [Nat.sqrt_eq'] at h2
        omega
      have h2r_min : B_base ≤ 2 ^ r_min := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.sqrt X)
        rw [pow_succ'] at hlt
        dsimp [r_min]
        omega
      have hM_B : B_base ≤ M := h2r_min.trans (Nat.pow_le_pow_right (by decide) hr_lo)
      have hM_M0 : M0 ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM_B)
      have hM_T : T_lg ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM_B)
      have hgM : 4 ≤ logScale M := hT_lg M hM_T
      have hM1 : 1 ≤ M := Nat.one_le_pow r 2 (by decide)
      have hsqrt_2M : Nat.sqrt X ≤ 2 * M := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.sqrt X)
        rw [pow_succ'] at hlt
        have hmono := Nat.pow_le_pow_right (by decide : 0 < 2) hr_lo
        dsimp [M, r_min] at *
        omega
      have h1log : 1 + Real.log (X : ℝ) ≤ 3 * (logScale M : ℝ) :=
        one_add_log_le_three_logScale hX4 hM1 hgM hsqrt_2M
      have hd_M : (d : ℝ) ≤ (logScale M : ℝ) ^ (2 * k_mod) := by
        have hg3 : (3 : ℝ) ≤ logScale M := by exact_mod_cast (by omega : 3 ≤ logScale M)
        have h3g : 3 * (logScale M : ℝ) ≤ (logScale M : ℝ) ^ 2 := by nlinarith
        calc (d : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ k_mod := hd_log
          _ ≤ ((logScale M : ℝ) ^ 2) ^ k_mod :=
              pow_le_pow_left₀ (by positivity) (h1log.trans h3g) k_mod
          _ = (logScale M : ℝ) ^ (2 * k_mod) := by rw [← pow_mul]
      have hb_res := hblk M (2 * M) hM_M0 (by omega) le_rfl d a b hd1 hd_M ha hb ha_cop hb_cop
      have hnum_le : ((2 * M - M : ℕ) : ℝ) + (Nat.sqrt M : ℝ) ≤ 2 * (M : ℝ) := by
        have hs : Nat.sqrt M ≤ M := Nat.sqrt_le_self M
        have hsR : (Nat.sqrt M : ℝ) ≤ M := by exact_mod_cast hs
        have hsub : 2 * M - M = M := by omega
        rw [hsub]; linarith
      have hpow_log : (1 + Real.log (X : ℝ)) ^ A ≤ (3 : ℝ) ^ m_goal * (logScale M : ℝ) ^ m_goal := by
        have hA_le : (1 + Real.log (X : ℝ)) ^ A ≤ (1 + Real.log (X : ℝ)) ^ m_goal := by
          have h1 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by
            linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ X)]
          exact pow_le_pow_right₀ h1 (by dsimp [m_goal]; omega)
        calc (1 + Real.log (X : ℝ)) ^ A ≤ (3 * (logScale M : ℝ)) ^ m_goal :=
              hA_le.trans (pow_le_pow_left₀ (by positivity) h1log m_goal)
          _ = (3 : ℝ) ^ m_goal * (logScale M : ℝ) ^ m_goal := mul_pow _ _ _
      have hMR : (M : ℝ) = (2 : ℝ) ^ r := by simp [M]
      calc
        ((excFinset d a b (Icc M (2 * M))).card : ℝ)
          ≤ C_win * (2 * (M : ℝ)) / (logScale M : ℝ) ^ m_goal :=
            hb_res.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnum_le hC_win.le) (by positivity))
        _ = (2 * C_win * (3 : ℝ) ^ m_goal * (M : ℝ)) / ((3 : ℝ) ^ m_goal * (logScale M : ℝ) ^ m_goal) := by
            field_simp
        _ ≤ (2 * C_win * (3 : ℝ) ^ m_goal * (M : ℝ)) / (1 + Real.log (X : ℝ)) ^ A :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hpow_log
        _ = (2 * C_win * (3 : ℝ) ^ m_goal / (1 + Real.log (X : ℝ)) ^ A) * ((2 : ℝ) ^ r) := by
            rw [hMR]; ring
    have hsum_dyad : (∑ r ∈ Icc r_min r_max, ((2 : ℝ) ^ r)) ≤ 4 * (H : ℝ) := by
      have hsub_r : Icc r_min r_max ⊆ range (r_max + 1) :=
        fun r hr => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
      have hpow_max : (2 : ℝ) ^ r_max ≤ (X : ℝ) := by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
      calc
        (∑ r ∈ Icc r_min r_max, (2 : ℝ) ^ r)
          ≤ ∑ r ∈ range (r_max + 1), (2 : ℝ) ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ => by positivity
        _ ≤ 2 * (2 : ℝ) ^ r_max := sum_two_pow_le r_max
        _ ≤ 2 * (X : ℝ) := mul_le_mul_of_nonneg_left hpow_max (by norm_num)
        _ ≤ 4 * (H : ℝ) := by linarith
    calc
      ((excFinset d a b (Icc (X - H) X)).card : ℝ)
        ≤ 2 * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A +
            (2 * C_win * (3 : ℝ) ^ m_goal / (1 + Real.log (X : ℝ)) ^ A) *
              ∑ r ∈ Icc r_min r_max, (2 : ℝ) ^ r := by
          refine hcard_split.trans (add_le_add hhead_le ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hr_bound
      _ ≤ 2 * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A +
            (2 * C_win * (3 : ℝ) ^ m_goal / (1 + Real.log (X : ℝ)) ^ A) * (4 * (H : ℝ)) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_dyad (by positivity))
      _ = (8 * C_win * (3 : ℝ) ^ m_goal + 2) * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by ring
      _ ≤ C_final * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          dsimp [C_final]; linarith [show (0 : ℝ) ≤ H by positivity]

end

end Conjectures.Cuts.Task3a3c3607970d083666e33917_aux

theorem Conjectures.Cuts.Task3a3c3607970d083666e33917 : (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑x7 : ℝ) ≤ (↑x8 : ℝ) ^ (2 : ℕ) → ∀ (x13 x14 x15 : ℕ), (1 : ℕ) ≤ x15 → (↑x15 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x13 < x15 → x14 < x15 → x13.Coprime x15 → x14.Coprime x15 → (↑{x22 : ℕ | x22 ∈ (↑(Finset.Icc (x7 - x8) x7) : Set ℕ) ∧ Even x22 ∧ x22 % x15 = (x13 + x14) % x15 ∧ ¬∃ (x23 : ℕ) (x24 : ℕ), Nat.Prime x23 ∧ Nat.Prime x24 ∧ x23 + x24 = x22 ∧ x23 % x15 = x13 ∧ x24 % x15 = x14}.ncard : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) :=
  Conjectures.Cuts.Task3a3c3607970d083666e33917_aux.main_proof
