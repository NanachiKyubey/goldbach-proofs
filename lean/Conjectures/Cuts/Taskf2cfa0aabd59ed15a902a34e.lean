import Mathlib
import Conjectures.Cuts.Task474580c269b155c270797611

/-!
Long-window Goldbach exceptional set in prescribed residue classes at polylogarithmic moduli.
Reuses Conjectures.Cuts.Task474580c269b155c270797611 (and its verified foundation
Conjectures.Goldbach.BeaumontOneSidedHoleCluster and Conjectures.Goldbach.EstermannAlmostAllPolylog).
-/

open Finset Filter MeasureTheory
open scoped BigOperators Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task474580c269b155c270797611_aux
open GoldbachMajorArc GoldbachBeaumontParameters GoldbachBeaumont GoldbachBeaumontMainArc
open GoldbachBeaumontLocalBessel

namespace APWindowProof
noncomputable section

def primeWeightAP (d a k : ℕ) : ℝ :=
  if Nat.Prime k ∧ Nat.mod k d = a then Real.log (k : ℝ) else 0

def primeSumAP (d a N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), (primeWeightAP d a k : ℂ) * phase ((k : ℝ) * t)

def S_AP (d a L D : ℕ) (t : ℝ) : ℂ :=
  primeSumAP d a (L + D + 1) t - primeSumAP d a L t

def integrandAP (d a b L D n : ℕ) (t : ℝ) : ℂ :=
  S_AP d a L D t * S_AP d b L D t * phase (-(n : ℝ) * t)

def majorCoeffAP (m d a b X y n : ℕ) : ℂ :=
  GoldbachBlockGeometry.majorContribution (majCutM m X) (centralWidth X)
    (integrandAP d a b (centralStart X y) (centralWidth X) n)

def minorCoeffAP (m d a b X y n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (majArcsM m X)ᶜ.indicator
    (integrandAP d a b (centralStart X y) (centralWidth X) n) t

def excSetAP (d a b : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun n => Even n ∧ Nat.mod n d = Nat.mod (a + b) d ∧
    ¬ (0 : ℕ) < ((Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (n - p) ∧ Nat.mod p d = a ∧ Nat.mod (n - p) d = b)).card)

def sqWindowAP (d a b X y : ℕ) : Finset ℕ :=
  excSetAP d a b (Finset.Icc y (y + Nat.sqrt X))

/-! ### Part 1 helpers: Fourier orthogonality, shift invariance, minor energy, and vanishing -/

private def wwAP (d a L D k : ℕ) : ℝ :=
  if L < k ∧ k ≤ L + D + 1 then primeWeightAP d a k else 0

private def wrapUnit (x : ℝ) : ℝ :=
  if x < 1 then x else x - 1

private theorem phase_int (z : ℤ) : phase (z : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I) =
      (z : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I z

private theorem phase_pow (x : ℝ) (r : ℕ) : phase x ^ r = phase ((r : ℝ) * x) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_periodic_nat (k : ℕ) (t : ℝ) :
    phase ((k : ℝ) * (t + 1)) = phase ((k : ℝ) * t) := by
  rw [mul_add, mul_one, BulkCircle.phase_add]
  have h : phase (k : ℝ) = 1 := by
    simpa only [Int.cast_natCast] using phase_int (k : ℤ)
  rw [h, mul_one]

private theorem primeSum_periodic (N : ℕ) (t : ℝ) :
    primeSum N (t + 1) = primeSum N t := by
  unfold primeSum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [phase_periodic_nat]

private theorem S_periodic (L D : ℕ) (t : ℝ) :
    BulkCircle.S L D (t + 1) = BulkCircle.S L D t := by
  unfold BulkCircle.S
  rw [primeSum_periodic, primeSum_periodic]

private theorem S_periodic_sub_one (L D : ℕ) (t : ℝ) :
    BulkCircle.S L D (t - 1) = BulkCircle.S L D t := by
  have h := S_periodic L D (t - 1)
  rw [sub_add_cancel] at h
  exact h.symm

private theorem S_wrapUnit (L D : ℕ) (x : ℝ) :
    BulkCircle.S L D (wrapUnit x) = BulkCircle.S L D x := by
  unfold wrapUnit
  split_ifs
  · rfl
  · exact S_periodic_sub_one L D x

private theorem S_AP_continuous (d a L D : ℕ) : Continuous (S_AP d a L D) := by
  unfold S_AP primeSumAP phase
  fun_prop

private theorem integrandAP_continuous (d a b L D n : ℕ) :
    Continuous (integrandAP d a b L D n) :=
  ((S_AP_continuous d a L D).mul (S_AP_continuous d b L D)).mul
    (by unfold phase; fun_prop)

private theorem S_continuous (L D : ℕ) : Continuous (BulkCircle.S L D) := by
  unfold BulkCircle.S primeSum phase
  fun_prop

private theorem S_AP_as_mask (d a x L D : ℕ) (hx : L + D + 1 ≤ x) (t : ℝ) :
    S_AP d a L D t = ∑ k ∈ Finset.range (x + 1), (wwAP d a L D k : ℂ) * phase ((k : ℝ) * t) := by
  let A := Finset.range (L + D + 1 + 1)
  let B := Finset.range (L + 1)
  have hsub : B ⊆ A := Finset.range_subset_range.mpr (by omega)
  have hset : A \ B = (Finset.range (x + 1)).filter (fun k => L < k ∧ k ≤ L + D + 1) := by
    ext k
    simp only [A, B, Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter]
    omega
  unfold S_AP primeSumAP
  rw [← Finset.sum_sdiff_eq_sub hsub, hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : L < k ∧ k ≤ L + D + 1 <;> simp [wwAP, h]

private theorem orth_mod (d a k : ℕ) (hd : 1 ≤ d) (ha : a < d) :
    (∑ r ∈ Finset.range d,
      phase (-((r : ℝ) * (a : ℝ)) / (d : ℝ)) * phase ((k : ℝ) * ((r : ℝ) / (d : ℝ)))) =
      if Nat.mod k d = a then (d : ℂ) else 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  let z : ℤ := (k : ℤ) - (a : ℤ)
  let ω : ℂ := phase ((z : ℝ) / (d : ℝ))
  have hterm : ∀ r : ℕ,
      phase (-((r : ℝ) * (a : ℝ)) / (d : ℝ)) * phase ((k : ℝ) * ((r : ℝ) / (d : ℝ))) =
        ω ^ r := by
    intro r
    rw [← BulkCircle.phase_add, phase_pow]
    congr 1
    dsimp [z]
    push_cast
    ring
  simp_rw [hterm]
  by_cases hmod : Nat.mod k d = a
  · simp only [hmod, ite_true]
    have hdiv : k = d * (k / d) + a := by
      have h := Nat.div_add_mod k d
      change d * (k / d) + Nat.mod k d = k at h
      rw [hmod] at h
      exact h.symm
    have hz : (z : ℝ) / (d : ℝ) = (((k / d : ℕ) : ℤ) : ℝ) := by
      have hkR : (k : ℝ) = (d : ℝ) * ((k / d : ℕ) : ℝ) + (a : ℝ) := by
        exact_mod_cast hdiv
      have hzR : (z : ℝ) = (k : ℝ) - (a : ℝ) := by
        dsimp [z]
        push_cast
        rfl
      rw [hzR, hkR, Int.cast_natCast]
      field_simp [hd0]
      ring
    have hω : ω = 1 := by
      dsimp [ω]
      rw [hz]
      exact phase_int (k / d : ℕ)
    simp [hω]
  · simp only [hmod, ite_false]
    have hω_ne : ω ≠ 1 := by
      intro hω1
      dsimp [ω] at hω1
      unfold phase at hω1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hω1
      have hpi0 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      have hmul : (((z : ℝ) / (d : ℝ) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        calc (((z : ℝ) / (d : ℝ) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
            = (((2 * Real.pi * ((z : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
          _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      have hC : (((z : ℝ) / (d : ℝ) : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
        have h1 := mul_right_cancel₀ hpi0 hmul
        simpa only [Complex.ofReal_intCast] using h1
      have hR : (z : ℝ) / (d : ℝ) = (m : ℝ) := Complex.ofReal_injective hC
      have hzR : (z : ℝ) = (m : ℝ) * (d : ℝ) := (div_eq_iff hd0).mp hR
      have hzZ : z = m * (d : ℤ) := by exact_mod_cast hzR
      have hkdiv : (k : ℤ) = (d : ℤ) * ((k / d : ℕ) : ℤ) + (Nat.mod k d : ℤ) := by
        exact_mod_cast (Nat.div_add_mod k d).symm
      have hlt : Nat.mod k d < d := Nat.mod_lt k (by omega)
      have hdiff : (Nat.mod k d : ℤ) - (a : ℤ) = (m - ((k / d : ℕ) : ℤ)) * (d : ℤ) := by
        dsimp [z] at hzZ
        linarith
      have hq0 : m - ((k / d : ℕ) : ℤ) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have : (m - ((k / d : ℕ) : ℤ)) * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
          omega
        · have : (d : ℤ) ≤ (m - ((k / d : ℕ) : ℤ)) * (d : ℤ) := by nlinarith
          omega
      have heqZ : (Nat.mod k d : ℤ) = (a : ℤ) := by
        rw [hq0, zero_mul] at hdiff
        omega
      exact hmod (by exact_mod_cast heqZ)
    rw [geom_sum_eq hω_ne]
    have hωd : ω ^ d = 1 := by
      dsimp [ω]
      rw [phase_pow]
      have hmul : (d : ℝ) * ((z : ℝ) / (d : ℝ)) = (z : ℝ) := by field_simp [hd0]
      rw [hmul]
      exact phase_int z
    rw [hωd, sub_self, zero_div]

private theorem primeSumAP_eq_avg (d a N : ℕ) (hd : 1 ≤ d) (ha : a < d) (t : ℝ) :
    primeSumAP d a N t =
      (1 / (d : ℂ)) * ∑ r ∈ Finset.range d,
        phase (-((r : ℝ) * (a : ℝ)) / (d : ℝ)) * primeSum N (t + (r : ℝ) / (d : ℝ)) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : (∑ r ∈ Finset.range d,
        phase (-((r : ℝ) * (a : ℝ)) / (d : ℝ)) * primeSum N (t + (r : ℝ) / (d : ℝ))) =
      ∑ k ∈ Finset.range (N + 1),
        (primeWeight k : ℂ) * phase ((k : ℝ) * t) *
          (∑ r ∈ Finset.range d,
            phase (-((r : ℝ) * (a : ℝ)) / (d : ℝ)) * phase ((k : ℝ) * ((r : ℝ) / (d : ℝ)))) := by
    unfold primeSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_add, BulkCircle.phase_add]
    ring
  rw [h1, Finset.mul_sum]
  unfold primeSumAP
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [orth_mod d a k hd ha]
  by_cases hp : Nat.Prime k
  · by_cases hm : Nat.mod k d = a
    · simp only [primeWeightAP, primeWeight, hp, hm, and_self, ite_true]
      field_simp [hdC]
    · simp [primeWeightAP, primeWeight, hp, hm]
  · simp [primeWeightAP, primeWeight, hp]

private theorem S_AP_eq_avg (d a L D : ℕ) (hd : 1 ≤ d) (ha : a < d) (t : ℝ) :
    S_AP d a L D t =
      (1 / (d : ℂ)) * ∑ r ∈ Finset.range d,
        phase (-((r : ℝ) * (a : ℝ)) / (d : ℝ)) * BulkCircle.S L D (t + (r : ℝ) / (d : ℝ)) := by
  unfold S_AP BulkCircle.S
  rw [primeSumAP_eq_avg d a (L + D + 1) hd ha t, primeSumAP_eq_avg d a L hd ha t]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private theorem norm_S_AP_sq_le_avg (d a L D : ℕ) (hd : 1 ≤ d) (ha : a < d) (t : ℝ) :
    ‖S_AP d a L D t‖ ^ 2 ≤
      (1 / (d : ℝ)) * ∑ r ∈ Finset.range d, ‖BulkCircle.S L D (t + (r : ℝ) / (d : ℝ))‖ ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hnorm : ‖S_AP d a L D t‖ ≤
      (1 / (d : ℝ)) * ∑ r ∈ Finset.range d, ‖BulkCircle.S L D (t + (r : ℝ) / (d : ℝ))‖ := by
    rw [S_AP_eq_avg d a L D hd ha t, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    rw [← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun r _ => ?_
    rw [norm_mul, BulkCircle.norm_phase, one_mul]
  have hsq : ‖S_AP d a L D t‖ ^ 2 ≤
      ((1 / (d : ℝ)) * ∑ r ∈ Finset.range d, ‖BulkCircle.S L D (t + (r : ℝ) / (d : ℝ))‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs : (∑ r ∈ Finset.range d, ‖BulkCircle.S L D (t + (r : ℝ) / (d : ℝ))‖) ^ 2 ≤
      (d : ℝ) * ∑ r ∈ Finset.range d, ‖BulkCircle.S L D (t + (r : ℝ) / (d : ℝ))‖ ^ 2 := by
    simpa only [Finset.card_range] using
      sq_sum_le_card_mul_sum_sq (s := Finset.range d)
        (f := fun r => ‖BulkCircle.S L D (t + (r : ℝ) / (d : ℝ))‖)
  calc ‖S_AP d a L D t‖ ^ 2
      ≤ (1 / (d : ℝ)) ^ 2 *
          (∑ r ∈ Finset.range d, ‖BulkCircle.S L D (t + (r : ℝ) / (d : ℝ))‖) ^ 2 := by
        simpa only [mul_pow] using hsq
    _ ≤ (1 / (d : ℝ)) ^ 2 *
          ((d : ℝ) * ∑ r ∈ Finset.range d, ‖BulkCircle.S L D (t + (r : ℝ) / (d : ℝ))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (1 / (d : ℝ)) * ∑ r ∈ Finset.range d, ‖BulkCircle.S L D (t + (r : ℝ) / (d : ℝ))‖ ^ 2 := by
        field_simp [hd0.ne']

private theorem shift_not_mem_arcs {Q0 Q1 D d r : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : 1 ≤ d) (_hr : r < d)
    (hQ : Q0 * d ≤ Q1) (hD : Q0 * d < D)
    (ht : t ∉ GoldbachBlockGeometry.arcs Q1 D) :
    wrapUnit (t + (r : ℝ) / (d : ℝ)) ∉ GoldbachBlockGeometry.arcs Q0 D := by
  intro hs
  obtain ⟨q, u, hq1, hqQ0, huq, hucop, habs⟩ := hs
  change |wrapUnit (t + (r : ℝ) / (d : ℝ)) - (u : ℝ) / (q : ℝ)| ≤
    (Q0 : ℝ) / ((q : ℝ) * (D : ℝ)) at habs
  have hq0 : 0 < q := by omega
  have hd0 : 0 < d := by omega
  have hqd0 : 0 < q * d := Nat.mul_pos hq0 hd0
  have hD0 : 0 < D := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hqdR : (0 : ℝ) < ((q * d : ℕ) : ℝ) := by exact_mod_cast hqd0
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  let δ : ℤ := if t + (r : ℝ) / (d : ℝ) < 1 then 0 else 1
  let numZ : ℤ := (u : ℤ) * (d : ℤ) - (r : ℤ) * (q : ℤ) + δ * ((q : ℤ) * (d : ℤ))
  have hwrap : wrapUnit (t + (r : ℝ) / (d : ℝ)) = t + (r : ℝ) / (d : ℝ) - (δ : ℝ) := by
    unfold wrapUnit
    dsimp [δ]
    split_ifs <;> simp
  have hdiff : wrapUnit (t + (r : ℝ) / (d : ℝ)) - (u : ℝ) / (q : ℝ) =
      t - (numZ : ℝ) / ((q * d : ℕ) : ℝ) := by
    rw [hwrap]
    dsimp [numZ]
    push_cast
    field_simp [hqR.ne', hdR.ne']
    ring
  rw [hdiff] at habs
  have hrad_lt : (Q0 : ℝ) / ((q : ℝ) * (D : ℝ)) < 1 / ((q * d : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ (mul_pos hqR hDR) hqdR]
    push_cast
    have hDR' : (Q0 : ℝ) * (d : ℝ) < (D : ℝ) := by exact_mod_cast hD
    nlinarith
  have hstrict : |t - (numZ : ℝ) / ((q * d : ℕ) : ℝ)| < 1 / ((q * d : ℕ) : ℝ) :=
    lt_of_le_of_lt habs hrad_lt
  have hnum_nonneg : 0 ≤ numZ := by
    by_contra hneg
    have hle : numZ ≤ -1 := by omega
    have hleR : (numZ : ℝ) ≤ -1 := by exact_mod_cast hle
    have hxle : (numZ : ℝ) / ((q * d : ℕ) : ℝ) ≤ -1 / ((q * d : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hleR hqdR.le
    have hge : 1 / ((q * d : ℕ) : ℝ) ≤ t - (numZ : ℝ) / ((q * d : ℕ) : ℝ) := by
      rw [neg_div] at hxle
      linarith
    have hle_abs := le_abs_self (t - (numZ : ℝ) / ((q * d : ℕ) : ℝ))
    linarith
  have hnum_le : numZ ≤ ((q * d : ℕ) : ℤ) := by
    by_contra hgt
    have hge : ((q * d : ℕ) : ℤ) + 1 ≤ numZ := by omega
    have hgeR : ((q * d : ℕ) : ℝ) + 1 ≤ (numZ : ℝ) := by exact_mod_cast hge
    have hxge : 1 + 1 / ((q * d : ℕ) : ℝ) ≤ (numZ : ℝ) / ((q * d : ℕ) : ℝ) := by
      rw [show 1 + 1 / ((q * d : ℕ) : ℝ) = (((q * d : ℕ) : ℝ) + 1) / ((q * d : ℕ) : ℝ) by
        field_simp [hqdR.ne']]
      exact div_le_div_of_nonneg_right hgeR hqdR.le
    have hgap : 1 / ((q * d : ℕ) : ℝ) ≤ (numZ : ℝ) / ((q * d : ℕ) : ℝ) - t := by linarith
    have hle_abs := neg_le_abs (t - (numZ : ℝ) / ((q * d : ℕ) : ℝ))
    linarith
  let m : ℕ := numZ.toNat
  have hmZ : (m : ℤ) = numZ := Int.toNat_of_nonneg hnum_nonneg
  have hm_le : m ≤ q * d := by exact_mod_cast (hmZ.symm ▸ hnum_le)
  let g : ℕ := Nat.gcd m (q * d)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hqd0
  let a' : ℕ := m / g
  let q' : ℕ := (q * d) / g
  have hgm : a' * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m (q * d))
  have hgq : q' * g = q * d := Nat.div_mul_cancel (Nat.gcd_dvd_right m (q * d))
  have hq'1 : 1 ≤ q' :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hgq; exact hqd0.ne' hgq.symm)
  have hq'_le_qd : q' ≤ q * d := Nat.div_le_self (q * d) g
  have hq'Q1 : q' ≤ Q1 := hq'_le_qd.trans ((Nat.mul_le_mul_right d hqQ0).trans hQ)
  have ha'_le_q' : a' ≤ q' := by
    have hmul : a' * g ≤ q' * g := by rw [hgm, hgq]; exact hm_le
    exact Nat.le_of_mul_le_mul_right hmul hg_pos
  have hcop' : a'.Coprime q' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
  have hfrac : (numZ : ℝ) / ((q * d : ℕ) : ℝ) = (a' : ℝ) / (q' : ℝ) := by
    have hmR : (numZ : ℝ) = (m : ℝ) := by exact_mod_cast hmZ.symm
    have h1 : (m : ℝ) = (a' : ℝ) * (g : ℝ) := by exact_mod_cast hgm.symm
    have h2 : ((q * d : ℕ) : ℝ) = (q' : ℝ) * (g : ℝ) := by exact_mod_cast hgq.symm
    rw [hmR, h1, h2]
    field_simp [hgR.ne', hq'R.ne']
  have hwidth_le : (Q0 : ℝ) / ((q : ℝ) * (D : ℝ)) ≤ (Q1 : ℝ) / ((q' : ℝ) * (D : ℝ)) := by
    rw [div_le_div_iff₀ (mul_pos hqR hDR) (mul_pos hq'R hDR)]
    have hmul_nat : Q0 * q' ≤ Q1 * q := by
      calc Q0 * q' ≤ Q0 * (q * d) := Nat.mul_le_mul_left Q0 hq'_le_qd
        _ = (Q0 * d) * q := by ring
        _ ≤ Q1 * q := Nat.mul_le_mul_right q hQ
    have hmul_R : (Q0 : ℝ) * (q' : ℝ) ≤ (Q1 : ℝ) * (q : ℝ) := by exact_mod_cast hmul_nat
    nlinarith
  apply ht
  refine ⟨q', a', hq'1, hq'Q1, ha'_le_q', hcop', ?_⟩
  change |t - (a' : ℝ) / (q' : ℝ)| ≤ (Q1 : ℝ) / ((q' : ℝ) * (D : ℝ))
  rw [← hfrac]
  exact habs.trans hwidth_le

private theorem interval_bound_of_cells {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} {E : ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hE : 0 ≤ E)
    (hcells : ∀ k < N, (∫ v in ((k : ℝ) / (N : ℝ))..(((k : ℝ) + 1) / (N : ℝ)), g v) ≤ E)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlen : b - a ≤ 1 / (N : ℝ)) :
    (∫ v in a..b, g v) ≤ 2 * E := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases ha1 : 1 ≤ a
  · have heq : a = b := le_antisymm hab (hb1.trans ha1)
    rw [heq, intervalIntegral.integral_same]
    linarith
  · push Not at ha1
    let k : ℕ := Nat.floor (a * (N : ℝ))
    have hk_le : (k : ℝ) ≤ a * (N : ℝ) := Nat.floor_le (mul_nonneg ha0 hNR.le)
    have hk_lt : a * (N : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (a * (N : ℝ))
    have hkN : k < N := by
      have h1 : (k : ℝ) < (N : ℝ) := lt_of_le_of_lt hk_le (by nlinarith)
      exact_mod_cast h1
    have hka : (k : ℝ) / (N : ℝ) ≤ a := (div_le_iff₀ hNR).mpr hk_le
    have hak1 : a < ((k : ℝ) + 1) / (N : ℝ) := (lt_div_iff₀ hNR).mpr hk_lt
    by_cases hbk : b ≤ ((k : ℝ) + 1) / (N : ℝ)
    · have hmono := intervalIntegral.integral_mono_interval hka hab hbk
        (Eventually.of_forall hg_nonneg) (hg_int _ _)
      linarith [hcells k hkN]
    · push Not at hbk
      have hk1N : k + 1 < N := by
        have h1 : ((k : ℝ) + 1) / (N : ℝ) < 1 := lt_of_lt_of_le hbk hb1
        have h2 : (k : ℝ) + 1 < (N : ℝ) := (div_lt_one hNR).mp h1
        exact_mod_cast h2
      have hbk2 : b ≤ (((k + 1 : ℕ) : ℝ) + 1) / (N : ℝ) := by
        push_cast
        have h1 : a + 1 / (N : ℝ) < ((k : ℝ) + 1 + 1) / (N : ℝ) := by
          rw [show ((k : ℝ) + 1 + 1) / (N : ℝ) = ((k : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) by ring]
          linarith
        linarith
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hg_int a (((k : ℝ) + 1) / (N : ℝ)))
        (hg_int (((k : ℝ) + 1) / (N : ℝ)) b)).symm
      rw [hsplit]
      have hpart1 : (∫ v in a..(((k : ℝ) + 1) / (N : ℝ)), g v) ≤ E :=
        (intervalIntegral.integral_mono_interval hka hak1.le le_rfl
          (Eventually.of_forall hg_nonneg) (hg_int _ _)).trans (hcells k hkN)
      have hpart2 : (∫ v in (((k : ℝ) + 1) / (N : ℝ))..b, g v) ≤ E := by
        have hcast : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) = ((k : ℝ) + 1) / (N : ℝ) := by push_cast; rfl
        have hcell2 := hcells (k + 1) hk1N
        rw [hcast] at hcell2
        exact (intervalIntegral.integral_mono_interval le_rfl hbk.le hbk2
          (Eventually.of_forall hg_nonneg) (hg_int _ _)).trans hcell2
      linarith

private theorem shifted_wrap_integrable_and_bound {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} {E : ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hE : 0 ≤ E)
    (hcells : ∀ k < N, (∫ v in ((k : ℝ) / (N : ℝ))..(((k : ℝ) + 1) / (N : ℝ)), g v) ≤ E)
    {l u α : ℝ} (hl0 : 0 ≤ l) (hlu : l ≤ u) (hu1 : u ≤ 1)
    (hlen : u - l ≤ 1 / (N : ℝ)) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IntervalIntegrable (fun t => g (wrapUnit (t + α))) volume l u ∧
      (∫ t in l..u, g (wrapUnit (t + α))) ≤ 2 * E := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hae_ne : ∀ c : ℝ, ∀ᵐ t ∂volume, t ≠ c := by
    intro c
    rw [ae_iff]
    simp
  by_cases huα : u + α ≤ 1
  · have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc l u → g (wrapUnit (t + α)) = g (t + α) := by
      filter_upwards [hae_ne u] with t ht hmem
      rw [Set.uIoc_of_le hlu] at hmem
      have hlt : t + α < 1 := by
        have : t < u := lt_of_le_of_ne hmem.2 ht
        linarith
      simp [wrapUnit, hlt]
    have hint_shift : IntervalIntegrable (fun t => g (t + α)) volume l u := by
      simpa only [add_sub_cancel_right] using (hg_int (l + α) (u + α)).comp_add_right α
    have hint : IntervalIntegrable (fun t => g (wrapUnit (t + α))) volume l u :=
      hint_shift.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hae] with t ht hmem; exact (ht hmem).symm))
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_comp_add_right]
    exact interval_bound_of_cells hN hg_nonneg hg_int hE hcells
      (by linarith) (by linarith) huα (by linarith)
  · push Not at huα
    by_cases hlα : 1 ≤ l + α
    · have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc l u → g (wrapUnit (t + α)) = g (t + (α - 1)) := by
        filter_upwards [hae_ne l] with t _ hmem
        rw [Set.uIoc_of_le hlu] at hmem
        have hge : ¬ (t + α < 1) := by linarith [hmem.1]
        simp [wrapUnit, hge, add_sub_assoc]
      have hint_shift : IntervalIntegrable (fun t => g (t + (α - 1))) volume l u := by
        simpa only [add_sub_cancel_right] using
          (hg_int (l + (α - 1)) (u + (α - 1))).comp_add_right (α - 1)
      have hint : IntervalIntegrable (fun t => g (wrapUnit (t + α))) volume l u :=
        hint_shift.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
          (by filter_upwards [hae] with t ht hmem; exact (ht hmem).symm))
      refine ⟨hint, ?_⟩
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_comp_add_right]
      exact interval_bound_of_cells hN hg_nonneg hg_int hE hcells
        (by linarith) (by linarith) (by linarith) (by linarith)
    · push Not at hlα
      let c : ℝ := 1 - α
      have hlc : l ≤ c := by dsimp [c]; linarith
      have hcu : c ≤ u := by dsimp [c]; linarith
      have hae1 : ∀ᵐ t ∂volume, t ∈ Set.uIoc l c → g (wrapUnit (t + α)) = g (t + α) := by
        filter_upwards [hae_ne c] with t ht hmem
        rw [Set.uIoc_of_le hlc] at hmem
        have hlt : t + α < 1 := by
          have : t < c := lt_of_le_of_ne hmem.2 ht
          dsimp [c] at this
          linarith
        simp [wrapUnit, hlt]
      have hae2 : ∀ᵐ t ∂volume, t ∈ Set.uIoc c u → g (wrapUnit (t + α)) = g (t + (α - 1)) := by
        filter_upwards [hae_ne c] with t _ hmem
        rw [Set.uIoc_of_le hcu] at hmem
        have hge : ¬ (t + α < 1) := by dsimp [c] at hmem; linarith [hmem.1]
        simp [wrapUnit, hge, add_sub_assoc]
      have hint1_shift : IntervalIntegrable (fun t => g (t + α)) volume l c := by
        simpa only [add_sub_cancel_right] using (hg_int (l + α) (c + α)).comp_add_right α
      have hint2_shift : IntervalIntegrable (fun t => g (t + (α - 1))) volume c u := by
        simpa only [add_sub_cancel_right] using
          (hg_int (c + (α - 1)) (u + (α - 1))).comp_add_right (α - 1)
      have hint1 : IntervalIntegrable (fun t => g (wrapUnit (t + α))) volume l c :=
        hint1_shift.congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr
            (by filter_upwards [hae1] with t ht hmem; exact (ht hmem).symm))
      have hint2 : IntervalIntegrable (fun t => g (wrapUnit (t + α))) volume c u :=
        hint2_shift.congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr
            (by filter_upwards [hae2] with t ht hmem; exact (ht hmem).symm))
      refine ⟨hint1.trans hint2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2]
      rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
      have hc1 : c + α = 1 := by dsimp [c]; ring
      have hc0 : c + (α - 1) = 0 := by dsimp [c]; ring
      rw [hc1, hc0]
      have hpart1 : (∫ v in (l + α)..1, g v) ≤ E := by
        have hcell := hcells (N - 1) (by omega)
        have hleft : ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ l + α := by
          have hcast : ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 - 1 / (N : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            field_simp [hNR.ne']
          rw [hcast]
          linarith
        have hright : (1 : ℝ) ≤ (((N - 1 : ℕ) : ℝ) + 1) / (N : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_add_cancel, div_self hNR.ne']
        exact (intervalIntegral.integral_mono_interval hleft hlα.le hright
          (Eventually.of_forall hg_nonneg) (hg_int _ _)).trans hcell
      have hpart2 : (∫ v in (0 : ℝ)..(u + (α - 1)), g v) ≤ E := by
        have hcell := hcells 0 hN
        have hleft : ((0 : ℕ) : ℝ) / (N : ℝ) ≤ 0 := by simp
        have hright : u + (α - 1) ≤ (((0 : ℕ) : ℝ) + 1) / (N : ℝ) := by
          simp only [Nat.cast_zero, zero_add]
          linarith
        exact (intervalIntegral.integral_mono_interval hleft (by linarith) hright
          (Eventually.of_forall hg_nonneg) (hg_int _ _)).trans hcell
      linarith

private theorem cell_minor_AP (k m0 : ℕ) (hm0 : 1 ≤ m0) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ d a : ℕ, 1 ≤ d → d ≤ logScale X ^ k → a < d →
      ∀ y : ℕ, X ≤ y → y ≤ 2 * X → ∀ j < Nat.sqrt X,
        (∫ t in ((j : ℝ) / (Nat.sqrt X : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt X : ℝ)),
          (majArcsM (m0 + k) X)ᶜ.indicator
            (fun u => ‖S_AP d a (centralStart X y) (centralWidth X) u‖ ^ 2) t) ≤
          6 * (X : ℝ) / (logScale X : ℝ) ^ (3 * m0) := by
  have hcell : cellBound m0 :=
    local_minorM m0 hm0
      (high_cells m0 hm0
        (all_box_cells m0 hm0
          (typeII_cells m0 hm0)
          (residual_cells m0 hm0)))
      (low_denominator_cellM m0 hm0
        (prefix_errorM m0 hm0)
        (pktRadM_bounds m0))
  filter_upwards [hcell, geometryM (m0 + k) (by omega), Filter.eventually_ge_atTop (1 : ℕ)]
    with X hlocal hgeom hX
  intro d a hd hd_le ha y hy hy2 j hj
  have hroot : 0 < Nat.sqrt X := Nat.sqrt_pos.mpr (by omega)
  have hrootR : (0 : ℝ) < (Nat.sqrt X : ℝ) := by exact_mod_cast hroot
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let L := centralStart X y
  let D := centralWidth X
  let N := Nat.sqrt X
  let l : ℝ := (j : ℝ) / (N : ℝ)
  let u : ℝ := ((j : ℝ) + 1) / (N : ℝ)
  let E0 : ℝ := ((3 * X : ℕ) : ℝ) / (logScale X : ℝ) ^ (3 * m0)
  let g : ℝ → ℝ := (majArcsM m0 X)ᶜ.indicator (fun v => ‖BulkCircle.S L D v‖ ^ 2)
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hlu : l ≤ u := div_le_div_of_nonneg_right (by linarith) hrootR.le
  have hu1 : u ≤ 1 := by
    dsimp [u]
    exact (div_le_one hrootR).mpr (by exact_mod_cast (by omega : j + 1 ≤ N))
  have hlen : u - l ≤ 1 / (N : ℝ) := by
    dsimp [u, l]
    rw [show ((j : ℝ) + 1) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) by ring]
  have hQ : majCutM m0 X * d ≤ majCutM (m0 + k) X := by
    calc majCutM m0 X * d
        ≤ logScale X ^ (18 * m0) * logScale X ^ k :=
          Nat.mul_le_mul_left _ hd_le
      _ = logScale X ^ (18 * m0 + k) := (pow_add _ _ _).symm
      _ ≤ logScale X ^ (18 * (m0 + k)) :=
          pow_le_pow_right₀ (logScale_pos X) (by omega)
  have hD : majCutM m0 X * d < D := by
    have h4 : 4 * majCutM (m0 + k) X ≤ D := hgeom.2.2.2.1
    have hpos : 0 < majCutM (m0 + k) X := pow_pos (logScale_pos X) _
    omega
  have hg_nonneg : ∀ v, 0 ≤ g v := fun v =>
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) v
  have hg_int : ∀ a' b' : ℝ, IntervalIntegrable g volume a' b' := by
    intro a' b'
    have hc := ((S_continuous L D).norm.pow 2).intervalIntegrable (μ := volume) a' b'
    exact ⟨hc.1.indicator (majArcsM_measurable m0 X).compl,
      hc.2.indicator (majArcsM_measurable m0 X).compl⟩
  have hE0 : 0 ≤ E0 := by dsimp [E0]; positivity
  have hS_AP_int : IntervalIntegrable
      ((majArcsM (m0 + k) X)ᶜ.indicator (fun v => ‖S_AP d a L D v‖ ^ 2)) volume l u := by
    have hc := ((S_AP_continuous d a L D).norm.pow 2).intervalIntegrable (μ := volume) l u
    exact ⟨hc.1.indicator (majArcsM_measurable (m0 + k) X).compl,
      hc.2.indicator (majArcsM_measurable (m0 + k) X).compl⟩
  have hshift (r : ℕ) (hr : r ∈ Finset.range d) :
      IntervalIntegrable (fun t => g (wrapUnit (t + (r : ℝ) / (d : ℝ)))) volume l u ∧
        (∫ t in l..u, g (wrapUnit (t + (r : ℝ) / (d : ℝ)))) ≤ 2 * E0 := by
    have hrlt : r < d := Finset.mem_range.mp hr
    exact shifted_wrap_integrable_and_bound hroot hg_nonneg hg_int hE0
      (hlocal y hy hy2) hl0 hlu hu1 hlen (by positivity)
      ((div_lt_one hdR).mpr (by exact_mod_cast hrlt))
  have hsum_int : IntervalIntegrable
      (fun t => (1 / (d : ℝ)) * ∑ r ∈ Finset.range d, g (wrapUnit (t + (r : ℝ) / (d : ℝ))))
      volume l u := by
    have h := (IntervalIntegrable.sum (Finset.range d) fun r hr => (hshift r hr).1).const_mul (1 / (d : ℝ))
    simpa only [Finset.sum_apply] using h
  have hpt : ∀ t ∈ Set.Icc l u,
      (majArcsM (m0 + k) X)ᶜ.indicator (fun v => ‖S_AP d a L D v‖ ^ 2) t ≤
        (1 / (d : ℝ)) * ∑ r ∈ Finset.range d, g (wrapUnit (t + (r : ℝ) / (d : ℝ))) := by
    intro t ht
    by_cases hmem : t ∈ (majArcsM (m0 + k) X)ᶜ
    · rw [Set.indicator_of_mem hmem]
      refine (norm_S_AP_sq_le_avg d a L D hd ha t).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
      have hrlt : r < d := Finset.mem_range.mp hr
      have hnot : wrapUnit (t + (r : ℝ) / (d : ℝ)) ∈ (majArcsM m0 X)ᶜ :=
        shift_not_mem_arcs (hl0.trans ht.1) (ht.2.trans hu1) hd hrlt hQ hD hmem
      dsimp [g]
      rw [Set.indicator_of_mem hnot, S_wrapUnit]
    · rw [Set.indicator_of_notMem hmem]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hg_nonneg _)
  have hmono := intervalIntegral.integral_mono_on hlu hS_AP_int hsum_int hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun r hr => (hshift r hr).1)] at hmono
  calc (∫ t in l..u, (majArcsM (m0 + k) X)ᶜ.indicator (fun v => ‖S_AP d a L D v‖ ^ 2) t)
      ≤ (1 / (d : ℝ)) * ∑ r ∈ Finset.range d, ∫ t in l..u, g (wrapUnit (t + (r : ℝ) / (d : ℝ))) :=
        hmono
    _ ≤ (1 / (d : ℝ)) * ∑ _r ∈ Finset.range d, (2 * E0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => (hshift r hr).2) (by positivity)
    _ = 2 * E0 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hdR.ne']
    _ = 6 * (X : ℝ) / (logScale X : ℝ) ^ (3 * m0) := by
        dsimp [E0]
        push_cast
        ring

private theorem global_band_energy_AP (N d a L D : ℕ) (hupper : L + D + 1 ≤ N)
    (W : Set ℝ) (hW : MeasurableSet W) :
    (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖S_AP d a L D u‖ ^ 2) t) ≤
      ((N : ℝ) + 1) * (Real.log N) ^ 2 := by
  have hi := ((S_AP_continuous d a L D).norm.pow 2).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have him : IntervalIntegrable (W.indicator (fun t => ‖S_AP d a L D t‖ ^ 2))
      volume (0 : ℝ) 1 := ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  have hpoly (t : ℝ) : S_AP d a L D t =
      GoldbachWindow.poly (N + 1) (fun k => (wwAP d a L D k : ℂ)) t :=
    S_AP_as_mask d a N L D hupper t
  have hle_ww (k : ℕ) : (wwAP d a L D k) ^ 2 ≤ (BulkCircle.ww L D k) ^ 2 := by
    unfold wwAP BulkCircle.ww primeWeightAP primeWeight
    split_ifs <;> simp_all [sq_nonneg]
  calc (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖S_AP d a L D u‖ ^ 2) t)
      ≤ ∫ t in (0 : ℝ)..1, ‖S_AP d a L D t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by norm_num) him hi
        intro t _
        by_cases hw : t ∈ W <;> simp [hw]
    _ = ∑ k ∈ Finset.range (N + 1), (wwAP d a L D k) ^ 2 := by
        simp_rw [hpoly]
        rw [GoldbachWindow.parseval]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ k ∈ Finset.range (N + 1), (BulkCircle.ww L D k) ^ 2 :=
        Finset.sum_le_sum fun k _ => hle_ww k
    _ ≤ ((N : ℝ) + 1) * (Real.log N) ^ 2 := BulkCircle.mask_energy N L D

private theorem eventual_global_band_energy_AP :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ d a : ℕ, ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ∀ W : Set ℝ, MeasurableSet W →
        (∫ t in (0 : ℝ)..1, W.indicator
          (fun u => ‖S_AP d a (centralStart X y) (centralWidth X) u‖ ^ 2) t) ≤
          4 * (X : ℝ) * (logScale X : ℝ) ^ 2 := by
  filter_upwards [GoldbachBeaumontMainArc.eventually_sqrt_small,
      GoldbachBeaumontParameters.logScale_tendsto.eventually_ge_atTop 32]
    with X hsmall hg
  intro d a y hy hy2 W hW
  obtain ⟨_, hupper, _, _, _⟩ :=
    GoldbachBeaumontMainArc.fixed_window_geometry hsmall.1 hsmall.2 hy hy2
  have hX : 0 < X := by omega
  have hmargin := GoldbachBeaumontParameters.natural_log_margin hX hg
  have hN : 0 < (scale X : ℝ) := by dsimp [scale]; positivity
  have hlog : Real.log (3 * X : ℕ) ≤ (logScale X : ℝ) := by
    have hh := Real.log_le_log hN
      (show (scale X : ℝ) ≤ 64 * (scale X : ℝ) by nlinarith)
    change Real.log (3 * X : ℕ) ≤ _
    dsimp [scale] at hh hmargin
    linarith
  have hNN : ((3 * X : ℕ) : ℝ) + 1 ≤ 4 * (X : ℝ) := by
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    push_cast
    linarith
  exact (global_band_energy_AP (3 * X) d a (centralStart X y) (centralWidth X)
    hupper W hW).trans
    (mul_le_mul hNN (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2)
      (sq_nonneg _) (by positivity))

private theorem minorCoeffAP_eq_masked (m d a b X y n : ℕ) :
    minorCoeffAP m d a b X y n =
      GoldbachBeaumontLocalBessel.maskedCoeff (majArcsM m X)ᶜ
        (fun t => S_AP d a (centralStart X y) (centralWidth X) t *
          S_AP d b (centralStart X y) (centralWidth X) t) n := by
  unfold minorCoeffAP GoldbachBeaumontLocalBessel.maskedCoeff integrandAP
  simp_rw [GoldbachBeaumontLocalBessel.conj_wave]
  rfl

private theorem integral_indicator_mul_le_avg {W : Set ℝ} (hW : MeasurableSet W)
    {f1 f2 : ℝ → ℂ} (hf1 : Continuous f1) (hf2 : Continuous f2) {l u : ℝ} (hlu : l ≤ u) :
    (∫ t in l..u, W.indicator (fun v => ‖f1 v * f2 v‖) t) ≤
      ((∫ t in l..u, W.indicator (fun v => ‖f1 v‖ ^ 2) t) +
        (∫ t in l..u, W.indicator (fun v => ‖f2 v‖ ^ 2) t)) / 2 := by
  have hi12 : IntervalIntegrable (W.indicator (fun v => ‖f1 v * f2 v‖)) volume l u :=
    have hc := (hf1.mul hf2).norm.intervalIntegrable (μ := volume) l u
    ⟨hc.1.indicator hW, hc.2.indicator hW⟩
  have hi1 : IntervalIntegrable (W.indicator (fun v => ‖f1 v‖ ^ 2)) volume l u :=
    have hc := (hf1.norm.pow 2).intervalIntegrable (μ := volume) l u
    ⟨hc.1.indicator hW, hc.2.indicator hW⟩
  have hi2 : IntervalIntegrable (W.indicator (fun v => ‖f2 v‖ ^ 2)) volume l u :=
    have hc := (hf2.norm.pow 2).intervalIntegrable (μ := volume) l u
    ⟨hc.1.indicator hW, hc.2.indicator hW⟩
  have hmono : (∫ t in l..u, W.indicator (fun v => ‖f1 v * f2 v‖) t) ≤
      ∫ t in l..u, (W.indicator (fun v => ‖f1 v‖ ^ 2) t +
        W.indicator (fun v => ‖f2 v‖ ^ 2) t) / 2 := by
    apply intervalIntegral.integral_mono_on hlu hi12 ((hi1.add hi2).div_const 2)
    intro t _
    by_cases ht : t ∈ W
    · simp only [Set.indicator_of_mem ht, norm_mul]
      nlinarith [sq_nonneg (‖f1 t‖ - ‖f2 t‖)]
    · simp [ht]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2] at hmono
  exact hmono

theorem minor_energy_AP (k m0 : ℕ) (hm0 : 1 ≤ m0) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ d a b : ℕ, 1 ≤ d → d ≤ logScale X ^ k → a < d → b < d →
      ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
        (∑ n ∈ Finset.Icc y (y + Nat.sqrt X), ‖minorCoeffAP (m0 + k) d a b X y n‖ ^ 2) ≤
          (48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) *
            (logScale X : ℝ) ^ 2 / (logScale X : ℝ) ^ (3 * m0) := by
  filter_upwards [cell_minor_AP k m0 hm0, eventual_global_band_energy_AP,
      Filter.eventually_ge_atTop (1 : ℕ)] with X hcell hglob hX
  intro d a b hd hd_le ha hb y hy hy2
  have hroot : 0 < Nat.sqrt X := Nat.sqrt_pos.mpr (by omega)
  have hrootR : (0 : ℝ) < (Nat.sqrt X : ℝ) := by exact_mod_cast hroot
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hgR : (0 : ℝ) < (logScale X : ℝ) := by exact_mod_cast logScale_pos X
  let W : Set ℝ := (majArcsM (m0 + k) X)ᶜ
  have hW : MeasurableSet W := (majArcsM_measurable (m0 + k) X).compl
  let L := centralStart X y
  let D := centralWidth X
  let P : ℝ → ℂ := fun t => S_AP d a L D t * S_AP d b L D t
  have hP : Continuous P := (S_AP_continuous d a L D).mul (S_AP_continuous d b L D)
  let E : ℝ := 6 * (X : ℝ) / (logScale X : ℝ) ^ (3 * m0)
  have hE : 0 < E := by dsimp [E]; positivity
  have hloc : ∀ j < Nat.sqrt X,
      (∫ t in ((j : ℝ) / (Nat.sqrt X : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt X : ℝ)),
        W.indicator (fun u => ‖P u‖) t) ≤ E := by
    intro j hj
    have hlu : (j : ℝ) / (Nat.sqrt X : ℝ) ≤ ((j : ℝ) + 1) / (Nat.sqrt X : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hrootR.le
    have havg := integral_indicator_mul_le_avg hW
      (S_AP_continuous d a L D) (S_AP_continuous d b L D) hlu
    have ha_cell := hcell d a hd hd_le ha y hy hy2 j hj
    have hb_cell := hcell d b hd hd_le hb y hy hy2 j hj
    exact havg.trans (by linarith)
  have hglobal : (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖P u‖) t) ≤
      4 * (X : ℝ) * (logScale X : ℝ) ^ 2 := by
    have havg := integral_indicator_mul_le_avg hW
      (S_AP_continuous d a L D) (S_AP_continuous d b L D) zero_le_one
    have ha_glob := hglob d a y hy hy2 W hW
    have hb_glob := hglob d b y hy hy2 W hW
    exact havg.trans (by linarith)
  have hbessel := GoldbachBeaumontLocalBessel.masked_window_bessel (Nat.sqrt X) y hroot
    W hW P hP E hE hloc
  have hcoeff (n : ℕ) : GoldbachBeaumontLocalBessel.maskedCoeff W P n =
      minorCoeffAP (m0 + k) d a b X y n :=
    (minorCoeffAP_eq_masked (m0 + k) d a b X y n).symm
  simp_rw [hcoeff] at hbessel
  calc (∑ n ∈ Finset.Icc y (y + Nat.sqrt X), ‖minorCoeffAP (m0 + k) d a b X y n‖ ^ 2)
      ≤ (2 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * E) *
          (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖P u‖) t) := hbessel
    _ ≤ (2 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * E) *
          (4 * (X : ℝ) * (logScale X : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hglobal (by positivity)
    _ = (48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) *
          (logScale X : ℝ) ^ 2 / (logScale X : ℝ) ^ (3 * m0) := by
        dsimp [E]
        ring

private theorem fourier_mode_phase (z : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((z : ℝ) * t)) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst z
    simp [phase]
  let c : ℂ := (z : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((z : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase
    dsimp [c]
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hz)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hz, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem zero_from_pairs_bilinear (w1 w2 : ℕ → ℝ) (n Y : ℕ)
    (hn : ∀ i j : ℕ, i + j = n → w1 i * w2 j = 0) :
    (∫ t in (0 : ℝ)..1,
      (∑ i ∈ Finset.range (Y + 1), (w1 i : ℂ) * phase ((i : ℝ) * t)) *
      (∑ j ∈ Finset.range (Y + 1), (w2 j : ℂ) * phase ((j : ℝ) * t)) *
      phase (-(n : ℝ) * t)) = 0 := by
  let I := Finset.range (Y + 1)
  let term := fun (i j : ℕ) (t : ℝ) =>
    ((w1 i : ℂ) * (w2 j : ℂ)) * phase (((((i : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (i j : ℕ) : Continuous (term i j) := by
    dsimp [term]
    unfold phase
    fun_prop
  have hpoint (t : ℝ) :
      (∑ i ∈ I, (w1 i : ℂ) * phase ((i : ℝ) * t)) *
      (∑ j ∈ I, (w2 j : ℂ) * phase ((j : ℝ) * t)) *
      phase (-(n : ℝ) * t) =
      ∑ i ∈ I, ∑ j ∈ I, term i j t := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    push_cast
    rw [show ((i : ℝ) + j - n) * t = ((i : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      BulkCircle.phase_add, BulkCircle.phase_add]
    ring
  change (∫ t in (0 : ℝ)..1,
    (∑ i ∈ I, (w1 i : ℂ) * phase ((i : ℝ) * t)) *
    (∑ j ∈ I, (w2 j : ℂ) * phase ((j : ℝ) * t)) *
    phase (-(n : ℝ) * t)) = 0
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum I (fun j _ => hcont i j)).intervalIntegrable _ _)]
  apply Finset.sum_eq_zero
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont i j).intervalIntegrable _ _)]
  apply Finset.sum_eq_zero
  intro j _
  simp only [term, intervalIntegral.integral_const_mul, fourier_mode_phase]
  by_cases heq : (i : ℤ) + j - n = 0
  · have hz : w1 i * w2 j = 0 := hn i j (by omega)
    simp only [heq, ite_true, mul_one]
    exact_mod_cast hz
  · simp [heq]

theorem major_add_minor_zero_AP (m : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ d a b : ℕ, 1 ≤ d → a < d → b < d →
      ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
        ∀ n ∈ sqWindowAP d a b X y,
          majorCoeffAP m d a b X y n + minorCoeffAP m d a b X y n = 0 := by
  refine Filter.Eventually.of_forall fun X d a b _hd _ha _hb y _hy _hy2 n hn => ?_
  have hno : ¬ (0 : ℕ) < ((Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (n - p) ∧ Nat.mod p d = a ∧ Nat.mod (n - p) d = b)).card :=
    (Finset.mem_filter.mp hn).2.2.2
  have hsplit : majorCoeffAP m d a b X y n + minorCoeffAP m d a b X y n =
      ∫ t in (0 : ℝ)..1, integrandAP d a b (centralStart X y) (centralWidth X) n t :=
    WindowBessel.ExceptionalCoefficients.indicator_integral_split
      (majArcsM_measurable m X)
      ((integrandAP_continuous d a b (centralStart X y) (centralWidth X) n).intervalIntegrable 0 1)
  rw [hsplit]
  let L := centralStart X y
  let D := centralWidth X
  let Y := L + D + 1
  change (∫ t in (0 : ℝ)..1, S_AP d a L D t * S_AP d b L D t * phase (-(n : ℝ) * t)) = 0
  simp_rw [S_AP_as_mask d a Y L D le_rfl, S_AP_as_mask d b Y L D le_rfl]
  refine zero_from_pairs_bilinear (wwAP d a L D) (wwAP d b L D) n Y ?_
  intro i j hij
  by_contra hne
  have h1 : wwAP d a L D i ≠ 0 := left_ne_zero_of_mul hne
  have h2 : wwAP d b L D j ≠ 0 := right_ne_zero_of_mul hne
  have hp1 : Nat.Prime i ∧ Nat.mod i d = a := by
    unfold wwAP primeWeightAP at h1
    split_ifs at h1 with hband hcond
    · exact hcond
    · contradiction
    · contradiction
  have hp2 : Nat.Prime j ∧ Nat.mod j d = b := by
    unfold wwAP primeWeightAP at h2
    split_ifs at h2 with hband hcond
    · exact hcond
    · contradiction
    · contradiction
  have hmem : i ∈ (Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (n - p) ∧ Nat.mod p d = a ∧ Nat.mod (n - p) d = b) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hsub : n - i = j := by omega
    rw [hsub]
    exact ⟨hp1.1, hp2.1, hp1.2, hp2.2⟩
  exact hno (Finset.card_pos.mpr ⟨i, hmem⟩)


namespace Part2

/-! ### Phase and arithmetic helper lemmas -/

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem phase_step (k : ℕ) (β : ℝ) :
    ‖phase (((k + 1 : ℕ) : ℝ) * β) - phase ((k : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  have shift : ((k + 1 : ℕ) : ℝ) * β = (k : ℝ) * β + β := by push_cast; ring
  rw [shift, phase_add, ← mul_sub_one, norm_mul, norm_phase, one_mul]
  unfold phase
  rw [mul_comm _ Complex.I]
  calc
    _ ≤ ‖2 * Real.pi * β‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

private theorem phase_mod_dvd {q M : ℕ} (hq : 0 < q) (hM : q ∣ M) (k u : ℕ) :
    phase ((k : ℝ) * ((u : ℝ) / (q : ℝ))) =
      phase (((Nat.mod k M : ℕ) : ℝ) * ((u : ℝ) / (q : ℝ))) := by
  obtain ⟨t, ht⟩ := hM
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk : (k : ℝ) = ((Nat.mod k M : ℕ) : ℝ) + (M : ℝ) * ((k / M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k M).symm
  have hMr : (M : ℝ) = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
  have harg : (k : ℝ) * ((u : ℝ) / (q : ℝ)) =
      ((Nat.mod k M : ℕ) : ℝ) * ((u : ℝ) / (q : ℝ)) + (((t * (k / M) * u : ℕ) : ℝ)) := by
    push_cast
    nth_rw 1 [hk]
    rw [hMr]
    field_simp
  rw [harg, phase_add, phase_nat, mul_one]

private theorem phase_mod_right {q : ℕ} (hq : 0 < q) (r k : ℕ) :
    phase ((r : ℝ) * (((Nat.mod k q : ℕ) : ℝ) / (q : ℝ))) =
      phase ((r : ℝ) * ((k : ℝ) / (q : ℝ))) := by
  have h1 : (r : ℝ) * (((Nat.mod k q : ℕ) : ℝ) / (q : ℝ)) =
      ((Nat.mod k q : ℕ) : ℝ) * ((r : ℝ) / (q : ℝ)) := by ring
  have h2 : (r : ℝ) * ((k : ℝ) / (q : ℝ)) = (k : ℝ) * ((r : ℝ) / (q : ℝ)) := by ring
  rw [h1, h2, ← phase_mod_dvd hq dvd_rfl k r]

private theorem phase_neg_mod_right {q : ℕ} (hq : 0 < q) (n k : ℕ) :
    phase (-(n : ℝ) * (((Nat.mod k q : ℕ) : ℝ) / (q : ℝ))) =
      phase (-(n : ℝ) * ((k : ℝ) / (q : ℝ))) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk : (k : ℝ) = ((Nat.mod k q : ℕ) : ℝ) + (q : ℝ) * ((k / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k q).symm
  let m : ℕ := n * (k / q)
  let j : ℤ := -(m : ℤ)
  have hj : (j : ℝ) = -((n : ℝ) * ((k / q : ℕ) : ℝ)) := by
    change ((-(m : ℤ) : ℤ) : ℝ) = -((n : ℝ) * ((k / q : ℕ) : ℝ))
    rw [Int.cast_neg, Int.cast_natCast]
    exact congrArg Neg.neg (Nat.cast_mul n (k / q))
  have harg : -(n : ℝ) * ((k : ℝ) / (q : ℝ)) =
      -(n : ℝ) * (((Nat.mod k q : ℕ) : ℝ) / (q : ℝ)) + (j : ℝ) := by
    rw [hj]
    nth_rw 1 [hk]
    field_simp
    ring
  rw [harg, phase_add, phase_int, mul_one]

private theorem phase_div_prime_ne_one {p m : ℕ} (hp : p.Prime) (hd : ¬ p ∣ m) :
    phase ((m : ℝ) / (p : ℝ)) ≠ 1 := by
  intro heq
  unfold phase at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have h2piI : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hmul : (((m : ℝ) / (p : ℝ) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
      (k : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
    push_cast at hk ⊢
    linear_combination hk
  have hdiv : (((m : ℝ) / (p : ℝ) : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI hmul
  have hreal : (m : ℝ) / (p : ℝ) = (k : ℝ) := by
    have := congrArg Complex.re hdiv
    simpa using this
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm_eq : (m : ℝ) = (k : ℝ) * (p : ℝ) := (div_eq_iff hp0).mp hreal
  have hint : (m : ℤ) = k * (p : ℤ) := by exact_mod_cast hm_eq
  have hdvdZ : (p : ℤ) ∣ (m : ℤ) := ⟨k, by linarith⟩
  exact hd (Int.ofNat_dvd.mp hdvdZ)

private theorem nat_mod_mod_of_dvd (a : ℕ) {b c : ℕ} (h : c ∣ b) :
    Nat.mod (Nat.mod a b) c = Nat.mod a c :=
  Nat.mod_mod_of_dvd a h

private theorem nat_add_mul_mod_self_left (x y z : ℕ) :
    Nat.mod (x + y * z) y = Nat.mod x y :=
  Nat.add_mul_mod_self_left x y z

private theorem coprime_mod_iff {a b : ℕ} : (Nat.mod a b).Coprime b ↔ a.Coprime b := by
  change (HMod.hMod a b).Coprime b ↔ a.Coprime b
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]

/-! ### AP unit mean and singular-series coefficient -/

def unitMeanAP (d a q u : ℕ) : ℂ :=
  let M := Nat.lcm q d
  (∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime r M ∧ Nat.mod r d = a),
    phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))) / ((M.totient : ℕ) : ℂ)

def coeffAP (d a b q n : ℕ) : ℂ :=
  ∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
    unitMeanAP d a q u * unitMeanAP d b q u * phase (-(n : ℝ) * ((u : ℝ) / (q : ℝ)))

private theorem unitsBelow_card (m : ℕ) :
    ((Finset.range m).filter (fun r => Nat.Coprime r m)).card = m.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

theorem unitMeanAP_norm_le {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (a u : ℕ) :
    ‖unitMeanAP d a q u‖ ≤ 1 := by
  let M := Nat.lcm q d
  have hM : 0 < M := Nat.lcm_pos hq hd
  have hφ : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  unfold unitMeanAP
  dsimp only
  rw [norm_div, Complex.norm_natCast, div_le_one hφ]
  have hsub : (Finset.range M).filter (fun r => Nat.Coprime r M ∧ Nat.mod r d = a) ⊆
      (Finset.range M).filter (fun r => Nat.Coprime r M) := by
    intro r hr
    obtain ⟨hrm, hc, _⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrm, hc⟩
  calc
    ‖∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime r M ∧ Nat.mod r d = a),
        phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))‖
      ≤ ∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime r M ∧ Nat.mod r d = a),
          ‖phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))‖ := norm_sum_le _ _
    _ = (((Finset.range M).filter (fun r => Nat.Coprime r M ∧ Nat.mod r d = a)).card : ℝ) := by
        simp [norm_phase]
    _ ≤ (((Finset.range M).filter (fun r => Nat.Coprime r M)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = (M.totient : ℝ) := by exact_mod_cast unitsBelow_card M

theorem unitMeanAP_one_eq (d a : ℕ) : unitMeanAP d a 1 0 = unitMeanAP d a 1 1 := by
  unfold unitMeanAP
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have h0 : (r : ℝ) * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by simp
  have h1 : (r : ℝ) * (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 0 := by simp
  have h2 : (r : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = (r : ℝ) := by simp
  rw [h1, h2, phase_nat]
  simp [phase]

/-! ### Exact factorization of `coeffAP` -/

private theorem lcm_eq_mul_div_gcd {q d : ℕ} (hq : 0 < q) :
    Nat.lcm q d = d * (q / Nat.gcd q d) := by
  have hg : 0 < Nat.gcd q d := Nat.gcd_pos_of_pos_left d hq
  have h1 : Nat.gcd q d * Nat.lcm q d = q * d := Nat.gcd_mul_lcm q d
  have h2 : Nat.gcd q d * (q / Nat.gcd q d) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    Nat.gcd q d * Nat.lcm q d = q * d := h1
    _ = Nat.gcd q d * (q / Nat.gcd q d) * d := by rw [h2]
    _ = Nat.gcd q d * (d * (q / Nat.gcd q d)) := by ring

private theorem lcm_eq_q_mul_div_gcd {q d : ℕ} (hq : 0 < q) :
    Nat.lcm q d = q * (d / Nat.gcd q d) := by
  have hg : 0 < Nat.gcd q d := Nat.gcd_pos_of_pos_left d hq
  have h1 : Nat.gcd q d * Nat.lcm q d = q * d := Nat.gcd_mul_lcm q d
  have h2 : Nat.gcd q d * (d / Nat.gcd q d) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right q d)
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    Nat.gcd q d * Nat.lcm q d = q * d := h1
    _ = q * (Nat.gcd q d * (d / Nat.gcd q d)) := by rw [h2]
    _ = Nat.gcd q d * (q * (d / Nat.gcd q d)) := by ring

private theorem unitMeanAP_eq_zero_of_not_coprime {d a q u : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hu : u.Coprime q) (hnc : ¬ (q / Nat.gcd q d).Coprime d) :
    unitMeanAP d a q u = 0 := by
  let q1 := Nat.gcd q d
  let q2 := q / q1
  let d1 := d / q1
  let M := Nat.lcm q d
  have hq1_pos : 0 < q1 := Nat.gcd_pos_of_pos_left d hq
  have hq_eq : q1 * q2 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)
  have hq2_pos : 0 < q2 := by
    rcases Nat.eq_zero_or_pos q2 with h | h
    · rw [h, mul_zero] at hq_eq; omega
    · exact h
  have hM_pos : 0 < M := Nat.lcm_pos hq hd
  have hM_dq2 : M = d * q2 := lcm_eq_mul_div_gcd hq
  have hM_qd1 : M = q * d1 := lcm_eq_q_mul_div_gcd hq
  have hq2_cop_d1 : q2.Coprime d1 := Nat.coprime_div_gcd_div_gcd hq1_pos
  have hg_ne1 : Nat.gcd q2 d ≠ 1 := by
    intro h1
    exact hnc h1
  let p := (Nat.gcd q2 d).minFac
  have hp : p.Prime := Nat.minFac_prime hg_ne1
  have hp_q2 : p ∣ q2 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left q2 d)
  have hp_d : p ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right q2 d)
  let s := d * (q2 / p)
  have hps : p * s = M := by
    calc
      p * s = d * (p * (q2 / p)) := by dsimp [s]; ring
      _ = d * q2 := by rw [Nat.mul_div_cancel' hp_q2]
      _ = M := hM_dq2.symm
  have hd_dvd_s : d ∣ s := dvd_mul_right d (q2 / p)
  have hprime_dvd_s : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → ℓ ∣ s := by
    intro ℓ hℓ hℓM
    rw [hM_dq2] at hℓM
    rcases hℓ.dvd_mul.mp hℓM with hℓd | hℓq2
    · exact hℓd.trans hd_dvd_s
    · by_cases hℓp : ℓ = p
      · exact (hℓp ▸ hp_d).trans hd_dvd_s
      · have hq2eq : q2 = p * (q2 / p) := (Nat.mul_div_cancel' hp_q2).symm
        rw [hq2eq] at hℓq2
        rcases hℓ.dvd_mul.mp hℓq2 with hℓp' | hℓq2'
        · exfalso
          exact hℓp ((hp.eq_one_or_self_of_dvd ℓ hℓp').resolve_left hℓ.ne_one)
        · exact hℓq2'.trans (dvd_mul_left (q2 / p) d)
  have hcop_shift : ∀ r : ℕ, r.Coprime M → (Nat.mod (r + s) M).Coprime M := by
    intro r hr
    rw [coprime_mod_iff]
    by_contra hnc'
    have hg' : Nat.gcd (r + s) M ≠ 1 := hnc'
    let ℓ := (Nat.gcd (r + s) M).minFac
    have hℓ : ℓ.Prime := Nat.minFac_prime hg'
    have hℓrs : ℓ ∣ r + s := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hℓM : ℓ ∣ M := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hℓs : ℓ ∣ s := hprime_dvd_s ℓ hℓ hℓM
    have hℓr : ℓ ∣ r := (Nat.dvd_add_left hℓs).mp hℓrs
    have hℓ1 : ℓ ∣ 1 := hr.gcd_eq_one ▸ Nat.dvd_gcd hℓr hℓM
    exact hℓ.not_dvd_one hℓ1
  let S := (Finset.range M).filter (fun r => Nat.Coprime r M ∧ Nat.mod r d = a)
  let f : ℕ → ℕ := fun r => Nat.mod (r + s) M
  have hmaps : S.image f ⊆ S := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hrm, hrcop, hrmod⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM_pos), hcop_shift r hrcop, ?_⟩
    dsimp [f]
    rw [nat_mod_mod_of_dvd (r + s) (Nat.dvd_lcm_right q d)]
    obtain ⟨t, ht⟩ := hd_dvd_s
    rw [ht, nat_add_mul_mod_self_left, hrmod]
  have hinj : Set.InjOn f (↑S) := by
    intro r1 hr1 r2 hr2 heq
    have h1 : r1 < M := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
    have h2 : r2 < M := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
    have hmod : r1 + s ≡ r2 + s [MOD M] := heq
    have hmod' : r1 ≡ r2 [MOD M] := Nat.ModEq.add_right_cancel' s hmod
    exact hmod'.eq_of_lt_of_lt h1 h2
  have hcovers : S.image f = S := by
    apply Finset.eq_of_subset_of_card_le hmaps
    rw [Finset.card_image_of_injOn hinj]
  let ζ := phase ((s : ℝ) * ((u : ℝ) / (q : ℝ)))
  have hstep : ∀ r ∈ S, phase ((f r : ℝ) * ((u : ℝ) / (q : ℝ))) =
      ζ * phase ((r : ℝ) * ((u : ℝ) / (q : ℝ))) := by
    intro r _
    dsimp [f, ζ]
    rw [← phase_mod_dvd hq (Nat.dvd_lcm_left q d) (r + s) u]
    push_cast
    rw [add_mul, phase_add, mul_comm]
  have hsum_eq : (∑ r ∈ S, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))) =
      ζ * (∑ r ∈ S, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))) := by
    calc
      ∑ r ∈ S, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))
        = ∑ r ∈ S.image f, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ))) := by rw [hcovers]
      _ = ∑ r ∈ S, phase ((f r : ℝ) * ((u : ℝ) / (q : ℝ))) := Finset.sum_image hinj
      _ = ∑ r ∈ S, ζ * phase ((r : ℝ) * ((u : ℝ) / (q : ℝ))) := Finset.sum_congr rfl hstep
      _ = ζ * ∑ r ∈ S, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ))) := (Finset.mul_sum _ _ _).symm
  have hζ_ne1 : ζ ≠ 1 := by
    have hsuq : (s : ℝ) * ((u : ℝ) / (q : ℝ)) = ((d1 * u : ℕ) : ℝ) / (p : ℝ) := by
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hps_qd1 : (p : ℝ) * (s : ℝ) = (q : ℝ) * (d1 : ℝ) := by
        exact_mod_cast (hps.trans hM_qd1)
      push_cast
      field_simp
      linear_combination (u : ℝ) * hps_qd1
    have hndvd_d1 : ¬ p ∣ d1 := by
      intro hpd1
      have hp1 : p ∣ 1 := hq2_cop_d1.gcd_eq_one ▸ Nat.dvd_gcd hp_q2 hpd1
      exact hp.not_dvd_one hp1
    have hndvd_u : ¬ p ∣ u := by
      intro hpu
      have hpq : p ∣ q := hp_q2.trans (hq_eq ▸ dvd_mul_left q2 q1)
      have hp1 : p ∣ 1 := hu.gcd_eq_one ▸ Nat.dvd_gcd hpu hpq
      exact hp.not_dvd_one hp1
    have hndvd : ¬ p ∣ d1 * u := fun h => (hp.dvd_mul.mp h).elim hndvd_d1 hndvd_u
    dsimp [ζ]
    rw [hsuq]
    exact phase_div_prime_ne_one hp hndvd
  have hsum_zero : (∑ r ∈ S, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))) = 0 := by
    have h0 : (ζ - 1) * (∑ r ∈ S, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))) = 0 := by
      linear_combination -hsum_eq
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hζ_ne1)
  unfold unitMeanAP
  change (∑ r ∈ S, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))) / ((M.totient : ℕ) : ℂ) = 0
  rw [hsum_zero, zero_div]

theorem coeffAP_eq_zero_of_not_coprime {d a b q n : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hnc : ¬ (q / Nat.gcd q d).Coprime d) :
    coeffAP d a b q n = 0 := by
  unfold coeffAP
  apply Finset.sum_eq_zero
  intro u hu
  rw [unitMeanAP_eq_zero_of_not_coprime hd hq (Finset.mem_filter.mp hu).2 hnc]
  simp

private theorem unitMeanAP_factor_coprime {d a q1 q2 u1 u2 : ℕ}
    (hd : 0 < d) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hq1_dvd : q1 ∣ d) (hq2_d : q2.Coprime d)
    (ha : a < d) (hac : a.Coprime d) :
    unitMeanAP d a (q1 * q2) (Nat.mod (q2 * u1 + q1 * u2) (q1 * q2)) =
      (1 / ((d.totient : ℕ) : ℂ)) * phase ((a : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) *
        unitMean q2 u2 := by
  let q := q1 * q2
  have hq : 0 < q := Nat.mul_pos hq1 hq2
  have hgcd : Nat.gcd q d = q1 := by
    dsimp [q]
    rw [hq2_d.gcd_mul_right_cancel q1, Nat.gcd_eq_left hq1_dvd]
  have hq2_eq : q / Nat.gcd q d = q2 := by
    rw [hgcd]
    exact Nat.mul_div_cancel_left q2 hq1
  have hM : Nat.lcm q d = d * q2 := by
    rw [lcm_eq_mul_div_gcd hq, hq2_eq]
  have hd_cop_q2 : d.Coprime q2 := hq2_d.symm
  have hM_tot : (Nat.lcm q d).totient = d.totient * q2.totient := by
    rw [hM, Nat.totient_mul hd_cop_q2]
  have hM_pos : 0 < d * q2 := Nat.mul_pos hd hq2
  let S := (Finset.range (d * q2)).filter (fun r => Nat.Coprime r (d * q2) ∧ Nat.mod r d = a)
  let U2 := (Finset.range q2).filter (fun r2 => Nat.Coprime r2 q2)
  let u := Nat.mod (q2 * u1 + q1 * u2) q
  have hphase_split (r : ℕ) (hrmod : Nat.mod r d = a) :
      phase ((r : ℝ) * ((u : ℝ) / (q : ℝ))) =
        phase ((a : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) * phase (((Nat.mod r q2 : ℕ) : ℝ) * ((u2 : ℝ) / (q2 : ℝ))) := by
    have hq1R : (q1 : ℝ) ≠ 0 := by exact_mod_cast hq1.ne'
    have hq2R : (q2 : ℝ) ≠ 0 := by exact_mod_cast hq2.ne'
    have harg : (r : ℝ) * (((q2 * u1 + q1 * u2 : ℕ) : ℝ) / (q : ℝ)) =
        (r : ℝ) * ((u1 : ℝ) / (q1 : ℝ)) + (r : ℝ) * ((u2 : ℝ) / (q2 : ℝ)) := by
      dsimp [q]
      push_cast
      field_simp
    have hr_q1 : Nat.mod r q1 = Nat.mod a q1 := by
      rw [← nat_mod_mod_of_dvd r hq1_dvd, hrmod]
    calc
      phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))
        = phase ((r : ℝ) * (((q2 * u1 + q1 * u2 : ℕ) : ℝ) / (q : ℝ))) :=
          phase_mod_right hq r (q2 * u1 + q1 * u2)
      _ = phase ((r : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) * phase ((r : ℝ) * ((u2 : ℝ) / (q2 : ℝ))) := by
          rw [harg, phase_add]
      _ = phase ((a : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) *
            phase (((Nat.mod r q2 : ℕ) : ℝ) * ((u2 : ℝ) / (q2 : ℝ))) := by
          rw [phase_mod_dvd hq1 dvd_rfl r u1, hr_q1, ← phase_mod_dvd hq1 dvd_rfl a u1,
            phase_mod_dvd hq2 dvd_rfl r u2]
  have hsum_bij : (∑ r ∈ S, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))) =
      phase ((a : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) *
        ∑ r2 ∈ U2, phase ((r2 : ℝ) * ((u2 : ℝ) / (q2 : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun r _ => Nat.mod r q2)
    · intro r hr
      obtain ⟨_, hrcop, _⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hq2), ?_⟩
      exact coprime_mod_iff.mpr (Nat.coprime_mul_iff_right.mp hrcop).2
    · intro r1 hr1 r2 hr2 heq
      obtain ⟨hr1m, _, hr1d⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr2m, _, hr2d⟩ := Finset.mem_filter.mp hr2
      have hd_mod : r1 ≡ r2 [MOD d] := hr1d.trans hr2d.symm
      have hq2_mod : r1 ≡ r2 [MOD q2] := heq
      have hM_mod : r1 ≡ r2 [MOD d * q2] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hd_cop_q2).mp ⟨hd_mod, hq2_mod⟩
      exact hM_mod.eq_of_lt_of_lt (Finset.mem_range.mp hr1m) (Finset.mem_range.mp hr2m)
    · intro r2 hr2
      obtain ⟨hr2lt, hr2cop⟩ := Finset.mem_filter.mp hr2
      let cr := Nat.chineseRemainder hd_cop_q2 a r2
      let r := Nat.mod cr.1 (d * q2)
      have hrm : r < d * q2 := Nat.mod_lt cr.1 hM_pos
      have hrd : Nat.mod r d = a := by
        dsimp [r]
        rw [nat_mod_mod_of_dvd cr.1 (dvd_mul_right d q2)]
        exact Eq.trans cr.2.1 (Nat.mod_eq_of_lt ha)
      have hrq2 : Nat.mod r q2 = r2 := by
        dsimp [r]
        rw [nat_mod_mod_of_dvd cr.1 (dvd_mul_left q2 d)]
        exact Eq.trans cr.2.2 (Nat.mod_eq_of_lt (Finset.mem_range.mp hr2lt))
      have hrcop : r.Coprime (d * q2) := by
        apply Nat.coprime_mul_iff_right.mpr
        constructor
        · rw [← coprime_mod_iff, hrd]; exact hac
        · rw [← coprime_mod_iff, hrq2]; exact hr2cop
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, hrcop, hrd⟩, hrq2⟩
    · intro r hr
      exact hphase_split r (Finset.mem_filter.mp hr).2.2
  unfold unitMeanAP unitMean
  dsimp only
  rw [hM_tot, hM]
  change (∑ r ∈ S, phase ((r : ℝ) * ((u : ℝ) / (q : ℝ)))) /
      ((d.totient * q2.totient : ℕ) : ℂ) = _
  rw [hsum_bij, Nat.cast_mul]
  ring

theorem coeffAP_eq_mul_of_coprime {d a b q n : ℕ}
    (hd : 0 < d) (hq : 0 < q) (ha : a < d) (hb : b < d)
    (hac : a.Coprime d) (hbc : b.Coprime d)
    (hn : Nat.mod n d = Nat.mod (a + b) d)
    (hcop : (q / Nat.gcd q d).Coprime d) :
    coeffAP d a b q n =
      ((((Nat.gcd q d).totient : ℕ) : ℂ) / (((d.totient : ℕ) : ℂ) ^ 2)) *
        coefficient (q / Nat.gcd q d) n := by
  let q1 := Nat.gcd q d
  let q2 := q / q1
  have hq1_pos : 0 < q1 := Nat.gcd_pos_of_pos_left d hq
  have hq1_dvd_d : q1 ∣ d := Nat.gcd_dvd_right q d
  have hq_eq : q1 * q2 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)
  have hq2_pos : 0 < q2 := by
    rcases Nat.eq_zero_or_pos q2 with h | h
    · rw [h, mul_zero] at hq_eq; omega
    · exact h
  have hq1_cop_q2 : q1.Coprime q2 := (hcop.coprime_dvd_right hq1_dvd_d).symm
  let U1 := (Finset.range q1).filter (fun u => Nat.Coprime u q1)
  let U2 := (Finset.range q2).filter (fun u => Nat.Coprime u q2)
  let Uq := (Finset.range (q1 * q2)).filter (fun u => Nat.Coprime u (q1 * q2))
  let combine : ℕ × ℕ → ℕ := fun x => Nat.mod (q2 * x.1 + q1 * x.2) (q1 * q2)
  let pairs := U1 ×ˢ U2
  have hmaps : pairs.image combine ⊆ Uq := by
    intro z hz
    obtain ⟨⟨u1, u2⟩, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hq1_pos hq2_pos)), ?_⟩
    rw [coprime_mod_iff]
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · dsimp only
      rw [mul_comm q1 u2, Nat.coprime_add_mul_right_left]
      exact hq1_cop_q2.symm.mul_left (Finset.mem_filter.mp hu1).2
    · dsimp only
      rw [add_comm, mul_comm q2 u1, Nat.coprime_add_mul_right_left]
      exact hq1_cop_q2.mul_left (Finset.mem_filter.mp hu2).2
  have hinj : Set.InjOn combine (↑pairs) := by
    rintro ⟨u1, u2⟩ hu ⟨v1, v2⟩ hv he
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
    have hcong : q2 * u1 + q1 * u2 ≡ q2 * v1 + q1 * v2 [MOD q1 * q2] := he
    apply Prod.ext
    · have hmod := hcong.of_dvd (dvd_mul_right q1 q2)
      have hred : q2 * u1 ≡ q2 * v1 [MOD q1] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime hq1_cop_q2 hred).eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hu1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hv1).1)
    · have hmod := hcong.of_dvd (dvd_mul_left q2 q1)
      have hred : q1 * u2 ≡ q1 * v2 [MOD q2] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime hq1_cop_q2.symm hred).eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hu2).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hv2).1)
  have hcovers : pairs.image combine = Uq := by
    apply Finset.eq_of_subset_of_card_le hmaps
    rw [Finset.card_image_of_injOn hinj, Finset.card_product,
      unitsBelow_card, unitsBelow_card, unitsBelow_card, Nat.totient_mul hq1_cop_q2]
  have habn_phase : ∀ u1 : ℕ,
      phase ((a : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) * phase ((b : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) *
        phase (-(n : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) = 1 := by
    intro u1
    have hmod_q1 : Nat.mod n q1 = Nat.mod (a + b) q1 := by
      rw [← nat_mod_mod_of_dvd n hq1_dvd_d, hn, nat_mod_mod_of_dvd (a + b) hq1_dvd_d]
    have hdvd_Z : (q1 : ℤ) ∣ (((a + b : ℕ) : ℤ) - (n : ℤ)) :=
      Nat.modEq_iff_dvd.mp hmod_q1
    obtain ⟨m, hm⟩ := hdvd_Z
    have hq1R : (q1 : ℝ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
    have hmR : (a : ℝ) + (b : ℝ) - (n : ℝ) = (q1 : ℝ) * (m : ℝ) := by
      have : ((a : ℤ) + (b : ℤ) - (n : ℤ) : ℤ) = (q1 : ℤ) * m := by
        simpa [Nat.cast_add] using hm
      exact_mod_cast this
    rw [← phase_add, ← phase_add]
    have harg : (a : ℝ) * ((u1 : ℝ) / (q1 : ℝ)) + (b : ℝ) * ((u1 : ℝ) / (q1 : ℝ)) +
        -(n : ℝ) * ((u1 : ℝ) / (q1 : ℝ)) = ((m * (u1 : ℤ) : ℤ) : ℝ) := by
      push_cast
      have : (a : ℝ) * ((u1 : ℝ) / (q1 : ℝ)) + (b : ℝ) * ((u1 : ℝ) / (q1 : ℝ)) +
          -(n : ℝ) * ((u1 : ℝ) / (q1 : ℝ)) = ((a : ℝ) + (b : ℝ) - (n : ℝ)) * ((u1 : ℝ) / (q1 : ℝ)) := by
        ring
      rw [this, hmR]
      field_simp
    rw [harg, phase_int]
  have hterm : ∀ x ∈ pairs,
      unitMeanAP d a (q1 * q2) (combine x) * unitMeanAP d b (q1 * q2) (combine x) *
        phase (-(n : ℝ) * ((combine x : ℝ) / ((q1 * q2 : ℕ) : ℝ))) =
      (1 / (((d.totient : ℕ) : ℂ) ^ 2)) *
        ((unitMean q2 x.2) ^ 2 * phase (-(n : ℝ) * ((x.2 : ℝ) / (q2 : ℝ)))) := by
    rintro ⟨u1, u2⟩ _
    dsimp [combine]
    rw [unitMeanAP_factor_coprime hd hq1_pos hq2_pos hq1_dvd_d hcop ha hac,
      unitMeanAP_factor_coprime hd hq1_pos hq2_pos hq1_dvd_d hcop hb hbc]
    have hq1R : (q1 : ℝ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
    have hq2R : (q2 : ℝ) ≠ 0 := by exact_mod_cast hq2_pos.ne'
    have hpn : phase (-(n : ℝ) * (((Nat.mod (q2 * u1 + q1 * u2) (q1 * q2) : ℕ) : ℝ) / ((q1 * q2 : ℕ) : ℝ))) =
        phase (-(n : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) * phase (-(n : ℝ) * ((u2 : ℝ) / (q2 : ℝ))) := by
      rw [phase_neg_mod_right (Nat.mul_pos hq1_pos hq2_pos) n (q2 * u1 + q1 * u2), ← phase_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [hpn]
    calc
      (1 / ((d.totient : ℕ) : ℂ)) * phase ((a : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) * unitMean q2 u2 *
          ((1 / ((d.totient : ℕ) : ℂ)) * phase ((b : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) * unitMean q2 u2) *
          (phase (-(n : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) * phase (-(n : ℝ) * ((u2 : ℝ) / (q2 : ℝ))))
        = (1 / (((d.totient : ℕ) : ℂ) ^ 2)) *
            (phase ((a : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) * phase ((b : ℝ) * ((u1 : ℝ) / (q1 : ℝ))) *
              phase (-(n : ℝ) * ((u1 : ℝ) / (q1 : ℝ)))) *
            ((unitMean q2 u2) ^ 2 * phase (-(n : ℝ) * ((u2 : ℝ) / (q2 : ℝ)))) := by ring
      _ = (1 / (((d.totient : ℕ) : ℂ) ^ 2)) *
            ((unitMean q2 u2) ^ 2 * phase (-(n : ℝ) * ((u2 : ℝ) / (q2 : ℝ)))) := by
          rw [habn_phase u1, mul_one]
  have hq1_back : Nat.gcd (q1 * q2) d = q1 := by
    rw [hcop.gcd_mul_right_cancel q1, Nat.gcd_eq_left hq1_dvd_d]
  have hq2_back : (q1 * q2) / Nat.gcd (q1 * q2) d = q2 := by
    rw [hq1_back]
    exact Nat.mul_div_cancel_left q2 hq1_pos
  unfold coeffAP
  change ∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
      unitMeanAP d a q u * unitMeanAP d b q u * phase (-(n : ℝ) * ((u : ℝ) / (q : ℝ))) = _
  rw [← hq_eq]
  change ∑ u ∈ Uq, unitMeanAP d a (q1 * q2) u * unitMeanAP d b (q1 * q2) u *
      phase (-(n : ℝ) * ((u : ℝ) / ((q1 * q2 : ℕ) : ℝ))) = _
  rw [← hcovers, Finset.sum_image hinj, Finset.sum_congr rfl hterm]
  rw [Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, unitsBelow_card q1, ← Finset.mul_sum,
    sum_centers_eq_coefficient q2 n, hq2_back, hq1_back]
  ring

theorem coeffAP_im_zero {d a b q n : ℕ}
    (hd : 0 < d) (hq : 0 < q) (ha : a < d) (hb : b < d)
    (hac : a.Coprime d) (hbc : b.Coprime d)
    (hn : Nat.mod n d = Nat.mod (a + b) d) :
    (coeffAP d a b q n).im = 0 := by
  by_cases hcop : (q / Nat.gcd q d).Coprime d
  · rw [coeffAP_eq_mul_of_coprime hd hq ha hb hac hbc hn hcop]
    have hq2_pos : 0 < q / Nat.gcd q d := by
      have hmul : Nat.gcd q d * (q / Nat.gcd q d) = q :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)
      rcases Nat.eq_zero_or_pos (q / Nat.gcd q d) with h | h
      · rw [h, mul_zero] at hmul; omega
      · exact h
    have hreal : ((((Nat.gcd q d).totient : ℕ) : ℂ) / (((d.totient : ℕ) : ℂ) ^ 2)) =
        ((((Nat.gcd q d).totient : ℝ) / ((d.totient : ℝ) ^ 2) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      coefficient_im_zero n hq2_pos]
    ring
  · rw [coeffAP_eq_zero_of_not_coprime hd hq hcop]
    rfl

/-! ### Arithmetic floor and mode loss for AP model -/

private theorem coefficient_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime u v hu hv huv iu iv =>
    rw [coefficient_mul (by omega) (by omega) huv]
    by_cases h : Squarefree u
    · rw [iv (by omega) (fun h' => hs ((Nat.squarefree_mul huv).mpr ⟨h, h'⟩)), mul_zero]
    · rw [iu (by omega) h, zero_mul]

private theorem coefficient_prime_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      coefficient_mul hprime.pos (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]

private theorem signed_powerset_floor_coprime (n : ℕ) (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k)
    (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (B G : Finset ℕ) (hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
    (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n) (d0 : ℕ) (hd0 : 0 < d0) :
    W d0 / 3 ≤ ∑ t ∈ (G ∪ B).powerset,
      (∏ p ∈ t, localCoefficient p n) * W (d0 * ∏ p ∈ t, p) := by
  classical
  induction G using Finset.induction_on generalizing d0 with
  | empty =>
    rw [Finset.empty_union]
    apply (negative_factors_lower (fun p hp => (hB p hp).1) W hnonneg hmono hd0).trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro t ht
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    simp [localCoefficient, badFactor, (hB p (Finset.mem_powerset.mp ht hp)).2]
  | @insert p G hp ih =>
    have hp' := hG p (Finset.mem_insert_self _ _)
    have hG' : ∀ r ∈ G, r.Prime ∧ r ∣ n := fun r hr => hG _ (Finset.mem_insert_of_mem hr)
    have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
    have hpGB : p ∉ G ∪ B := by simp [hp, hpB]
    have hsign : 0 ≤ localCoefficient p n := by
      have h : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
      simp [localCoefficient, hp'.2, le_of_lt h]
    rw [Finset.insert_union, Finset.sum_powerset_insert hpGB]
    have hsecond : 0 ≤ ∑ t ∈ (G ∪ B).powerset, (∏ r ∈ insert p t, localCoefficient r n) *
        W (d0 * ∏ r ∈ insert p t, r) := by
      calc
        0 ≤ localCoefficient p n * (∑ t ∈ (G ∪ B).powerset, (∏ r ∈ t, localCoefficient r n) *
            W (d0 * p * ∏ r ∈ t, r)) :=
          mul_nonneg hsign ((div_nonneg (hnonneg _) (by norm_num)).trans
            (ih hG' _ (Nat.mul_pos hd0 hp'.1.pos)))
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          have hpt : p ∉ t := fun h => hpGB (Finset.mem_powerset.mp ht h)
          rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ← mul_assoc d0,
            mul_assoc (localCoefficient p n)]
    linarith [ih hG' d0 hd0]

private theorem reindex_denominators_coprime (d Q n : ℕ) (W : ℕ → ℝ)
    (hcut : ∀ q, Q < q → W q = 0) :
    (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q.Coprime d), (coefficient q n).re * W q) =
      ∑ t ∈ (((Finset.range (Q + 1)).filter Nat.Prime).filter (fun p => ¬ p ∣ d)).powerset,
        (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) := by
  classical
  let P := ((Finset.range (Q + 1)).filter Nat.Prime).filter (fun p => ¬ p ∣ d)
  have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).1).2
  have hndvd {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, ¬ p ∣ d :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  symm
  apply Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hprime ht p hp).pos,
      le_of_not_gt fun h => hnz (by rw [hcut _ h, mul_zero])⟩, ?_⟩
    exact Nat.coprime_prod_left_iff.mpr fun p hp =>
      (hprime ht p hp).coprime_iff_not_dvd.mpr (hndvd ht p hp)
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    obtain ⟨hqI, hqcop⟩ := Finset.mem_filter.mp hq
    have hq' := Finset.mem_Icc.mp hqI
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (by rw [coefficient_not_squarefree n hq'.1 hh]; simp)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ P.powerset := by
      apply Finset.mem_powerset.mpr
      intro p hp
      have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpDvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
      have hpNdvd : ¬ p ∣ d := fun hpd =>
        hpPrime.not_dvd_one (hqcop.gcd_eq_one ▸ Nat.dvd_gcd hpDvd hpd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
          hpPrime⟩, hpNdvd⟩
    have hc := coefficient_prime_product n q.primeFactors (hprime hsub)
    rw [hprod] at hc
    exact ⟨q.primeFactors, hsub,
      fun hh => hnz (by rw [hprod] at hh; simpa only [hc, Complex.ofReal_re] using hh), hprod⟩
  · intro t ht _
    rw [coefficient_prime_product n t (hprime ht), Complex.ofReal_re]

private theorem coprime_arithmetic_floor {d Q n : ℕ} (hn : Even n) (W : ℕ → ℝ)
    (hnonneg : ∀ k, 0 ≤ W k) (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (hcut : ∀ q, Q < q → W q = 0) :
    W 1 / 3 ≤ ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q.Coprime d), (coefficient q n).re * W q := by
  classical
  let P := ((Finset.range (Q + 1)).filter Nat.Prime).filter (fun p => ¬ p ∣ d)
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬ p ∣ n)
  have hGB : G ∪ B = P := by ext p; simp [G, B]; tauto
  have hB (p : ℕ) (hp : p ∈ B) : (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    have hp' := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp'.1).1).2
    have hne : p ≠ 2 := fun e => hp'.2 (e ▸ even_iff_two_dvd.mp hn)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ∣ n :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2,
      (Finset.mem_filter.mp hp).2⟩
  have h := signed_powerset_floor_coprime n W hnonneg hmono B G hB hG 1 zero_lt_one
  rw [hGB] at h
  rw [reindex_denominators_coprime d Q n W hcut]
  simpa only [one_mul] using h

private theorem arithmetic_floor_AP {d a b Q n : ℕ} (hd : 0 < d) (ha : a < d) (hb : b < d)
    (hac : a.Coprime d) (hbc : b.Coprime d) (heven : Even n)
    (hn : Nat.mod n d = Nat.mod (a + b) d)
    (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k) (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (hcut : ∀ q, Q < q → W q = 0) :
    W 1 / (3 * (d : ℝ) ^ 2) ≤ ∑ q ∈ Finset.Icc 1 Q, (coeffAP d a b q n).re * W q := by
  let Q2 := (Finset.Icc 1 Q).filter (fun r => r.Coprime d)
  let D := d.divisors
  have hreidx : (∑ q ∈ Finset.Icc 1 Q, (coeffAP d a b q n).re * W q) =
      ∑ x ∈ D ×ˢ Q2,
        ((x.1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) * ((coefficient x.2 n).re * W (x.1 * x.2)) := by
    symm
    apply Finset.sum_bij_ne_zero (fun x _ _ => x.1 * x.2)
    · rintro ⟨q1, q2⟩ hx hnz
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hx
      have hq1_pos : 0 < q1 := Nat.pos_of_mem_divisors hq1
      have hq2_pos : 0 < q2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).1
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hq1_pos hq2_pos, le_of_not_gt fun hgt => hnz ?_⟩
      rw [hcut _ hgt, mul_zero, mul_zero]
    · rintro ⟨q1, q2⟩ hx _ ⟨q1', q2'⟩ hy _ heq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hx
      obtain ⟨hq1', hq2'⟩ := Finset.mem_product.mp hy
      have hq1_dvd : q1 ∣ d := Nat.dvd_of_mem_divisors hq1
      have hq1'_dvd : q1' ∣ d := Nat.dvd_of_mem_divisors hq1'
      have hq2_cop : q2.Coprime d := (Finset.mem_filter.mp hq2).2
      have hq2'_cop : q2'.Coprime d := (Finset.mem_filter.mp hq2').2
      have hg1 : Nat.gcd (q1 * q2) d = q1 := by
        rw [hq2_cop.gcd_mul_right_cancel q1, Nat.gcd_eq_left hq1_dvd]
      have hg2 : Nat.gcd (q1' * q2') d = q1' := by
        rw [hq2'_cop.gcd_mul_right_cancel q1', Nat.gcd_eq_left hq1'_dvd]
      have h1 : q1 = q1' := by rw [← hg1, heq, hg2]
      subst h1
      have h2 : q2 = q2' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hq1) heq
      exact Prod.ext rfl h2
    · intro q hq hnz
      have hqI := Finset.mem_Icc.mp hq
      have hcop : (q / Nat.gcd q d).Coprime d := by
        by_contra hnc
        apply hnz
        rw [coeffAP_eq_zero_of_not_coprime hd hqI.1 hnc]
        simp
      let q1 := Nat.gcd q d
      let q2 := q / q1
      have hq1_mem : q1 ∈ D := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q d, hd.ne'⟩
      have hq_eq : q1 * q2 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)
      have hq2_pos : 0 < q2 := by
        rcases Nat.eq_zero_or_pos q2 with h | h
        · rw [h, mul_zero] at hq_eq; omega
        · exact h
      have hq2_le : q2 ≤ Q := (Nat.div_le_self q q1).trans hqI.2
      have hq2_mem : q2 ∈ Q2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2_pos, hq2_le⟩, hcop⟩
      have hval : (coeffAP d a b q n).re =
          ((q1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) * (coefficient q2 n).re := by
        rw [coeffAP_eq_mul_of_coprime hd hqI.1 ha hb hac hbc hn hcop]
        have hreal : ((((q1.totient : ℕ) : ℂ) / (((d.totient : ℕ) : ℂ) ^ 2))) =
            (((q1.totient : ℝ) / ((d.totient : ℝ) ^ 2) : ℝ) : ℂ) := by
          simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
        rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      refine ⟨(q1, q2), Finset.mem_product.mpr ⟨hq1_mem, hq2_mem⟩, ?_, hq_eq⟩
      intro h0
      apply hnz
      rw [hval, mul_assoc, ← hq_eq]
      exact h0
    · rintro ⟨q1, q2⟩ hx _
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hx
      have hq1_pos : 0 < q1 := Nat.pos_of_mem_divisors hq1
      have hq1_dvd : q1 ∣ d := Nat.dvd_of_mem_divisors hq1
      have hq2_pos : 0 < q2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).1
      have hq2_cop : q2.Coprime d := (Finset.mem_filter.mp hq2).2
      have hgcd : Nat.gcd (q1 * q2) d = q1 := by
        rw [hq2_cop.gcd_mul_right_cancel q1, Nat.gcd_eq_left hq1_dvd]
      have hdiv : (q1 * q2) / Nat.gcd (q1 * q2) d = q2 := by
        rw [hgcd]
        exact Nat.mul_div_cancel_left q2 hq1_pos
      have hcop' : ((q1 * q2) / Nat.gcd (q1 * q2) d).Coprime d := by
        rw [hdiv]
        exact hq2_cop
      dsimp only
      rw [coeffAP_eq_mul_of_coprime hd (Nat.mul_pos hq1_pos hq2_pos) ha hb hac hbc hn hcop',
        hdiv, hgcd]
      have hreal : ((((q1.totient : ℕ) : ℂ) / (((d.totient : ℕ) : ℂ) ^ 2))) =
          (((q1.totient : ℝ) / ((d.totient : ℝ) ^ 2) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]
  rw [hreidx, Finset.sum_product]
  have hinner : ∀ q1 ∈ D,
      W q1 / 3 ≤ ∑ q2 ∈ Q2, (coefficient q2 n).re * W (q1 * q2) := by
    intro q1 hq1
    have hq1_pos : 0 < q1 := Nat.pos_of_mem_divisors hq1
    let W' : ℕ → ℝ := fun r => W (q1 * r)
    have hW'_nonneg : ∀ k, 0 ≤ W' k := fun k => hnonneg (q1 * k)
    have hW'_mono : ∀ i j, 0 < i → i ≤ j → W' j ≤ W' i := fun i j hi hij =>
      hmono (q1 * i) (q1 * j) (Nat.mul_pos hq1_pos hi) (Nat.mul_le_mul_left q1 hij)
    have hW'_cut : ∀ r, Q < r → W' r = 0 := fun r hr =>
      hcut (q1 * r) (lt_of_lt_of_le hr (Nat.le_mul_of_pos_left r hq1_pos))
    have hf := coprime_arithmetic_floor (d := d) (Q := Q) heven W' hW'_nonneg hW'_mono hW'_cut
    simpa [W', Q2] using hf
  have hterm_nonneg : ∀ q1 ∈ D,
      0 ≤ ∑ q2 ∈ Q2, ((q1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) *
        ((coefficient q2 n).re * W (q1 * q2)) := by
    intro q1 hq1
    rw [← Finset.mul_sum]
    exact mul_nonneg (by positivity) ((div_nonneg (hnonneg q1) (by norm_num)).trans (hinner q1 hq1))
  have h1_mem : 1 ∈ D := Nat.mem_divisors.mpr ⟨one_dvd d, hd.ne'⟩
  have hsingle : (∑ q2 ∈ Q2, ((Nat.totient 1 : ℝ) / ((d.totient : ℝ) ^ 2)) *
      ((coefficient q2 n).re * W (1 * q2))) ≤
      ∑ q1 ∈ D, ∑ q2 ∈ Q2, ((q1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) *
        ((coefficient q2 n).re * W (q1 * q2)) :=
    Finset.single_le_sum hterm_nonneg h1_mem
  have hdtot_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdtot_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
  have h1_low : W 1 / (3 * (d : ℝ) ^ 2) ≤
      ∑ q2 ∈ Q2, ((Nat.totient 1 : ℝ) / ((d.totient : ℝ) ^ 2)) *
        ((coefficient q2 n).re * W (1 * q2)) := by
    rw [← Finset.mul_sum]
    simp only [Nat.totient_one, Nat.cast_one]
    have h1 := hinner 1 h1_mem
    have hmul : (1 / ((d.totient : ℝ) ^ 2)) * (W 1 / 3) ≤
        (1 / ((d.totient : ℝ) ^ 2)) * ∑ q2 ∈ Q2, (coefficient q2 n).re * W (1 * q2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hle : W 1 / (3 * (d : ℝ) ^ 2) ≤ (1 / ((d.totient : ℝ) ^ 2)) * (W 1 / 3) := by
      have hsq : 3 * (d.totient : ℝ) ^ 2 ≤ 3 * (d : ℝ) ^ 2 := by
        nlinarith [hdtot_pos, hdtot_le]
      calc
        W 1 / (3 * (d : ℝ) ^ 2) ≤ W 1 / (3 * (d.totient : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (hnonneg 1) (by positivity) hsq
        _ = (1 / ((d.totient : ℝ) ^ 2)) * (W 1 / 3) := by ring
    exact hle.trans hmul
  exact h1_low.trans hsingle

private theorem sum_norm_coeffAP_le {d a b Q n : ℕ} (hd : 0 < d) (ha : a < d) (hb : b < d)
    (hac : a.Coprime d) (hbc : b.Coprime d) (hn : Nat.mod n d = Nat.mod (a + b) d) :
    ∑ q ∈ Finset.Icc 1 Q, ‖coeffAP d a b q n‖ ≤ 4 * (d : ℝ) * Real.sqrt Q := by
  let D := d.divisors
  let Q2 := (Finset.Icc 1 Q).filter (fun r => r.Coprime d)
  have hreidx : (∑ q ∈ Finset.Icc 1 Q, ‖coeffAP d a b q n‖) ≤
      ∑ x ∈ D ×ˢ Finset.Icc 1 Q,
        ((x.1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) * ‖coefficient x.2 n‖ := by
    have hle1 : (∑ q ∈ Finset.Icc 1 Q, ‖coeffAP d a b q n‖) =
        ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => (q / Nat.gcd q d).Coprime d), ‖coeffAP d a b q n‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hnot
      have hq1 : 0 < q := (Finset.mem_Icc.mp hq).1
      have hnc : ¬ (q / Nat.gcd q d).Coprime d := fun hc => hnot (Finset.mem_filter.mpr ⟨hq, hc⟩)
      rw [coeffAP_eq_zero_of_not_coprime hd hq1 hnc, norm_zero]
    rw [hle1]
    let f : ℕ → ℕ × ℕ := fun q => (Nat.gcd q d, q / Nat.gcd q d)
    have hmaps : ∀ q ∈ (Finset.Icc 1 Q).filter (fun q => (q / Nat.gcd q d).Coprime d),
        f q ∈ D ×ˢ Finset.Icc 1 Q := by
      intro q hq
      obtain ⟨hqI, _⟩ := Finset.mem_filter.mp hq
      have hq' := Finset.mem_Icc.mp hqI
      have hq_eq : Nat.gcd q d * (q / Nat.gcd q d) = q :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)
      have hq2_pos : 0 < q / Nat.gcd q d := by
        rcases Nat.eq_zero_or_pos (q / Nat.gcd q d) with h | h
        · rw [h, mul_zero] at hq_eq; omega
        · exact h
      refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q d, hd.ne'⟩,
        Finset.mem_Icc.mpr ⟨hq2_pos, (Nat.div_le_self q _).trans hq'.2⟩⟩
    have hinj : Set.InjOn f ↑((Finset.Icc 1 Q).filter (fun q => (q / Nat.gcd q d).Coprime d)) := by
      intro q1 _ q2 _ heq
      have h1 : Nat.gcd q1 d = Nat.gcd q2 d := congrArg Prod.fst heq
      have h2 : q1 / Nat.gcd q1 d = q2 / Nat.gcd q2 d := congrArg Prod.snd heq
      calc
        q1 = Nat.gcd q1 d * (q1 / Nat.gcd q1 d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q1 d)).symm
        _ = Nat.gcd q2 d * (q2 / Nat.gcd q2 d) := by rw [h2, h1]
        _ = q2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left q2 d)
    have hval : ∀ q ∈ (Finset.Icc 1 Q).filter (fun q => (q / Nat.gcd q d).Coprime d),
        ‖coeffAP d a b q n‖ =
          (((f q).1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) * ‖coefficient (f q).2 n‖ := by
      intro q hq
      obtain ⟨hqI, hcop⟩ := Finset.mem_filter.mp hq
      rw [coeffAP_eq_mul_of_coprime hd (Finset.mem_Icc.mp hqI).1 ha hb hac hbc hn hcop,
        norm_mul, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    calc
      ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => (q / Nat.gcd q d).Coprime d), ‖coeffAP d a b q n‖
        = ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => (q / Nat.gcd q d).Coprime d),
            (((f q).1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) * ‖coefficient (f q).2 n‖ :=
          Finset.sum_congr rfl hval
      _ = ∑ x ∈ ((Finset.Icc 1 Q).filter (fun q => (q / Nat.gcd q d).Coprime d)).image f,
            ((x.1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) * ‖coefficient x.2 n‖ :=
          (Finset.sum_image (f := fun x : ℕ × ℕ =>
            ((x.1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) * ‖coefficient x.2 n‖) hinj).symm
      _ ≤ ∑ x ∈ D ×ˢ Finset.Icc 1 Q,
            ((x.1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) * ‖coefficient x.2 n‖ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
            exact hmaps q hq
          · intro x _ _
            positivity
  have hsum_tot : ∑ q1 ∈ D, (q1.totient : ℝ) = (d : ℝ) := by
    exact_mod_cast Nat.sum_totient d
  have hdtot1 : (1 : ℝ) ≤ (d.totient : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
    nlinarith
  have hdiv_le : (d : ℝ) / ((d.totient : ℝ) ^ 2) ≤ (d : ℝ) :=
    div_le_self (Nat.cast_nonneg d) hdtot1
  calc
    ∑ q ∈ Finset.Icc 1 Q, ‖coeffAP d a b q n‖
      ≤ ∑ x ∈ D ×ˢ Finset.Icc 1 Q,
          ((x.1.totient : ℝ) / ((d.totient : ℝ) ^ 2)) * ‖coefficient x.2 n‖ := hreidx
    _ = ((∑ q1 ∈ D, (q1.totient : ℝ)) / ((d.totient : ℝ) ^ 2)) *
          ∑ q2 ∈ Finset.Icc 1 Q, ‖coefficient q2 n‖ := by
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
    _ = ((d : ℝ) / ((d.totient : ℝ) ^ 2)) * ∑ q2 ∈ Finset.Icc 1 Q, ‖coefficient q2 n‖ := by
        rw [hsum_tot]
    _ ≤ (d : ℝ) * (4 * Real.sqrt Q) :=
        mul_le_mul hdiv_le (sum_norm_coefficient_le_sqrt Q n)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg d)
    _ = 4 * (d : ℝ) * Real.sqrt Q := by ring

def anchoredModelAP (d a b M Q n m : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, (coeffAP d a b q n).re *
    ∫ t in -(blockWidth M Q q)..blockWidth M Q q, (GoldbachEstermannKernel.twisted M m t).re

theorem anchoredModelAP_floor {d a b M Q n m : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d) (hac : a.Coprime d) (hbc : b.Coprime d)
    (hM : 0 < M) (hQ : 1 ≤ Q) (hdis : 2 * Q ≤ M) (hmode : m ≤ M)
    (heven : Even n) (hn : Nat.mod n d = Nat.mod (a + b) d) :
    (M : ℝ) / (72 * (d : ℝ) ^ 2) - 4 * (d : ℝ) * Real.sqrt Q * ((M : ℝ) - m) ≤
      anchoredModelAP d a b M Q n m := by
  let W (q : ℕ) := if q ≤ Q then kernelMass M (blockWidth M Q q) else 0
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hQr : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hwr (q : ℕ) : 0 ≤ blockWidth M Q q := by unfold blockWidth; positivity
  have hn' : 0 ≤ (M : ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hmode)
  have hnon (q : ℕ) : 0 ≤ W q := by
    dsimp only [W]; split_ifs
    · apply intervalIntegral.integral_nonneg (by linarith [hwr q]); intro t _; exact sq_nonneg _
    · rfl
  have hmono (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) : W j ≤ W i := by
    by_cases hj : j ≤ Q
    · simp only [W, ite_eq_left hj, ite_eq_left (hij.trans hj)]
      apply kernelMass_mono (hwr j)
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by exact_mod_cast hi) hMr)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hMr.le
    · simp only [W, ite_eq_right hj]; exact hnon i
  have hsum := arithmetic_floor_AP (Q := Q) hd ha hb hac hbc heven hn W hnon hmono
    (by intro q hq; simp [W, not_le.mpr hq])
  have h1 : 1 / (6 * (M : ℝ)) ≤ blockWidth M Q 1 := by
    unfold blockWidth; simp only [Nat.cast_one, one_mul]
    rw [div_le_div_iff₀ (by positivity) hMr]
    nlinarith [mul_le_mul_of_nonneg_right hQr hMr.le]
  have hmodel : (M : ℝ) / (72 * (d : ℝ) ^ 2) ≤ ∑ q ∈ Finset.Icc 1 Q, (coeffAP d a b q n).re * W q := by
    rw [show W 1 = kernelMass M (blockWidth M Q 1) by simp [W, hQ]] at hsum
    have hkm := kernelMass_floor hM h1
    have hd2 : (0 : ℝ) < 3 * (d : ℝ) ^ 2 := by positivity
    have hlow : (M : ℝ) / (72 * (d : ℝ) ^ 2) ≤ kernelMass M (blockWidth M Q 1) / (3 * (d : ℝ) ^ 2) := by
      calc
        (M : ℝ) / (72 * (d : ℝ) ^ 2) = ((M : ℝ) / 24) / (3 * (d : ℝ) ^ 2) := by ring
        _ ≤ kernelMass M (blockWidth M Q 1) / (3 * (d : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hkm hd2.le
    exact hlow.trans hsum
  have hdiff (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (coeffAP d a b q n).re * W q - (coeffAP d a b q n).re *
        (∫ t in -(blockWidth M Q q)..blockWidth M Q q, (GoldbachEstermannKernel.twisted M m t).re) ≤
      ‖coeffAP d a b q n‖ * ((M : ℝ) - m) := by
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
  have hcoef := mul_le_mul_of_nonneg_right (sum_norm_coeffAP_le (Q := Q) hd ha hb hac hbc hn) hn'
  unfold anchoredModelAP
  linarith

theorem anchoredModelAP_real {d a b M Q n m : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d) (hac : a.Coprime d) (hbc : b.Coprime d)
    (hn : Nat.mod n d = Nat.mod (a + b) d) :
    (∑ q ∈ Finset.Icc 1 Q, coeffAP d a b q n *
      ∫ t in -(blockWidth M Q q)..blockWidth M Q q, GoldbachEstermannKernel.twisted M m t).re =
    anchoredModelAP d a b M Q n m := by
  rw [Complex.re_sum]
  unfold anchoredModelAP
  apply Finset.sum_congr rfl
  intro q hq
  have hc : Continuous (GoldbachEstermannKernel.twisted M m) := by
    unfold GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  rw [Complex.mul_re, coeffAP_im_zero hd (Finset.mem_Icc.mp hq).1 ha hb hac hbc hn,
    zero_mul, sub_zero]
  exact congrArg ((coeffAP d a b q n).re * ·)
    (intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (hc.intervalIntegrable _ _)).symm

/-! ### Prefix discrepancy, Abel summation, and Siegel-Walfisz for AP sums -/

def centerErrorTermAP (d a : ℕ) (r : ℝ) (A : ℂ) (k : ℕ) : ℂ :=
  (primeWeightAP d a k : ℂ) * phase ((k : ℝ) * r) - A

def prefixErrorAP (d a n : ℕ) (r : ℝ) (A : ℂ) : ℝ :=
  (Finset.range (n + 2)).sup' ⟨0, by simp⟩
    (fun m => ‖∑ k ∈ Finset.range m, centerErrorTermAP d a r A k‖)

private theorem prefix_le_AP {d a m n : ℕ} (hm : m ≤ n + 1) (r : ℝ) (A : ℂ) :
    ‖∑ k ∈ Finset.range m, centerErrorTermAP d a r A k‖ ≤ prefixErrorAP d a n r A :=
  Finset.le_sup' (fun m => ‖∑ k ∈ Finset.range m, centerErrorTermAP d a r A k‖)
    (Finset.mem_range.mpr (by omega))

private theorem pref_mono_AP {d a u x : ℕ} (hu : u ≤ x) (r : ℝ) (A : ℂ) :
    prefixErrorAP d a u r A ≤ prefixErrorAP d a x r A := by
  unfold prefixErrorAP
  apply Finset.sup'_le
  intro k hk
  exact Finset.le_sup' (fun m => ‖∑ j ∈ Finset.range m, centerErrorTermAP d a r A j‖)
    (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))

private theorem shifted_sum_error_AP (d a n : ℕ) (r β : ℝ) (A : ℂ) :
    ‖primeSumAP d a n (r + β) - A * kernel n β‖ ≤
      prefixErrorAP d a n r A * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
  let g := centerErrorTermAP d a r A
  let v := fun k : ℕ => phase ((k : ℝ) * β)
  let D := prefixErrorAP d a n r A
  have hD : 0 ≤ D := (norm_nonneg _).trans (prefix_le_AP (m := 0) (n := n) (by omega) r A)
  have expand : primeSumAP d a n (r + β) - A * kernel n β = ∑ k ∈ Finset.range (n + 1), v k * g k := by
    unfold primeSumAP kernel
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, phase_add]
    dsimp [v, g, centerErrorTermAP]
    ring
  have habel := Finset.sum_range_by_parts (M := ℂ) v g (n + 1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at habel
  have hfirst : ‖v n * ∑ k ∈ Finset.range (n + 1), g k‖ ≤ D := by
    rw [norm_mul, show ‖v n‖ = 1 from norm_phase _, one_mul]
    exact prefix_le_AP le_rfl r A
  have htail : ‖∑ i ∈ Finset.range n, (v (i + 1) - v i) * ∑ k ∈ Finset.range (i + 1), g k‖ ≤
      (n : ℝ) * (2 * Real.pi * |β| * D) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, ‖(v (i + 1) - v i) * ∑ k ∈ Finset.range (i + 1), g k‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range n, 2 * Real.pi * |β| * D := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul (phase_step i β)
          (prefix_le_AP (by have := Finset.mem_range.mp hi; omega) r A)
          (norm_nonneg _) (by positivity)
      _ = _ := by simp
  rw [expand, habel]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ D + (n : ℝ) * (2 * Real.pi * |β| * D) := add_le_add hfirst htail
    _ = _ := by dsimp [D]; ring

private theorem center_prefix_eq_AP {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (a u m : ℕ) :
    ∑ k ∈ Finset.range m, centerErrorTermAP d a ((u : ℝ) / q) (unitMeanAP d a q u) k =
      ∑ r ∈ (Finset.range (Nat.lcm q d)).filter (fun r => Nat.mod r d = a),
        (classError m (Nat.lcm q d) r : ℂ) * phase ((r : ℝ) * ((u : ℝ) / q)) := by
  let M := Nat.lcm q d
  have hM : 0 < M := Nat.lcm_pos hq hd
  let e := fun k : ℕ => phase ((k : ℝ) * ((u : ℝ) / q))
  have hpw (k : ℕ) : primeWeightAP d a k = if Nat.mod k d = a then primeWeight k else 0 := by
    unfold primeWeightAP primeWeight
    by_cases h1 : Nat.Prime k <;> by_cases h2 : Nat.mod k d = a <;> simp [h1, h2]
  have masses : (∑ k ∈ Finset.range m, (primeWeightAP d a k : ℂ) * e k) =
      ∑ r ∈ (Finset.range M).filter (fun r => Nat.mod r d = a), (classMass m M r : ℂ) * e r := by
    symm
    calc
      ∑ r ∈ (Finset.range M).filter (fun r => Nat.mod r d = a), (classMass m M r : ℂ) * e r
        = ∑ r ∈ (Finset.range M).filter (fun r => Nat.mod r d = a),
            ∑ k ∈ (Finset.range m).filter (fun k => Nat.mod k M = r),
              (primeWeight k : ℂ) * e k := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [classMass, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkr : Nat.mod k M = r := (Finset.mem_filter.mp hk).2
          have he : e k = e r := by
            dsimp [e]
            rw [phase_mod_dvd hq (Nat.dvd_lcm_left q d) k u, hkr]
          rw [he]
      _ = ∑ r ∈ Finset.range M,
            ∑ k ∈ (Finset.range m).filter (fun k => Nat.mod k M = r),
              (primeWeightAP d a k : ℂ) * e k := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hrd : Nat.mod r d = a
          · rw [ite_eq_left hrd]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkr : Nat.mod k M = r := (Finset.mem_filter.mp hk).2
            have hkd : Nat.mod k d = a := by
              rw [← nat_mod_mod_of_dvd k (Nat.dvd_lcm_right q d), hkr, hrd]
            rw [hpw k, ite_eq_left hkd]
          · rw [ite_eq_right hrd]
            symm
            apply Finset.sum_eq_zero
            intro k hk
            have hkr : Nat.mod k M = r := (Finset.mem_filter.mp hk).2
            have hkd : Nat.mod k d ≠ a := by
              rw [← nat_mod_mod_of_dvd k (Nat.dvd_lcm_right q d), hkr]
              exact hrd
            rw [hpw k, ite_eq_right hkd, Complex.ofReal_zero, zero_mul]
      _ = ∑ k ∈ Finset.range m, (primeWeightAP d a k : ℂ) * e k :=
          Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hM)) _
  have model : (m : ℂ) * unitMeanAP d a q u =
      ∑ r ∈ (Finset.range M).filter (fun r => Nat.mod r d = a),
        (↑(if r.Coprime M then (m : ℝ) / M.totient else 0) : ℂ) * e r := by
    calc
      (m : ℂ) * unitMeanAP d a q u
        = ((m : ℂ) / (M.totient : ℂ)) *
            ∑ r ∈ ((Finset.range M).filter (fun r => Nat.mod r d = a)).filter (fun r => r.Coprime M),
              e r := by
          unfold unitMeanAP
          dsimp only [M, e]
          have hf : (Finset.range M).filter (fun r => r.Coprime M ∧ Nat.mod r d = a) =
              ((Finset.range M).filter (fun r => Nat.mod r d = a)).filter (fun r => r.Coprime M) := by
            ext r; simp only [Finset.mem_filter]; tauto
          rw [hf]
          ring
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h : r.Coprime M
          · rw [ite_eq_left h, ite_eq_left h, Complex.ofReal_div,
              Complex.ofReal_natCast, Complex.ofReal_natCast]
          · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero, zero_mul]
  change (∑ k ∈ Finset.range m, ((primeWeightAP d a k : ℂ) * e k - unitMeanAP d a q u)) = _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, masses, model,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← sub_mul, classError, Complex.ofReal_sub]

private theorem center_prefix_bound_AP {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (a u m : ℕ) :
    ‖∑ k ∈ Finset.range m, centerErrorTermAP d a ((u : ℝ) / q) (unitMeanAP d a q u) k‖ ≤
      ∑ r ∈ Finset.range (Nat.lcm q d), |classError m (Nat.lcm q d) r| := by
  rw [center_prefix_eq_AP hd hq a u m]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ r ∈ (Finset.range (Nat.lcm q d)).filter (fun r => Nat.mod r d = a),
        ‖(classError m (Nat.lcm q d) r : ℂ) * phase ((r : ℝ) * ((u : ℝ) / q))‖
      = ∑ r ∈ (Finset.range (Nat.lcm q d)).filter (fun r => Nat.mod r d = a),
          |classError m (Nat.lcm q d) r| := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ r ∈ Finset.range (Nat.lcm q d), |classError m (Nat.lcm q d) r| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)

private theorem nat_log_two_le_two_log {u : ℕ} (hu : 1 ≤ u) :
    (Nat.log 2 u : ℝ) ≤ 2 * Real.log u := by
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast hu)
  have h₂ := Real.log_two_gt_d9
  have h := Real.natLog_le_logb u 2
  simp only [Nat.cast_ofNat, Real.logb] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr ?_)
  nlinarith only [mul_nonneg hL (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]

private theorem class_error_trivial_AP (u M b : ℕ) (hM : 0 < M) :
    |classError (u + 1) M b| ≤ (Real.log 4 + 1) * ((u : ℝ) + 1) := by
  have hw (k : ℕ) : 0 ≤ primeWeight k := by
    unfold primeWeight
    split_ifs with h
    · exact Real.log_nonneg (by exact_mod_cast h.one_le)
    · exact le_rfl
  have hmass : classMass (u + 1) M b ≤ Real.log 4 * u := by
    unfold classMass
    calc
      _ ≤ ∑ k ∈ Finset.range (u + 1), primeWeight k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hw k)
      _ = Chebyshev.theta u := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, Finset.sum_filter]
        rfl
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)
  have hφ : (1 : ℝ) ≤ M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hfrac : ((u + 1 : ℕ) : ℝ) / M.totient ≤ (u : ℝ) + 1 := by
    push_cast
    exact div_le_self (by positivity) hφ
  push_cast at hfrac
  have hm : 0 ≤ classMass (u + 1) M b := Finset.sum_nonneg (fun k _ => hw k)
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold classError
  split_ifs
  · apply abs_le.mpr
    constructor <;> push_cast <;>
      nlinarith [show 0 ≤ ((u : ℝ) + 1) / M.totient by positivity,
        mul_nonneg hlog (Nat.cast_nonneg (α := ℝ) u)]
  · rw [sub_zero, abs_of_nonneg hm]
    linarith [Nat.cast_nonneg (α := ℝ) u]

private theorem uniform_class_error_sum (B K : ℕ) (hB : 0 < B) :
    ∃ C_sw : ℝ, 0 < C_sw ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ M : ℕ, 0 < M → M ≤ Polylog.cutoff B n →
      ∀ m : ℕ, m ≤ n + 1 →
        ∑ b ∈ Finset.range M, |classError m M b| ≤ (M : ℝ) * Polylog.errorEnvelope B K C_sw n := by
  obtain ⟨C_sw, hC_sw, x₀, hx₀, hAP⟩ :=
    all_class_error ((K + 1 : ℕ) : ℝ) ((2 * B : ℕ) : ℝ) (by positivity) (by positivity)
  refine ⟨C_sw, hC_sw, ?_⟩
  have hlim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hroot := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hlim.eventually_ge_atTop 16,
    hroot.eventually_ge_atTop x₀] with n hn hL hrootN
  change (16 : ℝ) ≤ Real.log n at hL
  change x₀ ≤ Real.sqrt n at hrootN
  intro M hM hMcut m hm
  have hnL : 0 < Real.log n := by linarith
  have hM' : (M : ℝ) ≤ (4 * Real.log n) ^ B :=
    (show (M : ℝ) ≤ Polylog.cutoff B n by exact_mod_cast hMcut).trans (Polylog.cutoff_le_log B hn)
  have hconst : 0 < Real.log 4 + 1 := by positivity
  have henv : 0 ≤ Polylog.errorEnvelope B K C_sw n := by unfold Polylog.errorEnvelope; positivity
  calc
    ∑ b ∈ Finset.range M, |classError m M b|
      ≤ ∑ _b ∈ Finset.range M, Polylog.errorEnvelope B K C_sw n := by
        apply Finset.sum_le_sum
        intro b hb
        cases m with
        | zero => simpa [classError, classMass] using henv
        | succ u =>
          have hun : u ≤ n := by omega
          have hun' : (u : ℝ) ≤ n := by exact_mod_cast hun
          by_cases hs : (u : ℝ) < Real.sqrt n
          · refine (class_error_trivial_AP u M b hM).trans ?_
            have hsmall := mul_le_mul_of_nonneg_left (add_le_add hs.le (le_refl (1 : ℝ))) hconst.le
            unfold Polylog.errorEnvelope
            linarith [show 0 ≤ C_sw * 2 ^ (K + 1) * n / (Real.log n) ^ (K + 1) by positivity,
              show 0 ≤ (2 * 4 ^ B) * (Real.log n) ^ (B + 1) by positivity,
              show 0 ≤ 2 * Real.sqrt n * Real.log n by positivity]
          · have hsu := le_of_not_gt hs
            have hux : x₀ ≤ (u : ℝ) := hrootN.trans hsu
            have hu1 : (1 : ℝ) < u := hx₀.trans_le hux
            have huL := Real.log_pos hu1
            have hhalf := Real.log_le_log (by linarith : 0 < Real.sqrt n) hsu
            rw [Real.log_sqrt (Nat.cast_nonneg n)] at hhalf
            have hupper := Real.log_le_log (by linarith : 0 < (u : ℝ)) hun'
            have hu8 : 8 ≤ Real.log u := by linarith
            have hbase : 4 * Real.log n ≤ (Real.log u) ^ 2 := by
              nlinarith only [hhalf, hu8, mul_nonneg huL.le (sub_nonneg.mpr hu8)]
            have hmod : (M : ℝ) ≤ (Real.log u) ^ (2 * B : ℕ) := by
              rw [pow_mul]
              exact hM'.trans (pow_le_pow_left₀ (by positivity) hbase B)
            have hraw := hAP u M b hux hM (by simpa only [Real.rpow_natCast] using hmod)
              (Finset.mem_range.mp hb)
            have hrpow : (Real.log u) ^ (-((K + 1 : ℕ) : ℝ)) = 1 / (Real.log u) ^ (K + 1) := by
              rw [Real.rpow_neg huL.le, Real.rpow_natCast, one_div]
            rw [hrpow, ← div_eq_mul_one_div] at hraw
            have hpow := pow_le_pow_left₀ hnL.le (show Real.log n ≤ 2 * Real.log u by linarith) (K + 1)
            rw [mul_pow] at hpow
            have hmain : C_sw * (u : ℝ) / (Real.log u) ^ (K + 1) ≤
                C_sw * 2 ^ (K + 1) * n / (Real.log n) ^ (K + 1) := by
              apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
              calc
                _ ≤ (C_sw * n) * (2 ^ (K + 1) * (Real.log u) ^ (K + 1)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hun' hC_sw.le) hpow (by positivity) (by positivity)
                _ = _ := by ring
            have hNat := (nat_log_two_le_two_log (u := u) (by exact_mod_cast hu1.le)).trans
              (mul_le_mul_of_nonneg_left hupper (by norm_num : (0 : ℝ) ≤ 2))
            have hlogM : Real.log M ≤ (4 * Real.log n) ^ B :=
              (Real.log_le_self (Nat.cast_nonneg M)).trans hM'
            have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
            have herr := mul_le_mul hNat hlogM hlogM0 (by positivity)
            have hsqrt := mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hun') (by norm_num : (0 : ℝ) ≤ 2))
              hupper huL.le (by positivity)
            have herr' : (Nat.log 2 u : ℝ) * Real.log M ≤ (2 * 4 ^ B) * (Real.log n) ^ (B + 1) := by
              refine herr.trans_eq ?_
              rw [mul_pow, pow_succ]
              ring
            unfold Polylog.errorEnvelope
            linarith only [hraw, hmain, herr', hsqrt,
              mul_nonneg hconst.le (show 0 ≤ Real.sqrt n + 1 by positivity)]
    _ = _ := by simp

/-! ### Pointwise and integrated major-arc error for AP sums -/

private theorem primeWeightAP_nonneg (d a k : ℕ) : 0 ≤ primeWeightAP d a k := by
  unfold primeWeightAP
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  · exact le_rfl

private theorem primeWeightAP_le (d a k : ℕ) : primeWeightAP d a k ≤ primeWeight k := by
  unfold primeWeightAP primeWeight
  by_cases h1 : Nat.Prime k
  · have h1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1.one_le
    by_cases h2 : Nat.mod k d = a
    · simp [h1, h2]
    · simp [h1, h2, Real.log_nonneg h1']
  · simp [h1]

private theorem norm_primeSumAP_le (d a k : ℕ) (t : ℝ) :
    ‖primeSumAP d a k t‖ ≤ 2 * (k : ℝ) := by
  have hsum : ∑ j ∈ Finset.range (k + 1), primeWeight j = Chebyshev.theta k := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, Finset.sum_filter]; rfl
  calc
    ‖primeSumAP d a k t‖
      ≤ ∑ j ∈ Finset.range (k + 1), primeWeightAP d a j :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (primeWeightAP_nonneg d a j)])
    _ ≤ ∑ j ∈ Finset.range (k + 1), primeWeight j :=
        Finset.sum_le_sum fun j _ => primeWeightAP_le d a j
    _ ≤ 2 * (k : ℝ) := by
        rw [hsum]
        have h4 : Real.log (4 : ℝ) ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
          linarith [Real.log_two_lt_d9]
        exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
          (mul_le_mul_of_nonneg_right h4 (by positivity))

private theorem point_approx_AP {d a x Q q r u D : ℕ} {β E : ℝ}
    (hx : x ≤ 64 * D) (hu : 0 < u) (hux : u ≤ x)
    (hq : 0 < q) (hqQ : q ≤ Q) (hβ : |β| ≤ blockWidth D Q q) (hE0 : 0 ≤ E)
    (hE : prefixErrorAP d a x ((r : ℝ) / q) (unitMeanAP d a q r) ≤ (q : ℝ) * E) :
    ‖primeSumAP d a u ((r : ℝ) / q + β) - unitMeanAP d a q r * kernel u β‖ ≤ 500 * (Q : ℝ) * E := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hQ : (0 : ℝ) ≤ Q := by positivity
  have huD : (u : ℝ) ≤ 64 * D := by exact_mod_cast (show u ≤ 64 * D by omega)
  have hβ' : (u : ℝ) * |β| ≤ 64 * (Q : ℝ) / (q : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hβ huR.le
    refine hmul.trans ?_
    unfold blockWidth
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hqR hD) hqR]
    nlinarith [mul_le_mul_of_nonneg_left huD (mul_nonneg hQ hqR.le)]
  have hsh := shifted_sum_error_AP d a u ((r : ℝ) / q) β (unitMeanAP d a q r)
  have hpref : prefixErrorAP d a u ((r : ℝ) / q) (unitMeanAP d a q r) ≤ (q : ℝ) * E :=
    (pref_mono_AP hux _ _).trans hE
  have hfac : 1 + 2 * Real.pi * (u : ℝ) * |β| ≤ 1 + 128 * Real.pi * (Q : ℝ) / (q : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hβ' (show 0 ≤ 2 * Real.pi by positivity)
    linarith [show 2 * Real.pi * (64 * (Q : ℝ) / (q : ℝ)) = 128 * Real.pi * (Q : ℝ) / (q : ℝ) by ring]
  calc
    ‖primeSumAP d a u ((r : ℝ) / q + β) - unitMeanAP d a q r * kernel u β‖
      ≤ ((q : ℝ) * E) * (1 + 128 * Real.pi * (Q : ℝ) / (q : ℝ)) :=
        hsh.trans (mul_le_mul hpref hfac (by positivity) (by positivity))
    _ = E * ((q : ℝ) + 128 * Real.pi * (Q : ℝ)) := by field_simp
    _ ≤ 500 * (Q : ℝ) * E := by
        have hq' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
        have hpi := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_d2) hQ
        calc
          E * ((q : ℝ) + 128 * Real.pi * (Q : ℝ)) ≤ E * (500 * (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hE0
          _ = 500 * (Q : ℝ) * E := by ring

private theorem remove_phase_AP (d a b q u L D n m : ℕ) (hn : n = m + 2 * (L + 1)) (t : ℝ) :
    ‖integrandAP d a b L D n (GoldbachBlockGeometry.center q u + t) -
      (unitMeanAP d a q u * unitMeanAP d b q u * phase (-(n : ℝ) * GoldbachBlockGeometry.center q u)) *
        GoldbachEstermannKernel.twisted D m t‖ =
      ‖S_AP d a L D (GoldbachBlockGeometry.center q u + t) *
          S_AP d b L D (GoldbachBlockGeometry.center q u + t) -
        (unitMeanAP d a q u * BulkCircle.U L D t) * (unitMeanAP d b q u * BulkCircle.U L D t)‖ := by
  let r := GoldbachBlockGeometry.center q u
  have hR : (n : ℝ) = (m : ℝ) + 2 * ((L : ℝ) + 1) := by exact_mod_cast hn
  have he : phase (((L : ℝ) + 1) * t) ^ 2 * phase (-(n : ℝ) * (r + t)) =
      phase (-(n : ℝ) * r) * phase (-(m : ℝ) * t) := by
    rw [pow_two, ← phase_add, ← phase_add, ← phase_add]
    congr 1
    rw [hR]
    ring
  have hmodel : (unitMeanAP d a q u * BulkCircle.U L D t) *
      (unitMeanAP d b q u * BulkCircle.U L D t) * phase (-(n : ℝ) * (r + t)) =
      (unitMeanAP d a q u * unitMeanAP d b q u * phase (-(n : ℝ) * r)) *
        GoldbachEstermannKernel.twisted D m t := by
    rw [BulkCircle.shifted_kernel]
    change (_ * (_ * _)) * (_ * (_ * _)) * _ =
      (_ * _ * _) * ((kernel D t) ^ 2 * phase (-(m : ℝ) * t))
    calc
      unitMeanAP d a q u * (phase (((L : ℝ) + 1) * t) * kernel D t) *
          (unitMeanAP d b q u * (phase (((L : ℝ) + 1) * t) * kernel D t)) *
          phase (-(n : ℝ) * (r + t))
        = unitMeanAP d a q u * unitMeanAP d b q u * (kernel D t) ^ 2 *
            (phase (((L : ℝ) + 1) * t) ^ 2 * phase (-(n : ℝ) * (r + t))) := by ring
      _ = _ := by rw [he]; ring
  unfold integrandAP
  change ‖S_AP d a L D (r + t) * S_AP d b L D (r + t) * phase (-(n : ℝ) * (r + t)) - _‖ = _
  rw [← hmodel, ← sub_mul, norm_mul, norm_phase, mul_one]

private theorem point_product_AP {d a b x Q q u L D : ℕ} {β E : ℝ}
    (hd : 0 < d) (hx : x ≤ 64 * D) (hL : 0 < L) (hux : L + D + 1 ≤ x)
    (hq : 0 < q) (hqQ : q ≤ Q) (hβ : |β| ≤ blockWidth D Q q) (hE0 : 0 ≤ E)
    (hEa : prefixErrorAP d a x ((u : ℝ) / q) (unitMeanAP d a q u) ≤ (q : ℝ) * E)
    (hEb : prefixErrorAP d b x ((u : ℝ) / q) (unitMeanAP d b q u) ≤ (q : ℝ) * E) :
    ‖S_AP d a L D ((u : ℝ) / q + β) * S_AP d b L D ((u : ℝ) / q + β) -
      (unitMeanAP d a q u * BulkCircle.U L D β) * (unitMeanAP d b q u * BulkCircle.U L D β)‖ ≤
      8000 * (x : ℝ) * (Q : ℝ) * E := by
  let r := (u : ℝ) / q + β
  let Aa := unitMeanAP d a q u
  let Ab := unitMeanAP d b q u
  have small_a : ‖S_AP d a L D r - Aa * BulkCircle.U L D β‖ ≤ 1000 * (Q : ℝ) * E := by
    have he : S_AP d a L D r - Aa * BulkCircle.U L D β =
        (primeSumAP d a (L + D + 1) r - Aa * kernel (L + D + 1) β) -
          (primeSumAP d a L r - Aa * kernel L β) := by unfold S_AP BulkCircle.U; ring
    rw [he]
    apply (norm_sub_le ..).trans
    have h1 := point_approx_AP hx (by omega : 0 < L + D + 1) hux hq hqQ hβ hE0 hEa
    have h2 := point_approx_AP hx hL (by omega : L ≤ x) hq hqQ hβ hE0 hEa
    linarith
  have small_b : ‖S_AP d b L D r - Ab * BulkCircle.U L D β‖ ≤ 1000 * (Q : ℝ) * E := by
    have he : S_AP d b L D r - Ab * BulkCircle.U L D β =
        (primeSumAP d b (L + D + 1) r - Ab * kernel (L + D + 1) β) -
          (primeSumAP d b L r - Ab * kernel L β) := by unfold S_AP BulkCircle.U; ring
    rw [he]
    apply (norm_sub_le ..).trans
    have h1 := point_approx_AP hx (by omega : 0 < L + D + 1) hux hq hqQ hβ hE0 hEb
    have h2 := point_approx_AP hx hL (by omega : L ≤ x) hq hqQ hβ hE0 hEb
    linarith
  have hxU : ((L + D + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hux
  have hxL : (L : ℝ) ≤ x := by exact_mod_cast (show L ≤ x by omega)
  have hSb : ‖S_AP d b L D r‖ ≤ 4 * (x : ℝ) := (norm_sub_le ..).trans
    (by linarith only [norm_primeSumAP_le d b (L + D + 1) r, norm_primeSumAP_le d b L r, hxU, hxL])
  have hU : ‖BulkCircle.U L D β‖ ≤ 4 * (x : ℝ) := (norm_sub_le ..).trans
    (by linarith only [BulkCircle.norm_kernel_le (L + D + 1) β, BulkCircle.norm_kernel_le L β,
      hxU, hxL, show (1 : ℝ) ≤ x by exact_mod_cast (show 1 ≤ x by omega)])
  have hAaU : ‖Aa * BulkCircle.U L D β‖ ≤ 4 * (x : ℝ) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unitMeanAP_norm_le hd hq a u)).trans hU
  have hsplit : S_AP d a L D r * S_AP d b L D r -
      (Aa * BulkCircle.U L D β) * (Ab * BulkCircle.U L D β) =
      (S_AP d a L D r - Aa * BulkCircle.U L D β) * S_AP d b L D r +
        (Aa * BulkCircle.U L D β) * (S_AP d b L D r - Ab * BulkCircle.U L D β) := by ring
  change ‖S_AP d a L D r * S_AP d b L D r -
    (Aa * BulkCircle.U L D β) * (Ab * BulkCircle.U L D β)‖ ≤ _
  rw [hsplit]
  calc
    ‖(S_AP d a L D r - Aa * BulkCircle.U L D β) * S_AP d b L D r +
        (Aa * BulkCircle.U L D β) * (S_AP d b L D r - Ab * BulkCircle.U L D β)‖
      ≤ ‖(S_AP d a L D r - Aa * BulkCircle.U L D β) * S_AP d b L D r‖ +
          ‖(Aa * BulkCircle.U L D β) * (S_AP d b L D r - Ab * BulkCircle.U L D β)‖ :=
        norm_add_le _ _
    _ = ‖S_AP d a L D r - Aa * BulkCircle.U L D β‖ * ‖S_AP d b L D r‖ +
          ‖Aa * BulkCircle.U L D β‖ * ‖S_AP d b L D r - Ab * BulkCircle.U L D β‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ (1000 * (Q : ℝ) * E) * (4 * (x : ℝ)) + (4 * (x : ℝ)) * (1000 * (Q : ℝ) * E) := by
        exact add_le_add
          (mul_le_mul small_a hSb (norm_nonneg _) (by positivity))
          (mul_le_mul hAaU small_b (norm_nonneg _) (by positivity))
    _ = 8000 * (x : ℝ) * (Q : ℝ) * E := by ring

private theorem total_product_AP {d a b x Q L D : ℕ}
    (hd : 0 < d) (hx : x ≤ 64 * D) (hL : 0 < L) (hux : L + D + 1 ≤ x) (hQ : 1 ≤ Q)
    {E : ℝ} (hE0 : 0 ≤ E)
    (hEa : ∀ q u : ℕ, 0 < q → q ≤ Q →
      prefixErrorAP d a x ((u : ℝ) / q) (unitMeanAP d a q u) ≤ (q : ℝ) * E)
    (hEb : ∀ q u : ℕ, 0 < q → q ≤ Q →
      prefixErrorAP d b x ((u : ℝ) / q) (unitMeanAP d b q u) ≤ (q : ℝ) * E) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ u ∈ Finset.range (q + 1),
      ∫ β in -(blockWidth D Q q)..blockWidth D Q q,
        ‖S_AP d a L D ((u : ℝ) / q + β) * S_AP d b L D ((u : ℝ) / q + β) -
          (unitMeanAP d a q u * BulkCircle.U L D β) * (unitMeanAP d b q u * BulkCircle.U L D β)‖) ≤
      2048000 * (Q : ℝ) ^ 4 * E := by
  let B := 1024000 * (Q : ℝ) ^ 2 * E
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hxr : (x : ℝ) ≤ 64 * D := by exact_mod_cast hx
  have hf (q u : ℕ) : Continuous (fun β =>
      ‖S_AP d a L D ((u : ℝ) / q + β) * S_AP d b L D ((u : ℝ) / q + β) -
        (unitMeanAP d a q u * BulkCircle.U L D β) * (unitMeanAP d b q u * BulkCircle.U L D β)‖) := by
    unfold S_AP BulkCircle.U primeSumAP kernel phase; fun_prop
  have each (q u : ℕ) (hq : 0 < q) (hqq : q ≤ Q) :
      (∫ β in -(blockWidth D Q q)..blockWidth D Q q,
        ‖S_AP d a L D ((u : ℝ) / q + β) * S_AP d b L D ((u : ℝ) / q + β) -
          (unitMeanAP d a q u * BulkCircle.U L D β) * (unitMeanAP d b q u * BulkCircle.U L D β)‖) ≤ B := by
    let W := blockWidth D Q q
    let K := 8000 * (x : ℝ) * Q * E
    have hw : 0 ≤ W := by unfold W blockWidth; positivity
    have hsmall : W ≤ (Q : ℝ) / D := by
      apply div_le_div_of_nonneg_left (by positivity) hD
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (1 : ℝ) ≤ q) hD.le
    calc
      _ ≤ ∫ _ in -W..W, K := intervalIntegral.integral_mono_on (by linarith only [hw])
        ((hf q u).intervalIntegrable ..) intervalIntegrable_const
        (fun β hβ => point_product_AP hd hx hL hux hq hqq (abs_le.mpr hβ) hE0
          (hEa q u hq hqq) (hEb q u hq hqq))
      _ = 2 * W * K := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 2 * ((Q : ℝ) / D) * K := mul_le_mul_of_nonneg_right (by linarith only [hsmall])
        (by dsimp [K]; positivity)
      _ ≤ B := by
        dsimp [K, B]
        field_simp
        linarith only [mul_le_mul_of_nonneg_right hxr hE0]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ((Q : ℝ) + 1) * B := by
      apply Finset.sum_le_sum; intro q hq
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hq
      calc
        _ ≤ ∑ _u ∈ Finset.range (q + 1), B := Finset.sum_le_sum (fun u _ => each q u hl hr)
        _ = ((q : ℝ) + 1) * B := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show q + 1 ≤ Q + 1 by omega)) hb
    _ = (Q : ℝ) * (((Q : ℝ) + 1) * B) := by simp
    _ ≤ (Q : ℝ) * ((2 * (Q : ℝ)) * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hb) (by positivity)
    _ = _ := by dsimp [B]; ring

theorem major_error_AP {d a b x Q L D n m : ℕ}
    (hd : 0 < d) (ha : a < d) (hb : b < d) (hac : a.Coprime d) (hbc : b.Coprime d)
    (hn_mod : Nat.mod n d = Nat.mod (a + b) d)
    (hx : x ≤ 64 * D) (hL : 0 < L) (hux : L + D + 1 ≤ x)
    (hn : n = m + 2 * (L + 1)) (hsep : 2 * Q ^ 2 < D) (hQ : 1 ≤ Q) {E : ℝ} (hE0 : 0 ≤ E)
    (hEa : ∀ q u : ℕ, 0 < q → q ≤ Q →
      prefixErrorAP d a x ((u : ℝ) / q) (unitMeanAP d a q u) ≤ (q : ℝ) * E)
    (hEb : ∀ q u : ℕ, 0 < q → q ≤ Q →
      prefixErrorAP d b x ((u : ℝ) / q) (unitMeanAP d b q u) ≤ (q : ℝ) * E) :
    anchoredModelAP d a b D Q n m -
        (GoldbachBlockGeometry.majorContribution Q D (integrandAP d a b L D n)).re ≤
      2048000 * (Q : ℝ) ^ 4 * E := by
  let C (q u : ℕ) :=
    unitMeanAP d a q u * unitMeanAP d b q u * phase (-(n : ℝ) * GoldbachBlockGeometry.center q u)
  let K := GoldbachEstermannKernel.twisted D m
  have hC : C 1 0 = C 1 1 := by
    have hz : phase 0 = 1 := by simp [phase]
    have hint : phase (-(n : ℝ)) = 1 := by
      simpa using phase_int (-(n : ℤ))
    simp [C, unitMeanAP_one_eq, GoldbachBlockGeometry.center, hz, hint]
  have hF : Continuous (integrandAP d a b L D n) := by
    unfold integrandAP S_AP primeSumAP phase; fun_prop
  have hK : Continuous K := by
    unfold K GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel
      GoldbachEstermannKernel.phase
    fun_prop
  have h := GoldbachBlockGeometry.major_error (integrandAP d a b L D n) K hF hK C hC hsep
  have hcoef (q : ℕ) : (∑ u ∈ (Finset.range q).filter (fun u => u.Coprime q), C q u) =
      coeffAP d a b q n := rfl
  simp_rw [hcoef] at h
  let model := ∑ q ∈ Finset.Icc 1 Q, coeffAP d a b q n *
    ∫ β in -(blockWidth D Q q)..blockWidth D Q q, GoldbachEstermannKernel.twisted D m β
  have ht (q u : ℕ) (t : ℝ) :
      ‖integrandAP d a b L D n (GoldbachBlockGeometry.center q u + t) - C q u * K t‖ =
        ‖S_AP d a L D ((u : ℝ) / q + t) * S_AP d b L D ((u : ℝ) / q + t) -
          (unitMeanAP d a q u * BulkCircle.U L D t) * (unitMeanAP d b q u * BulkCircle.U L D t)‖ :=
    remove_phase_AP d a b q u L D n m hn t
  simp_rw [ht] at h
  have hr := Complex.re_le_norm (model - GoldbachBlockGeometry.majorContribution Q D (integrandAP d a b L D n))
  rw [Complex.sub_re, norm_sub_rev] at hr
  rw [← anchoredModelAP_real hd ha hb hac hbc hn_mod]
  change model.re - _ ≤ _
  exact hr.trans (h.trans (total_product_AP hd hx hL hux hQ hE0 hEa hEb))

end Part2

theorem eventually_major_floor_AP (k m1 : ℕ) (hm1 : 1 ≤ m1) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ d a b : ℕ, 1 ≤ d → d ≤ logScale X ^ k →
      a < d → b < d → a.Coprime d → b.Coprime d →
      ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
        ∀ n ∈ Finset.Icc y (y + Nat.sqrt X), Even n → Nat.mod n d = Nat.mod (a + b) d →
          (X : ℝ) / (4096 * (logScale X : ℝ) ^ (2 * k)) ≤ (majorCoeffAP m1 d a b X y n).re := by
  let B : ℕ := 18 * m1 + k
  let K : ℕ := 72 * m1 + 3 * k
  have hB : 0 < B := by dsimp [B]; omega
  obtain ⟨C_sw, hC_sw, hsw⟩ := Part2.uniform_class_error_sum B K hB
  have ht3 : Tendsto (fun X : ℕ => 3 * X) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun X => by change X ≤ 3 * X; omega) tendsto_id
  let C_err : ℝ := 2048000 * (4 : ℝ) ^ K
  have hlim := ((Polylog.envelope_saving B K C_sw).comp ht3).const_mul C_err
  simp only [mul_zero] at hlim
  filter_upwards [eventually_sqrt_small,
    Filter.eventually_ge_atTop (1024 : ℕ),
    ht3.eventually hsw,
    hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / (64 * 288)),
    eventually_mul_logScale_power_le_rpow 256 (by norm_num) (36 * m1) 1 (by norm_num),
    eventually_mul_logScale_power_le_rpow 32768 (by norm_num) (3 * k + 9 * m1) (1 / 2) (by norm_num)]
    with X hsmall hX1024 hswX herr hsep_ev hloss_ev
  intro d a b hd1 hd_le ha hb hac hbc y hy hy2 n hn heven hn_mod
  obtain ⟨hL, hux, hxD, _, hfreq⟩ := fixed_window_geometry hsmall.1 hsmall.2 hy hy2
  obtain ⟨m, hnm, hmD, hDm⟩ := hfreq n hn
  let Q := majCutM m1 X
  let D := centralWidth X
  let L := centralStart X y
  change 0 < L at hL
  change L + D + 1 ≤ 3 * X at hux
  change 3 * X ≤ 64 * D at hxD
  change n = m + 2 * (L + 1) at hnm
  change m ≤ D at hmD
  change D - m ≤ Nat.sqrt X + 2 at hDm
  have hD : 0 < D := by dsimp [D, centralWidth, BulkCircle.length]; omega
  have hlogPos : 0 < logScale X := logScale_pos X
  have hlogR : (0 : ℝ) < (logScale X : ℝ) := by exact_mod_cast hlogPos
  have hQ : 1 ≤ Q := pow_pos hlogPos _
  have hsep : 2 * Q ^ 2 < D := by
    have hsepN : 256 * logScale X ^ (36 * m1) ≤ X := by
      have hr : (256 : ℝ) * (logScale X : ℝ) ^ (36 * m1) ≤ (X : ℝ) := by
        simpa only [Real.rpow_one] using hsep_ev
      exact_mod_cast hr
    have hQ2 : Q ^ 2 = logScale X ^ (36 * m1) := by
      dsimp [Q, majCutM]
      rw [← pow_mul]
      congr 1
      omega
    rw [hQ2]
    have : 3 * X ≤ 64 * D := hxD
    omega
  have hdis : 2 * Q ≤ D := by
    have hQle : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) Q
    omega
  let env := Polylog.errorEnvelope B K C_sw (3 * X)
  have henv0 : 0 ≤ env := by unfold env Polylog.errorEnvelope; positivity
  have hE0 : 0 ≤ (d : ℝ) * env := by positivity
  have hpref (c : ℕ) (q u : ℕ) (hq : 0 < q) (hqQ : q ≤ Q) :
      Part2.prefixErrorAP d c (3 * X) ((u : ℝ) / q) (Part2.unitMeanAP d c q u) ≤
        (q : ℝ) * ((d : ℝ) * env) := by
    let M := Nat.lcm q d
    have hMpos : 0 < M := Nat.lcm_pos hq hd1
    have hMle_qd : M ≤ q * d := by
      have h1 : Nat.gcd q d * M = q * d := Nat.gcd_mul_lcm q d
      have hg1 : 1 ≤ Nat.gcd q d := Nat.gcd_pos_of_pos_left d hq
      nlinarith
    have hMcut : M ≤ Polylog.cutoff B (3 * X) := by
      calc
        M ≤ q * d := hMle_qd
        _ ≤ logScale X ^ (18 * m1) * logScale X ^ k := Nat.mul_le_mul hqQ hd_le
        _ = logScale X ^ B := by rw [← pow_add]
        _ = Polylog.cutoff B (3 * X) := rfl
    unfold Part2.prefixErrorAP
    apply Finset.sup'_le
    intro j hj
    have hjle : j ≤ 3 * X + 1 := by have := Finset.mem_range.mp hj; omega
    calc
      ‖∑ i ∈ Finset.range j,
          Part2.centerErrorTermAP d c ((u : ℝ) / q) (Part2.unitMeanAP d c q u) i‖
        ≤ ∑ r ∈ Finset.range M, |classError j M r| := Part2.center_prefix_bound_AP hd1 hq c u j
      _ ≤ (M : ℝ) * env := hswX M hMpos hMcut j hjle
      _ ≤ ((q * d : ℕ) : ℝ) * env :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hMle_qd) henv0
      _ = (q : ℝ) * ((d : ℝ) * env) := by push_cast; ring
  have hact := Part2.major_error_AP hd1 ha hb hac hbc hn_mod hxD hL hux hnm hsep hQ hE0
    (hpref a) (hpref b)
  have hmodel := Part2.anchoredModelAP_floor hd1 ha hb hac hbc hD hQ hdis hmD heven hn_mod
  have hlog2k_pos : (0 : ℝ) < (logScale X : ℝ) ^ (2 * k) := by positivity
  have hd_leR : (d : ℝ) ≤ (logScale X : ℝ) ^ k := by exact_mod_cast hd_le
  have hd2_le : (d : ℝ) ^ 2 ≤ (logScale X : ℝ) ^ (2 * k) := by
    calc
      (d : ℝ) ^ 2 ≤ ((logScale X : ℝ) ^ k) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg d) hd_leR 2
      _ = (logScale X : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hmain_low : (D : ℝ) / (72 * (logScale X : ℝ) ^ (2 * k)) ≤ (D : ℝ) / (72 * (d : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg D) (by positivity)
    linarith [hd2_le]
  have herr_bound : 2048000 * (Q : ℝ) ^ 4 * ((d : ℝ) * env) ≤
      (D : ℝ) / (288 * (logScale X : ℝ) ^ (2 * k)) := by
    have hlog_le : (logScale X : ℝ) ≤ 4 * Real.log ((3 * X : ℕ) : ℝ) := by
      simpa only [Polylog.cutoff, logScale, pow_one] using
        Polylog.cutoff_le_log 1 (by omega : 2 ≤ 3 * X)
    have hpowK : (logScale X : ℝ) ^ K ≤ (4 : ℝ) ^ K * (Real.log ((3 * X : ℕ) : ℝ)) ^ K := by
      simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_le K
    have hQ4d : (Q : ℝ) ^ 4 * (d : ℝ) * (logScale X : ℝ) ^ (2 * k) ≤ (logScale X : ℝ) ^ K := by
      have hQ4 : (Q : ℝ) ^ 4 = (logScale X : ℝ) ^ (72 * m1) := by
        dsimp [Q, majCutM]
        rw [Nat.cast_pow, ← pow_mul]
        congr 1
        omega
      rw [hQ4]
      calc
        (logScale X : ℝ) ^ (72 * m1) * (d : ℝ) * (logScale X : ℝ) ^ (2 * k)
          ≤ (logScale X : ℝ) ^ (72 * m1) * (logScale X : ℝ) ^ k * (logScale X : ℝ) ^ (2 * k) := by
            gcongr
        _ = (logScale X : ℝ) ^ K := by
            rw [← pow_add, ← pow_add]
            congr 1
            dsimp [K]
            omega
    have h3X_pos : (0 : ℝ) < ((3 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * X)
    change C_err * ((Real.log ((3 * X : ℕ) : ℝ)) ^ K * env / ((3 * X : ℕ) : ℝ)) <
      1 / (64 * 288) at herr
    rw [← mul_div_assoc, div_lt_iff₀ h3X_pos] at herr
    have hxDr : ((3 * X : ℕ) : ℝ) ≤ 64 * (D : ℝ) := by exact_mod_cast hxD
    have hmul : 2048000 * (Q : ℝ) ^ 4 * ((d : ℝ) * env) * (logScale X : ℝ) ^ (2 * k) ≤
        (D : ℝ) / 288 := by
      calc
        2048000 * (Q : ℝ) ^ 4 * ((d : ℝ) * env) * (logScale X : ℝ) ^ (2 * k)
          = 2048000 * ((Q : ℝ) ^ 4 * (d : ℝ) * (logScale X : ℝ) ^ (2 * k)) * env := by ring
        _ ≤ 2048000 * ((4 : ℝ) ^ K * (Real.log ((3 * X : ℕ) : ℝ)) ^ K) * env :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hQ4d.trans hpowK) (by norm_num)) henv0
        _ = C_err * ((Real.log ((3 * X : ℕ) : ℝ)) ^ K * env) := by dsimp [C_err]; ring
        _ ≤ (1 / (64 * 288)) * ((3 * X : ℕ) : ℝ) := herr.le
        _ ≤ (1 / (64 * 288)) * (64 * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hxDr (by norm_num)
        _ = (D : ℝ) / 288 := by ring
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 288 * (logScale X : ℝ) ^ (2 * k))]
    linarith only [hmul]
  have hloss_bound : 4 * (d : ℝ) * Real.sqrt Q * ((D : ℝ) - m) ≤
      (D : ℝ) / (288 * (logScale X : ℝ) ^ (2 * k)) := by
    have hsqrtQ : Real.sqrt (Q : ℝ) = (logScale X : ℝ) ^ (9 * m1) := by
      have hQeq : (Q : ℝ) = ((logScale X : ℝ) ^ (9 * m1)) ^ 2 := by
        dsimp [Q, majCutM]
        rw [Nat.cast_pow, ← pow_mul]
        congr 1
        omega
      rw [hQeq, Real.sqrt_sq (by positivity)]
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hDm_nonneg : (0 : ℝ) ≤ (D : ℝ) - (m : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast hmD)
    have hDmR : (D : ℝ) - (m : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hDm1 : (D : ℝ) - (m : ℝ) ≤ (Nat.sqrt X : ℝ) + 2 := by
        have hnat : D ≤ m + (Nat.sqrt X + 2) := by omega
        have hr : (D : ℝ) ≤ (m : ℝ) + ((Nat.sqrt X : ℝ) + 2) := by exact_mod_cast hnat
        linarith
      have hsq1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le]
        exact_mod_cast Nat.sqrt_le' X
      have h2le : (2 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hX_pos.le]
        have : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 4 ≤ X by omega)
        linarith
      rw [← Real.sqrt_eq_rpow]
      linarith
    have hcf : (X : ℝ) / 4096 ≤ (D : ℝ) / 288 := centralWidth_floor hX1024
    have hmul : 4 * (d : ℝ) * Real.sqrt Q * ((D : ℝ) - m) * (logScale X : ℝ) ^ (2 * k) ≤
        (D : ℝ) / 288 := by
      have hprod : 4 * (d : ℝ) * Real.sqrt Q * ((D : ℝ) - m) * (logScale X : ℝ) ^ (2 * k) ≤
          (X : ℝ) / 4096 := by
        rw [hsqrtQ]
        have h1 : 4 * (d : ℝ) * (logScale X : ℝ) ^ (9 * m1) * ((D : ℝ) - m) *
            (logScale X : ℝ) ^ (2 * k) ≤
            4 * (logScale X : ℝ) ^ k * (logScale X : ℝ) ^ (9 * m1) * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) *
              (logScale X : ℝ) ^ (2 * k) := by
          gcongr
        have h2 : 4 * (logScale X : ℝ) ^ k * (logScale X : ℝ) ^ (9 * m1) *
            (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (logScale X : ℝ) ^ (2 * k) =
            (32768 * (logScale X : ℝ) ^ (3 * k + 9 * m1)) * (X : ℝ) ^ (1 / 2 : ℝ) / 4096 := by
          have hexp : (logScale X : ℝ) ^ k * (logScale X : ℝ) ^ (9 * m1) * (logScale X : ℝ) ^ (2 * k) =
              (logScale X : ℝ) ^ (3 * k + 9 * m1) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          calc
            4 * (logScale X : ℝ) ^ k * (logScale X : ℝ) ^ (9 * m1) *
                (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (logScale X : ℝ) ^ (2 * k)
              = 8 * ((logScale X : ℝ) ^ k * (logScale X : ℝ) ^ (9 * m1) *
                  (logScale X : ℝ) ^ (2 * k)) * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
            _ = 8 * (logScale X : ℝ) ^ (3 * k + 9 * m1) * (X : ℝ) ^ (1 / 2 : ℝ) := by rw [hexp]
            _ = _ := by ring
        have h3 : (32768 * (logScale X : ℝ) ^ (3 * k + 9 * m1)) * (X : ℝ) ^ (1 / 2 : ℝ) / 4096 ≤
            (X : ℝ) / 4096 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          calc
            (32768 * (logScale X : ℝ) ^ (3 * k + 9 * m1)) * (X : ℝ) ^ (1 / 2 : ℝ)
              ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hloss_ev (by positivity)
            _ = (X : ℝ) := by
                rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hX_pos.le]
        exact h1.trans (h2.le.trans h3)
      exact hprod.trans hcf
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 288 * (logScale X : ℝ) ^ (2 * k))]
    linarith only [hmul]
  have hcf_div : (X : ℝ) / (4096 * (logScale X : ℝ) ^ (2 * k)) ≤
      (D : ℝ) / (288 * (logScale X : ℝ) ^ (2 * k)) := by
    have hcf := centralWidth_floor hX1024
    calc
      (X : ℝ) / (4096 * (logScale X : ℝ) ^ (2 * k))
        = ((X : ℝ) / 4096) / (logScale X : ℝ) ^ (2 * k) := by ring
      _ ≤ ((D : ℝ) / 288) / (logScale X : ℝ) ^ (2 * k) :=
        div_le_div_of_nonneg_right hcf hlog2k_pos.le
      _ = (D : ℝ) / (288 * (logScale X : ℝ) ^ (2 * k)) := by ring
  have hD_pos : (0 : ℝ) ≤ (D : ℝ) / (288 * (logScale X : ℝ) ^ (2 * k)) := by positivity
  have h72 : (D : ℝ) / (72 * (logScale X : ℝ) ^ (2 * k)) =
      4 * ((D : ℝ) / (288 * (logScale X : ℝ) ^ (2 * k))) := by ring
  change _ ≤ (GoldbachBlockGeometry.majorContribution Q D (integrandAP d a b L D n)).re
  linarith only [hact, hmodel, hmain_low, herr_bound, hloss_bound, hcf_div, hD_pos, h72]


namespace Part3

private lemma pow_div_pow_le_AP (A g : ℝ) (a b c : ℕ)
    (hg : 1 ≤ g) (hA : 0 ≤ A) (hexp : a + c ≤ b) :
    A * g ^ a / g ^ b ≤ A / g ^ c := by
  have hg0 : 0 < g := by linarith
  have hgb : 0 < g ^ b := pow_pos hg0 b
  have hgc : 0 < g ^ c := pow_pos hg0 c
  rw [div_le_div_iff₀ hgb hgc]
  calc A * g ^ a * g ^ c = A * (g ^ a * g ^ c) := by ring
    _ = A * g ^ (a + c) := by rw [← pow_add]
    _ ≤ A * g ^ b := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg hexp) hA

private lemma coverAP (d a b u v s : ℕ) (hs : 0 < s) :
    (excSetAP d a b (Finset.Icc u v)).card ≤
      ∑ i ∈ Finset.range ((v - u) / s + 1),
        (excSetAP d a b (Finset.Icc (u + i * s) (u + i * s + (s - 1)))).card := by
  have hsub : excSetAP d a b (Finset.Icc u v) ⊆
      (Finset.range ((v - u) / s + 1)).biUnion
        (fun i => excSetAP d a b (Finset.Icc (u + i * s) (u + i * s + (s - 1)))) := by
    intro n hn
    obtain ⟨hnIcc, hP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hu, hv⟩ := Finset.mem_Icc.mp hnIcc
    refine Finset.mem_biUnion.mpr ⟨(n - u) / s, Finset.mem_range.mpr ?_, ?_⟩
    · have hdiv : (n - u) / s ≤ (v - u) / s := Nat.div_le_div_right (by omega)
      omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hP⟩
      · have h1 := Nat.div_mul_le_self (n - u) s
        omega
      · have h1 : (n - u) / s * s + Nat.mod (n - u) s = n - u := by
          rw [mul_comm]
          exact Nat.div_add_mod (n - u) s
        have h2 : Nat.mod (n - u) s < s := Nat.mod_lt (n - u) hs
        omega
  calc (excSetAP d a b (Finset.Icc u v)).card
      ≤ ((Finset.range ((v - u) / s + 1)).biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range ((v - u) / s + 1),
          (excSetAP d a b (Finset.Icc (u + i * s) (u + i * s + (s - 1)))).card :=
        Finset.card_biUnion_le

private lemma one_add_log_le_two_logScale {X : ℕ} (hX : 1 ≤ X) (hg : 4 ≤ logScale X) :
    (1 : ℝ) + Real.log (X : ℝ) ≤ 2 * (logScale X : ℝ) := by
  set L := logScale X
  have hlt : 3 * X + 2 < 2 ^ (L + 1) := by
    dsimp [L, logScale]
    exact Nat.lt_pow_succ_log_self (by decide) (3 * X + 2)
  have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXle : (X : ℝ) ≤ ((2 : ℝ) ^ (L + 1)) := by
    have hnat : X ≤ 2 ^ (L + 1) := by omega
    exact_mod_cast hnat
  have hlog1 : Real.log (X : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
    calc Real.log (X : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hXp hXle
      _ = ((L : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg
  nlinarith

private lemma one_add_log_le_four_logScale {X M : ℕ} (hX : 1 ≤ X) (hM : 1 ≤ M)
    (hXM : X ≤ 16 * M ^ 2) (hg : 4 ≤ logScale M) :
    (1 : ℝ) + Real.log (X : ℝ) ≤ 4 * (logScale M : ℝ) := by
  set L := logScale M
  have hlt : 3 * M + 2 < 2 ^ (L + 1) := by
    dsimp [L, logScale]
    exact Nat.lt_pow_succ_log_self (by decide) (3 * M + 2)
  have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMle : (M : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    have hnat : M ≤ 2 ^ (L + 1) := by omega
    exact_mod_cast hnat
  have hlogM : Real.log (M : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
    calc Real.log (M : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hMp hMle
      _ = ((L : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hXMr : (X : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) * (M : ℝ) ^ (2 : ℕ) := by
    have h1 : (X : ℝ) ≤ 16 * (M : ℝ) ^ (2 : ℕ) := by exact_mod_cast hXM
    norm_num at h1 ⊢
    exact h1
  have hlogX : Real.log (X : ℝ) ≤ 4 * Real.log 2 + 2 * Real.log (M : ℝ) := by
    calc Real.log (X : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (4 : ℕ) * (M : ℝ) ^ (2 : ℕ)) := Real.log_le_log hXp hXMr
      _ = Real.log ((2 : ℝ) ^ (4 : ℕ)) + Real.log ((M : ℝ) ^ (2 : ℕ)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = 4 * Real.log 2 + 2 * Real.log (M : ℝ) := by
          rw [Real.log_pow, Real.log_pow]
          push_cast
          ring
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hg
  nlinarith

private lemma eventually_one_add_log_pow_le_rpow_half (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ((1 : ℝ) + Real.log (X : ℝ)) ^ A ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
      logScale_tendsto.eventually_ge_atTop 4,
      eventually_mul_logScale_power_le_rpow ((2 : ℝ) ^ A) (by positivity) A (1 / 2) (by norm_num)]
    with X hX hg hpow
  have hlog0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hbase : (1 : ℝ) + Real.log (X : ℝ) ≤ 2 * (logScale X : ℝ) :=
    one_add_log_le_two_logScale hX hg
  calc ((1 : ℝ) + Real.log (X : ℝ)) ^ A
      ≤ (2 * (logScale X : ℝ)) ^ A := pow_le_pow_left₀ (by linarith) hbase A
    _ = (2 : ℝ) ^ A * (logScale X : ℝ) ^ A := mul_pow _ _ _
    _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpow

private lemma excSetAP_Icc_dyadic_sum (d a b Y0 : ℕ) (K : ℝ) (hK : 0 ≤ K) (hY0 : 2 ≤ Y0)
    (hdyad : ∀ M : ℕ, Y0 / 2 ≤ M →
      ((excSetAP d a b (Finset.Icc M (2 * M))).card : ℝ) ≤ K * (M : ℝ)) :
    ∀ U : ℕ, ((excSetAP d a b (Finset.Icc (Y0 + 1) U)).card : ℝ) ≤ 2 * K * (U : ℝ) := by
  intro U
  induction U using Nat.strong_induction_on with
  | ind U ih =>
    by_cases hU : U ≤ Y0
    · have hemp : Finset.Icc (Y0 + 1) U = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp]
      simp only [excSetAP, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      positivity
    · set M := (U + 1) / 2
      have hM1 : 1 ≤ M := by omega
      have hMlt : M - 1 < U := by omega
      have hMY : Y0 / 2 ≤ M := by omega
      have hU2M : U ≤ 2 * M := by omega
      have hsub : excSetAP d a b (Finset.Icc (Y0 + 1) U) ⊆
          excSetAP d a b (Finset.Icc (Y0 + 1) (M - 1)) ∪
            excSetAP d a b (Finset.Icc M (2 * M)) := by
        intro n hn
        obtain ⟨hnIcc, hP⟩ := Finset.mem_filter.mp hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hnIcc
        rw [Finset.mem_union]
        by_cases hnm : n ≤ M - 1
        · left
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hnm⟩, hP⟩
        · right
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hP⟩
      have hcardN : (excSetAP d a b (Finset.Icc (Y0 + 1) U)).card ≤
          (excSetAP d a b (Finset.Icc (Y0 + 1) (M - 1))).card +
            (excSetAP d a b (Finset.Icc M (2 * M))).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcardR : ((excSetAP d a b (Finset.Icc (Y0 + 1) U)).card : ℝ) ≤
          ((excSetAP d a b (Finset.Icc (Y0 + 1) (M - 1))).card : ℝ) +
            ((excSetAP d a b (Finset.Icc M (2 * M))).card : ℝ) := by
        exact_mod_cast hcardN
      have h1 := ih (M - 1) hMlt
      have h2 := hdyad M hMY
      have hlinN : 2 * (M - 1) + M ≤ 2 * U := by omega
      have hlinR : 2 * ((M - 1 : ℕ) : ℝ) + (M : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast hlinN
      calc ((excSetAP d a b (Finset.Icc (Y0 + 1) U)).card : ℝ)
          ≤ 2 * K * ((M - 1 : ℕ) : ℝ) + K * (M : ℝ) := by linarith
        _ = K * (2 * ((M - 1 : ℕ) : ℝ) + (M : ℝ)) := by ring
        _ ≤ K * (2 * (U : ℝ)) := mul_le_mul_of_nonneg_left hlinR hK
        _ = 2 * K * (U : ℝ) := by ring

end Part3

theorem window_boundAP
    (hminor : ∀ (k m0 : ℕ), 1 ≤ m0 →
      ∀ᶠ X : ℕ in Filter.atTop, ∀ d a b : ℕ, 1 ≤ d → d ≤ logScale X ^ k → a < d → b < d →
        ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
          (∑ n ∈ Finset.Icc y (y + Nat.sqrt X), ‖minorCoeffAP (m0 + k) d a b X y n‖ ^ 2) ≤
            (48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) *
              (logScale X : ℝ) ^ 2 / (logScale X : ℝ) ^ (3 * m0))
    (hzero : ∀ (m : ℕ),
      ∀ᶠ X : ℕ in Filter.atTop, ∀ d a b : ℕ, 1 ≤ d → a < d → b < d →
        ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
          ∀ n ∈ sqWindowAP d a b X y,
            majorCoeffAP m d a b X y n + minorCoeffAP m d a b X y n = 0)
    (hmajor : ∀ (k m1 : ℕ), 1 ≤ m1 →
      ∀ᶠ X : ℕ in Filter.atTop, ∀ d a b : ℕ, 1 ≤ d → d ≤ logScale X ^ k →
        a < d → b < d → a.Coprime d → b.Coprime d →
        ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
          ∀ n ∈ Finset.Icc y (y + Nat.sqrt X), Even n → Nat.mod n d = Nat.mod (a + b) d →
            (X : ℝ) / (4096 * (logScale X : ℝ) ^ (2 * k)) ≤ (majorCoeffAP m1 d a b X y n).re)
    (k m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      ∀ d a b : ℕ, 1 ≤ d → d ≤ logScale X ^ k → a < d → b < d → a.Coprime d → b.Coprime d →
      ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
        ((sqWindowAP d a b X y).card : ℝ) ≤ C * (Nat.sqrt X : ℝ) / (logScale X : ℝ) ^ m := by
  let m0 : ℕ := m + 2 * k + 1
  have hm0 : 1 ≤ m0 := by dsimp [m0]; omega
  let m1 : ℕ := m0 + k
  have hm1 : 1 ≤ m1 := by dsimp [m1]; omega
  refine ⟨48 * (1 + 4 * Real.pi) * 4096 ^ 2, by positivity, ?_⟩
  filter_upwards [hminor k m0 hm0, hzero m1, hmajor k m1 hm1,
      Filter.eventually_ge_atTop (1 : ℕ)] with X hmin hz hmaj hX1
  intro d a b hd1 hdk ha hb hac hbc y hy1 hy2
  let g : ℝ := (logScale X : ℝ)
  have hgN : 1 ≤ logScale X := logScale_pos X
  have hg1 : (1 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hgN
  have hg0 : 0 < g := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  let δ : ℝ := (X : ℝ) / (4096 * g ^ (2 * k))
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hpt : ∀ n ∈ sqWindowAP d a b X y, δ ^ 2 ≤ ‖minorCoeffAP m1 d a b X y n‖ ^ 2 := by
    intro n hn
    obtain ⟨hnIcc, heven, hmod, _⟩ := Finset.mem_filter.mp hn
    have hz_n : majorCoeffAP m1 d a b X y n + minorCoeffAP m1 d a b X y n = 0 :=
      hz d a b hd1 ha hb y hy1 hy2 n hn
    have hmaj_n : δ ≤ (majorCoeffAP m1 d a b X y n).re :=
      hmaj d a b hd1 hdk ha hb hac hbc y hy1 hy2 n hnIcc heven hmod
    have heq_neg : majorCoeffAP m1 d a b X y n = -minorCoeffAP m1 d a b X y n :=
      eq_neg_of_add_eq_zero_left hz_n
    have hle_norm : δ ≤ ‖minorCoeffAP m1 d a b X y n‖ := by
      calc δ ≤ (majorCoeffAP m1 d a b X y n).re := hmaj_n
        _ ≤ ‖majorCoeffAP m1 d a b X y n‖ := Complex.re_le_norm _
        _ = ‖-minorCoeffAP m1 d a b X y n‖ := by rw [heq_neg]
        _ = ‖minorCoeffAP m1 d a b X y n‖ := norm_neg _
    exact pow_le_pow_left₀ hδpos.le hle_norm 2
  have hsum_lo : ((sqWindowAP d a b X y).card : ℝ) * δ ^ 2 ≤
      ∑ n ∈ Finset.Icc y (y + Nat.sqrt X), ‖minorCoeffAP m1 d a b X y n‖ ^ 2 := by
    calc ((sqWindowAP d a b X y).card : ℝ) * δ ^ 2
        = ∑ _n ∈ sqWindowAP d a b X y, δ ^ 2 := by simp
      _ ≤ ∑ n ∈ sqWindowAP d a b X y, ‖minorCoeffAP m1 d a b X y n‖ ^ 2 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ Finset.Icc y (y + Nat.sqrt X), ‖minorCoeffAP m1 d a b X y n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
  have hmin_X := hmin d a b hd1 hdk ha hb y hy1 hy2
  have hpow_le : (48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) *
      g ^ 2 / g ^ (3 * m0) ≤
      (48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) / g ^ (m + 4 * k) :=
    Part3.pow_div_pow_le_AP _ g 2 (3 * m0) (m + 4 * k) hg1 (by positivity)
      (by dsimp [m0]; omega)
  have hcomb : ((sqWindowAP d a b X y).card : ℝ) * δ ^ 2 ≤
      (48 * (1 + 4 * Real.pi) * 4096 ^ 2 * (Nat.sqrt X : ℝ) / g ^ m) * δ ^ 2 := by
    have hrew : (48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) / g ^ (m + 4 * k) =
        (48 * (1 + 4 * Real.pi) * 4096 ^ 2 * (Nat.sqrt X : ℝ) / g ^ m) * δ ^ 2 := by
      dsimp [δ]
      have h4k : (g ^ (2 * k)) ^ 2 = g ^ (4 * k) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [div_pow, mul_pow, h4k, pow_add]
      field_simp
    calc ((sqWindowAP d a b X y).card : ℝ) * δ ^ 2
        ≤ ∑ n ∈ Finset.Icc y (y + Nat.sqrt X), ‖minorCoeffAP m1 d a b X y n‖ ^ 2 := hsum_lo
      _ ≤ (48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) *
            g ^ 2 / g ^ (3 * m0) := hmin_X
      _ ≤ (48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) /
            g ^ (m + 4 * k) := hpow_le
      _ = (48 * (1 + 4 * Real.pi) * 4096 ^ 2 * (Nat.sqrt X : ℝ) / g ^ m) * δ ^ 2 := hrew
  exact le_of_mul_le_mul_right hcomb (pow_pos hδpos 2)

theorem final_of_window_boundAP
    (hwin : ∀ (k m : ℕ), 1 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      ∀ d a b : ℕ, 1 ≤ d → d ≤ logScale X ^ k → a < d → b < d → a.Coprime d → b.Coprime d →
      ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
        ((sqWindowAP d a b X y).card : ℝ) ≤ C * (Nat.sqrt X : ℝ) / (logScale X : ℝ) ^ m) :
    (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro k ε _hε A
  let m : ℕ := max A 1
  have hm : 1 ≤ m := le_max_right A 1
  have hAm : A ≤ m := le_max_left A 1
  let k' : ℕ := k + 1
  obtain ⟨C, hC, hwin_ev⟩ := hwin k' m hm
  obtain ⟨X1, hwin'⟩ := Filter.eventually_atTop.mp hwin_ev
  obtain ⟨X2, hgs⟩ := Filter.eventually_atTop.mp
    (logScale_tendsto.eventually_ge_atTop (max 4 (4 ^ k)))
  obtain ⟨X3, hlogpow⟩ := Filter.eventually_atTop.mp
    (Part3.eventually_one_add_log_pow_le_rpow_half A)
  let Mmin : ℕ := max (max X1 X2) 1
  let T : ℕ := max (max 256 (2 * Mmin)) (max (16 * Mmin ^ 2) X3)
  refine ⟨8 * C * (4 : ℝ) ^ m + 3, by positivity, T, ?_⟩
  intro X H hXT hHX _hside a b d hd1 hdk ha hb hac hbc hHroot
  change ((excSetAP d a b (Finset.Icc (X - H) X)).card : ℝ) ≤
    (8 * C * (4 : ℝ) ^ m + 3) * (H : ℝ) / ((1 : ℝ) + Real.log (X : ℝ)) ^ A
  have hX256 : 256 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXT
  have hX2M : 2 * Mmin ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXT
  have hX16M : 16 * Mmin ^ 2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hXT
  have hXX3 : X3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hXT
  have hX1 : 1 ≤ X := by omega
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
  let L : ℝ := (1 : ℝ) + Real.log (X : ℝ)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  have hLApos : 0 < L ^ A := pow_pos hLpos A
  have hLAle : L ^ A ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hlogpow X hXX3
  have hroot_sq : ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (X : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt hX0
  have hHsq : X ≤ H ^ 2 := by
    have h1 : (X : ℝ) ≤ (H : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hX0 (1 / 2 : ℝ)) hHroot 2
      rwa [hroot_sq] at h2
    exact_mod_cast h1
  have hscale_prep : ∀ M : ℕ, Mmin ≤ M → X ≤ 16 * M ^ 2 →
      d ≤ logScale M ^ k' ∧ L ^ A ≤ (4 : ℝ) ^ m * (logScale M : ℝ) ^ m := by
    intro M hMM hXM
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hMM
    have hMX2 : X2 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMM
    have hgsM := hgs M hMX2
    have hg4 : 4 ≤ logScale M := le_trans (le_max_left _ _) hgsM
    have hg4k : 4 ^ k ≤ logScale M := le_trans (le_max_right _ _) hgsM
    have hL4g : L ≤ 4 * (logScale M : ℝ) := Part3.one_add_log_le_four_logScale hX1 hM1 hXM hg4
    constructor
    · have hdr : (d : ℝ) ≤ (logScale M : ℝ) ^ k' := by
        calc (d : ℝ) ≤ L ^ k := hdk
          _ ≤ (4 * (logScale M : ℝ)) ^ k := pow_le_pow_left₀ hLpos.le hL4g k
          _ = (4 : ℝ) ^ k * (logScale M : ℝ) ^ k := mul_pow _ _ _
          _ ≤ (logScale M : ℝ) * (logScale M : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hg4k) (by positivity)
          _ = (logScale M : ℝ) ^ k' := by dsimp [k']; rw [pow_succ']
      exact_mod_cast hdr
    · calc L ^ A ≤ L ^ m := pow_le_pow_right₀ hL1 hAm
        _ ≤ (4 * (logScale M : ℝ)) ^ m := pow_le_pow_left₀ hLpos.le hL4g m
        _ = (4 : ℝ) ^ m * (logScale M : ℝ) ^ m := mul_pow _ _ _
  by_cases hcase : 2 * H ≤ X
  · set M := X - H
    have hMM : Mmin ≤ M := by omega
    have hMX1 : X1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMM
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hMM
    have hX2M' : X ≤ 2 * M := by omega
    have hXM : X ≤ 16 * M ^ 2 := by nlinarith
    obtain ⟨hdkM, hLA4g⟩ := hscale_prep M hMM hXM
    have hcov := Part3.coverAP d a b M X (Nat.sqrt M + 1) (by omega)
    have hXMsub : X - M = H := by omega
    rw [hXMsub] at hcov
    have hterm : ∀ i ∈ Finset.range (H / (Nat.sqrt M + 1) + 1),
        ((excSetAP d a b (Finset.Icc (M + i * (Nat.sqrt M + 1))
            (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1)))).card : ℝ) ≤
          C * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m := by
      intro i hi
      have hi' : i ≤ H / (Nat.sqrt M + 1) := by
        have := Finset.mem_range.mp hi
        omega
      have his : i * (Nat.sqrt M + 1) ≤ H :=
        le_trans (Nat.mul_le_mul_right _ hi') (Nat.div_mul_le_self H _)
      have hy1 : M ≤ M + i * (Nat.sqrt M + 1) := Nat.le_add_right _ _
      have hy2 : M + i * (Nat.sqrt M + 1) ≤ 2 * M := by omega
      exact hwin' M hMX1 d a b hd1 hdkM ha hb hac hbc (M + i * (Nat.sqrt M + 1)) hy1 hy2
    have hsum : (∑ i ∈ Finset.range (H / (Nat.sqrt M + 1) + 1),
        ((excSetAP d a b (Finset.Icc (M + i * (Nat.sqrt M + 1))
            (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1)))).card : ℝ)) ≤
        ((H / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) *
          (C * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m) := by
      calc _ ≤ ∑ _i ∈ Finset.range (H / (Nat.sqrt M + 1) + 1),
            (C * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m) := Finset.sum_le_sum hterm
        _ = _ := by simp
    have hKN : (H / (Nat.sqrt M + 1) + 1) * Nat.sqrt M ≤ 2 * H := by
      have h1 : H / (Nat.sqrt M + 1) * Nat.sqrt M ≤ H := by
        calc H / (Nat.sqrt M + 1) * Nat.sqrt M
            ≤ H / (Nat.sqrt M + 1) * (Nat.sqrt M + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ ≤ H := Nat.div_mul_le_self H _
      have hN : Nat.sqrt M ≤ H := by
        have hM2 : M ≤ H ^ 2 := le_trans (by omega) hHsq
        have := Nat.sqrt_le_sqrt hM2
        rwa [Nat.sqrt_eq'] at this
      have h2 : (H / (Nat.sqrt M + 1) + 1) * Nat.sqrt M =
          H / (Nat.sqrt M + 1) * Nat.sqrt M + Nat.sqrt M := by ring
      omega
    have hKNr : ((H / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ) ≤ 2 * (H : ℝ) := by
      exact_mod_cast hKN
    have hgMpos : 0 < (logScale M : ℝ) ^ m := pow_pos (by exact_mod_cast logScale_pos M) m
    have htotal : ((excSetAP d a b (Finset.Icc M X)).card : ℝ) ≤
        2 * C * (H : ℝ) / (logScale M : ℝ) ^ m := by
      calc ((excSetAP d a b (Finset.Icc M X)).card : ℝ)
          ≤ (∑ i ∈ Finset.range (H / (Nat.sqrt M + 1) + 1),
              ((excSetAP d a b (Finset.Icc (M + i * (Nat.sqrt M + 1))
                (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1)))).card : ℝ)) := by
            exact_mod_cast hcov
        _ ≤ ((H / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) *
              (C * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m) := hsum
        _ = C * (((H / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ)) /
              (logScale M : ℝ) ^ m := by ring
        _ ≤ C * (2 * (H : ℝ)) / (logScale M : ℝ) ^ m :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKNr hC.le) hgMpos.le
        _ = 2 * C * (H : ℝ) / (logScale M : ℝ) ^ m := by ring
    have hinv : 2 * C * (H : ℝ) / (logScale M : ℝ) ^ m ≤
        2 * C * (4 : ℝ) ^ m * (H : ℝ) / L ^ A := by
      rw [div_le_div_iff₀ hgMpos hLApos]
      calc 2 * C * (H : ℝ) * L ^ A
          ≤ 2 * C * (H : ℝ) * ((4 : ℝ) ^ m * (logScale M : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hLA4g (by positivity)
        _ = 2 * C * (4 : ℝ) ^ m * (H : ℝ) * (logScale M : ℝ) ^ m := by ring
    calc ((excSetAP d a b (Finset.Icc M X)).card : ℝ)
        ≤ 2 * C * (4 : ℝ) ^ m * (H : ℝ) / L ^ A := htotal.trans hinv
      _ ≤ (8 * C * (4 : ℝ) ^ m + 3) * (H : ℝ) / L ^ A := by
          apply div_le_div_of_nonneg_right _ hLApos.le
          have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
          have h4m : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
          exact mul_le_mul_of_nonneg_right (by nlinarith) hH0
  · set Y0 : ℕ := ⌊(X : ℝ) / L ^ A⌋₊
    have h16root : (16 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : ((16 : ℝ) ^ 2) ≤ (X : ℝ) := by
        have : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX256
        linarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_eq_rpow] at h2
      exact h2
    have hroot_le_ratio : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) / L ^ A := by
      rw [le_div_iff₀ hLApos]
      calc (X : ℝ) ^ (1 / 2 : ℝ) * L ^ A
          ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hLAle (Real.rpow_nonneg hX0 _)
        _ = ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
        _ = (X : ℝ) := hroot_sq
    have hroot_lt_Y0 : (X : ℝ) ^ (1 / 2 : ℝ) < (Y0 : ℝ) + 1 :=
      lt_of_le_of_lt hroot_le_ratio (Nat.lt_floor_add_one _)
    have hY0_16 : 16 ≤ Y0 := by
      by_contra hlt
      have hYle : (Y0 : ℝ) ≤ 15 := by exact_mod_cast (show Y0 ≤ 15 by omega)
      linarith
    let K : ℝ := 2 * C * (4 : ℝ) ^ m / L ^ A
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hdyad : ∀ M : ℕ, Y0 / 2 ≤ M →
        ((excSetAP d a b (Finset.Icc M (2 * M))).card : ℝ) ≤ K * (M : ℝ) := by
      intro M hMY
      have hY4M : Y0 + 1 ≤ 4 * M := by omega
      have hroot_lt_4M : (X : ℝ) ^ (1 / 2 : ℝ) < 4 * (M : ℝ) := by
        have h1 : (Y0 : ℝ) + 1 ≤ 4 * (M : ℝ) := by exact_mod_cast hY4M
        linarith
      have hXM : X ≤ 16 * M ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) hroot_lt_4M.le 2
        rw [hroot_sq] at hsq
        have h1 : (X : ℝ) ≤ 16 * (M : ℝ) ^ 2 := by linarith
        exact_mod_cast h1
      have hMM : Mmin ≤ M := by nlinarith
      have hMX1 : X1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMM
      obtain ⟨hdkM, hLA4g⟩ := hscale_prep M hMM hXM
      have hcov := Part3.coverAP d a b M (2 * M) (Nat.sqrt M + 1) (by omega)
      have h2MM : 2 * M - M = M := by omega
      rw [h2MM] at hcov
      have hterm : ∀ i ∈ Finset.range (M / (Nat.sqrt M + 1) + 1),
          ((excSetAP d a b (Finset.Icc (M + i * (Nat.sqrt M + 1))
              (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1)))).card : ℝ) ≤
            C * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m := by
        intro i hi
        have hi' : i ≤ M / (Nat.sqrt M + 1) := by
          have := Finset.mem_range.mp hi
          omega
        have his : i * (Nat.sqrt M + 1) ≤ M :=
          le_trans (Nat.mul_le_mul_right _ hi') (Nat.div_mul_le_self M _)
        have hy1 : M ≤ M + i * (Nat.sqrt M + 1) := Nat.le_add_right _ _
        have hy2 : M + i * (Nat.sqrt M + 1) ≤ 2 * M := by omega
        exact hwin' M hMX1 d a b hd1 hdkM ha hb hac hbc (M + i * (Nat.sqrt M + 1)) hy1 hy2
      have hsum : (∑ i ∈ Finset.range (M / (Nat.sqrt M + 1) + 1),
          ((excSetAP d a b (Finset.Icc (M + i * (Nat.sqrt M + 1))
              (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1)))).card : ℝ)) ≤
          ((M / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) *
            (C * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m) := by
        calc _ ≤ ∑ _i ∈ Finset.range (M / (Nat.sqrt M + 1) + 1),
              (C * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m) := Finset.sum_le_sum hterm
          _ = _ := by simp
      have hKN : (M / (Nat.sqrt M + 1) + 1) * Nat.sqrt M ≤ 2 * M := by
        have h1 : M / (Nat.sqrt M + 1) * Nat.sqrt M ≤ M := by
          calc M / (Nat.sqrt M + 1) * Nat.sqrt M
              ≤ M / (Nat.sqrt M + 1) * (Nat.sqrt M + 1) :=
                Nat.mul_le_mul_left _ (Nat.le_succ _)
            _ ≤ M := Nat.div_mul_le_self M _
        have hN : Nat.sqrt M ≤ M := Nat.sqrt_le_self M
        have h2 : (M / (Nat.sqrt M + 1) + 1) * Nat.sqrt M =
            M / (Nat.sqrt M + 1) * Nat.sqrt M + Nat.sqrt M := by ring
        omega
      have hKNr : ((M / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ) ≤ 2 * (M : ℝ) := by
        exact_mod_cast hKN
      have hgMpos : 0 < (logScale M : ℝ) ^ m := pow_pos (by exact_mod_cast logScale_pos M) m
      have htotal : ((excSetAP d a b (Finset.Icc M (2 * M))).card : ℝ) ≤
          2 * C * (M : ℝ) / (logScale M : ℝ) ^ m := by
        calc ((excSetAP d a b (Finset.Icc M (2 * M))).card : ℝ)
            ≤ (∑ i ∈ Finset.range (M / (Nat.sqrt M + 1) + 1),
                ((excSetAP d a b (Finset.Icc (M + i * (Nat.sqrt M + 1))
                  (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1)))).card : ℝ)) := by
              exact_mod_cast hcov
          _ ≤ ((M / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) *
                (C * (Nat.sqrt M : ℝ) / (logScale M : ℝ) ^ m) := hsum
          _ = C * (((M / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ)) /
                (logScale M : ℝ) ^ m := by ring
          _ ≤ C * (2 * (M : ℝ)) / (logScale M : ℝ) ^ m :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKNr hC.le) hgMpos.le
          _ = 2 * C * (M : ℝ) / (logScale M : ℝ) ^ m := by ring
      calc ((excSetAP d a b (Finset.Icc M (2 * M))).card : ℝ)
          ≤ 2 * C * (M : ℝ) / (logScale M : ℝ) ^ m := htotal
        _ ≤ K * (M : ℝ) := by
            dsimp [K]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hgMpos hLApos]
            calc 2 * C * (M : ℝ) * L ^ A
                ≤ 2 * C * (M : ℝ) * ((4 : ℝ) ^ m * (logScale M : ℝ) ^ m) :=
                  mul_le_mul_of_nonneg_left hLA4g (by positivity)
              _ = 2 * C * (4 : ℝ) ^ m * (M : ℝ) * (logScale M : ℝ) ^ m := by ring
    have hupper := Part3.excSetAP_Icc_dyadic_sum d a b Y0 K hK (by omega) hdyad X
    have hsplit : excSetAP d a b (Finset.Icc (X - H) X) ⊆
        Finset.Icc 0 Y0 ∪ excSetAP d a b (Finset.Icc (Y0 + 1) X) := by
      intro n hn
      obtain ⟨hnIcc, hP⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hhi⟩ := Finset.mem_Icc.mp hnIcc
      rw [Finset.mem_union]
      by_cases hnY : n ≤ Y0
      · left
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, hnY⟩
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hP⟩
    have hcardN : (excSetAP d a b (Finset.Icc (X - H) X)).card ≤
        (Finset.Icc 0 Y0).card + (excSetAP d a b (Finset.Icc (Y0 + 1) X)).card :=
      (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have hcardY0 : (Finset.Icc 0 Y0).card = Y0 + 1 := by simp [Nat.card_Icc]
    have hcardR : ((excSetAP d a b (Finset.Icc (X - H) X)).card : ℝ) ≤
        ((Y0 : ℝ) + 1) + ((excSetAP d a b (Finset.Icc (Y0 + 1) X)).card : ℝ) := by
      rw [hcardY0] at hcardN
      exact_mod_cast hcardN
    have hX2H : (X : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (show X ≤ 2 * H by omega)
    have hY0le : (Y0 : ℝ) ≤ 2 * (H : ℝ) / L ^ A := by
      calc (Y0 : ℝ) ≤ (X : ℝ) / L ^ A := Nat.floor_le (by positivity)
        _ ≤ 2 * (H : ℝ) / L ^ A := div_le_div_of_nonneg_right hX2H hLApos.le
    have h1le : (1 : ℝ) ≤ (H : ℝ) / L ^ A := by
      rw [le_div_iff₀ hLApos, one_mul]
      exact hLAle.trans hHroot
    have h2KX : 2 * K * (X : ℝ) ≤ 8 * C * (4 : ℝ) ^ m * (H : ℝ) / L ^ A := by
      calc 2 * K * (X : ℝ) ≤ 2 * K * (2 * (H : ℝ)) :=
            mul_le_mul_of_nonneg_left hX2H (by linarith)
        _ = 8 * C * (4 : ℝ) ^ m * (H : ℝ) / L ^ A := by dsimp [K]; ring
    calc ((excSetAP d a b (Finset.Icc (X - H) X)).card : ℝ)
        ≤ ((Y0 : ℝ) + 1) + 2 * K * (X : ℝ) := by linarith
      _ ≤ (2 * (H : ℝ) / L ^ A + (H : ℝ) / L ^ A) +
            8 * C * (4 : ℝ) ^ m * (H : ℝ) / L ^ A := by linarith
      _ = (8 * C * (4 : ℝ) ^ m + 3) * (H : ℝ) / L ^ A := by ring

end
end APWindowProof

theorem Conjectures.Cuts.Taskf2cfa0aabd59ed15a902a34e : (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) :=
  APWindowProof.final_of_window_boundAP
    (APWindowProof.window_boundAP
      APWindowProof.minor_energy_AP
      APWindowProof.major_add_minor_zero_AP
      APWindowProof.eventually_major_floor_AP)
