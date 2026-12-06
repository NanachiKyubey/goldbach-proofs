import Goldbach.DoubleSieve2MeanCertAuxLog

/-! Double sieve 2, module C2: closed forms of nested unit integrals.

* constant weights factor out (`unest_consts`);
* an affine leaf with the weights `1/(m_i + v)`: `(α r + β) ∏ L - α T` (`unest_affine`), and the
  centred combination `Z = (k/2) ∏ L - T = Σ_j ξ(m_j) ∏_{i≠j} L_i ≥ 0` (Lemma M1's linear term);
* a quadratic leaf with unit weights: `(r - y₀ - k/2)² + k/12` (independent centred uniforms);
* truncated powers `pp n x = x₊ⁿ` and the Irwin–Hall formula `unest_pp`;
* the moment at the first position: `k ∫ (v₁ - 1/2) Λ = ∫ Λ · (r - y - k/2)` (`unest_ctr_sym`, by the
  swap lemma), and the frozen `ds2VolC`, `ds2MomC` for the cut boxes. -/

namespace Goldbach.DoubleSieve2MeanCert

open Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

/-- The unit weight, the centred weight, and `k` unit weights. -/
def one : ℝ → ℝ := fun _ => 1
def ctr : ℝ → ℝ := fun v => v - 1/2
def ones (k : ℕ) : List (ℝ → ℝ) := List.replicate k one

lemma one_WOK : WOK one := WOK.const 1
lemma ctr_WOK : WOK ctr := WOK.of_continuous (continuous_id.sub continuous_const)

lemma ones_WOK (k : ℕ) : ∀ q ∈ ones k, WOK q := by
  intro q hq
  rw [ones, List.mem_replicate] at hq
  rw [hq.2]
  exact one_WOK

lemma ones_succ (k : ℕ) : ones (k + 1) = one :: ones k := rfl

@[simp] lemma ones_length (k : ℕ) : (ones k).length = k := List.length_replicate

lemma ones_nonneg (k : ℕ) : ∀ q ∈ ones k, ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ q v := by
  intro q hq v _
  rw [ones, List.mem_replicate] at hq
  rw [hq.2]
  exact zero_le_one

lemma unest_one_cons (Λ : ℝ → ℝ) (qs : List (ℝ → ℝ)) (r : ℝ) :
    unest Λ (one :: qs) r = ∫ v in (0:ℝ)..1, unest Λ qs (r - v) := by
  rw [unest_cons]
  simp [one]

/-- Constant weights factor out. -/
lemma unest_consts (Λ : ℝ → ℝ) (cs : List ℝ) (r : ℝ) :
    unest Λ (cs.map fun c => fun (_ : ℝ) => c) r = cs.prod * unest Λ (ones cs.length) r := by
  induction cs generalizing r with
  | nil => simp [ones]
  | cons c cs ih =>
    simp only [List.map_cons, unest_cons, List.length_cons, ones_succ, ih, List.prod_cons, one,
      one_mul]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring

/-! ### Affine leaves with the weights `1/(m_i + v)` -/

/-- `∏ L(m_i)`. -/
def PL : List ℕ → ℝ
  | [] => 1
  | m :: ms => Lg m * PL ms

/-- `Σ_j μ(m_j) ∏_{i≠j} L(m_i)`. -/
def TL : List ℕ → ℝ
  | [] => 0
  | m :: ms => Mu m * PL ms + Lg m * TL ms

/-- `Σ_j ξ(m_j) ∏_{i≠j} L(m_i)`. -/
def ZL : List ℕ → ℝ
  | [] => 0
  | m :: ms => Xi m * PL ms + Lg m * ZL ms

lemma ZL_eq (ms : List ℕ) : ZL ms = (ms.length : ℝ) / 2 * PL ms - TL ms := by
  induction ms with
  | nil => simp [ZL, PL, TL]
  | cons m ms ih =>
    simp only [ZL, PL, TL, ih, List.length_cons, Nat.cast_succ, ← Xi_eq]
    ring

lemma unest_affine (α β : ℝ) (ms : List ℕ) (hms : ∀ m ∈ ms, 1 ≤ m) (r : ℝ) :
    unest (fun y => α * y + β) (ms.map cellW) r = (α * r + β) * PL ms - α * TL ms := by
  induction ms generalizing r with
  | nil => simp [PL, TL]
  | cons m ms ih =>
    have hm : 1 ≤ m := hms m (by simp)
    have hms' : ∀ m' ∈ ms, 1 ≤ m' := fun m' h => hms m' (by simp [h])
    have hc : ContinuousOn (cellW m) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun v hv => ?_
      have := hv.1
      have : (1:ℝ) ≤ m := by exact_mod_cast hm
      positivity
    have hI : IntervalIntegrable (cellW m) volume 0 1 := hc.intervalIntegrable
    have hIv : IntervalIntegrable (fun v => v * cellW m v) volume 0 1 :=
      (continuousOn_id.mul hc).intervalIntegrable
    simp only [List.map_cons, unest_cons, ih hms']
    have heq : ∀ v ∈ uIcc (0:ℝ) 1, cellW m v * ((α * (r - v) + β) * PL ms - α * TL ms) =
        ((α * r + β) * PL ms - α * TL ms) * cellW m v - (α * PL ms) * (v * cellW m v) := by
      intro v _; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub (hI.const_mul _)
      (hIv.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cellW hm, integral_v_cellW hm]
    simp only [PL, TL]
    ring

lemma PL_bounds (ms : List ℕ) (hms : ∀ m ∈ ms, 1 ≤ m) :
    (((ms.map ds2LogLo).prod : ℚ) : ℝ) ≤ PL ms ∧ PL ms ≤ (((ms.map ds2LogHi).prod : ℚ) : ℝ) ∧
      0 < PL ms := by
  induction ms with
  | nil => simp [PL]
  | cons m ms ih =>
    have hm : 1 ≤ m := hms m (by simp)
    obtain ⟨h1, h2, h3⟩ := ih fun m' h => hms m' (by simp [h])
    obtain ⟨l1, l2⟩ := log_bounds hm
    have hLg := Lg_pos hm
    have hlo0 : (0:ℝ) ≤ ((ds2LogLo m : ℚ) : ℝ) := by
      simp only [ds2LogLo]; push_cast; positivity
    have hplo0 : (0:ℝ) ≤ (((ms.map ds2LogLo).prod : ℚ) : ℝ) := by
      have : (0:ℚ) ≤ (ms.map ds2LogLo).prod := List.prod_nonneg fun x hx => by
        obtain ⟨m', _, rfl⟩ := List.mem_map.1 hx
        simp only [ds2LogLo]; positivity
      exact_mod_cast this
    simp only [List.map_cons, List.prod_cons, PL, Rat.cast_mul]
    refine ⟨mul_le_mul l1 h1 hplo0 hLg.le, mul_le_mul l2 h2 h3.le (hLg.le.trans l2), mul_pos hLg h3⟩

lemma LogHi_pos (m : ℕ) : 0 < ds2LogHi m := by
  simp only [ds2LogHi]
  have hy : (0:ℚ) < 1 / (2 * (m:ℚ) + 1) := by positivity
  have hy1 : 1 / (2 * (m:ℚ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0:ℚ) ≤ m := Nat.cast_nonneg m; linarith
  have h2 : (0:ℚ) ≤ 2 * (1 / (2 * (m:ℚ) + 1)) ^ 5 / (5 * (1 - (1 / (2 * (m:ℚ) + 1)) ^ 2)) := by
    apply div_nonneg (by positivity)
    have : (1 / (2 * (m:ℚ) + 1)) ^ 2 ≤ 1 := pow_le_one₀ hy.le hy1
    linarith
  positivity

/-- `0 ≤ Z ≤ ∏ LogHi · Σ XHi/LogHi` (Lemma M1: `|X_j| ≤ ds2XHi m_j / S`). -/
lemma ZL_bounds (ms : List ℕ) (hms : ∀ m ∈ ms, 1 ≤ m) :
    0 ≤ ZL ms ∧ ZL ms ≤ ((((ms.map ds2LogHi).prod * (ms.map fun m => ds2XHi m / ds2LogHi m).sum) : ℚ) : ℝ) := by
  induction ms with
  | nil => simp [ZL]
  | cons m ms ih =>
    have hm : 1 ≤ m := hms m (by simp)
    have hms' : ∀ m' ∈ ms, 1 ≤ m' := fun m' h => hms m' (by simp [h])
    obtain ⟨z0, z1⟩ := ih hms'
    obtain ⟨x0, x1⟩ := Xi_bounds hm
    obtain ⟨p0, p1, p2⟩ := PL_bounds ms hms'
    obtain ⟨l0, l1⟩ := log_bounds hm
    have hLg := Lg_pos hm
    have hH := LogHi_pos m
    refine ⟨by simp only [ZL]; positivity, ?_⟩
    have heq : (((ds2LogHi m * (ms.map ds2LogHi).prod) *
        (ds2XHi m / ds2LogHi m + (ms.map fun m => ds2XHi m / ds2LogHi m).sum) : ℚ) : ℝ) =
        ((ds2XHi m : ℚ) : ℝ) * (((ms.map ds2LogHi).prod : ℚ) : ℝ) + ((ds2LogHi m : ℚ) : ℝ) *
          ((((ms.map ds2LogHi).prod * (ms.map fun m => ds2XHi m / ds2LogHi m).sum) : ℚ) : ℝ) := by
      push_cast
      field_simp
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ZL]
    rw [heq]
    exact add_le_add (mul_le_mul x1 p1 p2.le (x0.trans x1)) (mul_le_mul l1 z1 z0 (hLg.le.trans l1))

/-! ### Quadratic leaves with unit weights -/

lemma integral_sq_sub (z : ℝ) : ∫ v in (0:ℝ)..1, (z - v) ^ 2 = (z - 1/2) ^ 2 + 1/12 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) z, integral_pow]
  ring

lemma unest_sq (y₀ : ℝ) (k : ℕ) (r : ℝ) :
    unest (fun y => (y - y₀) ^ 2) (ones k) r = (r - y₀ - k/2) ^ 2 + k/12 := by
  induction k generalizing r with
  | zero => simp [ones]
  | succ k ih =>
    rw [ones_succ, unest_one_cons]
    simp only [ih]
    have h := integral_sq_sub (r - y₀ - k/2)
    have heq : ∀ v ∈ uIcc (0:ℝ) 1, (r - v - y₀ - (k:ℝ)/2) ^ 2 + (k:ℝ)/12 =
        (r - y₀ - (k:ℝ)/2 - v) ^ 2 + (k:ℝ)/12 := fun v _ => by ring
    have hc : Continuous fun v : ℝ => (r - y₀ - (k:ℝ)/2 - v) ^ 2 :=
      (continuous_const.sub continuous_id).pow 2
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add
      (hc.intervalIntegrable 0 1) intervalIntegrable_const, h]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    push_cast
    ring

end

end Goldbach.DoubleSieve2MeanCert
