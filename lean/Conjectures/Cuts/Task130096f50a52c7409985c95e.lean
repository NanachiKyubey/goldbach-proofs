import Mathlib

open Real

private noncomputable def oddTarget (q x : ℝ) : ℝ :=
  √x * (log x ^ 2 / (8 * π) + log q * log x / (2 * π) + (3 / 4) * log x + (1 / 2) * log q)

private lemma oddTarget_mono {q x y : ℝ} (hq : 1 ≤ q) (hx : 1 ≤ x) (hxy : x ≤ y) :
    oddTarget q x ≤ oddTarget q y := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ log x := log_nonneg hx
  have hlogq : 0 ≤ log q := log_nonneg hq
  have hlogxy : log x ≤ log y := log_le_log hx0 hxy
  have hπ : 0 < π := pi_pos
  unfold oddTarget
  gcongr

private lemma oddGridTransfer {x : ℝ} {q : ℕ} (hx : 100 ≤ x) (hx' : x ≤ (10 : ℝ)^8)
    (hq : 3 ≤ q) (hqx : (q : ℝ) < √x) :
    100 ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ ≤ 10^8 ∧ q^2 ≤ ⌊x⌋₊ ∧ oddTarget q ⌊x⌋₊ ≤ oddTarget q x := by
  have hx0 : 0 ≤ x := by linarith
  have h100 : 100 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).2 (by exact_mod_cast hx)
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hq2 : (q : ℝ)^2 ≤ x := by
    rw [← sq_sqrt hx0]
    exact pow_le_pow_left₀ (Nat.cast_nonneg q) hqx.le 2
  refine ⟨h100, ?_, (Nat.le_floor_iff hx0).2 (by exact_mod_cast hq2), ?_⟩
  · exact_mod_cast hfloor.trans hx'
  · exact oddTarget_mono (by exact_mod_cast (show 1 ≤ q by omega))
      (by exact_mod_cast (show 1 ≤ ⌊x⌋₊ by omega)) hfloor

private lemma oddResidueBound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.Odd) (A : ZMod q → ℝ) :
    ‖∑ r : ZMod q, (A r : ℂ) * χ r‖ ≤ (∑ r : ZMod q, |A r - A (-r)|) / 2 := by
  let S : ℂ := ∑ r : ZMod q, (A r : ℂ) * χ r
  have hneg : (∑ r : ZMod q, (A (-r) : ℂ) * χ r) = -S := by
    calc
      _ = ∑ r : ZMod q, (A (-(-r)) : ℂ) * χ (-r) :=
        (Equiv.sum_comp (Equiv.neg (ZMod q)) (fun r => (A (-r) : ℂ) * χ r)).symm
      _ = -S := by simp [S, hχ.eval_neg, Finset.sum_neg_distrib]
  have htwice : (∑ r : ZMod q, ((A r-A (-r) : ℝ) : ℂ) * χ r) = (2:ℂ)*S := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, hneg]
    change S - (-S) = _
    ring
  have hbound : ‖(2:ℂ)*S‖ ≤ ∑ r : ZMod q, |A r - A (-r)| := by
    rw [← htwice]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
  rw [norm_mul, Complex.norm_ofNat] at hbound
  change ‖S‖ ≤ _
  linarith only [hbound]

private lemma oddTwistFiber {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 m, (w n : ℂ) * χ (n : ZMod q)) =
      ∑ r : ZMod q, ((∑ n ∈ (Finset.Icc 1 m).filter (fun n : ℕ => (n : ZMod q) = r), w n : ℝ) : ℂ) * χ r := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod q)))
    (g := fun n : ℕ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [(Finset.mem_filter.mp hn).2]

private lemma oddWeightError {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m : ℕ) (w : ℕ → ℤ) {δ : ℝ} (_hδ : 0 ≤ δ)
    (h : ∀ n ≤ m, |ArithmeticFunction.vonMangoldt n - (w n : ℝ) / 1000| ≤ δ) :
    ‖∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      ‖∑ n ∈ Finset.Icc 1 m, ((w n : ℝ) : ℂ) * χ (n : ZMod q)‖ / 1000 + (m : ℝ) * δ := by
  let F (n : ℕ) := (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)
  let G (n : ℕ) := ((w n : ℝ) : ℂ) * χ (n : ZMod q)
  let E (n : ℕ) := (((ArithmeticFunction.vonMangoldt n - (w n : ℝ) / 1000 : ℝ) : ℂ) * χ (n : ZMod q))
  have hF : ∀ n, F n = G n / 1000 + E n := by
    intro n
    simp only [F,G,E,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  have hsplit : (∑ n ∈ Finset.Icc 1 m, F n) =
      (∑ n ∈ Finset.Icc 1 m, G n) / 1000 + ∑ n ∈ Finset.Icc 1 m, E n := by
    simp only [hF, Finset.sum_add_distrib, Finset.sum_div]
  have hE : ‖∑ n ∈ Finset.Icc 1 m, E n‖ ≤ (m : ℝ) * δ := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 m, δ := by
        apply Finset.sum_le_sum
        intro n hn
        rw [show ‖E n‖ = |ArithmeticFunction.vonMangoldt n - (w n : ℝ) / 1000| * ‖χ (n : ZMod q)‖ by
          dsimp only [E]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]]
        exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans (h n (Finset.mem_Icc.mp hn).2)
      _ = _ := by simp
  change ‖∑ n ∈ Finset.Icc 1 m, F n‖ ≤ ‖∑ n ∈ Finset.Icc 1 m, G n‖ / 1000 + _
  rw [hsplit]
  have htri := norm_add_le ((∑ n ∈ Finset.Icc 1 m, G n) / 1000) (∑ n ∈ Finset.Icc 1 m, E n)
  rw [norm_div, Complex.norm_ofNat] at htri
  linarith only [htri,hE]


namespace GoldbachGridWeights

/-- Four odd terms of the logarithm series at `(1+r)/(1-r)`. -/
def T (r : ℚ) : ℚ := 2 * (r + r ^ 3 / 3 + r ^ 5 / 5 + r ^ 7 / 7)

def logApprox (p : ℕ) : ℚ :=
  let j := Nat.log 2 p
  let q : ℚ := 2 ^ j
  (j : ℚ) * T (1 / 3) + T (((p : ℚ) - q) / ((p : ℚ) + q))

/-- A computable lower approximation to `1000 * vonMangoldt n`. -/
def w (n : ℕ) : ℤ :=
  if IsPrimePow n then ⌊1000 * logApprox n.minFac⌋ else 0

private noncomputable def tReal (r : ℝ) : ℝ := 2 * (r + r ^ 3 / 3 + r ^ 5 / 5 + r ^ 7 / 7)

private theorem cast_T (r : ℚ) : (T r : ℝ) = tReal (r : ℝ) := by
  simp [T, tReal]

open Finset in
private theorem tReal_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    tReal r ≤ Real.log ((1 + r) / (1 - r)) ∧
    Real.log ((1 + r) / (1 - r)) ≤ tReal r + 1 / 40000 := by
  have hr1 : r < 1 := hr3.trans_lt (by norm_num)
  have hlo := Real.sum_range_le_log_div hr0 hr1 4
  have hhi := Real.log_div_le_sum_range_add hr0 hr1 5
  norm_num [sum_range_succ] at hlo hhi
  have hsq := pow_le_pow_left₀ hr0 hr3 2
  have hden : (0 : ℝ) < 1 - (1 / 3 : ℝ) ^ 2 := by norm_num
  have hden_le : 1 - (1 / 3 : ℝ) ^ 2 ≤ 1 - r ^ 2 := sub_le_sub_left hsq 1
  have htail : 2 * (r ^ 9 / 9 + r ^ 11 / (1 - r ^ 2)) ≤ (1 : ℝ) / 40000 := by
    calc
      _ ≤ 2 * ((1 / 3 : ℝ) ^ 9 / 9 + (1 / 3 : ℝ) ^ 11 / (1 - (1 / 3 : ℝ) ^ 2)) := by
        gcongr
      _ ≤ _ := by norm_num
  unfold tReal
  constructor <;> linarith only [hlo, hhi, htail]

private theorem logApprox_bounds {p : ℕ} (hp : 0 < p) (hp500 : p ≤ 500) :
    (logApprox p : ℝ) ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ (logApprox p : ℝ) + 9 / 40000 := by
  let j := Nat.log 2 p
  let q : ℝ := 2 ^ j
  let r : ℝ := ((p : ℝ) - q) / ((p : ℝ) + q)
  have hj : j ≤ 8 := (Nat.log_mono_right (b := 2) hp500).trans (by decide)
  have hjR : (j : ℝ) ≤ 8 := by exact_mod_cast hj
  have hq : 0 < q := by dsimp [q]; positivity
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hqlo : q ≤ p := by
    dsimp [q, j]
    exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have hqhi : (p : ℝ) ≤ 2 * q := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
    rw [pow_succ, mul_comm] at h
    dsimp [q, j]
    exact_mod_cast h
  have hden : 0 < (p : ℝ) + q := add_pos hpR hq
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hqlo) hden.le
  have hr3 : r ≤ 1 / 3 := by
    apply (div_le_iff₀ hden).2
    linarith only [hqhi]
  have hr1 : r < 1 := hr3.trans_lt (by norm_num)
  have hratio : (1 + r) / (1 - r) = (p : ℝ) / q := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hr1.ne') hq.ne').2
    dsimp [r]
    field_simp [hden.ne']
    ring
  have hlog : Real.log (p : ℝ) = (j : ℝ) * Real.log 2 + Real.log ((p : ℝ) / q) := by
    calc
      _ = Real.log (q * ((p : ℝ) / q)) := by rw [mul_div_cancel₀ _ hq.ne']
      _ = _ := by rw [Real.log_mul hq.ne' (by positivity), show q = (2 : ℝ) ^ j from rfl,
          Real.log_pow]
  have hcast : (logApprox p : ℝ) = (j : ℝ) * tReal (1 / 3) + tReal r := by
    simp [logApprox, cast_T, j, q, r]
  obtain ⟨hbaseL, hbaseU⟩ := tReal_bounds (r := 1 / 3) (by norm_num) le_rfl
  norm_num at hbaseL hbaseU
  obtain ⟨hremL, hremU⟩ := tReal_bounds hr0 hr3
  rw [hratio] at hremL hremU
  have hmulL := mul_le_mul_of_nonneg_left hbaseL (Nat.cast_nonneg (α := ℝ) j)
  have hmulU := mul_le_mul_of_nonneg_left hbaseU (Nat.cast_nonneg (α := ℝ) j)
  rw [hlog, hcast]
  constructor <;> linarith only [hmulL, hmulU, hremL, hremU, hjR]

/-- The weight lies below `vonMangoldt` and loses at most `0.002`. -/
theorem weight_bounds {n : ℕ} (hn : n ≤ 500) :
    (w n : ℝ) / 1000 ≤ ArithmeticFunction.vonMangoldt n ∧
    ArithmeticFunction.vonMangoldt n ≤ (w n : ℝ) / 1000 + 0.002 := by
  by_cases h : IsPrimePow n
  · rw [w, ArithmeticFunction.vonMangoldt_apply, ite_eq_left h, ite_eq_left h]
    obtain ⟨hL, hU⟩ := logApprox_bounds (Nat.minFac_pos n) ((Nat.minFac_le h.pos).trans hn)
    let a : ℚ := 1000 * logApprox n.minFac
    have hfL : (⌊a⌋ : ℝ) ≤ (a : ℝ) := by exact_mod_cast Int.floor_le a
    have hfU : (a : ℝ) < (⌊a⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one a
    have ha : (a : ℝ) = 1000 * (logApprox n.minFac : ℝ) := by simp [a]
    change (⌊a⌋ : ℝ) / 1000 ≤ _ ∧ _ ≤ (⌊a⌋ : ℝ) / 1000 + _
    constructor <;> linarith only [hL, hU, hfL, hfU, ha]
  · simp [w, ArithmeticFunction.vonMangoldt_apply, h]
    norm_num

theorem abs_vonMangoldt_sub_weight_le {n : ℕ} (hn : n ≤ 500) :
    |ArithmeticFunction.vonMangoldt n - (w n : ℝ) / 1000| ≤ 0.002 := by
  obtain ⟨hL, hU⟩ := weight_bounds hn
  rw [abs_of_nonneg (sub_nonneg.mpr hL)]
  linarith only [hU]

end GoldbachGridWeights

namespace GoldbachOddFinite
open Finset

private def weight := GoldbachGridWeights.w
private def initial (q : ℕ) : Array ℤ := Array.replicate q 0
private def push (q : ℕ) (a : Array ℤ) (n : ℕ) : Array ℤ :=
  let i := Nat.mod n q
  a.setIfInBounds i (a[i]! + weight n)
private def opposite (q r : ℕ) : ℕ := if r = 0 then 0 else q-r
private def paired (q : ℕ) (a : Array ℤ) : ℕ :=
  (List.range q).foldl (fun s r => s + (a[r]! - a[opposite q r]!).natAbs) 0
private def cap (m : ℕ) : ℕ := if m ≤ 300 then 88000 else 156000
private def run (q : ℕ) : ℕ → Array ℤ × Bool
  | 0 => (initial q, true)
  | m+1 =>
    let (a, ok) := run q m
    let a' := push q a (m+1)
    (a', ok && (if 100 ≤ m+1 ∧ q*q ≤ m+1 then decide (paired q a' ≤ cap (m+1)) else true))

-- Each modulus is certified separately so the kernel can release the reduction cache.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked3 : (run 3 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked4 : (run 4 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked5 : (run 5 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked6 : (run 6 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked7 : (run 7 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked8 : (run 8 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked9 : (run 9 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked10 : (run 10 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked11 : (run 11 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked12 : (run 12 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked13 : (run 13 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked14 : (run 14 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked15 : (run 15 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked16 : (run 16 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked17 : (run 17 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked18 : (run 18 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked19 : (run 19 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked20 : (run 20 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked21 : (run 21 500).2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked22 : (run 22 500).2 = true := by decide +kernel

private theorem checked {q : ℕ} (h₁ : 3 ≤ q) (h₂ : q < 23) : (run q 500).2 = true := by
  interval_cases q
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22

private lemma row_spec (q j : ℕ) (hrow : (run q j).2 = true) (m : ℕ)
    (hmj : m ≤ j) (hm : 100 ≤ m) (hs : q*q ≤ m) : paired q (run q m).1 ≤ cap m := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h : (run q j).2 = true ∧
        (if 100 ≤ j+1 ∧ q*q ≤ j+1 then
          decide (paired q (push q (run q j).1 (j+1)) ≤ cap (j+1)) else true) = true := by
      simpa only [run, Bool.and_eq_true] using hrow
    by_cases hj : m = j+1
    · subst m
      have hc : 100 ≤ j+1 ∧ q*q ≤ j+1 := ⟨hm, hs⟩
      simpa only [run, ite_eq_left hc, decide_eq_true_eq] using h.2
    · exact ih h.1 (by omega)

private lemma bucket_size (q m : ℕ) : (run q m).1.size = q := by
  induction m with
  | zero => simp [run, initial]
  | succ m ih => simpa only [run, push, Array.size_setIfInBounds] using ih

private def bucket (q m r : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (m+1), if Nat.mod n q = r then weight n else 0

private lemma bucket_eq {q m r : ℕ} (hq : 0 < q) (hr : r < q) :
    (run q m).1[r]! = bucket q m r := by
  induction m with
  | zero =>
    have hw : weight 0 = 0 := by decide
    simp [run, initial, getElem!_def, Array.getElem?_eq_getElem (show r < (Array.replicate q (0 : ℤ)).size by simpa), bucket, hw]
  | succ m ih =>
    have hi : Nat.mod (m+1) q < (run q m).1.size := by rw [bucket_size]; exact Nat.mod_lt _ hq
    rw [bucket, Finset.sum_range_succ]
    change (push q (run q m).1 (m+1))[r]! = bucket q m r + _
    by_cases h : Nat.mod (m+1) q = r
    · simp only [push, getElem!_def, Array.getElem?_setIfInBounds, ite_eq_left h, ite_eq_left hi]
      rw [h]
      simp only [getElem!_def] at ih
      rw [ih]
    · simp only [push, getElem!_def, Array.getElem?_setIfInBounds, ite_eq_right h, add_zero] at ih ⊢
      exact ih

private lemma fold_range (f : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun s r => s+f r) 0 = ∑ r ∈ Finset.range k, f r := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← ih]; rfl

private theorem integer_bound {m q : ℕ} (hm : 100 ≤ m) (hm' : m ≤ 500)
    (hq : 3 ≤ q) (hs : q*q ≤ m) :
    (∑ r ∈ Finset.range q, (bucket q m r - bucket q m (opposite q r)).natAbs) ≤ cap m := by
  have hq' : q < 23 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have hrow := checked hq hq'
  have h := row_spec q 500 hrow m hm' hm hs
  unfold paired at h
  rw [fold_range] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.mem_range.mp hr
  have hq0 : 0 < q := by omega
  have ho : opposite q r < q := by unfold opposite; split <;> omega
  rw [bucket_eq hq0 hr', bucket_eq hq0 ho]

private lemma val_opposite {q : ℕ} [NeZero q] (r : ZMod q) :
    (-r).val = opposite q r.val := by
  rw [ZMod.neg_val, opposite]
  simp [ZMod.val_eq_zero]

private lemma val_sum {q : ℕ} [NeZero q] (F : ℕ → ℕ) :
    (∑ r : ZMod q, F r.val) = ∑ r ∈ Finset.range q, F r := by
  refine Finset.sum_bij (fun r _ => r.val) (fun r _ => Finset.mem_range.mpr (ZMod.val_lt r))
    (fun _ _ _ _ h => ZMod.val_injective q h) ?_ (fun _ _ => rfl)
  intro r hr
  exact ⟨(r : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩

private lemma bucket_real {q : ℕ} [NeZero q] (m : ℕ) (r : ZMod q) :
    (∑ n ∈ (Finset.Icc 1 m).filter (fun n : ℕ => (n : ZMod q) = r), (weight n : ℝ)) =
      (bucket q m r.val : ℝ) := by
  rw [Finset.sum_filter, bucket, Int.cast_sum]
  refine (Finset.sum_subset ?_ ?_).trans (Finset.sum_congr rfl fun n _ => ?_)
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  · intro n hn hnot
    simp only [Finset.mem_range, Finset.mem_Icc] at hn hnot
    have hz : n = 0 := by omega
    have hw : weight 0 = 0 := by decide
    subst n
    simp [hw]
  · have he : (n : ZMod q) = r ↔ Nat.mod n q = r.val := by
      rw [← ZMod.val_injective q |>.eq_iff, ZMod.val_natCast]
      rfl
    by_cases hh : (n : ZMod q) = r
    · simp [hh, he.mp hh]
    · have hnr : Nat.mod n q ≠ r.val := fun h => hh (he.mpr h)
      simp [hh, hnr]

private lemma finite_bound {q m : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.Odd)
    (hm : 100 ≤ m) (hm' : m ≤ 500) (hq : 3 ≤ q) (hs : q*q ≤ m) :
    ‖∑ n ∈ Finset.Icc 1 m, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      (cap m : ℝ) / 2000 + (m : ℝ) * 0.002 := by
  have hE := oddWeightError χ m weight (by norm_num : (0:ℝ) ≤ 0.002)
    (fun n hn => GoldbachGridWeights.abs_vonMangoldt_sub_weight_le (hn.trans hm'))
  have hS : ‖∑ n ∈ Finset.Icc 1 m, ((weight n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤ (cap m : ℝ)/2 := by
    rw [oddTwistFiber]
    refine (oddResidueBound χ hχ _).trans ?_
    simp_rw [bucket_real]
    have hI := integer_bound hm hm' hq hs
    have he : (∑ r : ZMod q, |(bucket q m r.val : ℝ) - (bucket q m (-r).val : ℝ)|) =
      ((∑ r ∈ Finset.range q, (bucket q m r - bucket q m (opposite q r)).natAbs : ℕ) : ℝ) := by
      push_cast
      simp_rw [val_opposite, ← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs]
      simpa only [Nat.cast_sum, Int.cast_natCast] using congrArg (fun z : ℕ => (z : ℝ))
        (val_sum (q := q) (fun r => (bucket q m r-bucket q m (opposite q r)).natAbs))
    rw [he]
    have hIR : ((∑ r ∈ Finset.range q, (bucket q m r - bucket q m (opposite q r)).natAbs : ℕ) : ℝ) ≤ (cap m : ℝ) := by
      exact_mod_cast hI
    linarith only [hIR]
  linarith only [hS, hE]

end GoldbachOddFinite

namespace GoldbachOddFinite

private lemma nat_le_log {n : ℕ} {x : ℝ} (h : (3 : ℝ) ^ n ≤ x) :
    (n : ℝ) ≤ Real.log x := by
  apply (Real.le_log_iff_exp_le (lt_of_lt_of_le (by positivity) h)).2
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n
  exact (by simpa only [mul_one] using Real.exp_nat_mul 1 n : _ = _).le.trans (he.trans h)

private lemma rhs_lower {x a s : ℝ} {q : ℕ}
    (ha : 0 ≤ a) (_hs : 0 ≤ s) (hlog : a ≤ Real.log x)
    (hroot : s ≤ Real.sqrt x) (hq : 3 ≤ q) :
    s * (a ^ 2 / 32 + a / 8 + (3 / 4 : ℝ) * a + 1 / 2) ≤ oddTarget q x := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqlog : 1 ≤ Real.log (q : ℝ) := by
    simpa using nat_le_log (n := 1) (by simpa using hqR)
  have h1 : a ^ 2 / 32 ≤ Real.log x ^ 2 / (8 * Real.pi) := by
    calc
      a ^ 2 / 32 ≤ a ^ 2 / (8 * Real.pi) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by linarith [Real.pi_lt_four])
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hlog 2) (by positivity)
  have h2 : a / 8 ≤ Real.log (q : ℝ) * Real.log x / (2 * Real.pi) := by
    calc
      a / 8 ≤ a / (2 * Real.pi) :=
        div_le_div_of_nonneg_left ha (by positivity) (by linarith [Real.pi_lt_four])
      _ ≤ _ := div_le_div_of_nonneg_right
        (by simpa only [one_mul] using
          mul_le_mul hqlog hlog ha (by linarith : 0 ≤ Real.log (q : ℝ)))
        (by positivity)
  have h3 : (3 / 4 : ℝ) * a ≤ (3 / 4 : ℝ) * Real.log x := by linarith
  have h4 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (q : ℝ) := by linarith
  unfold oddTarget
  exact mul_le_mul hroot (by linarith only [h1, h2, h3, h4])
    (by positivity) (Real.sqrt_nonneg x)

private lemma rhs_ge_45 {x : ℝ} {q : ℕ} (hx : 100 ≤ x) (hq : 3 ≤ q) :
    45 ≤ oddTarget q x := by
  have hl : (4 : ℝ) ≤ Real.log x := nat_le_log (n := 4) (le_trans (by norm_num) hx)
  have hs : (10 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have h := rhs_lower (by norm_num) (by norm_num) hl hs hq
  norm_num at h ⊢
  exact h

private lemma rhs_ge_96 {x : ℝ} {q : ℕ} (hx : 301 ≤ x) (hq : 3 ≤ q) :
    96 ≤ oddTarget q x := by
  have hl : (5 : ℝ) ≤ Real.log x := nat_le_log (n := 5) (le_trans (by norm_num) hx)
  have hs : (17 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have h := rhs_lower (by norm_num) (by norm_num) hl hs hq
  linarith

/-- The original bound on the initial integer-grid band, without any zero hypothesis. -/
theorem initial_band {x : ℝ} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hx : 100 ≤ x) (hx' : ⌊x⌋₊ ≤ 500) (hq : 3 ≤ q) (hqx : (q : ℝ) < Real.sqrt x)
    (hχ : χ.Odd) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) + Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) := by
  have hhi : x ≤ (10 : ℝ)^8 := by
    have hs := Nat.lt_floor_add_one x
    have hR : (⌊x⌋₊ : ℝ) ≤ 500 := by exact_mod_cast hx'
    have hlt : x < 501 := by linarith
    have h501 : (501 : ℝ) ≤ (10 : ℝ)^8 := by norm_num
    linarith
  obtain ⟨hm, _, hq2, _⟩ := oddGridTransfer hx hhi hq hqx
  have hF := finite_bound χ hχ hm hx' hq (by simpa [pow_two] using hq2)
  change _ ≤ oddTarget q x
  by_cases hs : ⌊x⌋₊ ≤ 300
  · apply hF.trans
    have hsR : (⌊x⌋₊ : ℝ) ≤ 300 := by exact_mod_cast hs
    have hR := rhs_ge_45 hx hq
    simp only [cap, ite_eq_left hs]
    norm_num
    linarith only [hsR, hR]
  · apply hF.trans
    have h301 : (301 : ℝ) ≤ x := by
      exact ((by exact_mod_cast (show 301 ≤ ⌊x⌋₊ by omega)) : (301 : ℝ) ≤ ⌊x⌋₊).trans
        (Nat.floor_le (by linarith))
    have hR := rhs_ge_96 h301 hq
    have hsR : (⌊x⌋₊ : ℝ) ≤ 500 := by exact_mod_cast hx'
    simp only [cap, ite_eq_right hs]
    norm_num
    linarith only [hsR, hR]

end GoldbachOddFinite

theorem Conjectures.Cuts.Task130096f50a52c7409985c95e : (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (100 : ℝ) ≤ x1 → ⌊x1⌋₊ ≤ (500 : ℕ) → (3 : ℕ) ≤ x2 → ↑x2 < √x1 → x4.Odd → ‖∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x10) * x4 ↑x10‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) := by
  intro x q _ χ hx hx' hq hqx hχ
  exact GoldbachOddFinite.initial_band χ hx hx' hq hqx hχ
