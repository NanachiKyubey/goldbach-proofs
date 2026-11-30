import Mathlib
import Conjectures.Goldbach.FareySemiprimeFactorRectangle
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio

/-!
Refutation of `L-goldbach-cut-549aa5aa0a631227821aaaf7`.

The statement bounds the number of middle-third candidates `u` whose least prime factor and
whose complement's least prime factor are semiprime factors in the window
`n^(9/20) < u.minFac <= n^(1/2 - x8)`, `n^(2/5) < (n-u).minFac <= n^(1/2 - x8)` with the
ordering `(n-u).minFac * n^x9 < u.minFac`, by `159/4000` times the Farey volume.

With `x8 = x9 = 1/1000` the region is a staircase in the exponent of `u.minFac`.  It is
covered from below by five disjoint rectangles, each of which is a box of the joint factor
window law `Conjectures.Goldbach.FareySemiprimeFactorRectangle`.  The captured mass is
`0.05455`, so the true mean coefficient is `(e^gamma/3)^2 * mass * 9/4 >= 0.0431 > 159/4000`,
where the factor `9/4` is the cube-root to square-root volume ratio of
`Conjectures.Goldbach.FareyCubeSqrtDensityRatio`.  Hence for arbitrarily large even `n` the
count exceeds `159/4000 * V(n)`.

Adapted from the mean-refutation method of `Conjectures.Cuts.Refuteecae07782613a7260fbbcaa1`
and `Conjectures.Cuts.Refute29952a4156349f5cd5eb5835` (Apache-2.0).
-/

namespace Refute549Aux
open Finset

noncomputable section

/-! ### The target sets of the statement -/

def s1 (n : ℕ) : Finset ℕ := Finset.Icc ((n + 2) / 3) (2 * n / 3)
def s2 (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def s3 (n : ℕ) : Finset ℕ :=
  {x4 ∈ s1 n | (s2 n < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧
    s2 n < (n - x4).minFac ∧ Nat.Prime (n - x4).minFac ∧ Nat.Prime ((n - x4) / (n - x4).minFac)}
def s5 (n : ℕ) (x8 : ℝ) : ℕ := ⌊(n : ℝ) ^ ((1 / 2 : ℝ) - x8)⌋₊
def s6 (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
def s7 (n : ℕ) (x8 x9 : ℝ) : Finset ℕ := by
  classical
  exact {x10 ∈ s3 n | x10.minFac ≤ s5 n x8 ∧ (n - x10).minFac ≤ s5 n x8 ∧ s6 n < x10.minFac ∧
    ((n - x10).minFac : ℝ) * (n : ℝ) ^ x9 < (x10.minFac : ℝ)}

/-- The counted set of the statement, with the `have` chain of the statement expanded. -/
def lit (n : ℕ) (x8 x9 : ℝ) : Finset ℕ :=
  {x17 ∈ s7 n x8 x9 | s6 n < (n - x17).minFac ∧ ⌊(n : ℝ) ^ (9 / 20 : ℝ)⌋₊ < x17.minFac}

def Rset (a b c d : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (FareySemiprimeFactorRectangle_I n).filter
    (fun u : ℕ => u.Coprime n ∧ FareySemiprimeFactorRectangle_box n u a b ∧
      FareySemiprimeFactorRectangle_box n (n - u) c d)

lemma Rset_card (a b c d : ℝ) (n : ℕ) :
    (Rset a b c d n).card = FareySemiprimeFactorRectangle_R a b c d n := by
  unfold FareySemiprimeFactorRectangle_R
  congr 1
  ext u
  simp only [Rset, FareySemiprimeFactorRectangle_I, Finset.mem_filter, Finset.mem_Icc]
  simp only [FareySemiprimeFactorRectangle_box]

/-! ### The five rectangles -/

def tA (j : ℕ) : ℝ := 9 / 20 + (j : ℝ) * (49 / 5000)
def boxA (j : ℕ) : ℝ := tA j
def boxB (j : ℕ) : ℝ := tA j + 49 / 5000
def boxC : ℝ := 2 / 5
def boxD (j : ℕ) : ℝ := tA j - 1 / 1000

lemma boxA_ge (j : ℕ) : 9 / 20 ≤ boxA j := by
  unfold boxA tA
  have h1 : (0 : ℝ) ≤ (j : ℝ) * (49 / 5000) := by positivity
  linarith

lemma boxB_le (j : ℕ) (hj : j < 5) : boxB j ≤ 499 / 1000 := by
  unfold boxB tA
  have h2 : (j : ℝ) ≤ 4 := by exact_mod_cast (by omega : j ≤ 4)
  have h3 : (j : ℝ) * (49 / 5000) ≤ 4 * (49 / 5000) :=
    mul_le_mul_of_nonneg_right h2 (by norm_num)
  linarith

lemma boxD_le (j : ℕ) (hj : j < 5) : boxD j ≤ 499 / 1000 := by
  unfold boxD tA
  have h2 : (j : ℝ) ≤ 4 := by exact_mod_cast (by omega : j ≤ 4)
  have h3 : (j : ℝ) * (49 / 5000) ≤ 4 * (49 / 5000) :=
    mul_le_mul_of_nonneg_right h2 (by norm_num)
  linarith

lemma boxD_add (j : ℕ) : boxD j + 1 / 1000 = boxA j := by unfold boxD boxA; ring

lemma boxB_le_boxA (i j : ℕ) (h : i < j) : boxB i ≤ boxA j := by
  unfold boxB boxA tA
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have h2 : ((i : ℝ) + 1) * (49 / 5000) ≤ (j : ℝ) * (49 / 5000) :=
    mul_le_mul_of_nonneg_right h1 (by norm_num)
  linarith

lemma box_sides (j : ℕ) (hj : j < 5) :
    1 / 3 ≤ boxA j ∧ boxA j < boxB j ∧ boxB j ≤ 1 / 2 ∧ 1 / 3 ≤ boxC ∧
      boxC < boxD j ∧ boxD j ≤ 1 / 2 := by
  refine ⟨by have := boxA_ge j; unfold boxA tA at *; linarith, by unfold boxA boxB; linarith,
    by have := boxB_le j hj; norm_num at this ⊢; linarith, by unfold boxC; norm_num,
    by unfold boxC boxD tA; have := boxA_ge j; unfold boxA tA at *; linarith,
    by have := boxD_le j hj; norm_num at this ⊢; linarith⟩

/-! ### Real logarithms and the captured mass -/

private lemma log_lower (x : ℝ) (hx : 1 ≤ x) : 2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  let f : ℝ → ℝ := fun y => Real.log y - 2 * (y - 1) / (y + 1)
  have hlog : ∀ y : ℝ, 0 < y → HasDerivAt (fun z : ℝ => Real.log z) y⁻¹ y := fun y hy =>
    Real.hasDerivAt_log hy.ne'
  have hrat : ∀ y : ℝ, y + 1 ≠ 0 →
      HasDerivAt (fun z : ℝ => 2 * (z - 1) / (z + 1)) (2 * ((y + 1) - (y - 1)) / (y + 1) ^ 2) y := by
    intro y hy
    have num := (hasDerivAt_id y).sub (hasDerivAt_const y (1 : ℝ))
    have den := (hasDerivAt_id y).add (hasDerivAt_const y (1 : ℝ))
    have h := (num.const_mul 2).div den hy
    exact h.congr_deriv (by simp only [Pi.add_apply, Pi.sub_apply]; simp; ring)
  have hconv : Convex ℝ (Set.Icc (1 : ℝ) x) := convex_Icc 1 x
  have hcont : ContinuousOn f (Set.Icc 1 x) := by
    have h1 : ContinuousOn (fun y : ℝ => Real.log y) (Set.Icc 1 x) :=
      (Real.continuousOn_log).mono (fun y hy => ne_of_gt (by linarith [hy.1]))
    have hne : ∀ y ∈ Set.Icc (1:ℝ) x, y + 1 ≠ 0 := fun y hy => by linarith [hy.1]
    have h2 : ContinuousOn (fun y : ℝ => 2 * (y - 1) / (y + 1)) (Set.Icc 1 x) :=
      ContinuousOn.div (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        (continuousOn_id.add continuousOn_const) hne
    exact h1.sub h2
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (1 : ℝ) x)) := by
    intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    exact ((hlog y hy0).sub (hrat y (by linarith))).differentiableAt.differentiableWithinAt
  have hderiv : ∀ y ∈ interior (Set.Icc (1:ℝ) x), 0 ≤ deriv f y := by
    intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hd := (hlog y hy0).sub (hrat y (by linarith))
    change HasDerivAt f (y⁻¹ - 2 * ((y + 1) - (y - 1)) / (y + 1) ^ 2) y at hd
    rw [hd.deriv]
    have hval : (y⁻¹ - 2 * ((y + 1) - (y - 1)) / (y + 1) ^ 2) =
        (y - 1) ^ 2 / (y * (y + 1) ^ 2) := by
      field_simp
      ring
    rw [hval]
    positivity
  have hmono : MonotoneOn f (Set.Icc 1 x) :=
    monotoneOn_of_deriv_nonneg hconv hcont hdiff hderiv
  have h1x : f 1 ≤ f x := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  have hf1 : f 1 = 0 := by simp [f]
  have hfx : f x = Real.log x - 2 * (x - 1) / (x + 1) := rfl
  linarith

private lemma w_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    2 * (b * (1 - a) / (a * (1 - b)) - 1) / (b * (1 - a) / (a * (1 - b)) + 1) ≤
      FareySemiprimeFactorRectangle_w a b := by
  unfold FareySemiprimeFactorRectangle_w
  refine log_lower _ ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma gamma_lower : (5761 / 10000 : ℝ) < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 511
  have rat : (68145 / 10000 : ℚ) < harmonic 511 := by norm_num [harmonic, Finset.sum_range_succ]
  have hr : (68145 / 10000 : ℝ) < (harmonic 511 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr rat
  have hp := Real.log_pow (2 : ℝ) 9
  norm_num at hp
  unfold Real.eulerMascheroniSeq at h
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at h
  have he : (511 : ℝ) + 1 = 512 := by norm_num
  linarith [Real.log_two_lt_d9]

lemma exp_gamma_lower : (1779 / 1000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5761 / 10000) 8
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at e
  have eg := Real.exp_lt_exp.mpr gamma_lower
  linarith

lemma mass_lower :
    (10911 / 200000 : ℝ) ≤
      ∑ j ∈ range 5, FareySemiprimeFactorRectangle_w (boxA j) (boxB j) *
        FareySemiprimeFactorRectangle_w boxC (boxD j) := by
  have hstep : ∀ j < 5,
      2 * (boxB j * (1 - boxA j) / (boxA j * (1 - boxB j)) - 1) /
          (boxB j * (1 - boxA j) / (boxA j * (1 - boxB j)) + 1) *
        (2 * (boxD j * (1 - boxC) / (boxC * (1 - boxD j)) - 1) /
          (boxD j * (1 - boxC) / (boxC * (1 - boxD j)) + 1)) ≤
      FareySemiprimeFactorRectangle_w (boxA j) (boxB j) *
        FareySemiprimeFactorRectangle_w boxC (boxD j) := by
    intro j hj
    have ha : 0 < boxA j := by
      unfold boxA tA; have := (show (0 : ℝ) ≤ j by positivity); nlinarith
    have hab : boxA j < boxB j := by unfold boxA boxB; linarith
    have hb : boxB j < 1 := by
      unfold boxB tA
      have h1 : (0 : ℝ) ≤ j := by positivity
      have h2 : (j : ℝ) < 5 := by exact_mod_cast hj
      nlinarith
    have hc : 0 < boxC := by unfold boxC; norm_num
    have hcd : boxC < boxD j := by
      unfold boxC boxD tA; have := (show (0 : ℝ) ≤ j by positivity); nlinarith
    have hd : boxD j < 1 := by
      unfold boxD tA
      have h1 : (0 : ℝ) ≤ j := by positivity
      have h2 : (j : ℝ) < 5 := by exact_mod_cast hj
      nlinarith
    have h1 := w_lower ha hab hb
    have h2 := w_lower hc hcd hd
    have h1p : 0 ≤ 2 * (boxB j * (1 - boxA j) / (boxA j * (1 - boxB j)) - 1) /
        (boxB j * (1 - boxA j) / (boxA j * (1 - boxB j)) + 1) := by
      have hge : 1 ≤ boxB j * (1 - boxA j) / (boxA j * (1 - boxB j)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hpos : 0 < boxB j * (1 - boxA j) / (boxA j * (1 - boxB j)) + 1 := by linarith
      have hnn : 0 ≤ boxB j * (1 - boxA j) / (boxA j * (1 - boxB j)) - 1 := by linarith
      positivity
    have h2p : 0 ≤ 2 * (boxD j * (1 - boxC) / (boxC * (1 - boxD j)) - 1) /
        (boxD j * (1 - boxC) / (boxC * (1 - boxD j)) + 1) := by
      have hge : 1 ≤ boxD j * (1 - boxC) / (boxC * (1 - boxD j)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hpos : 0 < boxD j * (1 - boxC) / (boxC * (1 - boxD j)) + 1 := by linarith
      have hnn : 0 ≤ boxD j * (1 - boxC) / (boxC * (1 - boxD j)) - 1 := by linarith
      positivity
    exact mul_le_mul h1 h2 h2p (by linarith)
  have hsum := Finset.sum_le_sum (fun j hj => hstep j (Finset.mem_range.mp hj))
  have hrw : (10911 / 200000 : ℝ) ≤ (∑ j ∈ range 5,
      2 * (boxB j * (1 - boxA j) / (boxA j * (1 - boxB j)) - 1) /
          (boxB j * (1 - boxA j) / (boxA j * (1 - boxB j)) + 1) *
        (2 * (boxD j * (1 - boxC) / (boxC * (1 - boxD j)) - 1) /
          (boxD j * (1 - boxC) / (boxC * (1 - boxD j)) + 1))) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    norm_num [boxA, boxB, boxC, boxD, tA]
  exact hrw.trans hsum

/-! ### Semiprimes -/

private lemma two_factors {u : ℕ} (h : u.primeFactorsList.length = 2) :
    ∃ p q : ℕ, u = p * q ∧ p.Prime ∧ q.Prime := by
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, Nat.primeFactorsList_zero] at h
    simp at h
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp h
  refine ⟨p, q, ?_, ?_, ?_⟩
  · have hprod := Nat.prod_primeFactorsList hu0
    rw [hpq] at hprod
    simpa using hprod.symm
  · exact Nat.prime_of_mem_primeFactorsList (by rw [hpq]; exact List.mem_cons_self)
  · exact Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)

private lemma prime_minFac_quot {u p q : ℕ} (h : u = p * q) (hp : p.Prime) (hq : q.Prime) :
    Nat.Prime u.minFac ∧ Nat.Prime (u / u.minFac) := by
  subst h
  have h4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  have hne : p * q ≠ 1 := by omega
  have hm : (p * q).minFac.Prime := Nat.minFac_prime hne
  have hdvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd (p * q)
  refine ⟨hm, ?_⟩
  rcases (Nat.Prime.dvd_mul hm).mp hdvd with h1 | h1
  · have hpe : (p * q).minFac = p := (Nat.prime_dvd_prime_iff_eq hm hp).mp h1
    rw [hpe, Nat.mul_div_cancel_left _ hp.pos]
    exact hq
  · have hqe : (p * q).minFac = q := (Nat.prime_dvd_prime_iff_eq hm hq).mp h1
    rw [hqe, mul_comm p q, Nat.mul_div_cancel_left _ hq.pos]
    exact hp

/-! ### Boxes land in the counted set -/

private lemma floor_lt_of_lt {n m : ℕ} {e : ℝ} (h : (n : ℝ) ^ e < (m : ℝ)) :
    ⌊(n : ℝ) ^ e⌋₊ < m := by
  have hnn : 0 ≤ (n : ℝ) ^ e := Real.rpow_nonneg (Nat.cast_nonneg n) e
  exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hnn) h)

private lemma le_floor_of_le {n m : ℕ} {e : ℝ} (h : (m : ℝ) ≤ (n : ℝ) ^ e) :
    m ≤ ⌊(n : ℝ) ^ e⌋₊ := Nat.le_floor h

lemma mem_lit {n u j : ℕ} (hn : 1 ≤ n) (hj : j < 5)
    (hu : u ∈ FareySemiprimeFactorRectangle_I n)
    (hu1 : FareySemiprimeFactorRectangle_box n u (boxA j) (boxB j))
    (hv1 : FareySemiprimeFactorRectangle_box n (n - u) boxC (boxD j)) :
    u ∈ lit n (1 / 1000) (1 / 1000) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  unfold FareySemiprimeFactorRectangle_box at hu1 hv1
  obtain ⟨hlen, hlo, hhi⟩ := hu1
  obtain ⟨vlen, vlo, vhi⟩ := hv1
  have huI : (n + 2) / 3 ≤ u ∧ u ≤ 2 * n / 3 := by
    unfold FareySemiprimeFactorRectangle_I at hu
    exact Finset.mem_Icc.mp hu
  -- exponent comparisons
  have hA13 : (1 / 3 : ℝ) ≤ boxA j := by
    have := boxA_ge j; unfold boxA tA at *; nlinarith
  have hA25 : (2 / 5 : ℝ) ≤ boxA j := by have := boxA_ge j; nlinarith
  have hA920 : (9 / 20 : ℝ) ≤ boxA j := boxA_ge j
  have hB499 : boxB j ≤ (1 / 2 : ℝ) - 1 / 1000 := by
    have := boxB_le j hj; norm_num at this ⊢; linarith
  have hD499 : boxD j ≤ (1 / 2 : ℝ) - 1 / 1000 := by
    have := boxD_le j hj; norm_num at this ⊢; linarith
  -- floors
  have h13 : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < u.minFac :=
    floor_lt_of_lt (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hnR hA13) hlo)
  have vlo' : (n : ℝ) ^ (2 / 5 : ℝ) < ((n - u).minFac : ℝ) := by simpa [boxC] using vlo
  have h13v : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (n - u).minFac :=
    floor_lt_of_lt (lt_of_le_of_lt
      (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (1 / 3 : ℝ) ≤ 2 / 5)) vlo')
  have h25 : ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ < u.minFac :=
    floor_lt_of_lt (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hnR hA25) hlo)
  have h25v : ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊ < (n - u).minFac := floor_lt_of_lt vlo'
  have h920 : ⌊(n : ℝ) ^ (9 / 20 : ℝ)⌋₊ < u.minFac :=
    floor_lt_of_lt (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hnR hA920) hlo)
  have hcap : u.minFac ≤ ⌊(n : ℝ) ^ ((1 / 2 : ℝ) - 1 / 1000)⌋₊ :=
    le_floor_of_le (le_trans hhi (Real.rpow_le_rpow_of_exponent_le hnR hB499))
  have hcapv : (n - u).minFac ≤ ⌊(n : ℝ) ^ ((1 / 2 : ℝ) - 1 / 1000)⌋₊ :=
    le_floor_of_le (le_trans vhi (Real.rpow_le_rpow_of_exponent_le hnR hD499))
  -- orientation
  have hori : ((n - u).minFac : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) < (u.minFac : ℝ) := by
    have h1 : ((n - u).minFac : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) ≤
        (n : ℝ) ^ boxD j * (n : ℝ) ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right vhi (Real.rpow_nonneg hn0 _)
    have h2 : (n : ℝ) ^ boxD j * (n : ℝ) ^ (1 / 1000 : ℝ) = (n : ℝ) ^ boxA j := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < n), boxD_add j]
    linarith
  -- primality
  obtain ⟨p, q, hpq, hp, hq⟩ := two_factors hlen
  obtain ⟨p', q', hpq', hp', hq'⟩ := two_factors vlen
  obtain ⟨hpu, hqu⟩ := prime_minFac_quot hpq hp hq
  obtain ⟨hpv, hqv⟩ := prime_minFac_quot hpq' hp' hq'
  -- assemble
  simp only [lit, s7, s3, s1, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨⟨⟨huI.1, huI.2⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ⟨⟨h13, hpu, hqu⟩, h13v, hpv, hqv⟩
  · exact ⟨hcap, hcapv, h25, hori⟩
  · exact ⟨h25v, h920⟩

/-! ### Disjointness and positivity -/

lemma Rset_disjoint {n j j' : ℕ} (hn : 1 ≤ n) (h : j < j') :
    Disjoint (Rset (boxA j) (boxB j) boxC (boxD j) n)
      (Rset (boxA j') (boxB j') boxC (boxD j') n) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [Rset, FareySemiprimeFactorRectangle_I, Finset.mem_filter, Finset.mem_Icc] at hu hu'
  obtain ⟨_, _, hbox⟩ := hu
  obtain ⟨_, _, hbox'⟩ := hu'
  unfold FareySemiprimeFactorRectangle_box at hbox hbox'
  obtain ⟨_, _, hhi⟩ := hbox
  obtain ⟨_, hlo', _⟩ := hbox'
  have h2 : (n : ℝ) ^ boxB j ≤ (n : ℝ) ^ boxA j' :=
    Real.rpow_le_rpow_of_exponent_le hnR (boxB_le_boxA j j' h)
  linarith

lemma V_pos {n : ℕ} (hn : 2 ≤ n) (he : Even n) (z : ℕ) :
    0 < FareySemiprimeFactorRectangle_V n z := by
  unfold FareySemiprimeFactorRectangle_V FareySemiprimeFactorRectangle_I
    FareySemiprimeFactorRectangle_P
  have hcard : 0 < (Finset.Icc ((n + 2) / 3) (2 * n / 3)).card :=
    Finset.card_pos.mpr ⟨(n + 2) / 3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hphi : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  refine mul_pos (div_pos (mul_pos (by exact_mod_cast hcard) (by exact_mod_cast hphi))
    (by exact_mod_cast (by omega : 0 < n))) ?_
  refine Finset.prod_pos fun p hp => ?_
  obtain ⟨hpp, hnd⟩ := Finset.mem_filter.mp hp
  have hpr : p.Prime := (Finset.mem_filter.mp hpp).2
  have hne2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp he)
  have hp3 : (2 : ℝ) < p := by exact_mod_cast (by have := hpr.two_le; omega : 2 < p)
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp3)

lemma V_Z1_pos {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    0 < FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) :=
  V_pos hn he _

end
end Refute549Aux

open Refute549Aux Finset

theorem Conjectures.Cuts.Refute549aa5aa0a631227821aaaf7 : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ⌊(↑x14 : ℝ) ^ (9 / 20 : ℝ)⌋₊ < x17.minFac}.card : ℝ) ≤ (159 / 4000 : ℝ) * x4 x14) := by
  classical
  rintro h
  dsimp only at h
  have hpos : (0 : ℝ) < 1 / 1000 := by norm_num
  have hlt : (1 / 1000 : ℝ) < 1 / 10 := by norm_num
  specialize h (1 / 1000) (1 / 1000) hpos hlt hpos
  obtain ⟨x13, h⟩ := h
  -- one mean law per rectangle
  have hbox : ∀ j : ℕ, j < 5 → ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      (∑ n ∈ FareySemiprimeFactorRectangle_B X,
        |(FareySemiprimeFactorRectangle_R (boxA j) (boxB j) boxC (boxD j) n : ℝ) /
            FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) -
          FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC (boxD j)|) ≤
        (1 / 100000 : ℝ) * ((FareySemiprimeFactorRectangle_B X).card : ℝ) := by
    intro j hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := box_sides j hj
    have H := Conjectures.Goldbach.FareySemiprimeFactorRectangle (boxA j) (boxB j) boxC
      (boxD j) h1 h2 h3 h4 h5 h6 (1 / 100000) (by norm_num)
    dsimp only at H
    exact H
  obtain ⟨T0, hT0⟩ := hbox 0 (by decide)
  obtain ⟨T1, hT1⟩ := hbox 1 (by decide)
  obtain ⟨T2, hT2⟩ := hbox 2 (by decide)
  obtain ⟨T3, hT3⟩ := hbox 3 (by decide)
  obtain ⟨T4, hT4⟩ := hbox 4 (by decide)
  -- the cube-root to square-root volume ratio
  obtain ⟨N, hN64, hN⟩ := Conjectures.Goldbach.FareyCubeSqrtDensityRatio (1 / 1000) (by norm_num)
  dsimp only at hN
  set X := max (max (max T0 T1) (max T2 (max T3 T4))) (max N x13) + 1
  have hX1 : 1 ≤ X := by unfold X; omega
  have hXT : ∀ j : ℕ, j < 5 → T0 ≤ X ∧ T1 ≤ X ∧ T2 ≤ X ∧ T3 ≤ X ∧ T4 ≤ X := by
    intro j hj; unfold X; omega
  have b0 := hT0 X (by unfold X; omega)
  have b1 := hT1 X (by unfold X; omega)
  have b2 := hT2 X (by unfold X; omega)
  have b3 := hT3 X (by unfold X; omega)
  have b4 := hT4 X (by unfold X; omega)
  let g : ℕ → ℕ → ℝ := fun j n =>
    (FareySemiprimeFactorRectangle_R (boxA j) (boxB j) boxC (boxD j) n : ℝ) /
      FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) -
    FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC (boxD j)
  let D : ℕ → ℝ := fun n => ∑ j ∈ range 5, g j n
  have htri : ∀ n, |D n| ≤ ∑ j ∈ range 5, |g j n| := fun n => Finset.abs_sum_le_sum_abs _ _
  have htot : (∑ n ∈ FareySemiprimeFactorRectangle_B X, |D n|) ≤
      (5 / 100000 : ℝ) * ((FareySemiprimeFactorRectangle_B X).card : ℝ) := by
    calc (∑ n ∈ FareySemiprimeFactorRectangle_B X, |D n|)
        ≤ ∑ n ∈ FareySemiprimeFactorRectangle_B X, ∑ j ∈ range 5, |g j n| :=
          Finset.sum_le_sum fun n _ => htri n
      _ = ∑ j ∈ range 5, ∑ n ∈ FareySemiprimeFactorRectangle_B X, |g j n| := Finset.sum_comm
      _ ≤ ∑ j ∈ range 5, (1 / 100000 : ℝ) * ((FareySemiprimeFactorRectangle_B X).card : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj5 : j < 5 := Finset.mem_range.mp hj
          have hgj : (∑ n ∈ FareySemiprimeFactorRectangle_B X, |g j n|) =
              ∑ n ∈ FareySemiprimeFactorRectangle_B X,
                |(FareySemiprimeFactorRectangle_R (boxA j) (boxB j) boxC (boxD j) n : ℝ) /
                    FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) -
                  FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC (boxD j)| := rfl
          rw [hgj]
          interval_cases j
          · exact b0
          · exact b1
          · exact b2
          · exact b3
          · exact b4
      _ = (5 / 100000 : ℝ) * ((FareySemiprimeFactorRectangle_B X).card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
          ring
  have hmem2X : 2 * X ∈ FareySemiprimeFactorRectangle_B X :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      even_iff_two_dvd.mpr ⟨X, rfl⟩⟩
  have hBpos : 0 < ((FareySemiprimeFactorRectangle_B X).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨2 * X, hmem2X⟩
  have hex : ∃ n ∈ FareySemiprimeFactorRectangle_B X, |D n| ≤ 5 / 100000 := by
    by_contra hne
    push_neg at hne
    have h1 : (5 / 100000 : ℝ) * ((FareySemiprimeFactorRectangle_B X).card : ℝ) <
        ∑ n ∈ FareySemiprimeFactorRectangle_B X, |D n| := by
      calc (5 / 100000 : ℝ) * ((FareySemiprimeFactorRectangle_B X).card : ℝ)
          = ∑ _n ∈ FareySemiprimeFactorRectangle_B X, (5 / 100000 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ < ∑ n ∈ FareySemiprimeFactorRectangle_B X, |D n| :=
            Finset.sum_lt_sum (fun n hn => le_of_lt (hne n hn)) ⟨2 * X, hmem2X, hne _ hmem2X⟩
    linarith
  obtain ⟨n, hnB, hnD⟩ := hex
  have hnI : X ≤ n ∧ n ≤ 2 * X := Finset.mem_Icc.mp (Finset.mem_filter.mp hnB).1
  have hEven : Even n := (Finset.mem_filter.mp hnB).2
  have hnN : N ≤ n := by unfold X at hnI; omega
  have hn13 : x13 ≤ n := by unfold X at hnI; omega
  have hn2 : 2 ≤ n := by have := hN64; unfold X at hnI; omega
  -- the five counts are dominated by the counted set
  have hsub : (range 5).biUnion (fun j => Rset (boxA j) (boxB j) boxC (boxD j) n) ⊆
      lit n (1 / 1000) (1 / 1000) := by
    intro u hu
    obtain ⟨j, hj, hu'⟩ := Finset.mem_biUnion.mp hu
    have hj5 : j < 5 := Finset.mem_range.mp hj
    unfold Rset at hu'
    obtain ⟨huI, _, hbu, hbv⟩ := Finset.mem_filter.mp hu'
    exact mem_lit (by omega) hj5 huI hbu hbv
  have hdisj : (↑(range 5) : Set ℕ).PairwiseDisjoint
      (fun j => Rset (boxA j) (boxB j) boxC (boxD j) n) := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Rset_disjoint (by omega) hlt
    · exact (Rset_disjoint (by omega) hlt).symm
  have hcard : (∑ j ∈ range 5, (FareySemiprimeFactorRectangle_R (boxA j) (boxB j) boxC
        (boxD j) n : ℝ)) ≤ ((lit n (1 / 1000) (1 / 1000)).card : ℝ) := by
    have h1 : (∑ j ∈ range 5, (FareySemiprimeFactorRectangle_R (boxA j) (boxB j) boxC
        (boxD j) n : ℝ)) = (((range 5).biUnion
        (fun j => Rset (boxA j) (boxB j) boxC (boxD j) n)).card : ℝ) := by
      rw [Finset.card_biUnion hdisj]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Rset_card]
    rw [h1]
    exact_mod_cast Finset.card_le_card hsub
  -- the mean coefficient
  have hKtot : (1779 / 3000) ^ 2 * (10911 / 200000 : ℝ) ≤
      ∑ j ∈ range 5, FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC (boxD j) := by
    have h1 : (∑ j ∈ range 5, FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC (boxD j)) =
        (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 *
          ∑ j ∈ range 5, FareySemiprimeFactorRectangle_w (boxA j) (boxB j) *
            FareySemiprimeFactorRectangle_w boxC (boxD j) := by
      unfold FareySemiprimeFactorRectangle_K
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h2 : (1779 / 3000) ^ 2 ≤ (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 := by
      have hg := exp_gamma_lower
      have hnn : (0 : ℝ) ≤ 1779 / 1000 := by norm_num
      nlinarith
    have h3 := mass_lower
    have h4 : (0 : ℝ) ≤ (1779 / 3000) ^ 2 := by positivity
    have h5 : 0 ≤ ∑ j ∈ range 5, FareySemiprimeFactorRectangle_w (boxA j) (boxB j) *
        FareySemiprimeFactorRectangle_w boxC (boxD j) := by linarith
    calc (1779 / 3000) ^ 2 * (10911 / 200000 : ℝ)
        ≤ (1779 / 3000) ^ 2 * (∑ j ∈ range 5, FareySemiprimeFactorRectangle_w (boxA j)
            (boxB j) * FareySemiprimeFactorRectangle_w boxC (boxD j)) :=
          mul_le_mul_of_nonneg_left h3 h4
      _ ≤ (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 *
            (∑ j ∈ range 5, FareySemiprimeFactorRectangle_w (boxA j) (boxB j) *
              FareySemiprimeFactorRectangle_w boxC (boxD j)) :=
          mul_le_mul_of_nonneg_right h2 h5
      _ = ∑ j ∈ range 5, FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC (boxD j) := h1.symm
  have hV1 : 0 < FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) :=
    V_Z1_pos hn2 hEven
  have hV2 : 0 < FareySemiprimeFactorRectangle_V n n.sqrt := V_pos hn2 hEven _
  have hD : D n = (∑ j ∈ range 5, (FareySemiprimeFactorRectangle_R (boxA j) (boxB j) boxC
        (boxD j) n : ℝ)) / FareySemiprimeFactorRectangle_V n
        (FareySemiprimeFactorRectangle_Z1 n) -
      ∑ j ∈ range 5, FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC (boxD j) := by
    unfold D g
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  have hratio : (9 / 4 - 1 / 1000) * FareySemiprimeFactorRectangle_V n n.sqrt ≤
      FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) := by
    have hM' : |FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) /
        FareySemiprimeFactorRectangle_V n n.sqrt - 9 / 4| ≤ 1 / 1000 := hN n hnN hEven
    have hM := abs_le.mp hM'
    have hge : (9 / 4 - 1 / 1000 : ℝ) ≤
        FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) /
          FareySemiprimeFactorRectangle_V n n.sqrt := by linarith
    exact (le_div_iff₀ hV2).mp hge
  have hnum : (159 / 4000 : ℝ) <
      ((1779 / 3000) ^ 2 * (10911 / 200000) - 5 / 100000) * (9 / 4 - 1 / 1000) := by norm_num
  have hposK : 0 ≤ (1779 / 3000) ^ 2 * (10911 / 200000 : ℝ) - 5 / 100000 := by norm_num
  have hlow : ((1779 / 3000) ^ 2 * (10911 / 200000 : ℝ) - 5 / 100000) *
      FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) ≤
      ∑ j ∈ range 5, (FareySemiprimeFactorRectangle_R (boxA j) (boxB j) boxC (boxD j) n : ℝ) := by
    have hfrom := abs_le.mp hnD
    have hdiv : (∑ j ∈ range 5, FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC
        (boxD j)) - 5 / 100000 ≤
        (∑ j ∈ range 5, (FareySemiprimeFactorRectangle_R (boxA j) (boxB j) boxC (boxD j) n : ℝ)) /
          FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) := by
      linarith
    have hmul := (le_div_iff₀ hV1).mp hdiv
    have hsubK : (1779 / 3000) ^ 2 * (10911 / 200000 : ℝ) - 5 / 100000 ≤
        ∑ j ∈ range 5, FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC (boxD j) -
          5 / 100000 := sub_le_sub_right hKtot _
    have hstep : ((1779 / 3000) ^ 2 * (10911 / 200000 : ℝ) - 5 / 100000) *
        FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) ≤
        (∑ j ∈ range 5, FareySemiprimeFactorRectangle_K (boxA j) (boxB j) boxC (boxD j) -
          5 / 100000) * FareySemiprimeFactorRectangle_V n (FareySemiprimeFactorRectangle_Z1 n) :=
      mul_le_mul_of_nonneg_right hsubK (le_of_lt hV1)
    linarith
  have hfin : (159 / 4000 : ℝ) * FareySemiprimeFactorRectangle_V n n.sqrt <
      ∑ j ∈ range 5, (FareySemiprimeFactorRectangle_R (boxA j) (boxB j) boxC (boxD j) n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hratio hposK
    have hstrict : (159 / 4000 : ℝ) * FareySemiprimeFactorRectangle_V n n.sqrt <
        ((1779 / 3000) ^ 2 * (10911 / 200000 : ℝ) - 5 / 100000) *
          ((9 / 4 - 1 / 1000) * FareySemiprimeFactorRectangle_V n n.sqrt) := by
      nlinarith
    linarith
  have hh := h n hn13 hEven
  change ((lit n (1 / 1000) (1 / 1000)).card : ℝ) ≤
    (159 / 4000 : ℝ) * FareySemiprimeFactorRectangle_V n n.sqrt at hh
  linarith

open Refute549Aux in
theorem Conjectures.Cuts.Refute2b4f007d3e9be0e4cc3b8bff : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ⌊(↑x14 : ℝ) ^ (9 / 20 : ℝ)⌋₊ < x17.minFac}.card : ℝ) ≤ (159 / 4000 : ℝ) * x4 x14) := by
  first
  | exact Conjectures.Cuts.Refute549aa5aa0a631227821aaaf7
  | exact Refute549Aux.V_Z1_pos
  | exact Refute549Aux.V_pos
  | exact Refute549Aux.Rset_disjoint
  | exact Refute549Aux.mem_lit
  | exact Refute549Aux.le_floor_of_le
  | exact Refute549Aux.floor_lt_of_lt
  | exact Refute549Aux.prime_minFac_quot
  | exact Refute549Aux.two_factors
  | exact Refute549Aux.mass_lower
  | exact Refute549Aux.exp_gamma_lower
  | exact Refute549Aux.gamma_lower
