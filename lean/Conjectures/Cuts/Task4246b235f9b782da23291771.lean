import Mathlib

namespace PsiLowSieve

def pp (i : ℕ) : ℕ := (2 ^ 128) ^ (i / 128) * 2 ^ Nat.mod i 128

theorem pp_eq (i : ℕ) : pp i = 2 ^ i := by
  rw [pp, ← pow_mul, ← pow_add]
  exact congrArg (fun j : ℕ => (2 : ℕ) ^ j) (Nat.div_add_mod i 128)

def prepMask (w d : ℕ) : ℕ :=
  (pp (d * (2 + w / d)) - 1) / (pp d - 1) * (pp d - 2)

private def digits (d n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range n, (2 ^ d : ℕ) ^ k) * (2 ^ d - 2)

private theorem prepMask_eq (w d : ℕ) (hd : 2 ≤ d) :
    prepMask w d = digits d (2 + w / d) := by
  have hb : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  simp only [prepMask, pp_eq, pow_mul, digits]
  rw [← geom_sum_mul_of_one_le hb.le, Nat.mul_div_cancel _ (by omega)]

private theorem digits_succ (d n : ℕ) :
    digits d (n + 1) = 2 ^ d * digits d n + (2 ^ d - 2) := by
  simp only [digits, geom_sum_succ]
  ring

private theorem digits_bit_dvd (d n j : ℕ) (hd : 2 ≤ d) (hj : j < d * n)
    (hdvd : d ∣ j) : (digits d n).testBit j = false := by
  have hb : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [digits_succ, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with h
    · have hj0 : j = 0 := by
        obtain ⟨k, rfl⟩ := hdvd
        rcases k with _ | k
        · simp
        · rw [Nat.mul_succ] at h
          omega
      subst hj0
      rw [show (2 : ℕ) = 1 + 1 by decide, Nat.testBit_two_pow_sub_succ hb]
      simp
    · apply ih (j - d)
      · rw [Nat.mul_succ] at hj
        omega
      · exact Nat.dvd_sub hdvd (dvd_refl d)

theorem prepMask_dvd_bit (w l i d : ℕ) (hi : i < w) (hd : 2 ≤ d) (hdvd : d ∣ l + i) :
    (prepMask w d >>> Nat.mod l d).testBit i = false := by
  rw [Nat.testBit_shiftRight, prepMask_eq w d hd]
  apply digits_bit_dvd d _ _ hd
  · have h₁ : Nat.mod l d < d := Nat.mod_lt l (by omega : 0 < d)
    have h₂ := Nat.mod_lt w (by omega : 0 < d)
    have h₃ := Nat.div_add_mod w d
    rw [Nat.mul_add, Nat.mul_two]
    omega
  · have hm : Nat.mod (l + i) d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have he : Nat.mod (Nat.mod l d + i) d = 0 := (Nat.mod_add_mod l d i).trans hm
    exact Nat.dvd_of_mod_eq_zero he

theorem fold_land_false (masks : List ℕ) (acc i : ℕ)
    (h : acc.testBit i = false ∨ ∃ m ∈ masks, m.testBit i = false) :
    (masks.foldl Nat.land acc).testBit i = false := by
  induction masks generalizing acc with
  | nil =>
    rcases h with ha | ⟨_, hm, _⟩
    · exact ha
    · cases hm
  | cons m ms ih =>
    apply ih
    rcases h with ha | ⟨x, hx, hxf⟩
    · left
      change (acc &&& m).testBit i = false
      simp [Nat.testBit_and, ha]
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · left
        change (acc &&& x).testBit i = false
        simp [Nat.testBit_and, hxf]
      · right
        exact ⟨x, hmem, hxf⟩

end PsiLowSieve

open Finset

namespace PsiLowPacked

def mask (w h : ℕ) : ℕ := ((2 ^ w) ^ h - 1) / (2 ^ w - 1)

def bit (v i : ℕ) : ℕ := (v.testBit i).toNat

def countSpec (v w h : ℕ) := ∑ j ∈ range h, bit v (w * j)

def momentSpec (v w h : ℕ) := ∑ j ∈ range h, j * bit v (w * j)

private def unpack (v lanes u u2 : ℕ) : ℕ × ℕ :=
  let z := Nat.mod (v &&& lanes) u2
  (Nat.mod z u, z / u)

def decode (v w h : ℕ) : ℕ × ℕ :=
  let u := 2 ^ w - 1
  unpack v (mask w h) u (u ^ 2)

private theorem mask_sum {w : ℕ} (hw : 0 < w) (h : ℕ) :
    mask w h = ∑ j ∈ range h, (2 ^ w) ^ j := by
  exact (Nat.geomSum_eq (by exact Nat.one_lt_two_pow hw.ne' : 1 < 2 ^ w) h).symm

private theorem mask_lt {w : ℕ} (hw : 0 < w) (h : ℕ) : mask w h < 2 ^ (w * h) := by
  rw [mask_sum hw, pow_mul]
  exact Nat.geomSum_lt (Nat.one_lt_two_pow hw.ne') (fun _ hj => mem_range.mp hj)

private theorem packed_add {w : ℕ} (hw : 0 < w) (h v : ℕ) :
    (v &&& mask w (h + 1)) = (v &&& mask w h) + 2 ^ (w * h) * bit v (w * h) := by
  let d := 2 ^ (w * h)
  have hd : 0 < d := by dsimp [d]; positivity
  have sm : mask w (h + 1) = mask w h + d := by
    rw [mask_sum hw, mask_sum hw, sum_range_succ, ← pow_mul]
  have hm : mask w h < d := mask_lt hw h
  have hlow : HMod.hMod (v &&& mask w (h + 1)) d = v &&& mask w h := by
    dsimp [d]
    rw [Nat.and_mod_two_pow, sm]
    change (HMod.hMod v d &&& HMod.hMod (mask w h + d) d) = _
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    have re := Nat.and_mod_two_pow (a := v) (b := mask w h) (n := w * h)
    have lt : v &&& mask w h < d := Nat.and_le_right.trans_lt hm
    change HMod.hMod (v &&& mask w h) d = (HMod.hMod v d &&& HMod.hMod (mask w h) d) at re
    rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt lt] at re
    exact re.symm
  have hhigh : (v &&& mask w (h + 1)) / d = bit v (w * h) := by
    dsimp [d]
    rw [Nat.and_div_two_pow, sm]
    change (v / d &&& ((mask w h + d) / d)) = _
    rw [Nat.add_div_right _ hd, Nat.div_eq_of_lt hm]
    simp [bit, Nat.toNat_testBit, d]
  calc
    _ = HMod.hMod (v &&& mask w (h + 1)) d + d * ((v &&& mask w (h + 1)) / d) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [hlow, hhigh]

private theorem pow_lift (u j : ℕ) : ∃ t : ℕ, (1 + u) ^ j = 1 + u * j + u ^ 2 * t := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨j + t * (1 + u), ?_⟩
    rw [pow_succ, ht]
    ring

private theorem packed_lift {w : ℕ} (hw : 0 < w) (h v : ℕ) :
    ∃ t : ℕ, (v &&& mask w h) = countSpec v w h + (2 ^ w - 1) * momentSpec v w h + (2 ^ w - 1) ^ 2 * t := by
  induction h with
  | zero => exact ⟨0, by simp [mask, countSpec, momentSpec]⟩
  | succ h ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := pow_lift (2 ^ w - 1) h
    have hb : 1 + (2 ^ w - 1) = 2 ^ w := by have := Nat.one_lt_two_pow hw.ne'; omega
    rw [hb, ← pow_mul] at hs
    refine ⟨t + s * bit v (w * h), ?_⟩
    rw [packed_add hw, ht, hs]
    simp only [countSpec, momentSpec, sum_range_succ]
    ring

theorem decode_eq {w h v : ℕ} (hw : 0 < w) (hc : countSpec v w h < 2 ^ w - 1)
    (hm : momentSpec v w h < 2 ^ w - 1) :
    decode v w h = (countSpec v w h, momentSpec v w h) := by
  obtain ⟨t, ht⟩ := packed_lift hw h v
  let u := 2 ^ w - 1
  let c := countSpec v w h
  let m := momentSpec v w h
  change c < u at hc
  change m < u at hm
  change (v &&& mask w h) = c + u * m + u ^ 2 * t at ht
  have hu : 0 < u := by omega
  have hs : c + u * m < u ^ 2 := by
    calc
      c + u * m < u + u * m := Nat.add_lt_add_right hc _
      _ = u * (m + 1) := by ring
      _ ≤ u * u := Nat.mul_le_mul_left _ hm
      _ = u ^ 2 := by ring
  change (HMod.hMod (HMod.hMod (v &&& mask w h) (u ^ 2)) u, HMod.hMod (v &&& mask w h) (u ^ 2) / u) = _
  rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hc, Nat.add_mul_div_left _ _ hu, Nat.div_eq_of_lt hc, zero_add]

private theorem bit_le (v i : ℕ) : bit v i ≤ 1 := by
  unfold bit
  cases v.testBit i <;> decide

private theorem count_le (v w h : ℕ) : countSpec v w h ≤ h := by
  calc
    _ ≤ ∑ _j ∈ range h, 1 := sum_le_sum (fun j _ => bit_le v (w * j))
    _ = _ := by simp

private theorem moment_le (v w h : ℕ) : momentSpec v w h ≤ h * h := by
  calc
    _ ≤ ∑ _j ∈ range h, h := by
      apply sum_le_sum
      intro j hj
      exact (Nat.mul_le_mul_left j (bit_le v (w * j))).trans (by simpa using (mem_range.mp hj).le)
    _ = _ := by simp

private theorem range_grid (f : ℕ → ℕ) (w h : ℕ) :
    ∑ i ∈ range (w * h), f i = ∑ r ∈ range w, ∑ j ∈ range h, f (w * j + r) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]

def block (v w h : ℕ) : ℕ × ℕ :=
  let lanes := mask w h
  let u := 2 ^ w - 1
  let u2 := u ^ 2
  (List.range w).foldl (fun acc r =>
    let cm := unpack (v >>> r) lanes u u2
    (acc.1 + cm.1, acc.2 + r * cm.1 + w * cm.2)) (0, 0)

private theorem fold_pair (f g : ℕ → ℕ) (w : ℕ) (c m : ℕ) :
    (List.range w).foldl (fun (acc : ℕ × ℕ) r => (acc.1 + f r, acc.2 + g r)) (c, m) =
    (c + ∑ r ∈ range w, f r, m + ∑ r ∈ range w, g r) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ, List.foldl_append]
    simp [ih, sum_range_succ, Nat.add_assoc]

theorem block_eq (v w h : ℕ) (hw : 0 < w) (hc : h < 2 ^ w - 1) (hm : h * h < 2 ^ w - 1) :
    block v w h = (∑ i ∈ range (w * h), bit v i, ∑ i ∈ range (w * h), i * bit v i) := by
  have spec (r : ℕ) := decode_eq (v := v >>> r) hw ((count_le _ _ _).trans_lt hc) ((moment_le _ _ _).trans_lt hm)
  change (List.range w).foldl (fun acc r => (acc.1 + (decode (v >>> r) w h).1,
    acc.2 + r * (decode (v >>> r) w h).1 + w * (decode (v >>> r) w h).2)) (0, 0) = _
  simp_rw [spec]
  simp only [Nat.add_assoc]
  rw [fold_pair, range_grid (fun i => bit v i), range_grid (fun i => i * bit v i)]
  simp only [Nat.zero_add, Prod.mk.injEq]
  constructor
  · simp [countSpec, bit, Nat.testBit_shiftRight, Nat.add_comm]
  · apply sum_congr rfl
    intro r _
    simp only [countSpec, momentSpec, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [bit, Nat.testBit_shiftRight, Nat.add_comm r (w * j)]
    ring

end PsiLowPacked

namespace PsiLowLog

abbrev D : ℕ := 10 ^ 15

theorem log_step_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (b - a) / (a + b) ≤ Real.log b - Real.log a := by
  let f : ℝ → ℝ := fun x => Real.log x - Real.log a - 2 * (x - a) / (x + a)
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt f ((x - a) ^ 2 / (x * (x + a) ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hxa : x + a ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => Real.log t - Real.log a) x⁻¹ x :=
      (Real.hasDerivAt_log hx0.ne').sub_const (Real.log a)
    have h2 : HasDerivAt (fun t : ℝ => 2 * (t - a)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ => t + a) 1 x := by
      simpa using (hasDerivAt_id x).add_const a
    have hq := h2.div h3 hxa
    convert h1.sub hq using 1
    field_simp [hx0.ne', hxa]
    ring
  have hmono : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hx0 : 0 < x := ha.trans_le hx'.1
      positivity
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [f] at hle
  simp only [sub_self, mul_zero, zero_div] at hle
  rw [add_comm a b]
  linarith

def nextU (a b u : ℕ) : ℕ := u + (2 * D * (b - a)) / (a + b)

theorem nextU_le {a b u : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hu : (u : ℝ) / D ≤ Real.log a) :
    (nextU a b u : ℝ) / D ≤ Real.log b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hba : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hden : (0 : ℝ) < (a + b : ℕ) := by exact_mod_cast (by omega : 0 < a + b)
  let q := (2 * D * (b - a)) / (a + b)
  have hq : (q : ℝ) ≤ ((2 * D * (b - a) : ℕ) : ℝ) / ((a + b : ℕ) : ℝ) := by
    apply (le_div_iff₀ hden).mpr
    exact_mod_cast Nat.div_mul_le_self (2 * D * (b - a)) (a + b)
  have hstep : (q : ℝ) / D ≤ 2 * ((b : ℝ) - a) / ((a : ℝ) + b) := by
    have hD : (0 : ℝ) < D := by norm_num [D]
    rw [div_le_iff₀ hD]
    refine hq.trans_eq ?_
    push_cast [Nat.cast_sub hab]
    ring
  have hlog := log_step_lower ha' hba
  change ((u + q : ℕ) : ℝ) / D ≤ Real.log b
  rw [Nat.cast_add, add_div]
  linarith only [hu, hstep, hlog]

end PsiLowLog

namespace PsiLowCell

open Finset

noncomputable def T (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter Nat.Prime, Real.log p

theorem theta_eq_T (x : ℝ) : Chebyshev.theta x = T (⌊x⌋₊ + 1) := by
  rw [Chebyshev.theta_eq_sum_Icc, T]
  congr 2
  ext p
  simp

theorem T_mono : Monotone T := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.range_mono hab))
  intro p hp _
  exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

theorem T_le_theta {x : ℝ} {a : ℕ} (h : (a : ℝ) ≤ x) :
    T a ≤ Chebyshev.theta x := by
  rw [theta_eq_T]
  exact T_mono (Nat.le_succ_of_le (Nat.le_floor h))

private theorem tangentLow {a y b : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b) :
    Real.log a + (y - a) / b ≤ Real.log y := by
  have hy : 0 < y := ha.trans_le hay
  have h := Real.log_le_sub_one_of_pos (div_pos ha hy)
  rw [Real.log_div ha.ne' hy.ne'] at h
  have hsub : (y - a) / b ≤ (y - a) / y :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hay) hy hyb
  have h1 : 1 - a / y = (y - a) / y := by field_simp
  linarith

theorem T_ge_tangent (a b s v c j : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (honly : ∀ i < b - a, v.testBit (s + i) = true → Nat.Prime (a + i))
    (hc : c = ∑ i ∈ range (b - a), (v.testBit (s + i)).toNat)
    (hj : j = ∑ i ∈ range (b - a), i * (v.testBit (s + i)).toNat) :
    T a + (c : ℝ) * Real.log a + (j : ℝ) / b ≤ T b := by
  let g := fun i : ℕ => ((v.testBit (s + i)).toNat : ℝ)
  have hc' : (c : ℝ) = ∑ i ∈ range (b - a), g i := by rw [hc]; simp [g]
  have hj' : (j : ℝ) = ∑ i ∈ range (b - a), (i : ℝ) * g i := by rw [hj]; simp [g]
  have hs : T b = T a + ∑ i ∈ range (b - a),
      (if Nat.Prime (a + i) then Real.log ((a + i : ℕ) : ℝ) else 0) := by
    unfold T
    simp only [sum_filter]
    have H := sum_range_add (fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0) a (b - a)
    rw [Nat.add_sub_of_le hab] at H
    exact H
  let f := fun i : ℕ => Real.log (a : ℝ) + (i : ℝ) / b
  have cell : ∑ i ∈ range (b - a), f i * g i ≤
      ∑ i ∈ range (b - a), (if Nat.Prime (a + i) then Real.log ((a + i : ℕ) : ℝ) else 0) := by
    apply sum_le_sum
    intro i hi
    have hlt : i < b - a := mem_range.mp hi
    cases hbit : v.testBit (s + i) with
    | false =>
      simp only [g, hbit, Bool.toNat_false, Nat.cast_zero, mul_zero]
      split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + i))
      · exact le_rfl
    | true =>
      have hp : Nat.Prime (a + i) := honly i hlt hbit
      rw [ite_eq_left hp]
      simp only [g, hbit, Bool.toNat_true, Nat.cast_one, mul_one, f]
      have htan := tangentLow (by exact_mod_cast ha : (0 : ℝ) < a)
        (by exact_mod_cast (Nat.le_add_right a i) : (a : ℝ) ≤ (a + i : ℕ))
        (by exact_mod_cast (by omega : a + i ≤ b) : ((a + i : ℕ) : ℝ) ≤ b)
      have hsub : ((a + i : ℕ) : ℝ) - (a : ℝ) = (i : ℝ) := by push_cast; ring
      rw [hsub] at htan
      exact htan
  have eqterm (i : ℕ) : f i * g i = Real.log (a : ℝ) * g i + ((i : ℝ) * g i) / b := by
    dsimp [f]; ring
  simp_rw [eqterm] at cell
  rw [sum_add_distrib, ← mul_sum, ← sum_div, ← hc', ← hj'] at cell
  rw [hs]
  linarith only [cell]

end PsiLowCell

namespace PsiLowPowers

open Finset

def unit : ℕ := 32000000

theorem pow2_log_le {p k : ℕ} (_hp : 0 < p) (hnat : 2 ^ k ≤ p ^ 32) :
    ((693147 * k : ℕ) : ℝ) / unit ≤ Real.log (p : ℝ) := by
  have hr : (2 : ℝ) ^ k ≤ (p : ℝ) ^ 32 := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hr
  rw [Real.log_pow, Real.log_pow] at hlog
  have hc : (693147 : ℝ) / 1000000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hscale := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) k)
  change ((693147 * k : ℕ) : ℝ) / 32000000 ≤ Real.log (p : ℝ)
  push_cast
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog, hscale]

theorem difference_eq (b : ℕ) :
    Chebyshev.psi b - Chebyshev.theta b =
      ∑ p ∈ b.sqrt.primesLE, (↑(Nat.log p b - 1) : ℝ) * Real.log p := by
  rw [Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sub_distrib]
  calc
    _ = ∑ p ∈ b.primesLE, (↑(Nat.log p b - 1) : ℝ) * Real.log p := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hpb, hpr⟩ := Nat.mem_primesLE.mp hp
      have hlog : 1 ≤ Nat.log p b := Nat.le_log_of_pow_le hpr.one_lt (by simpa using hpb)
      rw [Nat.cast_sub hlog, Nat.cast_one]
      ring
    _ = _ := by
      symm
      apply sum_subset (Nat.primesLE_mono (Nat.sqrt_le_self b))
      intro p hpb hps
      obtain ⟨hpb, hpr⟩ := Nat.mem_primesLE.mp hpb
      have hsq : b < p ^ 2 := by
        by_contra! hh
        exact hps (Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr hh, hpr⟩)
      have hlog := Nat.log_lt_of_lt_pow (Nat.ne_of_gt (hpr.pos.trans_le hpb)) hsq
      simp [Nat.sub_eq_zero_of_le (by omega : Nat.log p b ≤ 1)]

theorem difference_mono : Monotone (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) := by
  intro x y hxy
  simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply sum_le_sum_of_subset_of_nonneg
  · apply filter_subset_filter
    exact Ioc_subset_Ioc_right (Nat.floor_mono hxy)
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

private def wheel64 : ℕ := 117288381359406970983270

private theorem wheel64_eq : wheel64 = ∏ p ∈ (range 64).filter Nat.Prime, p := by decide +kernel

def isPrimeSmall (p : ℕ) : Bool :=
  if p < 64 then decide p.Prime else decide (p.Coprime wheel64)

theorem isPrimeSmall_sound {p : ℕ} (hlt : p < 4096) (h : isPrimeSmall p = true) :
    Nat.Prime p := by
  by_cases h64 : p < 64
  · simpa [isPrimeSmall, h64] using h
  · simp only [isPrimeSmall, h64, ite_false, decide_eq_true_eq] at h
    by_contra hnp
    have hp1 : p ≠ 1 := by omega
    have hp0 : 0 < p := by omega
    let q := p.minFac
    have hqp : q.Prime := Nat.minFac_prime hp1
    have hqsq : q * q ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self hp0 hnp
    have hq64 : q < 64 := by
      by_contra hge
      have : 64 * 64 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmem : q ∈ (range 64).filter Nat.Prime := mem_filter.mpr ⟨mem_range.mpr hq64, hqp⟩
    have hqw : q ∣ wheel64 := by
      rw [wheel64_eq]
      exact Finset.dvd_prod_of_mem _ hmem
    have hqg : q ∣ Nat.gcd p wheel64 := Nat.dvd_gcd (Nat.minFac_dvd p) hqw
    rw [h.gcd_eq_one] at hqg
    have := Nat.le_of_dvd (by decide) hqg
    have := hqp.two_le
    omega

theorem isPrimeSmall_of_prime {p : ℕ} (hp : Nat.Prime p) : isPrimeSmall p = true := by
  by_cases h64 : p < 64
  · simp [isPrimeSmall, h64, hp]
  · simp only [isPrimeSmall, h64, ite_false, decide_eq_true_eq]
    rw [wheel64_eq, Nat.coprime_prod_right_iff]
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    exact hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hq2.pos ((mem_range.mp hq1).trans_le (by omega)))

def logDown (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | n, f + 1 => if n < p then 0 else 1 + logDown p (n / p) f

theorem logDown_le_log {p : ℕ} (hp : 1 < p) (n f : ℕ) :
    logDown p n f ≤ Nat.log p n := by
  induction f generalizing n with
  | zero => simp [logDown]
  | succ f ih =>
    simp only [logDown]
    split_ifs with hlt
    · exact Nat.zero_le _
    · have hle : p ≤ n := Nat.le_of_not_lt hlt
      rw [Nat.log_of_one_lt_of_le hp hle]
      have := ih (n / p)
      omega

private theorem takeWhile_spec {α : Type*} (P : α → Bool) (xs : List α) :
    ∀ x ∈ xs.takeWhile P, x ∈ xs ∧ P x = true := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    intro x hx
    rw [List.takeWhile_cons] at hx
    split at hx
    · next hPa =>
      rw [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨by simp, hPa⟩
      · exact ⟨List.mem_cons_of_mem a (ih x hmem).1, (ih x hmem).2⟩
    · cases hx

private theorem fold_sum (f : ℕ × ℕ → ℕ) (xs : List (ℕ × ℕ)) (s : ℕ) :
    xs.foldl (fun a x => a + f x) s = s + (xs.map f).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

def listBound (l : ℕ) (table : List (ℕ × ℕ)) : ℕ :=
  693147 * (table.takeWhile (fun pk => decide (pk.1 * pk.1 ≤ l))).foldl
    (fun s pk => s + (logDown pk.1 l 24 - 1) * pk.2) 0

private theorem list_sum_le_finset_sum {l : ℕ} (xs : List (ℕ × ℕ))
    (hnd : (xs.map Prod.fst).Nodup)
    (hpr : ∀ pk ∈ xs, Nat.Prime pk.1 ∧ pk.1 * pk.1 ≤ l ∧ 2 ^ pk.2 ≤ pk.1 ^ 32) :
    ((693147 * (xs.map (fun pk => (logDown pk.1 l 24 - 1) * pk.2)).sum : ℕ) : ℝ) / unit ≤
      ∑ p ∈ (xs.map Prod.fst).toFinset, (↑(Nat.log p l - 1) : ℝ) * Real.log p := by
  induction xs with
  | nil => simp
  | cons pk xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.sum_cons, List.toFinset_cons] at hnd ⊢
    rw [Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1)]
    have hpk := hpr pk (by simp)
    have hih := ih hnd.2 (fun q hq => hpr q (List.mem_cons_of_mem pk hq))
    have hhead : ((693147 * ((logDown pk.1 l 24 - 1) * pk.2) : ℕ) : ℝ) / unit ≤
        (↑(Nat.log pk.1 l - 1) : ℝ) * Real.log pk.1 := by
      have hld : (↑(logDown pk.1 l 24 - 1) : ℝ) ≤ (↑(Nat.log pk.1 l - 1) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right (logDown_le_log hpk.1.one_lt l 24) 1
      have hlw := pow2_log_le hpk.1.pos hpk.2.2
      have hmul := mul_le_mul hld hlw (by positivity) (Nat.cast_nonneg _)
      refine le_trans (le_of_eq ?_) hmul
      push_cast
      ring
    have hsplit :
        ((693147 * ((logDown pk.1 l 24 - 1) * pk.2 +
          (xs.map (fun pk => (logDown pk.1 l 24 - 1) * pk.2)).sum) : ℕ) : ℝ) / unit =
        ((693147 * ((logDown pk.1 l 24 - 1) * pk.2) : ℕ) : ℝ) / unit +
        ((693147 * (xs.map (fun pk => (logDown pk.1 l 24 - 1) * pk.2)).sum : ℕ) : ℝ) / unit := by
      push_cast
      ring
    rw [hsplit]
    exact add_le_add hhead hih

theorem listBound_le_diff {l : ℕ} {x : ℝ} (hlx : (l : ℝ) ≤ x)
    (table : List (ℕ × ℕ))
    (hnd : (table.map Prod.fst).Nodup)
    (hpr : ∀ pk ∈ table, Nat.Prime pk.1 ∧ 2 ^ pk.2 ≤ pk.1 ^ 32) :
    (listBound l table : ℝ) / unit ≤ Chebyshev.psi x - Chebyshev.theta x := by
  apply le_trans _ (difference_mono hlx)
  dsimp only
  rw [difference_eq]
  let sub := table.takeWhile (fun pk => decide (pk.1 * pk.1 ≤ l))
  have hsub_nd : (sub.map Prod.fst).Nodup := by
    have hsublist : sub.Sublist table := List.takeWhile_sublist _
    exact hnd.sublist (hsublist.map Prod.fst)
  have hsub_pr : ∀ pk ∈ sub, Nat.Prime pk.1 ∧ pk.1 * pk.1 ≤ l ∧ 2 ^ pk.2 ≤ pk.1 ^ 32 := by
    intro pk hpk
    have hsp := takeWhile_spec (fun q : ℕ × ℕ => decide (q.1 * q.1 ≤ l)) table pk hpk
    have hp := hpr pk hsp.1
    exact ⟨hp.1, of_decide_eq_true hsp.2, hp.2⟩
  have hbound : listBound l table = 693147 * (sub.map (fun pk => (logDown pk.1 l 24 - 1) * pk.2)).sum := by
    rw [listBound, fold_sum, Nat.zero_add]
  rw [hbound]
  refine (list_sum_le_finset_sum sub hsub_nd hsub_pr).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨pk, hpk, rfl⟩ := hp
    have h := hsub_pr pk hpk
    exact Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (by simpa [sq] using h.2.1), h.1⟩
  · intro p hp _
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))

end PsiLowPowers

namespace PsiLowState

open PsiLowCell PsiLowLog

abbrev unit : ℕ := PsiLowPowers.unit

structure St where
  a : ℕ
  s : ℕ
  u : ℕ

deriving instance DecidableEq for St

def step (q : St) (h c j : ℕ) : St :=
  let b := q.a + h
  ⟨b, q.s + c * q.u + (D * j) / b, nextU q.a b q.u⟩

def good (q : St) (h K : ℕ) : Bool :=
  decide (q.a + h ≤ 10 ^ 6 ∨ unit * D * (q.a + h) ≤ unit * q.s + D * K + (unit * D * 94 * q.a.sqrt) / 100)

structure Valid (q : St) : Prop where
  start : 3163 ≤ q.a
  mass : (q.s : ℝ) / D ≤ T q.a
  logLower : (q.u : ℝ) / D ≤ Real.log q.a

def Cover (q : St) : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ (6 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (7 : ℕ) → x < (q.a : ℝ) →
    -(0.94 * √x) ≤ Chebyshev.psi x - x

theorem step_of_bits (q : St) (h c j K s v : ℕ) (hv : Valid q) (hc : Cover q)
    (hg : good q h K = true)
    (honly : ∀ i < h, v.testBit (s + i) = true → Nat.Prime (q.a + i))
    (hcount : c = ∑ i ∈ Finset.range h, (v.testBit (s + i)).toNat)
    (hmom : j = ∑ i ∈ Finset.range h, i * (v.testBit (s + i)).toNat)
    (herr : ∀ x : ℝ, (q.a : ℝ) ≤ x → (K : ℝ) / unit ≤ Chebyshev.psi x - Chebyshev.theta x) :
    Valid (step q h c j) ∧ Cover (step q h c j) := by
  let b := q.a + h
  let t := step q h c j
  have ha0 : 0 < q.a := by have := hv.start; omega
  have hab : q.a ≤ b := Nat.le_add_right _ _
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hU : (t.u : ℝ) / D ≤ Real.log (b : ℝ) := nextU_le ha0 hab hv.logLower
  have hT : T q.a + (c : ℝ) * Real.log (q.a : ℝ) + (j : ℝ) / b ≤ T b :=
    T_ge_tangent q.a b s v c j ha0 hab (by simpa [b] using honly) (by simpa [b] using hcount) (by simpa [b] using hmom)
  have hqdiv : (((D * j) / b : ℕ) : ℝ) / D ≤ (j : ℝ) / b := by
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
    have hD : (0 : ℝ) < D := by norm_num [D]
    have h1 : (((D * j) / b : ℕ) : ℝ) ≤ ((D * j : ℕ) : ℝ) / b := by
      apply (le_div_iff₀ hbR).mpr
      exact_mod_cast Nat.div_mul_le_self (D * j) b
    rw [div_le_iff₀ hD]
    refine h1.trans_eq ?_
    push_cast
    ring
  have hs : (t.s : ℝ) / D ≤ T b := by
    have hcast : (t.s : ℝ) / D = (q.s : ℝ) / D + (c : ℝ) * ((q.u : ℝ) / D) + (((D * j) / b : ℕ) : ℝ) / D := by
      change ((q.s + c * q.u + (D * j) / b : ℕ) : ℝ) / D = _
      push_cast
      ring
    rw [hcast]
    have hcu : (c : ℝ) * ((q.u : ℝ) / D) ≤ (c : ℝ) * Real.log (q.a : ℝ) :=
      mul_le_mul_of_nonneg_left hv.logLower (Nat.cast_nonneg _)
    linarith only [hv.mass, hcu, hqdiv, hT]
  refine ⟨⟨hv.start.trans hab, hs, hU⟩, ?_⟩
  intro x hx hxhi hxb
  by_cases hxa : x < (q.a : ℝ)
  · exact hc x hx hxhi hxa
  have hax : (q.a : ℝ) ≤ x := le_of_not_gt hxa
  have hxb' : x < (b : ℝ) := hxb
  have hnot : ¬ b ≤ 10 ^ 6 := by
    intro hbad
    have bad : (b : ℝ) ≤ (10 : ℝ) ^ (6 : ℕ) := by exact_mod_cast hbad
    linarith only [bad, hxb', hx]
  have hgood : unit * D * b ≤ unit * q.s + D * K + (unit * D * 94 * q.a.sqrt) / 100 :=
    (of_decide_eq_true hg).resolve_left hnot
  have hcast : (unit : ℝ) * D * b ≤ (unit : ℝ) * q.s + (D : ℝ) * K + (((unit * D * 94 * q.a.sqrt) / 100 : ℕ) : ℝ) := by
    exact_mod_cast hgood
  have hdiv : (((unit * D * 94 * q.a.sqrt) / 100 : ℕ) : ℝ) ≤ (unit : ℝ) * D * 94 * q.a.sqrt / 100 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
    exact_mod_cast Nat.div_mul_le_self (unit * D * 94 * q.a.sqrt) 100
  have haRoot : ((q.a.sqrt : ℕ) : ℝ) ≤ Real.sqrt x :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hax)
  have he := herr x hax
  have ht := hv.mass.trans (T_le_theta hax)
  norm_num [D, unit, PsiLowPowers.unit] at hcast hdiv he ht ⊢
  linarith only [hcast, hdiv, haRoot, he, ht, hxb']

end PsiLowState

namespace PsiLowSeed

open Finset PsiLowPowers PsiLowCell PsiLowState PsiLowLog

private def factor (p : ℕ) : ℕ := if isPrimeSmall p then p else 1

private def mult : ℕ → ℕ → ℕ
  | 0, a => factor a
  | k + 1, a => mult k a * mult k (a + 2 ^ k)

private theorem mult_spec (k a : ℕ) :
    mult k a = ∏ i ∈ range (2 ^ k), factor (a + i) := by
  induction k generalizing a with
  | zero => simp [mult]
  | succ k ih =>
    simp only [mult, ih, pow_succ, Nat.mul_two, prod_range_add, Nat.add_assoc]

private theorem prod_lower (k : ℕ) (h : 2 ^ k ≤ ∏ i ∈ range 4096, factor i) :
    (k : ℝ) * Real.log 2 ≤ T 4096 := by
  let P := (range 4096).filter Nat.Prime
  have hz : ∀ p ∈ P, (0 : ℝ) < p := fun p hp => Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  have hh : 2 ^ k ≤ ∏ p ∈ P, p := by
    refine le_trans h ?_
    rw [show P = (range 4096).filter Nat.Prime from rfl, Finset.prod_filter]
    apply Finset.prod_le_prod
    intro i hi
    have hlt : i < 4096 := mem_range.mp hi
    by_cases hp : i.Prime
    · simp only [ite_eq_left hp, factor]
      split_ifs
      · exact le_rfl
      · exact hp.one_le
    · simp only [ite_eq_right hp, factor]
      split_ifs with hs
      · exact absurd (isPrimeSmall_sound hlt hs) hp
      · exact le_rfl
  have hh' : (2 : ℝ) ^ k ≤ ∏ p ∈ P, (p : ℝ) := by
    have hnat := (Nat.cast_le (α := ℝ)).mpr hh
    simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using hnat
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hh'
  rw [Real.log_prod (fun p hp => (hz p hp).ne'), Real.log_pow] at hl
  exact hl

private theorem seed_cap : (2 ^ 128 : ℕ) ^ 45 * 2 ^ 50 ≤ mult 12 0 := by decide +kernel

def q0 : St := ⟨4096, 4027185117543000000, 8317766163600000⟩

theorem seed : Valid q0 ∧ Cover q0 := by
  have hprod : 2 ^ 5810 ≤ ∏ i ∈ range 4096, factor i := by
    have hm : mult 12 0 = ∏ i ∈ range 4096, factor i := by
      have h12 : (2 : ℕ) ^ 12 = 4096 := by decide
      simpa only [zero_add, h12] using mult_spec 12 0
    rw [← hm]
    refine le_trans ?_ seed_cap
    rw [← pow_mul, ← pow_add, show 128 * 45 + 50 = 5810 by decide]
  have hT : (5810 : ℝ) * Real.log 2 ≤ T 4096 := prod_lower 5810 hprod
  refine ⟨⟨by decide, ?_, ?_⟩, ?_⟩
  · refine le_trans ?_ hT
    norm_num only [q0, D, Nat.cast_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  · rw [show ((q0.a : ℕ) : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num [q0], Real.log_pow]
    norm_num only [q0, D, Nat.cast_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  · intro x hx _ hy
    change x < (4096 : ℝ) at hy
    norm_num at hx
    linarith only [hx, hy]

end PsiLowSeed

namespace PsiLowWalk

open PsiLowSieve PsiLowPacked PsiLowPowers PsiLowState

abbrev width : ℕ := 262144

private def power (i : ℕ) : ℕ :=
  ((2 ^ 128 : ℕ) ^ 128) ^ (i / 16384) * (2 ^ 128) ^ ((HMod.hMod i 16384) / 128) *
    2 ^ (HMod.hMod (HMod.hMod i 16384) 128)

private theorem power_eq (i : ℕ) : power i = 2 ^ i := by
  simp only [power, ← pow_mul, ← pow_add]
  apply congrArg (fun j : ℕ => 2 ^ j)
  have h := Nat.div_add_mod i 16384
  have g := Nat.div_add_mod (HMod.hMod i 16384) 128
  omega

private def prep (d : ℕ) : ℕ × ℕ :=
  (d, (power (d * (2 + width / d)) - 1) / (power d - 1) * (power d - 2))

private theorem prep_eq (d : ℕ) : (prep d).2 = prepMask width d := by
  simp [prep, prepMask, power_eq, pp_eq]

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a < b) && isStrictSorted (b :: xs)

private theorem isStrictSorted_pairwise (xs : List ℕ) (h : isStrictSorted xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
      rw [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact h.1
      · exact h.1.trans (hpw.1 x hmem)

set_option maxRecDepth 8192 in
private def ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137]

set_option maxRecDepth 16384 in
private theorem ds_eq : ds = (List.range 3163).filter isPrimeSmall := by decide +kernel

set_option maxRecDepth 8192 in
private theorem ds_sorted_bool : isStrictSorted ds = true := by decide +kernel

private theorem ds_sorted_lt : ds.Pairwise (· < ·) :=
  isStrictSorted_pairwise ds ds_sorted_bool

private theorem ds_nodup : ds.Nodup :=
  ds_sorted_lt.imp (fun h => Nat.ne_of_lt h)

private theorem ds_sorted : ds.Pairwise (· ≤ ·) :=
  ds_sorted_lt.imp (fun h => Nat.le_of_lt h)

private theorem ds_prime : ∀ p ∈ ds, Nat.Prime p := by
  intro p hp
  rw [ds_eq, List.mem_filter, List.mem_range] at hp
  exact isPrimeSmall_sound (by omega) hp.2

private theorem prime_mem_ds {p : ℕ} (hle : p ≤ 3162) (hp : Nat.Prime p) : p ∈ ds := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  exact ⟨by omega, isPrimeSmall_of_prime hp⟩

private theorem mem_takeWhile_of_sorted {xs : List ℕ} {B x : ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hx : x ∈ xs) (hB : x * x ≤ B) :
    x ∈ xs.takeWhile (fun d => decide (d * d ≤ B)) := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    rw [List.pairwise_cons] at hs
    rw [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · simp [hB]
    · have ha : a ≤ x := hs.1 x hmem
      have haB : a * a ≤ B := (Nat.mul_le_mul ha ha).trans hB
      simp [haB, ih hs.2 hmem]

private def masks := ds.map prep

set_option maxRecDepth 8192 in
private def lowTableLit : List (ℕ × ℕ) := [(2, 32), (3, 50), (5, 74), (7, 89), (11, 110), (13, 118), (17, 130), (19, 135), (23, 144), (29, 155), (31, 158), (37, 166), (41, 171), (43, 173), (47, 177), (53, 183), (59, 188), (61, 189), (67, 194), (71, 196), (73, 198), (79, 201), (83, 204), (89, 207), (97, 211), (101, 213), (103, 213), (107, 215), (109, 216), (113, 218), (127, 223), (131, 225), (137, 227), (139, 227), (149, 231), (151, 231), (157, 233), (163, 235), (167, 236), (173, 237), (179, 239), (181, 239), (191, 242), (193, 242), (197, 243), (199, 244), (211, 247), (223, 249), (227, 250), (229, 250), (233, 251), (239, 252), (241, 253), (251, 255), (257, 256), (263, 257), (269, 258), (271, 258), (277, 259), (281, 260), (283, 260), (293, 262), (307, 264), (311, 264), (313, 265), (317, 265), (331, 267), (337, 268), (347, 270), (349, 270), (353, 270), (359, 271), (367, 272), (373, 273), (379, 274), (383, 274), (389, 275), (397, 276), (401, 276), (409, 277), (419, 278), (421, 278), (431, 280), (433, 280), (439, 280), (443, 281), (449, 281), (457, 282), (461, 283), (463, 283), (467, 283), (479, 284), (487, 285), (491, 286), (499, 286), (503, 287), (509, 287), (521, 288), (523, 288), (541, 290), (547, 291), (557, 291), (563, 292), (569, 292), (571, 293), (577, 293), (587, 294), (593, 294), (599, 295), (601, 295), (607, 295), (613, 296), (617, 296), (619, 296), (631, 297), (641, 298), (643, 298), (647, 298), (653, 299), (659, 299), (661, 299), (673, 300), (677, 300), (683, 301), (691, 301), (701, 302), (709, 303), (719, 303), (727, 304), (733, 304), (739, 304), (743, 305), (751, 305), (757, 306), (761, 306), (769, 306), (773, 307), (787, 307), (797, 308), (809, 309), (811, 309), (821, 309), (823, 309), (827, 310), (829, 310), (839, 310), (853, 311), (857, 311), (859, 311), (863, 312), (877, 312), (881, 313), (883, 313), (887, 313), (907, 314), (911, 314), (919, 315), (929, 315), (937, 315), (941, 316), (947, 316), (953, 316), (967, 317), (971, 317), (977, 317), (983, 318), (991, 318), (997, 318), (1009, 319), (1013, 319), (1019, 319), (1021, 319), (1031, 320), (1033, 320), (1039, 320), (1049, 321), (1051, 321), (1061, 321), (1063, 321), (1069, 321), (1087, 322), (1091, 322), (1093, 323), (1097, 323), (1103, 323), (1109, 323), (1117, 324), (1123, 324), (1129, 324), (1151, 325), (1153, 325), (1163, 325), (1171, 326), (1181, 326), (1187, 326), (1193, 327), (1201, 327), (1213, 327), (1217, 327), (1223, 328), (1229, 328), (1231, 328), (1237, 328), (1249, 329), (1259, 329), (1277, 330), (1279, 330), (1283, 330), (1289, 330), (1291, 330), (1297, 330), (1301, 331), (1303, 331), (1307, 331), (1319, 331), (1321, 331), (1327, 331), (1361, 333), (1367, 333), (1373, 333), (1381, 333), (1399, 334), (1409, 334), (1423, 335), (1427, 335), (1429, 335), (1433, 335), (1439, 335), (1447, 335), (1451, 336), (1453, 336), (1459, 336), (1471, 336), (1481, 337), (1483, 337), (1487, 337), (1489, 337), (1493, 337), (1499, 337), (1511, 337), (1523, 338), (1531, 338), (1543, 338), (1549, 339), (1553, 339), (1559, 339), (1567, 339), (1571, 339), (1579, 339), (1583, 340), (1597, 340), (1601, 340), (1607, 340), (1609, 340), (1613, 340), (1619, 341), (1621, 341), (1627, 341), (1637, 341), (1657, 342), (1663, 342), (1667, 342), (1669, 342), (1693, 343), (1697, 343), (1699, 343), (1709, 343), (1721, 343), (1723, 344), (1733, 344), (1741, 344), (1747, 344), (1753, 344), (1759, 344), (1777, 345), (1783, 345), (1787, 345), (1789, 345), (1801, 346), (1811, 346), (1823, 346), (1831, 346), (1847, 347), (1861, 347), (1867, 347), (1871, 347), (1873, 347), (1877, 347), (1879, 348), (1889, 348), (1901, 348), (1907, 348), (1913, 348), (1931, 349), (1933, 349), (1949, 349), (1951, 349), (1973, 350), (1979, 350), (1987, 350), (1993, 350), (1997, 350), (1999, 350), (2003, 350), (2011, 351), (2017, 351), (2027, 351), (2029, 351), (2039, 351), (2053, 352), (2063, 352), (2069, 352), (2081, 352), (2083, 352), (2087, 352), (2089, 352), (2099, 353), (2111, 353), (2113, 353), (2129, 353), (2131, 353), (2137, 353), (2141, 354), (2143, 354), (2153, 354), (2161, 354), (2179, 354), (2203, 355), (2207, 355), (2213, 355), (2221, 355), (2237, 356), (2239, 356), (2243, 356), (2251, 356), (2267, 356), (2269, 356), (2273, 356), (2281, 356), (2287, 357), (2293, 357), (2297, 357), (2309, 357), (2311, 357), (2333, 358), (2339, 358), (2341, 358), (2347, 358), (2351, 358), (2357, 358), (2371, 358), (2377, 358), (2381, 358), (2383, 358), (2389, 359), (2393, 359), (2399, 359), (2411, 359), (2417, 359), (2423, 359), (2437, 360), (2441, 360), (2447, 360), (2459, 360), (2467, 360), (2473, 360), (2477, 360), (2503, 361), (2521, 361), (2531, 361), (2539, 361), (2543, 361), (2549, 362), (2551, 362), (2557, 362), (2579, 362), (2591, 362), (2593, 362), (2609, 363), (2617, 363), (2621, 363), (2633, 363), (2647, 363), (2657, 364), (2659, 364), (2663, 364), (2671, 364), (2677, 364), (2683, 364), (2687, 364), (2689, 364), (2693, 364), (2699, 364), (2707, 364), (2711, 364), (2713, 364), (2719, 365), (2729, 365), (2731, 365), (2741, 365), (2749, 365), (2753, 365), (2767, 365), (2777, 366), (2789, 366), (2791, 366), (2797, 366), (2801, 366), (2803, 366), (2819, 366), (2833, 366), (2837, 367), (2843, 367), (2851, 367), (2857, 367), (2861, 367), (2879, 367), (2887, 367), (2897, 368), (2903, 368), (2909, 368), (2917, 368), (2927, 368), (2939, 368), (2953, 368), (2957, 368), (2963, 369), (2969, 369), (2971, 369), (2999, 369), (3001, 369), (3011, 369), (3019, 369), (3023, 369), (3037, 370), (3041, 370), (3049, 370), (3061, 370), (3067, 370), (3079, 370), (3083, 370), (3089, 370), (3109, 371), (3119, 371), (3121, 371), (3137, 371)]

set_option maxRecDepth 8192 in
private theorem lowTableLit_fst : lowTableLit.map Prod.fst = ds := by decide +kernel

set_option maxRecDepth 16384 in
private theorem lowTableLit_pow :
    lowTableLit.all (fun pk => decide (2 ^ pk.2 ≤ pk.1 ^ 32)) = true := by decide +kernel

private theorem lowTableLit_valid :
    ∀ pk ∈ lowTableLit, Nat.Prime pk.1 ∧ 2 ^ pk.2 ≤ pk.1 ^ 32 := by
  intro pk hpk
  have h1 : pk.1 ∈ ds := by
    rw [← lowTableLit_fst]
    exact List.mem_map.mpr ⟨pk, hpk, rfl⟩
  have h2 := List.all_eq_true.mp lowTableLit_pow pk hpk
  exact ⟨ds_prime pk.1 h1, of_decide_eq_true h2⟩

private def seg (l : ℕ) :=
  let selected := masks.takeWhile (fun p => decide (p.1 * p.1 ≤ l + width))
  selected.foldl (fun acc p => Nat.land acc (p.2 >>> Nat.mod l p.1)) (power width - 1)

private theorem seg_bit_prime {l i : ℕ} (hl : 3163 ≤ l) (hi : i < width)
    (hlt : l + i < 10004569) (hbit : (seg l).testBit i = true) :
    Nat.Prime (l + i) := by
  by_contra hnp
  let p := (l + i).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : l + i ≠ 1)
  have hpsq : p * p ≤ l + i := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < l + i) hnp
  have hp3162 : p ≤ 3162 := by
    by_contra hge
    have : 3163 * 3163 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp_mem : p ∈ ds := prime_mem_ds hp3162 hp
  let used := ds.takeWhile (fun d => decide (d * d ≤ l + width))
  have hp_used : p ∈ used := mem_takeWhile_of_sorted ds_sorted hp_mem (by omega)
  have hfalse : ((used.map (fun d => prepMask width d >>> Nat.mod l d)).foldl
      Nat.land (power width - 1)).testBit i = false := by
    apply fold_land_false
    right
    refine ⟨prepMask width p >>> Nat.mod l p, List.mem_map.mpr ⟨p, hp_used, rfl⟩, ?_⟩
    exact prepMask_dvd_bit width l i p hi hp.two_le (Nat.minFac_dvd (l + i))
  have heq : seg l = (used.map (fun d => prepMask width d >>> Nat.mod l d)).foldl
      Nat.land (power width - 1) := by
    simp only [seg, masks, used, List.takeWhile_map, List.foldl_map, Function.comp_def,
      prep, prepMask, power_eq, pp_eq]
  rw [heq] at hbit
  rw [hfalse] at hbit
  cases hbit

private def window (v s h : ℕ) : ℕ :=
  (v >>> s) &&& (power h - 1)

private theorem window_bit {v s i h : ℕ} (hi : i < h) :
    (window v s h).testBit i = v.testBit (s + i) := by
  simp [window, power_eq, Nat.testBit_shiftRight, hi]

private def walk (v rows K : ℕ) : ℕ → ℕ → St → Option St
  | 0, _, q => some q
  | n + 1, s, q =>
    let h := 16 * rows
    let cm := block (window v s h) 16 rows
    if good q h K then walk v rows K n (s + h) (step q h cm.1 cm.2) else none

def Inv (q : St) : Prop := Valid q ∧ Cover q

private theorem walk_sound {l rows K : ℕ} (hl : 3163 ≤ l) (hc : rows < 2 ^ 16 - 1)
    (hm : rows * rows < 2 ^ 16 - 1) (n s : ℕ) (q t : St) (he : q.a = l + s)
    (hq : Inv q) (hw : s + 16 * rows * n ≤ width) (htop : q.a + 16 * rows * n ≤ 10004569)
    (herr : ∀ x : ℝ, (l : ℝ) ≤ x → (K : ℝ) / PsiLowState.unit ≤ Chebyshev.psi x - Chebyshev.theta x)
    (hr : walk (seg l) rows K n s q = some t) : Inv t := by
  induction n generalizing s q with
  | zero =>
    simp [walk] at hr
    exact hr ▸ hq
  | succ n ih =>
    let h := 16 * rows
    let v := window (seg l) s h
    let cm := block v 16 rows
    change (if good q h K then _ else none) = some t at hr
    split at hr
    next hg =>
      have honly (i : ℕ) (hi : i < h) (hbit : v.testBit (0 + i) = true) :
          Nat.Prime (q.a + i) := by
        rw [zero_add, show v = window (seg l) s h from rfl, window_bit hi] at hbit
        simp only [Nat.mul_succ] at hw htop
        have hpr := seg_bit_prime hl (by dsimp [h] at hi; omega)
          (by dsimp [h] at hi; omega) hbit
        rwa [← Nat.add_assoc, ← he] at hpr
      have hcm := block_eq v 16 rows (by decide) hc hm
      have hvc := step_of_bits q h cm.1 cm.2 K 0 v hq.1 hq.2 hg honly
        (by simpa [cm, h, bit] using congrArg Prod.fst hcm)
        (by simpa [cm, h, bit] using congrArg Prod.snd hcm)
        (fun x hax => herr x (le_trans (by exact_mod_cast (by omega : l ≤ q.a)) hax))
      apply ih (s + h) (step q h cm.1 cm.2) (by simp [step, he, Nat.add_assoc]) hvc _ _ hr
      · dsimp [h]; rw [Nat.mul_succ] at hw; omega
      · change q.a + h + 16 * rows * n ≤ 10004569
        dsimp [h]; rw [Nat.mul_succ] at htop; omega
    next => contradiction

def segTile (rows cells : ℕ) (q : St) : Option St :=
  let len := 16 * rows * cells
  let K := if 10 ^ 6 ≤ q.a then listBound q.a lowTableLit else 0
  if rows < 2 ^ 16 - 1 ∧ rows * rows < 2 ^ 16 - 1 ∧ len ≤ width ∧ q.a + len ≤ 10004569 then
    walk (seg q.a) rows K cells 0 q
  else none

theorem segTile_sound {rows cells : ℕ} {q t : St} (hq : Inv q)
    (hr : segTile rows cells q = some t) : Inv t := by
  simp only [segTile] at hr
  split at hr
  next hg =>
    apply walk_sound hq.1.start hg.1 hg.2.1 cells 0 q t (by simp) hq
      (by simpa using hg.2.2.1) hg.2.2.2 _ hr
    intro x hax
    split_ifs with h1M
    · exact listBound_le_diff hax lowTableLit (by rw [lowTableLit_fst]; exact ds_nodup) lowTableLit_valid
    · simp only [Nat.cast_zero, zero_div]
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  next => cases hr

set_option maxRecDepth 24576 in
private theorem cert0 : segTile 4 192 ⟨4096, 4027185117543000000, 8317766163600000⟩ = some ⟨16384, 16254828039701507603, 9704050988409499⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert1 : segTile 12 256 ⟨16384, 16254828039701507603, 9704050988409499⟩ = some ⟨65536, 65173883797940119762, 11090339985248195⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert2 : segTile 32 384 ⟨65536, 65173883797940119762, 11090339985248195⟩ = some ⟨262144, 261449462261118604041, 12476631962209172⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert3 : segTile 64 256 ⟨262144, 261449462261118604041, 12476631962209172⟩ = some ⟨524288, 523664162217697963063, 13169778665933429⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert4 : segTile 128 128 ⟨524288, 523664162217697963063, 13169778665933429⟩ = some ⟨786432, 785427727420218954038, 13575243420830185⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert5 : segTile 128 104 ⟨786432, 785427727420218954038, 13575243420830185⟩ = some ⟨999424, 997957317698450030431, 13814916166489765⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert6 : segTile 36 1 ⟨999424, 997957317698450030431, 13814916166489765⟩ = some ⟨1000000, 998482295100776641501, 13815492332425554⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert7 : segTile 16 1024 ⟨1000000, 998482295100776641501, 13815492332425554⟩ = some ⟨1262144, 1260952260337309439311, 14048304193613997⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert8 : segTile 32 512 ⟨1262144, 1260952260337309439311, 14048304193613997⟩ = some ⟨1524288, 1523380548297909946326, 14237019745041320⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert9 : segTile 24 682 ⟨1524288, 1523380548297909946326, 14237019745041320⟩ = some ⟨1786176, 1784217504016995170735, 14395569350365845⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert10 : segTile 32 512 ⟨1786176, 1784217504016995170735, 14395569350365845⟩ = some ⟨2048320, 2047097726097879271893, 14532512272684807⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert11 : segTile 64 256 ⟨2048320, 2047097726097879271893, 14532512272684807⟩ = some ⟨2310464, 2309145776504138368265, 14652940695647967⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert12 : segTile 48 341 ⟨2310464, 2309145776504138368265, 14652940695647967⟩ = some ⟨2572352, 2570162161862981395377, 14760312980081367⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert13 : segTile 48 341 ⟨2572352, 2570162161862981395377, 14760312980081367⟩ = some ⟨2834240, 2832898496948905447556, 14857266147578613⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert14 : segTile 32 512 ⟨2834240, 2832898496948905447556, 14857266147578613⟩ = some ⟨3096384, 3094402126577460319789, 14945727302762821⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert15 : segTile 64 256 ⟨3096384, 3094402126577460319789, 14945727302762821⟩ = some ⟨3358528, 3356655767647017918821, 15026995105780312⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert16 : segTile 32 512 ⟨3358528, 3356655767647017918821, 15026995105780312⟩ = some ⟨3620672, 3618229164503598423844, 15102151966868337⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert17 : segTile 48 341 ⟨3620672, 3618229164503598423844, 15102151966868337⟩ = some ⟨3882560, 3880212076596743262075, 15171987052536470⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert18 : segTile 64 256 ⟨3882560, 3880212076596743262075, 15171987052536470⟩ = some ⟨4144704, 4142131881044656656108, 15237323696998319⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert19 : segTile 48 341 ⟨4144704, 4142131881044656656108, 15237323696998319⟩ = some ⟨4406592, 4403293799641487127626, 15298593923722435⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert20 : segTile 32 512 ⟨4406592, 4403293799641487127626, 15298593923722435⟩ = some ⟨4668736, 4665963336423636613573, 15356380693306300⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert21 : segTile 80 204 ⟨4668736, 4665963336423636613573, 15356380693306300⟩ = some ⟨4929856, 4927765373714661665352, 15410802100453087⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert22 : segTile 128 128 ⟨4929856, 4927765373714661665352, 15410802100453087⟩ = some ⟨5192000, 5189697704629688956658, 15462611300443947⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert23 : segTile 128 128 ⟨5192000, 5189697704629688956658, 15462611300443947⟩ = some ⟨5454144, 5452410410797317291457, 15511868007148994⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert24 : segTile 64 256 ⟨5454144, 5452410410797317291457, 15511868007148994⟩ = some ⟨5716288, 5713469885972208783016, 15558811963985006⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert25 : segTile 64 256 ⟨5716288, 5713469885972208783016, 15558811963985006⟩ = some ⟨5978432, 5975580735243822365553, 15603650646409640⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert26 : segTile 80 204 ⟨5978432, 5975580735243822365553, 15603650646409640⟩ = some ⟨6239552, 6236130133687904670492, 15646400704962860⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert27 : segTile 64 256 ⟨6239552, 6236130133687904670492, 15646400704962860⟩ = some ⟨6501696, 6498114577499461885309, 15687555385885902⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert28 : segTile 64 256 ⟨6501696, 6498114577499461885309, 15687555385885902⟩ = some ⟨6763840, 6760900418068638009621, 15727083095977535⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert29 : segTile 96 170 ⟨6763840, 6760900418068638009621, 15727083095977535⟩ = some ⟨7024960, 7022585645354906528155, 15764961840959760⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert30 : segTile 160 102 ⟨7024960, 7022585645354906528155, 15764961840959760⟩ = some ⟨7286080, 7283814736588952689334, 15801457997804452⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert31 : segTile 128 128 ⟨7286080, 7283814736588952689334, 15801457997804452⟩ = some ⟨7548224, 7545227333807918585291, 15836804622893552⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert32 : segTile 112 146 ⟨7548224, 7545227333807918585291, 15836804622893552⟩ = some ⟨7809856, 7806483738887688948788, 15870878844718738⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert33 : segTile 128 128 ⟨7809856, 7806483738887688948788, 15870878844718738⟩ = some ⟨8072000, 8069071401339826084960, 15903893601805418⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert34 : segTile 96 170 ⟨8072000, 8069071401339826084960, 15903893601805418⟩ = some ⟨8333120, 8329696405421370189831, 15935730254533363⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert35 : segTile 96 170 ⟨8333120, 8329696405421370189831, 15935730254533363⟩ = some ⟨8594240, 8591313098413990787828, 15966584529999349⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert36 : segTile 176 93 ⟨8594240, 8591313098413990787828, 15966584529999349⟩ = some ⟨8856128, 8853683745256852505013, 15996601967095205⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert37 : segTile 144 113 ⟨8856128, 8853683745256852505013, 15996601967095205⟩ = some ⟨9116480, 9112808138110690411098, 16025576082826950⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert38 : segTile 128 128 ⟨9116480, 9112808138110690411098, 16025576082826950⟩ = some ⟨9378624, 9375732491873324103381, 16053925375202053⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert39 : segTile 144 113 ⟨9378624, 9375732491873324103381, 16053925375202053⟩ = some ⟨9638976, 9635868702556345018092, 16081307196820470⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert40 : segTile 144 113 ⟨9638976, 9635868702556345018092, 16081307196820470⟩ = some ⟨9899328, 9895636650186807382261, 16107959193831744⟩ := by decide +kernel
set_option maxRecDepth 24576 in
private theorem cert41 : segTile 80 79 ⟨9899328, 9895636650186807382261, 16107959193831744⟩ = some ⟨10000448, 9995505216861767337383, 16118122209759444⟩ := by decide +kernel

theorem reach_ten_million : Inv ⟨10000448, 9995505216861767337383, 16118122209759444⟩ := by
  have h0 : Inv PsiLowSeed.q0 := PsiLowSeed.seed
  have h1 := segTile_sound h0 cert0
  have h2 := segTile_sound h1 cert1
  have h3 := segTile_sound h2 cert2
  have h4 := segTile_sound h3 cert3
  have h5 := segTile_sound h4 cert4
  have h6 := segTile_sound h5 cert5
  have h7 := segTile_sound h6 cert6
  have h8 := segTile_sound h7 cert7
  have h9 := segTile_sound h8 cert8
  have h10 := segTile_sound h9 cert9
  have h11 := segTile_sound h10 cert10
  have h12 := segTile_sound h11 cert11
  have h13 := segTile_sound h12 cert12
  have h14 := segTile_sound h13 cert13
  have h15 := segTile_sound h14 cert14
  have h16 := segTile_sound h15 cert15
  have h17 := segTile_sound h16 cert16
  have h18 := segTile_sound h17 cert17
  have h19 := segTile_sound h18 cert18
  have h20 := segTile_sound h19 cert19
  have h21 := segTile_sound h20 cert20
  have h22 := segTile_sound h21 cert21
  have h23 := segTile_sound h22 cert22
  have h24 := segTile_sound h23 cert23
  have h25 := segTile_sound h24 cert24
  have h26 := segTile_sound h25 cert25
  have h27 := segTile_sound h26 cert26
  have h28 := segTile_sound h27 cert27
  have h29 := segTile_sound h28 cert28
  have h30 := segTile_sound h29 cert29
  have h31 := segTile_sound h30 cert30
  have h32 := segTile_sound h31 cert31
  have h33 := segTile_sound h32 cert32
  have h34 := segTile_sound h33 cert33
  have h35 := segTile_sound h34 cert34
  have h36 := segTile_sound h35 cert35
  have h37 := segTile_sound h36 cert36
  have h38 := segTile_sound h37 cert37
  have h39 := segTile_sound h38 cert38
  have h40 := segTile_sound h39 cert39
  have h41 := segTile_sound h40 cert40
  have h42 := segTile_sound h41 cert41
  exact h42

end PsiLowWalk

theorem Conjectures.Cuts.Task4246b235f9b782da23291771 : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → x1 ≤ (10 : ℝ) ^ (7 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 hxlo _ hxhi
  exact PsiLowWalk.reach_ten_million.2 x1 hxlo hxhi (lt_of_le_of_lt hxhi (by norm_num))
