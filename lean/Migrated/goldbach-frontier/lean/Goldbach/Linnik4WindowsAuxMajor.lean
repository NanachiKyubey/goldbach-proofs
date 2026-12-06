import Goldbach.Linnik4Defs
import Goldbach.Linnik4WindowsAuxProduct

/-!
# Module 4W (auxiliary): the bad set of two blocks and its thickening

The set `productBad2 (region2 F c) i j par` of pairs of phases whose two-block mean leaves the
polytope is open and 1-periodic in each variable, so the generic smoothing of
`Linnik4WindowsAuxProduct` applies to it. Moving the phases by at most half of the central lobes
(`t.1 ∈ centralInterval (2^i)`, `t.2 ∈ centralInterval (2^j)`) moves each component of the mean by
at most `2π / (i + j)`, hence each facet value by at most `2π (|a₁| + … + |a₄|) / (i + j)`. With
positive offsets `b` and the dilation `dil`, a point outside `region2 F (1 + dil)` keeps all its
neighbours outside `region2 F 1` once `i + j` is large, so the smoothing there is at least one
(`majorization`; the K = 4 version is `psi_majorization`, with the thickening of
`region γ₀ ⊆ interior (region lam)` replaced by the dilation).
-/

namespace Goldbach.Linnik4.Win

open Finset MeasureTheory Goldbach.Linnik Goldbach.Linnik.Windows
open scoped Classical

noncomputable section

/-! ### Regularity of the bad set -/

private lemma continuous_block2 (par n : ℕ) : Continuous (block2 par n) := by
  unfold block2
  exact (continuous_finsetSum _ fun k _ =>
    continuous_e.comp (continuous_const.mul continuous_id)).prodMk
    (continuous_finsetSum _ fun k _ =>
      continuous_e.comp (continuous_const.mul continuous_id))

private lemma block2_periodic (par n : ℕ) (t : ℝ) : block2 par n (t + 1) = block2 par n t := by
  unfold block2
  have h (k : ℕ) : e ((2 : ℝ)^k * (t + 1)) = e ((2 : ℝ)^k * t) := by
    have h' : e ((((2 : ℤ)^k : ℤ) : ℝ) * (t + 1)) = e ((((2 : ℤ)^k : ℤ) : ℝ) * t) :=
      e_int_mul_periodic ((2 : ℤ)^k) t
    exact_mod_cast h'
  simp only [h]

private lemma continuous_blocks2 (i j par : ℕ) : Continuous (blocks2 i j par) := by
  have h1 : Continuous fun y : ℝ × ℝ => block2 1 i y.1 :=
    (continuous_block2 1 i).comp continuous_fst
  have h2 : Continuous fun y : ℝ × ℝ => block2 par j y.2 :=
    (continuous_block2 par j).comp continuous_snd
  unfold blocks2
  exact ((h1.fst.add h2.fst).div_const _).prodMk ((h1.snd.add h2.snd).div_const _)

private lemma continuous_eval (h : HalfSpace) : Continuous h.eval := by
  unfold HalfSpace.eval
  fun_prop

theorem isClosed_region2 (F : List HalfSpace) (c : ℝ) : IsClosed (region2 F c) := by
  have h : region2 F c = ⋂ h ∈ F, {p : ℂ × ℂ | h.eval p ≤ c * h.b} := by
    ext p
    simp [region2]
  rw [h]
  exact isClosed_biInter fun h _ => isClosed_le (continuous_eval h) continuous_const

theorem tset_productBad2 (F : List HalfSpace) (c : ℝ) (i j par : ℕ) :
    TSet (productBad2 (region2 F c) i j par) where
  meas := ((isClosed_region2 F c).preimage (continuous_blocks2 i j par)).measurableSet.compl
  perFst z t := by
    simp only [productBad2, Set.mem_ofPred_eq, blocks2, block2_periodic]
  perSnd z t := by
    simp only [productBad2, Set.mem_ofPred_eq, blocks2, block2_periodic]

/-! ### The shift of the means under the central lobes -/

private lemma sum_shift_le (m : ℕ) (y t : ℝ) (ht : t ∈ centralInterval (2^m)) (S : Finset ℕ)
    (hS : S ⊆ range m) :
    ‖∑ k ∈ S, (e ((2 : ℝ)^k * y) - e ((2 : ℝ)^k * (y - t)))‖ ≤ Real.pi := by
  have hgeom : ∑ k ∈ range m, (2 : ℝ)^k ≤ (2 : ℝ)^m := by
    clear ht hS
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  have hwidth : |t| ≤ 1 / (2 * (2 : ℝ)^m) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using abs_le_of_mem_central (2^m) ht
  have hmul : (2 : ℝ)^m * |t| ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ)^m)).mp hwidth
    linarith only [show 2 * ((2 : ℝ)^m * |t|) ≤ 1 by simpa [mul_assoc, mul_comm, mul_left_comm] using h]
  calc
    _ ≤ ∑ k ∈ S, 2 * Real.pi * ((2 : ℝ)^k * |t|) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      have h := norm_e_sub_le ((2 : ℝ)^k * y) ((2 : ℝ)^k * (y - t))
      rwa [show (2 : ℝ)^k * y - (2 : ℝ)^k * (y - t) = (2 : ℝ)^k * t by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^k)] at h
    _ ≤ ∑ k ∈ range m, 2 * Real.pi * ((2 : ℝ)^k * |t|) :=
      sum_le_sum_of_subset_of_nonneg hS fun k _ _ => by positivity
    _ = 2 * Real.pi * ((∑ k ∈ range m, (2 : ℝ)^k) * |t|) := by rw [sum_mul, mul_sum]
    _ ≤ 2 * Real.pi * ((2 : ℝ)^m * |t|) := by gcongr
    _ ≤ Real.pi := by
      linarith only [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * Real.pi)]

private lemma block2_shift_le (par m : ℕ) (y t : ℝ) (ht : t ∈ centralInterval (2^m)) :
    ‖(block2 par m y).1 - (block2 par m (y - t)).1‖ ≤ Real.pi ∧
    ‖(block2 par m y).2 - (block2 par m (y - t)).2‖ ≤ Real.pi := by
  constructor
  · unfold block2
    simp only
    rw [← sum_sub_distrib]
    exact sum_shift_le m y t ht _ (filter_subset _ _)
  · unfold block2
    simp only
    rw [← sum_sub_distrib]
    exact sum_shift_le m y t ht _ (filter_subset _ _)

private lemma blocks2_shift_le (i j par : ℕ) (y t : ℝ × ℝ)
    (hi : t.1 ∈ centralInterval (2^i)) (hj : t.2 ∈ centralInterval (2^j)) :
    ‖(blocks2 i j par y).1 - (blocks2 i j par (y - t)).1‖ ≤ 2 * Real.pi / ((i + j : ℕ) : ℝ) ∧
    ‖(blocks2 i j par y).2 - (blocks2 i j par (y - t)).2‖ ≤ 2 * Real.pi / ((i + j : ℕ) : ℝ) := by
  have h1 := block2_shift_le 1 i y.1 t.1 hi
  have h2 := block2_shift_le par j y.2 t.2 hj
  constructor
  · simp only [blocks2, ← sub_div, norm_div, Complex.norm_natCast, Prod.fst_sub, Prod.snd_sub]
    rw [show (block2 1 i y.1).1 + (block2 par j y.2).1 -
        ((block2 1 i (y.1 - t.1)).1 + (block2 par j (y.2 - t.2)).1) =
      ((block2 1 i y.1).1 - (block2 1 i (y.1 - t.1)).1) +
        ((block2 par j y.2).1 - (block2 par j (y.2 - t.2)).1) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ‖(block2 1 i y.1).1 - (block2 1 i (y.1 - t.1)).1‖ +
          ‖(block2 par j y.2).1 - (block2 par j (y.2 - t.2)).1‖ := norm_add_le _ _
      _ ≤ Real.pi + Real.pi := add_le_add h1.1 h2.1
      _ = 2 * Real.pi := by ring
  · simp only [blocks2, ← sub_div, norm_div, Complex.norm_natCast, Prod.fst_sub, Prod.snd_sub]
    rw [show (block2 1 i y.1).2 + (block2 par j y.2).2 -
        ((block2 1 i (y.1 - t.1)).2 + (block2 par j (y.2 - t.2)).2) =
      ((block2 1 i y.1).2 - (block2 1 i (y.1 - t.1)).2) +
        ((block2 par j y.2).2 - (block2 par j (y.2 - t.2)).2) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ‖(block2 1 i y.1).2 - (block2 1 i (y.1 - t.1)).2‖ +
          ‖(block2 par j y.2).2 - (block2 par j (y.2 - t.2)).2‖ := norm_add_le _ _
      _ ≤ Real.pi + Real.pi := add_le_add h1.2 h2.2
      _ = 2 * Real.pi := by ring

/-- A facet value moves by at most `Σ |aᵢ|` times the distance of the components. -/
private lemma eval_sub_le (h : HalfSpace) (p q : ℂ × ℂ) (r : ℝ) (h1 : ‖p.1 - q.1‖ ≤ r)
    (h2 : ‖p.2 - q.2‖ ≤ r) :
    |h.eval p - h.eval q| ≤ (|h.a1| + |h.a2| + |h.a3| + |h.a4|) * r := by
  have e1 : |p.1.re - q.1.re| ≤ r := by
    have := Complex.abs_re_le_norm (p.1 - q.1)
    simp only [Complex.sub_re] at this
    linarith
  have e2 : |p.1.im - q.1.im| ≤ r := by
    have := Complex.abs_im_le_norm (p.1 - q.1)
    simp only [Complex.sub_im] at this
    linarith
  have e3 : |p.2.re - q.2.re| ≤ r := by
    have := Complex.abs_re_le_norm (p.2 - q.2)
    simp only [Complex.sub_re] at this
    linarith
  have e4 : |p.2.im - q.2.im| ≤ r := by
    have := Complex.abs_im_le_norm (p.2 - q.2)
    simp only [Complex.sub_im] at this
    linarith
  have t1 : |h.a1 * (p.1.re - q.1.re)| ≤ |h.a1| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
  have t2 : |h.a2 * (p.1.im - q.1.im)| ≤ |h.a2| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
  have t3 : |h.a3 * (p.2.re - q.2.re)| ≤ |h.a3| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
  have t4 : |h.a4 * (p.2.im - q.2.im)| ≤ |h.a4| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
  have hsplit : h.eval p - h.eval q = h.a1 * (p.1.re - q.1.re) + h.a2 * (p.1.im - q.1.im) +
      h.a3 * (p.2.re - q.2.re) + h.a4 * (p.2.im - q.2.im) := by
    unfold HalfSpace.eval
    ring
  rw [hsplit]
  calc
    _ ≤ |h.a1 * (p.1.re - q.1.re)| + |h.a2 * (p.1.im - q.1.im)| +
        |h.a3 * (p.2.re - q.2.re)| + |h.a4 * (p.2.im - q.2.im)| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith only [t1, t2, t3, t4]

private lemma exists_bound (F : List HalfSpace) (f : HalfSpace → ℝ) :
    ∃ M : ℝ, ∀ h ∈ F, f h ≤ M := by
  induction F with
  | nil => exact ⟨0, by simp⟩
  | cons a F ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M (f a), fun h hh => ?_⟩
    rcases List.mem_cons.mp hh with rfl | hh
    · exact le_max_right _ _
    · exact (hM h hh).trans (le_max_left _ _)

/-- Outside `region2 F (1 + dil)` the smoothing is at least one, once `i + j` is large
(offsets positive). -/
theorem majorization {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ i j par : ℕ, m₀ ≤ i + j →
      ∀ y ∈ productBad2 (region2 F (1 + dil)) i j par,
        1 ≤ smooth (productBad2 (region2 F 1) i j par) i j y := by
  obtain ⟨M, hM⟩ := exists_bound F
    (fun h => 2 * Real.pi * (|h.a1| + |h.a2| + |h.a3| + |h.a4|) / (dil * h.b))
  have hdil : 0 < dil := by norm_num [dil]
  refine ⟨⌈M⌉₊ + 1, Nat.succ_pos _, fun i j par hm y hy => ?_⟩
  apply smooth_ge_one_of_central (tset_productBad2 F 1 i j par) i j y
  intro t hi hj
  change blocks2 i j par (y - t) ∉ region2 F 1
  have hex : ∃ h ∈ F, (1 + dil) * h.b < h.eval (blocks2 i j par y) := by
    by_contra hcon
    exact hy fun h hh => not_lt.mp fun hlt => hcon ⟨h, hh, hlt⟩
  obtain ⟨h, hhF, hlt⟩ := hex
  intro hin
  have hle : h.eval (blocks2 i j par (y - t)) ≤ 1 * h.b := hin h hhF
  have hbpos := hpos h hhF
  have hDpos : (0 : ℝ) < ((i + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMD : M < ((i + j : ℕ) : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : (⌈M⌉₊ : ℝ) + 1 ≤ ((i + j : ℕ) : ℝ) := by exact_mod_cast hm
    linarith
  have hsh := blocks2_shift_le i j par y t hi hj
  have hdiff := eval_sub_le h (blocks2 i j par y) (blocks2 i j par (y - t))
    (2 * Real.pi / ((i + j : ℕ) : ℝ)) hsh.1 hsh.2
  have hMh := hM h hhF
  have hdb : 0 < dil * h.b := mul_pos hdil hbpos
  have hΛ : 2 * Real.pi * (|h.a1| + |h.a2| + |h.a3| + |h.a4|) ≤ M * (dil * h.b) :=
    (div_le_iff₀ hdb).mp hMh
  have hΛ' : 2 * Real.pi * (|h.a1| + |h.a2| + |h.a3| + |h.a4|) <
      ((i + j : ℕ) : ℝ) * (dil * h.b) :=
    hΛ.trans_lt (mul_lt_mul_of_pos_right hMD hdb)
  have h3 : (|h.a1| + |h.a2| + |h.a3| + |h.a4|) * (2 * Real.pi / ((i + j : ℕ) : ℝ)) <
      dil * h.b := by
    rw [← mul_div_assoc, div_lt_iff₀ hDpos]
    nlinarith only [hΛ']
  have h2 := (le_abs_self _).trans hdiff
  linarith only [hlt, hle, h2, h3]

end

end Goldbach.Linnik4.Win
