import Goldbach.DoubleSieve5VarianceAuxDyadic

/-! Passing the additive box bound to half-open prime cells with unchanged continuous endpoints. -/

namespace Goldbach.DS5Variance

open Finset Filter MeasureTheory Set DSBox
open scoped Topology Classical

noncomputable section

private def moveLeft (δ : ℝ) (l : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  l.map fun e => (e.1 - δ, e.2 - δ)

private theorem massC_bound {A B : ℝ} (hA : 1 < A) {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, A ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ B) :
    massC l ≤ (max 1 ((B - A) / Real.log A)) ^ l.length := by
  unfold massC
  rw [← List.prod_replicate]
  simp only [← List.map_const]
  refine List.prod_map_le_prod_map₀ _ _ (fun e he => div_nonneg (sub_nonneg.mpr (hl e he).2.1)
    (Real.log_pos (hA.trans_le (hl e he).1)).le) ?_
  intro e he
  obtain ⟨h₁, h₂, h₃⟩ := hl e he
  change (e.2 - e.1) / Real.log e.1 ≤ max 1 ((B - A) / Real.log A)
  calc _ ≤ (B - A) / Real.log A :=
        div_le_div₀ (sub_nonneg.mpr (h₁.trans (h₂.trans h₃))) (by linarith) (Real.log_pos hA)
          (Real.log_le_log (by linarith) h₁)
    _ ≤ _ := le_max_right ..

private theorem continuous_count_displacement {A B : ℝ} (hA : 1 < A)
    {δ : ℝ} (hδ : 0 ≤ δ) (l : List (ℝ × ℝ))
    (hl : ∀ e ∈ l, A + δ ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ B) (y : ℝ) :
    |cont (moveLeft δ l) y - cont l y| ≤
      2 * (l.length : ℝ) * (max 1 ((B - A) / Real.log A)) ^ l.length * (δ / Real.log A) := by
  let K := max 1 ((B - A) / Real.log A)
  have hK : 1 ≤ K := le_max_left ..
  have hlog : 0 < Real.log A := Real.log_pos hA
  induction l generalizing y with
  | nil => simp [moveLeft]
  | cons e l ih =>
    obtain ⟨heA, he, heB⟩ := hl e List.mem_cons_self
    have ht (v : ℝ × ℝ) (hv : v ∈ l) := hl v (List.mem_cons_of_mem _ hv)
    have hu (v : ℝ × ℝ) (hv : v ∈ l) : A ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ B := by
      obtain ⟨h₁, h₂, h₃⟩ := ht v hv
      exact ⟨by linarith, h₂, h₃⟩
    have hv (v : ℝ × ℝ) (hm : v ∈ moveLeft δ l) : A ≤ v.1 ∧ v.1 ≤ v.2 ∧ v.2 ≤ B := by
      obtain ⟨v, hvl, rfl⟩ := List.mem_map.mp hm
      obtain ⟨h₁, h₂, h₃⟩ := ht v hvl
      exact ⟨by dsimp; linarith, sub_le_sub_right h₂ _, by dsimp; linarith⟩
    obtain ⟨hm, h₀, hmass⟩ := cont_props (fun v h => ⟨hA.trans_le (hu v h).1, (hu v h).2.1⟩)
    obtain ⟨hm', h₀', hmass'⟩ := cont_props (fun v h => ⟨hA.trans_le (hv v h).1, (hv v h).2.1⟩)
    let f (u : ℝ) := cont l (y / u) / Real.log u
    let f' (u : ℝ) := cont (moveLeft δ l) (y / u) / Real.log u
    have hf (a b : ℝ) (ha : A ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
      intervalIntegrable_div_log hm.measurable (fun x => by rw [abs_of_nonneg (h₀ x)]; exact hmass x)
        (hA.trans_le ha) hab y
    have hf' : IntervalIntegrable f' volume (e.1 - δ) (e.2 - δ) :=
      intervalIntegrable_div_log hm'.measurable (fun x => by rw [abs_of_nonneg (h₀' x)]; exact hmass' x)
        (by linarith) (sub_le_sub_right he _) y
    have hA₁ : A ≤ e.1 - δ := by linarith
    have hA₂ : A ≤ e.2 - δ := hA₁.trans (sub_le_sub_right he _)
    have h₁ : A ≤ e.1 := by linarith
    have h₂ : A ≤ e.2 := h₁.trans he
    have hnorm (u : ℝ) (huA : A ≤ u) : ‖f u‖ ≤ K ^ l.length / Real.log A := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h₀ _) (Real.log_nonneg (by linarith)))]
      exact div_le_div₀ (by positivity) ((hmass _).trans (massC_bound hA hu)) hlog
        (Real.log_le_log (by linarith) huA)
    have hdispl (v : ℝ) (hv : A ≤ v - δ) :
        |∫ u in v - δ..v, f u| ≤ K ^ l.length / Real.log A * δ := by
      simpa only [Real.norm_eq_abs, show v - (v - δ) = δ by ring, abs_of_nonneg hδ] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := v - δ) (b := v)
          (fun u h => hnorm u (hv.trans (by
            rw [uIoc_of_le (sub_le_self _ hδ)] at h
            exact h.1.le))))
    have hi : |(∫ u in e.1 - δ..e.2 - δ, f u) - ∫ u in e.1..e.2, f u| ≤
        2 * (K ^ l.length * (δ / Real.log A)) := by
      have hprim (a b : ℝ) (ha : A ≤ a) (hab : a ≤ b) :
          (∫ u in a..b, f u) = (∫ u in A..b, f u) - ∫ u in A..a, f u := by
        linarith [intervalIntegral.integral_add_adjacent_intervals (hf A a le_rfl ha) (hf a b ha hab)]
      rw [hprim _ _ hA₁ (sub_le_sub_right he _), hprim _ _ h₁ he]
      have hs (v : ℝ) (hv : A ≤ v - δ) :
          (∫ u in A..v, f u) - (∫ u in A..v - δ, f u) = ∫ u in v - δ..v, f u :=
        (hprim _ _ hv (sub_le_self _ hδ)).symm
      rw [show (∫ u in A..e.2 - δ, f u) - (∫ u in A..e.1 - δ, f u) -
          ((∫ u in A..e.2, f u) - (∫ u in A..e.1, f u)) =
          ((∫ u in A..e.1, f u) - (∫ u in A..e.1 - δ, f u)) -
          ((∫ u in A..e.2, f u) - (∫ u in A..e.2 - δ, f u)) by ring, hs _ hA₁, hs _ hA₂]
      calc _ ≤ |∫ u in e.1 - δ..e.1, f u| + |∫ u in e.2 - δ..e.2, f u| := by
            simpa only [sub_zero, zero_sub, abs_neg] using
              (abs_sub_le (∫ u in e.1 - δ..e.1, f u) 0 (∫ u in e.2 - δ..e.2, f u))
        _ ≤ K ^ l.length / Real.log A * δ + K ^ l.length / Real.log A * δ :=
            add_le_add (hdispl e.1 hA₁) (hdispl e.2 hA₂)
        _ = _ := by ring
    let E := 2 * (l.length : ℝ) * K ^ l.length * (δ / Real.log A)
    have hE : 0 ≤ E := by dsimp [E, K]; positivity
    have hj : |(∫ u in e.1 - δ..e.2 - δ, f' u) - ∫ u in e.1 - δ..e.2 - δ, f u| ≤ E * K := by
      rw [← intervalIntegral.integral_sub hf' (hf _ _ hA₁ (sub_le_sub_right he _))]
      have hb (u : ℝ) (hu' : u ∈ Set.uIoc (e.1 - δ) (e.2 - δ)) : ‖f' u - f u‖ ≤ E / Real.log A := by
        rw [uIoc_of_le (sub_le_sub_right he _)] at hu'
        have huA := hA₁.trans hu'.1.le
        have hfA := Real.log_le_log (by linarith : 0 < A) huA
        simp only [f, f', ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (hlog.trans_le hfA)]
        exact div_le_div₀ hE (ih ht _) hlog hfA
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [Real.norm_eq_abs, show e.2 - δ - (e.1 - δ) = e.2 - e.1 by ring,
        abs_of_nonneg (sub_nonneg.mpr he)] at hh
      refine hh.trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (by linarith) hlog.le).trans
        (le_max_right ..)) hE
    simp only [moveLeft, List.map_cons, cont_cons]
    change |(∫ u in e.1 - δ..e.2 - δ, f' u) - ∫ u in e.1..e.2, f u| ≤ _
    refine (abs_sub_le _ (∫ u in e.1 - δ..e.2 - δ, f u) _).trans ((add_le_add hj hi).trans ?_)
    have hterm := mul_le_mul_of_nonneg_right hK
      (show 0 ≤ 2 * (K ^ l.length * (δ / Real.log A)) by positivity)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ]
    change E * K + 2 * (K ^ l.length * (δ / Real.log A)) ≤
      2 * ((l.length : ℝ) + 1) * (K ^ l.length * K) * (δ / Real.log A)
    dsimp only [E]
    nlinarith only [hterm]

/-- All natural-number endpoints can be shifted down by a common infinitesimal
without changing any of the half-open prime predicates. -/
private theorem eventually_shift_test (a : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n : ℕ, a - δ < n ↔ a ≤ n := by
  have hd : 0 < a - ((⌈a⌉ : ℤ) - 1 : ℝ) := by
    rw [sub_pos, ← Int.cast_one, ← Int.cast_sub]
    exact Int.lt_ceil.mp (by omega)
  filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
    (eventually_lt_nhds hd).filter_mono inf_le_left] with δ hp hδ n
  have hδ₀ : 0 < δ := hp
  refine ⟨?_, fun h => by linarith⟩
  by_contra! h
  have hn : (n : ℤ) ≤ ⌈a⌉ - 1 := by
    have h' : ((n : ℤ) : ℝ) < a := by exact_mod_cast h.2
    have := Int.lt_ceil.mpr h'
    omega
  have hn' : (n : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) - 1 := by exact_mod_cast hn
  linarith [h.1]

/-- The local prime set used in a half-open physical interval. -/
def primesHalfIn (a b : ℝ) : Finset ℕ :=
  (range ⌈b⌉₊).filter fun n => n.Prime ∧ a ≤ (n : ℝ) ∧ (n : ℝ) < b

theorem mem_primesHalfIn {a b : ℝ} {n : ℕ} :
    n ∈ primesHalfIn a b ↔ n.Prime ∧ a ≤ (n : ℝ) ∧ (n : ℝ) < b := by
  simp only [primesHalfIn, mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

/-- Ordered multiplicative prime count with lower endpoints included. -/
def atomHalf {d : ℕ} (χ : DirichletCharacter ℂ d) : List (ℝ × ℝ) → ℝ → ℂ
  | [], y => if 1 ≤ y then 1 else 0
  | e :: l, y => ∑ p ∈ primesHalfIn e.1 e.2, χ (p : ZMod d) * atomHalf χ l (y / p)

private theorem eventually_atom_moveLeft {d : ℕ} (χ : DirichletCharacter ℂ d) (l : List (ℝ × ℝ)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y, atom χ (moveLeft δ l) y = atomHalf χ l y := by
  induction l with
  | nil => exact .of_forall fun δ y => atom_nil χ y
  | cons e l ih =>
    filter_upwards [eventually_shift_test e.1, eventually_shift_test e.2, ih] with δ h₁ h₂ ht y
    simp only [moveLeft, List.map_cons, atom_cons, atomHalf]
    have he : primesIn (e.1 - δ) (e.2 - δ) = primesHalfIn e.1 e.2 := by
      ext n
      have hn : (n : ℝ) ≤ e.2 - δ ↔ (n : ℝ) < e.2 := by
        rw [← not_lt, h₂ n, not_le]
      rw [mem_primesIn, mem_primesHalfIn, h₁ n, hn]
    rw [he]
    exact sum_congr rfl fun p _ => congrArg (fun z => χ (p : ZMod d) * z) (ht _)

private theorem eventually_moveLeft_bounds {A B : ℝ} {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, A < e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ B) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e ∈ l, A + δ ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ B := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hl e List.mem_cons_self
    have hd : 0 < e.1 - A := sub_pos.mpr h₁
    filter_upwards [(eventually_lt_nhds hd).filter_mono inf_le_left,
      ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))] with δ hδ ht v hv
    rcases List.mem_cons.mp hv with rfl | hvl
    · exact ⟨by linarith, h₂, h₃⟩
    · exact ht v hvl

private theorem tendsto_cont_moveLeft {A B : ℝ} (hA : 1 < A)
    {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, A < e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ B) (y : ℝ) :
    Tendsto (fun δ => cont (moveLeft δ l) y) (𝓝[>] 0) (𝓝 (cont l y)) := by
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := 2 * (l.length : ℝ) * (max 1 ((B - A) / Real.log A)) ^ l.length
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hε' : 0 < ε * Real.log A / (C + 1) := div_pos (mul_pos hε (Real.log_pos hA)) (by positivity)
  filter_upwards [ht.eventually (eventually_lt_nhds hε'),
    eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), eventually_moveLeft_bounds hl] with δ hδ hpos hbox
  have hδ₀ : 0 ≤ δ := le_of_lt hpos
  rw [Real.dist_eq]
  refine (continuous_count_displacement hA hδ₀ l hbox y).trans_lt ?_
  change C * (δ / Real.log A) < ε
  have hcalc := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hδ
  rw [← mul_div_assoc, div_lt_iff₀ (Real.log_pos hA)]
  nlinarith

/-- The degree-seven window theorem with the exact half-open atomic convention.
The strict lower slack permits approaching the endpoint from below. -/
theorem prime_box_window_halfOpen (H : DirichletLZerosOnLine) {t : ℝ}
    (ht : 1 / 8 < t) (ht' : t < 1 / 7) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
      (χ : DirichletCharacter ℂ d) (l : List (ℝ × ℝ)),
      3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X → 2 ≤ l.length → l.length ≤ 7 →
      (∀ e ∈ l, max 2 (x X ^ t) < e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ x X ^ 2) →
      (∑ u ∈ Icc (X / 8) (3 * X),
        ‖(atomHalf χ l (u + h) - atomHalf χ l u) -
          (if χ = 1 then ((cont l (u + h) - cont l u : ℝ) : ℂ) else 0)‖ ^ 2) ≤
        C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (x X ^ t) else 0)) := by
  obtain ⟨C, K, hC, hb⟩ := prime_box_window_intervals H ht ht'
  refine ⟨C, K, hC, ?_⟩
  intro X d h _ χ l hX hd h₁ h₂ hlen hlen' hl
  let A := max 2 (x X ^ t)
  have hA : 1 < A := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left ..)
  have hbox (y : ℝ) := tendsto_cont_moveLeft hA hl y
  let D (l : List (ℝ × ℝ)) (a : ℝ → ℂ) (u : ℕ) : ℂ :=
    (a (u + h) - a u) - (if χ = 1 then ((cont l (u + h) - cont l u : ℝ) : ℂ) else 0)
  have hlim (u : ℕ) : Tendsto (fun δ => D (moveLeft δ l) (atom χ (moveLeft δ l)) u)
      (𝓝[>] 0) (𝓝 (D l (atomHalf χ l) u)) := by
    refine Tendsto.congr' (f₁ := fun δ => D (moveLeft δ l) (atomHalf χ l) u) ?_ ?_
    · filter_upwards [eventually_atom_moveLeft χ l] with δ hδ
      simp only [D, hδ]
    · unfold D
      by_cases hχ : χ = 1
      · simp only [hχ, if_true]
        exact tendsto_const_nhds.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp ((hbox _).sub (hbox _)))
      · simp only [hχ, if_false, sub_zero]
        exact tendsto_const_nhds
  have hsum : Tendsto (fun δ => ∑ u ∈ Icc (X / 8) (3 * X),
      ‖D (moveLeft δ l) (atom χ (moveLeft δ l)) u‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∑ u ∈ Icc (X / 8) (3 * X), ‖D l (atomHalf χ l) u‖ ^ 2)) :=
    tendsto_finsetSum _ fun u _ => (hlim u).norm.pow 2
  apply le_of_tendsto hsum
  filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
    eventually_moveLeft_bounds hl] with δ hδ hδ'
  have hh : ∀ e ∈ moveLeft δ l, A ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ x X ^ 2 := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    obtain ⟨hv₁, hv₂, hv₃⟩ := hδ' v hv
    exact ⟨by dsimp; linarith, sub_le_sub_right hv₂ _,
      (sub_le_self _ (le_of_lt hδ)).trans hv₃⟩
  have hs := hb X d h χ (moveLeft δ l) hX hd h₁ h₂
    (by simpa [moveLeft] using hlen) (by simpa [moveLeft] using hlen') hh
  refine le_trans (le_of_eq (sum_congr rfl fun u _ => ?_)) hs
  unfold D Wbox
  congr 1
  congr 1
  split_ifs <;> push_cast <;> ring

end

end Goldbach.DS5Variance
