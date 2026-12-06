import Goldbach.DoubleSieveBoxChain

/-!
# Double sieve, module B, stage 3b: the counting functions in the multiplicative variable

* `atom`: measurable, bounded by `massA`, a function of `⌊y⌋₊`, zero below the product of the lower
  endpoints and below `2 ^ length`, zero if one interval is empty.
* `cont` (all lower endpoints `> 1`): monotone, between `0` and `massC`, zero below the product of
  the lower endpoints, zero if one interval is empty; Lipschitz with constant `(1 / log 2) ^ length`
  when every interval satisfies `2 ≤ a ≤ b ≤ 2a`.
* `atom_split`, `cont_split`: additivity in one interval of the list (cut points `c 0 ≤ … ≤ c K`).
-/

open MeasureTheory Finset

namespace Goldbach.DSBox

noncomputable section

variable {q : ℕ}

/-- The product of the lower endpoints. -/
def aprod (l : List (ℝ × ℝ)) : ℝ := (l.map Prod.fst).prod

theorem aprod_cons (e : ℝ × ℝ) (l : List (ℝ × ℝ)) : aprod (e :: l) = e.1 * aprod l := by
  simp [aprod]

theorem aprod_nonneg {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 0 ≤ e.1) : 0 ≤ aprod l := by
  induction l with
  | nil => simp [aprod]
  | cons e l ih =>
    rw [aprod_cons]
    exact mul_nonneg (hl e List.mem_cons_self)
      (ih fun e' he' => hl e' (List.mem_cons_of_mem _ he'))

/-! ### The atomic chain -/

theorem measurable_atom (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) :
    Measurable (atom χ l) := by
  induction l with
  | nil =>
    have h : atom χ [] = fun y => if 1 ≤ y then (1 : ℂ) else 0 := funext (atom_nil χ)
    rw [h]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  | cons e l ih =>
    have h : atom χ (e :: l) = fun y => ∑ p ∈ primesIn e.1 e.2,
        χ (p : ZMod q) * atom χ l (y / p) := funext (atom_cons χ e l)
    rw [h]
    exact Finset.measurable_sum _ fun p _ => (ih.comp (measurable_id.div_const _)).const_mul _

theorem massA_nonneg (l : List (ℝ × ℝ)) : 0 ≤ massA l := by
  unfold massA
  apply List.prod_nonneg
  intro x hx
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  positivity

theorem norm_atom_le (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) (y : ℝ) :
    ‖atom χ l y‖ ≤ massA l := by
  induction l generalizing y with
  | nil =>
    rw [atom_nil]
    simp only [massA, List.map_nil, List.prod_nil]
    split_ifs <;> simp
  | cons e l ih =>
    rw [atom_cons]
    simp only [massA, List.map_cons, List.prod_cons]
    calc ‖∑ p ∈ primesIn e.1 e.2, χ (p : ZMod q) * atom χ l (y / p)‖
        ≤ ∑ p ∈ primesIn e.1 e.2, ‖χ (p : ZMod q) * atom χ l (y / p)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ primesIn e.1 e.2, massA l := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul]
          calc ‖χ (p : ZMod q)‖ * ‖atom χ l (y / p)‖ ≤ 1 * massA l :=
                mul_le_mul (DirichletCharacter.norm_le_one χ _) (ih _) (norm_nonneg _) zero_le_one
            _ = massA l := one_mul _
      _ = ((primesIn e.1 e.2).card : ℝ) * massA l := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- The atomic chain is a function of the integer part. -/
theorem atom_floor (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) {y : ℝ} (hy : 0 ≤ y) :
    atom χ l y = atom χ l (⌊y⌋₊ : ℝ) := by
  induction l generalizing y with
  | nil =>
    rw [atom_nil, atom_nil]
    have h : (1 ≤ y) ↔ (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      rw [Nat.one_le_cast, Nat.one_le_floor_iff]
    by_cases h1 : 1 ≤ y
    · rw [if_pos h1, if_pos (h.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (h.mpr h2))]
  | cons e l ih =>
    rw [atom_cons, atom_cons]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [ih (div_nonneg hy hp0), ih (div_nonneg (Nat.cast_nonneg _) hp0), Nat.floor_div_natCast,
      Nat.floor_div_natCast, Nat.floor_natCast]

theorem atom_eq_zero_of_lt_pow (χ : DirichletCharacter ℂ q) (l : List (ℝ × ℝ)) {y : ℝ}
    (hy : y < 2 ^ l.length) : atom χ l y = 0 := by
  induction l generalizing y with
  | nil =>
    rw [atom_nil, if_neg]
    simpa using hy
  | cons e l ih =>
    rw [atom_cons]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIn.mp hp).1.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    rw [ih, mul_zero]
    rw [div_lt_iff₀ hp0]
    rw [List.length_cons, pow_succ] at hy
    have h2 : (0 : ℝ) < 2 ^ l.length := by positivity
    nlinarith

theorem atom_eq_zero_of_lt (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, 0 ≤ e.1) {y : ℝ} (hy : y < aprod l) : atom χ l y = 0 := by
  induction l generalizing y with
  | nil =>
    rw [atom_nil, if_neg]
    simpa [aprod] using hy
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, 0 ≤ e'.1 := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have he : 0 ≤ e.1 := hl e List.mem_cons_self
    rw [atom_cons]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp1 : e.1 < p := (mem_primesIn.mp hp).2.1
    have hp0 : (0 : ℝ) < p := by linarith
    rw [ih hl', mul_zero]
    rw [div_lt_iff₀ hp0]
    rw [aprod_cons] at hy
    have h2 := aprod_nonneg hl'
    nlinarith

theorem atom_eq_zero_of_empty (χ : DirichletCharacter ℂ q) {l : List (ℝ × ℝ)}
    (h : ∃ e ∈ l, e.2 ≤ e.1) (y : ℝ) : atom χ l y = 0 := by
  induction l generalizing y with
  | nil =>
    obtain ⟨e, he, _⟩ := h
    simp at he
  | cons e l ih =>
    obtain ⟨e', he', hle⟩ := h
    rw [atom_cons]
    rcases List.mem_cons.mp he' with rfl | he'
    · rw [primesIn_eq_empty hle, Finset.sum_empty]
    · exact Finset.sum_eq_zero fun p _ => by rw [ih ⟨e', he', hle⟩, mul_zero]

/-! ### The continuous chain -/

theorem intervalIntegrable_div_log {A : ℝ → ℝ} (hA : Measurable A) {M : ℝ}
    (hM : ∀ y, |A y| ≤ M) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (y : ℝ) :
    IntervalIntegrable (fun t => A (y / t) / Real.log t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hla : 0 < Real.log a := Real.log_pos ha
  refine Measure.integrableOn_of_bounded (M := M / Real.log a) (by simp)
    ((hA.comp (measurable_const.div measurable_id)).div Real.measurable_log).aestronglyMeasurable
    ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have hlt : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht.1.le
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hla.trans_le hlt)]
  exact div_le_div₀ hM0 (hM _) hla hlt

theorem massC_nonneg {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2) : 0 ≤ massC l := by
  unfold massC
  apply List.prod_nonneg
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1, h2⟩ := hl e he
  exact div_nonneg (by linarith) (Real.log_pos h1).le

theorem cont_props {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2) :
    Monotone (cont l) ∧ (∀ y, 0 ≤ cont l y) ∧ ∀ y, cont l y ≤ massC l := by
  induction l with
  | nil =>
    refine ⟨fun y y' h => ?_, fun y => ?_, fun y => ?_⟩
    · rw [cont_nil, cont_nil]
      by_cases h1 : 1 ≤ y
      · rw [if_pos h1, if_pos (h1.trans h)]
      · rw [if_neg h1]
        split_ifs <;> norm_num
    · rw [cont_nil]
      split_ifs <;> norm_num
    · rw [cont_nil]
      simp only [massC, List.map_nil, List.prod_nil]
      split_ifs <;> norm_num
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, 1 < e'.1 ∧ e'.1 ≤ e'.2 :=
      fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    obtain ⟨hmono, h0, hM⟩ := ih hl'
    obtain ⟨he1, hee⟩ := hl e List.mem_cons_self
    have hla : 0 < Real.log e.1 := Real.log_pos he1
    have hint : ∀ y, IntervalIntegrable (fun t => cont l (y / t) / Real.log t) volume e.1 e.2 :=
      fun y => intervalIntegrable_div_log hmono.measurable
        (fun y => by rw [abs_of_nonneg (h0 y)]; exact hM y) he1 hee y
    have hlog : ∀ t ∈ Set.Icc e.1 e.2, Real.log e.1 ≤ Real.log t :=
      fun t ht => Real.log_le_log (by linarith) ht.1
    refine ⟨fun y y' h => ?_, fun y => ?_, fun y => ?_⟩
    · rw [cont_cons, cont_cons]
      refine intervalIntegral.integral_mono_on hee (hint y) (hint y') fun t ht => ?_
      have ht0 : 0 ≤ t := by linarith [ht.1]
      exact div_le_div_of_nonneg_right (hmono (div_le_div_of_nonneg_right h ht0))
        (hla.le.trans (hlog t ht))
    · rw [cont_cons]
      exact intervalIntegral.integral_nonneg hee fun t ht =>
        div_nonneg (h0 _) (hla.le.trans (hlog t ht))
    · rw [cont_cons]
      calc ∫ t in e.1..e.2, cont l (y / t) / Real.log t
          ≤ ∫ _t in e.1..e.2, massC l / Real.log e.1 := by
            refine intervalIntegral.integral_mono_on hee (hint y) intervalIntegrable_const
              fun t ht => ?_
            exact div_le_div₀ (massC_nonneg hl') (hM _) hla (hlog t ht)
        _ = (e.2 - e.1) / Real.log e.1 * massC l := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
        _ = massC (e :: l) := by simp [massC]

theorem measurable_cont {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2) :
    Measurable (cont l) := (cont_props hl).1.measurable

theorem intervalIntegrable_cont {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2)
    {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (y : ℝ) :
    IntervalIntegrable (fun t => cont l (y / t) / Real.log t) volume a b :=
  intervalIntegrable_div_log (measurable_cont hl)
    (fun y => by rw [abs_of_nonneg ((cont_props hl).2.1 y)]; exact (cont_props hl).2.2 y) ha hab y

theorem cont_eq_zero_of_lt {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 0 < e.1 ∧ e.1 ≤ e.2) {y : ℝ}
    (hy : y < aprod l) : cont l y = 0 := by
  induction l generalizing y with
  | nil =>
    rw [cont_nil, if_neg]
    simpa [aprod] using hy
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, 0 < e'.1 ∧ e'.1 ≤ e'.2 :=
      fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    obtain ⟨he0, hee⟩ := hl e List.mem_cons_self
    rw [cont_cons]
    have h0 : Set.EqOn (fun t => cont l (y / t) / Real.log t) (fun _ => (0 : ℝ))
        (Set.uIcc e.1 e.2) := by
      intro t ht
      rw [Set.uIcc_of_le hee] at ht
      have ht0 : 0 < t := he0.trans_le ht.1
      simp only
      rw [ih hl', zero_div]
      rw [div_lt_iff₀ ht0]
      rw [aprod_cons] at hy
      have h2 := aprod_nonneg (fun e' he' => (hl' e' he').1.le)
      nlinarith [ht.1]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

theorem cont_eq_zero_of_empty {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, e.1 ≤ e.2)
    (h : ∃ e ∈ l, e.2 ≤ e.1) (y : ℝ) : cont l y = 0 := by
  induction l generalizing y with
  | nil =>
    obtain ⟨e, he, _⟩ := h
    simp at he
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, e'.1 ≤ e'.2 := fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    obtain ⟨e', he', hle⟩ := h
    rw [cont_cons]
    rcases List.mem_cons.mp he' with rfl | he'
    · rw [le_antisymm (hl e' List.mem_cons_self) hle, intervalIntegral.integral_same]
    · have h0 : ∀ t, cont l (y / t) / Real.log t = 0 := fun t => by
        rw [ih hl' ⟨e', he', hle⟩, zero_div]
      simp only [h0, intervalIntegral.integral_zero]

/-- The continuous chain of a box of dyadic intervals above `2` is Lipschitz. -/
theorem cont_lipschitz {l : List (ℝ × ℝ)} (hl : ∀ e ∈ l, 2 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1)
    (hne : l ≠ []) {y y' : ℝ} (h : y ≤ y') :
    cont l y' - cont l y ≤ (1 / Real.log 2) ^ l.length * (y' - y) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction l generalizing y y' with
  | nil => exact absurd rfl hne
  | cons e l ih =>
    have hl' : ∀ e' ∈ l, 2 ≤ e'.1 ∧ e'.1 ≤ e'.2 ∧ e'.2 ≤ 2 * e'.1 :=
      fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have hv' : ∀ e' ∈ l, 1 < e'.1 ∧ e'.1 ≤ e'.2 :=
      fun e' he' => ⟨by linarith [(hl' e' he').1], (hl' e' he').2.1⟩
    obtain ⟨he2, hee, hed⟩ := hl e List.mem_cons_self
    have he1 : 1 < e.1 := by linarith
    have hint := fun y => intervalIntegrable_cont hv' he1 hee y
    have hlog : ∀ t ∈ Set.Icc e.1 e.2, Real.log 2 ≤ Real.log t :=
      fun t ht => Real.log_le_log (by norm_num) (he2.trans ht.1)
    rw [cont_cons, cont_cons, ← intervalIntegral.integral_sub (hint y') (hint y)]
    by_cases hl0 : l = []
    · subst hl0
      simp only [cont_nil, List.length_cons, List.length_nil, zero_add, pow_one]
      -- compare with the indicator of `(y, y']`
      have hmaj : IntegrableOn (Set.indicator (Set.Ioc y y') fun _ : ℝ => 1 / Real.log 2)
          (Set.Ioc e.1 e.2) :=
        (integrableOn_const (by simp)).indicator measurableSet_Ioc
      have hI := hint y'
      have hI2 := hint y
      simp only [cont_nil] at hI hI2
      rw [intervalIntegral.integral_of_le hee]
      calc ∫ t in Set.Ioc e.1 e.2, ((if 1 ≤ y' / t then (1 : ℝ) else 0) / Real.log t -
            (if 1 ≤ y / t then (1 : ℝ) else 0) / Real.log t)
          ≤ ∫ t in Set.Ioc e.1 e.2,
              Set.indicator (Set.Ioc y y') (fun _ : ℝ => 1 / Real.log 2) t := by
            refine setIntegral_mono_on ((hI.1).sub (hI2.1)) hmaj measurableSet_Ioc fun t ht => ?_
            have ht0 : 0 < t := by linarith [ht.1]
            have hlt := hlog t ⟨ht.1.le, ht.2⟩
            have e1 : ∀ z : ℝ, (1 ≤ z / t) ↔ t ≤ z := fun z => by rw [le_div_iff₀ ht0, one_mul]
            simp only [e1]
            by_cases h1 : t ≤ y
            · rw [if_pos h1, if_pos (h1.trans h), sub_self]
              exact Set.indicator_nonneg (fun _ _ => by positivity) _
            · by_cases h2 : t ≤ y'
              · rw [if_neg h1, if_pos h2, zero_div, sub_zero,
                  Set.indicator_of_mem (show t ∈ Set.Ioc y y' from ⟨not_le.mp h1, h2⟩)]
                exact div_le_div_of_nonneg_left zero_le_one hlog2 hlt
              · rw [if_neg h1, if_neg h2, sub_self]
                exact Set.indicator_nonneg (fun _ _ => by positivity) _
        _ = 1 / Real.log 2 * volume.real (Set.Ioc e.1 e.2 ∩ Set.Ioc y y') := by
            rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ 1 / Real.log 2 * (y' - y) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc volume.real (Set.Ioc e.1 e.2 ∩ Set.Ioc y y') ≤ volume.real (Set.Ioc y y') :=
                  measureReal_mono Set.inter_subset_right (by simp)
              _ = y' - y := Real.volume_real_Ioc_of_le h
    · have ih' := fun {y y' : ℝ} (h : y ≤ y') => ih hl' hl0 h
      have hpos : 0 ≤ (1 / Real.log 2) ^ l.length := by positivity
      calc ∫ t in e.1..e.2, (cont l (y' / t) / Real.log t - cont l (y / t) / Real.log t)
          ≤ ∫ _t in e.1..e.2, (1 / Real.log 2) ^ l.length * (y' - y) / (e.1 * Real.log 2) := by
            refine intervalIntegral.integral_mono_on hee ((hint y').sub (hint y))
              intervalIntegrable_const fun t ht => ?_
            have ht0 : 0 < t := by linarith [ht.1]
            have hlt := hlog t ht
            have hd : y / t ≤ y' / t := div_le_div_of_nonneg_right h ht0.le
            have h3 := ih' hd
            rw [← sub_div]
            have h4 : y' / t - y / t = (y' - y) / t := by ring
            rw [h4] at h3
            calc (cont l (y' / t) - cont l (y / t)) / Real.log t
                ≤ ((1 / Real.log 2) ^ l.length * ((y' - y) / t)) / Real.log t :=
                  div_le_div_of_nonneg_right h3 (hlog2.le.trans hlt)
              _ = (1 / Real.log 2) ^ l.length * (y' - y) / (t * Real.log t) := by
                  field_simp
              _ ≤ (1 / Real.log 2) ^ l.length * (y' - y) / (e.1 * Real.log 2) := by
                  apply div_le_div_of_nonneg_left (mul_nonneg hpos (by linarith)) (by positivity)
                  exact mul_le_mul ht.1 hlt hlog2.le ht0.le
        _ = (e.2 - e.1) / e.1 * ((1 / Real.log 2) ^ (l.length + 1) * (y' - y)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, pow_succ]
            field_simp
        _ ≤ 1 * ((1 / Real.log 2) ^ (l.length + 1) * (y' - y)) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (by linarith))
            rw [div_le_one (by linarith)]
            linarith
        _ = (1 / Real.log 2) ^ (e :: l).length * (y' - y) := by
            rw [one_mul, List.length_cons]

/-! ### Additivity in one interval -/

theorem primesIn_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    primesIn a c = primesIn a b ∪ primesIn b c := by
  ext p
  simp only [Finset.mem_union, mem_primesIn]
  constructor
  · rintro ⟨hp, h1, h2⟩
    by_cases h : (p : ℝ) ≤ b
    · exact Or.inl ⟨hp, h1, h⟩
    · exact Or.inr ⟨hp, not_le.mp h, h2⟩
  · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩)
    · exact ⟨hp, h1, h2.trans hbc⟩
    · exact ⟨hp, lt_of_le_of_lt hab h1, h2⟩

theorem primesIn_disjoint (a b c : ℝ) : Disjoint (primesIn a b) (primesIn b c) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have := (mem_primesIn.mp h1).2.2
  have := (mem_primesIn.mp h2).2.1
  linarith

theorem atom_split (χ : DirichletCharacter ℂ q) (pre : List (ℝ × ℝ)) {c : ℕ → ℝ}
    (hc : Monotone c) (K : ℕ) (l : List (ℝ × ℝ)) (y : ℝ) :
    atom χ (pre ++ (c 0, c K) :: l) y =
      ∑ k ∈ range K, atom χ (pre ++ (c k, c (k + 1)) :: l) y := by
  induction pre generalizing y with
  | nil =>
    simp only [List.nil_append]
    induction K with
    | zero =>
      rw [atom_cons, primesIn_eq_empty le_rfl]
      simp
    | succ K ihK =>
      rw [Finset.sum_range_succ, ← ihK, atom_cons, atom_cons, atom_cons]
      simp only
      rw [primesIn_union (hc (Nat.zero_le K)) (hc (Nat.le_succ K)),
        Finset.sum_union (primesIn_disjoint _ _ _)]
  | cons e pre ih =>
    simp only [List.cons_append, atom_cons, ih, Finset.mul_sum]
    rw [Finset.sum_comm]

theorem cont_split (pre : List (ℝ × ℝ)) (hpre : ∀ e ∈ pre, 1 < e.1 ∧ e.1 ≤ e.2) {c : ℕ → ℝ}
    (hc : Monotone c) (h1 : 1 < c 0) (K : ℕ) {l : List (ℝ × ℝ)}
    (hl : ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2) (y : ℝ) :
    cont (pre ++ (c 0, c K) :: l) y =
      ∑ k ∈ range K, cont (pre ++ (c k, c (k + 1)) :: l) y := by
  induction pre generalizing y with
  | nil =>
    simp only [List.nil_append, cont_cons]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      intervalIntegrable_cont hl (lt_of_lt_of_le h1 (hc (Nat.zero_le k)))
        (hc (Nat.le_succ k)) y).symm
  | cons e pre ih =>
    have hpre' : ∀ e' ∈ pre, 1 < e'.1 ∧ e'.1 ≤ e'.2 :=
      fun e' he' => hpre e' (List.mem_cons_of_mem _ he')
    obtain ⟨he1, hee⟩ := hpre e List.mem_cons_self
    have hval : ∀ k, ∀ e' ∈ pre ++ (c k, c (k + 1)) :: l, 1 < e'.1 ∧ e'.1 ≤ e'.2 := by
      intro k e' he'
      rcases List.mem_append.mp he' with h | h
      · exact hpre' e' h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨lt_of_lt_of_le h1 (hc (Nat.zero_le k)), hc (Nat.le_succ k)⟩
        · exact hl e' h
    simp only [List.cons_append, cont_cons, ih hpre', Finset.sum_div]
    rw [intervalIntegral.integral_finsetSum fun k _ => intervalIntegrable_cont (hval k) he1 hee y]

end

end Goldbach.DSBox
