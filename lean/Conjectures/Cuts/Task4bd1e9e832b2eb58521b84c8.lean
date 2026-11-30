import Mathlib
import Conjectures.Goldbach.FrontierMedcoreModelFloor

open Filter Real Finset MeasureTheory

namespace ArcSplitDraft


theorem evBound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    2 * (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) < n := by
  have hlo := (isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).bound (c := 1 / 8) (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually hlo)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hb := hN n hnN
  simp only [Real.norm_eq_abs] at hb
  rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by positivity)] at hb
  -- Nat.log bound
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hk : ((Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / 4 : ℝ) / 4 := by
    have h1 := Real.natLog_le_logb (n + 2) 2
    push_cast at h1
    have h2 : Real.logb 2 ((n : ℝ) + 2) ≤ 2 * Real.log ((n : ℝ) + 2) := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      have := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)
      nlinarith
    linarith
  have hk0 : (0 : ℝ) ≤ ((Nat.log 2 (n + 2) : ℕ) : ℝ) := by positivity
  have hQ : (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / 2 : ℝ) / 16 := by
    push_cast
    have hsq : (((n : ℝ) + 2) ^ (1 / 4 : ℝ)) ^ 2 = ((n : ℝ) + 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    calc ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 2 ≤ (((n : ℝ) + 2) ^ (1 / 4 : ℝ) / 4) ^ 2 :=
          pow_le_pow_left₀ hk0 hk 2
      _ = ((n : ℝ) + 2) ^ (1 / 2 : ℝ) / 16 := by rw [div_pow, hsq]; norm_num
  have h3 : ((n : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have : ((n : ℝ) + 2) ≤ 4 * n := by linarith
    calc ((n : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ (4 * (n : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hx.le this (by norm_num)
      _ = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hn0.le]
          congr 1
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hP : (0 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := by positivity
  have hcomb : (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) ≤ n := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    calc (n : ℝ) ^ (1 / 2 + (1 / 6 + 1 / 5) : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  calc 2 * (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ))
      ≤ 2 * (((n : ℝ) + 2) ^ (1 / 2 : ℝ) / 16) * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
        gcongr
    _ ≤ 2 * (2 * (n : ℝ) ^ (1 / 2 : ℝ) / 16) * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
        gcongr
    _ = ((n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ))) / 4 := by ring
    _ ≤ n / 4 := by gcongr
    _ < n := by linarith



theorem one_le_abs_sub_of_ne {m k : ℕ} (h : m ≠ k) : (1 : ℝ) ≤ |(m : ℝ) - k| := by
  rcases lt_or_gt_of_ne h with h | h
  · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

theorem arcs_integral (Q P : ℕ) (δ : ℕ → ℝ) (hQ1 : 1 ≤ Q)
    (hsep : ∀ q q' : ℕ, Q < q → q ≤ P → Q < q' → q' ≤ P → δ q + δ q' < 1 / ((q : ℝ) * q'))
    (hsmall : ∀ q : ℕ, Q < q → q ≤ P → δ q < 1 / (q : ℝ))
    (hδ0 : ∀ q : ℕ, 0 ≤ δ q) (f : ℝ → ℂ) (hf : Continuous f) :
    ∫ t in (0 : ℝ)..1, {x : ℝ | ∃ q a : ℕ, Q < q ∧ q ≤ P ∧ 1 ≤ q ∧ a ≤ q ∧ a.Coprime q ∧
        |x - (a : ℝ) / q| ≤ δ q}.indicator f t
      = ∑ q ∈ Ioc Q P, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
          ∫ t in ((a : ℝ) / q - δ q)..((a : ℝ) / q + δ q), f t := by
  set T : Finset (Σ _ : ℕ, ℕ) := (Ioc Q P).sigma (fun q => (range (q + 1)).filter (fun a => a.Coprime q)) with hT
  set J : (Σ _ : ℕ, ℕ) → Set ℝ := fun i => Set.Icc ((i.2 : ℝ) / i.1 - δ i.1) ((i.2 : ℝ) / i.1 + δ i.1) with hJ
  have memT : ∀ i : (Σ _ : ℕ, ℕ), i ∈ T ↔ Q < i.1 ∧ i.1 ≤ P ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1 := by
    intro i
    simp only [hT, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, by omega, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, by omega, h4⟩
  have hSeq : {x : ℝ | ∃ q a : ℕ, Q < q ∧ q ≤ P ∧ 1 ≤ q ∧ a ≤ q ∧ a.Coprime q ∧
        |x - (a : ℝ) / q| ≤ δ q} = ⋃ i ∈ T, J i := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hJ, Set.mem_Icc, exists_prop]
    constructor
    · rintro ⟨q, a, h1, h2, -, h4, h5, h6⟩
      refine ⟨⟨q, a⟩, (memT _).2 ⟨h1, h2, h4, h5⟩, ?_⟩
      rw [abs_le] at h6; constructor <;> linarith [h6.1, h6.2]
    · rintro ⟨⟨q, a⟩, hi, hx⟩
      obtain ⟨h1, h2, h4, h5⟩ := (memT _).1 hi
      simp only at h1 h2 h4 h5 hx
      refine ⟨q, a, h1, h2, by omega, h4, h5, ?_⟩
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  -- facts about an index
  have qpos : ∀ i ∈ T, (2 : ℝ) ≤ i.1 := by
    intro i hi; have := ((memT i).1 hi).1
    exact_mod_cast (show 2 ≤ i.1 by omega)
  have aRange : ∀ i ∈ T, 1 ≤ i.2 ∧ i.2 + 1 ≤ i.1 := by
    intro i hi
    obtain ⟨h1, -, h3, h4⟩ := (memT i).1 hi
    constructor
    · by_contra h0
      have : i.2 = 0 := by omega
      rw [this, Nat.coprime_zero_left] at h4; omega
    · by_contra h0
      have : i.2 = i.1 := by omega
      rw [this, Nat.coprime_self] at h4; omega
  have hsub : (⋃ i ∈ T, J i) ⊆ Set.Ioc 0 1 := by
    intro x hx
    simp only [Set.mem_iUnion, hJ, Set.mem_Icc, exists_prop] at hx
    obtain ⟨i, hi, hx1, hx2⟩ := hx
    obtain ⟨h1, h2, -, -⟩ := (memT i).1 hi
    have hq := qpos i hi
    obtain ⟨ha1, ha2⟩ := aRange i hi
    have hs := hsmall i.1 h1 h2
    have hq0 : (0 : ℝ) < i.1 := by linarith
    have ha1' : (1 : ℝ) ≤ i.2 := by exact_mod_cast ha1
    have ha2' : (i.2 : ℝ) + 1 ≤ i.1 := by exact_mod_cast ha2
    have e1 : 1 / (i.1 : ℝ) ≤ (i.2 : ℝ) / i.1 := by
      apply div_le_div_of_nonneg_right ha1' hq0.le
    have e2 : (i.2 : ℝ) / i.1 + 1 / (i.1 : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hq0]; exact ha2'
    constructor <;> linarith
  have hdisj : Set.Pairwise (↑T : Set (Σ _ : ℕ, ℕ)) (Function.onFun Disjoint J) := by
    rintro ⟨q, a⟩ hi ⟨q', a'⟩ hj hne
    obtain ⟨h1, h2, h3, h4⟩ := (memT _).1 hi
    obtain ⟨h1', h2', h3', h4'⟩ := (memT _).1 hj
    simp only at h1 h2 h3 h4 h1' h2' h3' h4'
    have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hq' : (0 : ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
    have hcross : a * q' ≠ a' * q := by
      intro heq
      have d1 : q ∣ q' := (Nat.Coprime.symm h4).dvd_of_dvd_mul_left ⟨a', by rw [heq]; ring⟩
      have d2 : q' ∣ q := (Nat.Coprime.symm h4').dvd_of_dvd_mul_left ⟨a, by rw [← heq]; ring⟩
      have hqq : q = q' := Nat.dvd_antisymm d1 d2
      subst hqq
      have : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) heq
      subst this
      exact hne rfl
    have hgap : 1 / ((q : ℝ) * q') ≤ |(a : ℝ) / q - (a' : ℝ) / q'| := by
      have h1 := one_le_abs_sub_of_ne hcross
      push_cast at h1
      have : (a : ℝ) / q - (a' : ℝ) / q' = ((a : ℝ) * q' - a' * q) / (q * q') := by
        field_simp
      rw [this, abs_div, abs_of_pos (mul_pos hq hq')]
      exact div_le_div_of_nonneg_right h1 (mul_pos hq hq').le
    have hs := hsep q q' h1 h2 h1' h2'
    show Disjoint (J ⟨q, a⟩) (J ⟨q', a'⟩)
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [hJ, Set.mem_Icc] at hx hx'
    have : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ δ q + δ q' := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    linarith
  have hmeas : MeasurableSet (⋃ i ∈ T, J i) :=
    Finset.measurableSet_biUnion T (fun i _ => measurableSet_Icc)
  rw [hSeq, intervalIntegral.integral_of_le zero_le_one, integral_indicator hmeas,
    Measure.restrict_restrict hmeas, Set.inter_eq_left.2 hsub,
    integral_biUnion_finset T (fun i _ => measurableSet_Icc) hdisj
      (fun i _ => hf.integrableOn_Icc), Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [intervalIntegral.integral_of_le (by linarith [hδ0 q]), integral_Icc_eq_integral_Ioc]

end ArcSplitDraft

theorem Conjectures.Cuts.Task4bd1e9e832b2eb58521b84c8 : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 5 : ℝ)⌋₊; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑x4 : ℝ) / (↑x3 : ℝ); have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => (↑(x1 x4) : ℝ) * (↑x4 : ℝ) ^ (1 / 6 : ℝ) / ((↑x5 : ℝ) * (↑x4 : ℝ)); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), x1 x5 < x7 ∧ x7 ≤ x2 x5 ∧ (1 : ℕ) ≤ x7 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - x3 x7 x8| ≤ x4 x5 x7}; have x6 : ℕ → (ℕ → ℕ → ℝ → ℂ) → ℂ := fun (x6 : ℕ) (x7 : ℕ → ℕ → ℝ → ℂ) => ∑ x8 ∈ Finset.Ioc (x1 x6) (x2 x6), ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)) with x9.Coprime x8, ∫ (x10 : ℝ) in x3 x8 x9 - x4 x6 x8..x3 x8 x9 + x4 x6 x8, x7 x8 x9 x10; ∃ (x7 : ℕ), ∀ x8 ≥ x7, ∀ (x10 : ℝ → ℂ), Continuous x10 → ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8).indicator x10 x12 = x6 x8 fun (x12 x13 : ℕ) => x10) := by
  dsimp only
  obtain ⟨N, hN⟩ := ArcSplitDraft.evBound
  refine ⟨max N 1, fun n hn f hf => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hb := hN n hnN
  set Qn : ℕ := Nat.log 2 (n + 2) ^ 2 with hQn
  set Pn : ℕ := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ with hPn
  set s : ℝ := (n : ℝ) ^ (1 / 6 : ℝ) with hs
  set r : ℝ := (n : ℝ) ^ (1 / 5 : ℝ) with hr
  have hs0 : 0 ≤ s := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hQ0 : (0 : ℝ) ≤ (Qn : ℝ) := by positivity
  have hQ1 : 1 ≤ Qn := Nat.one_le_pow _ _ (Nat.log_pos (by norm_num) (by omega))
  have hqP : ∀ q : ℕ, q ≤ Pn → (q : ℝ) ≤ r := fun q hq => (Nat.le_floor_iff hr0).1 hq
  have key : ∀ q q' : ℕ, q ≤ Pn → q' ≤ Pn → (Qn : ℝ) * s * ((q : ℝ) + q') < n := by
    intro q q' hq hq'
    have h1 := hqP q hq
    have h2 := hqP q' hq'
    calc (Qn : ℝ) * s * ((q : ℝ) + q') ≤ (Qn : ℝ) * s * (2 * r) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hQ0 hs0)
      _ = 2 * (Qn : ℝ) * (s * r) := by ring
      _ < n := hb
  refine ArcSplitDraft.arcs_integral Qn Pn (fun q => (Qn : ℝ) * s / ((q : ℝ) * n)) hQ1 ?_ ?_
    (fun q => by positivity) f hf
  · intro q q' h1 h2 h1' h2'
    have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hq' : (0 : ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
    have k := key q q' h2 h2'
    have e1 : (Qn : ℝ) * s / ((q : ℝ) * n) + (Qn : ℝ) * s / ((q' : ℝ) * n)
        = (Qn : ℝ) * s * ((q : ℝ) + q') / ((q : ℝ) * q' * n) := by
      field_simp; ring
    have e2 : 1 / ((q : ℝ) * q') = (n : ℝ) / ((q : ℝ) * q' * n) := by
      field_simp
    show (Qn : ℝ) * s / ((q : ℝ) * n) + (Qn : ℝ) * s / ((q' : ℝ) * n) < 1 / ((q : ℝ) * q')
    rw [e1, e2]
    exact div_lt_div_of_pos_right k (by positivity)
  · intro q h1 h2
    have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have k := key q q h2 h2
    have k' : (Qn : ℝ) * s < n := by nlinarith [mul_nonneg hQ0 hs0]
    show (Qn : ℝ) * s / ((q : ℝ) * n) < 1 / (q : ℝ)
    rw [div_lt_div_iff₀ (by positivity) hq]
    nlinarith
