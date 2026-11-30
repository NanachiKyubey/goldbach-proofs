import Mathlib

/- The parent is the high-cofactor premise of the public B13 real-part
   reduction by zsc907, cut 9cfb3c712353c1bc02aa04be.
   Dividing its cofactor range again exposes a short divisor range in
   the upper piece through the exact identity a * (m / a) = m. -/
-- child 1 zh: 深次弧实部估计，右侧余因子介于 n^(33/64) 和 n^(7/12)，右侧除数至多 n^(31/64)。
-- child 1 en: Deep-minor real-part saving with right cofactors between the floors of n^(33/64) and n^(7/12), and right divisors at most the floor of n^(31/64).
-- child 2 zh: 深次弧实部估计，右侧余因子超过 n^(7/12)，右侧除数至多 n^(5/12)。
-- child 2 en: Deep-minor real-part saving for right cofactors above the floor of n^(7/12) and right divisors at most the floor of n^(5/12).

open Finset MeasureTheory

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut859e972b6c021cc2e8f006ee
  (hMiddle :
    let P := fun (t : ℝ) => Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)
    let F := fun (n : ℕ) (s : ℝ) => ⌊(n : ℝ)^s⌋₊
    let D := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a : ℝ)/q| ≤ (↑(256 * F n (1/3) * (Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*n)}
    let W := fun (n l r p q m : ℕ) => ∑ a ∈ m.divisors with l < a ∧ a ≤ r ∧
      max (F n (1/16)) p < m/a ∧ m/a ≤ q,
      (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
        ArithmeticFunction.vonMangoldt (m/a)
    let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) =>
      ∑ m ∈ Ioo (F n (63/64)) (n - F n (63/64)), (w m : ℂ) * P ((m : ℝ)*t)
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∫ t in (0 : ℝ)..1, (D n)ᶜ.indicator (fun x =>
        S n (W n (F n (1/16)) (F n (1/4)) 0 n) x *
        S n (W n (F n (1/3)) (F n (31/64)) (F n (33/64)) (F n (7/12))) x *
        P (-(n : ℝ)*x)) t).re| ≤ ε * n)
  (hLong :
    let P := fun (t : ℝ) => Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)
    let F := fun (n : ℕ) (s : ℝ) => ⌊(n : ℝ)^s⌋₊
    let D := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a : ℝ)/q| ≤ (↑(256 * F n (1/3) * (Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*n)}
    let W := fun (n l r p q m : ℕ) => ∑ a ∈ m.divisors with l < a ∧ a ≤ r ∧
      max (F n (1/16)) p < m/a ∧ m/a ≤ q,
      (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
        ArithmeticFunction.vonMangoldt (m/a)
    let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) =>
      ∑ m ∈ Ioo (F n (63/64)) (n - F n (63/64)), (w m : ℂ) * P ((m : ℝ)*t)
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(∫ t in (0 : ℝ)..1, (D n)ᶜ.indicator (fun x =>
        S n (W n (F n (1/16)) (F n (1/4)) 0 n) x *
        S n (W n (F n (1/3)) (F n (5/12)) (F n (7/12)) (n)) x *
        P (-(n : ℝ)*x)) t).re| ≤ ε * n) :  (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 (1 / 3 : ℝ) ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ (↑((256 : ℕ) * x2 x3 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x5 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 x8 x9 : ℕ) => ∑ x10 ∈ x9.divisors with x5 < x10 ∧ x10 ≤ x6 ∧ Max.max (x2 x4 (1 / 16 : ℝ)) x7 < x9 / x10 ∧ x9 / x10 ≤ x8, (∑ x11 ∈ x10.divisors with x2 x4 (1 / 16 : ℝ) < x11, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x9 / x10); have x5 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℕ → ℝ) (x7 : ℝ) => ∑ x8 ∈ Finset.Ioo (x2 x5 (63 / 64 : ℝ)) (x5 - x2 x5 (63 / 64 : ℝ)), (↑(x6 x8) : ℂ) * x1 ((↑x8 : ℝ) * x7); have x6 : ℕ → ℕ := fun (x6 : ℕ) => x2 x6 (33 / 64 : ℝ); ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → |(∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x10)ᶜ.indicator (fun (x14 : ℝ) => x5 x10 (x4 x10 (x2 x10 (1 / 16 : ℝ)) (x2 x10 (1 / 4 : ℝ)) (0 : ℕ) x10) x14 * x5 x10 (x4 x10 (x2 x10 (1 / 3 : ℝ)) (x2 x10 (2 / 3 : ℝ)) (x6 x10) x10) x14 * x1 (-(↑x10 : ℝ) * x14)) x13).re| ≤ x7 * (↑x10 : ℝ)) := by
  let P (t : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)
  let F (n : ℕ) (s : ℝ) : ℕ := ⌊(n : ℝ)^s⌋₊
  let D (n : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
    |t-(a : ℝ)/q| ≤ (↑(256 * F n (1/3) * (Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*n)}
  let W (n l r p q m : ℕ) : ℝ := ∑ a ∈ m.divisors with l < a ∧ a ≤ r ∧
    max (F n (1/16)) p < m/a ∧ m/a ≤ q,
    (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
      ArithmeticFunction.vonMangoldt (m/a)
  let S (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ m ∈ Ioo (F n (63/64)) (n - F n (63/64)), (w m : ℂ) * P ((m : ℝ)*t)
  let left (n : ℕ) := W n (F n (1/16)) (F n (1/4)) 0 n
  let right (n : ℕ) := W n (F n (1/3)) (F n (2/3)) (F n (33/64)) n
  let middle (n : ℕ) := W n (F n (1/3)) (F n (31/64)) (F n (33/64)) (F n (7/12))
  let long (n : ℕ) := W n (F n (1/3)) (F n (5/12)) (F n (7/12)) n
  let J (n : ℕ) (v : ℕ → ℝ) : ℂ := ∫ t in (0 : ℝ)..1,
    (D n)ᶜ.indicator (fun x => S n (left n) x * S n v x * P (-(n : ℝ)*x)) t
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    |(J n (middle n)).re| ≤ ε * n at hMiddle
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    |(J n (long n)).re| ≤ ε * n at hLong
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    |(J n (right n)).re| ≤ ε * n

  have divisorBound (n m a : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) (ha : a ∈ m.divisors)
      (s r : ℝ) (hr : r + s = 1) (hb : F n s < m/a) : a ≤ F n r := by
    have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have limit : (n : ℝ)^r * (n : ℝ)^s = n := by rw [← Real.rpow_add hnPos, hr, Real.rpow_one]
    have size : (n : ℝ)^s < (m/a : ℕ) := Nat.lt_of_floor_lt hb
    have product : (a : ℝ) * (m/a : ℕ) ≤ n := by
      have eq : a * (m/a) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
      exact_mod_cast eq.le.trans hm
    by_contra! h
    have bound : (n : ℝ)^r < (a : ℝ) := Nat.lt_of_floor_lt h
    have strict : (n : ℝ)^r * (n : ℝ)^s < (a : ℝ) * (m/a : ℕ) :=
      (mul_lt_mul_of_pos_right bound (Real.rpow_pos_of_pos hnPos _)).trans_le
        (mul_le_mul_of_nonneg_left size.le (Nat.cast_nonneg a))
    rw [limit] at strict
    exact (not_lt_of_ge product) strict

  have splitWeight (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) :
      right n m = middle n m + long n m := by
    have base : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have lo : F n (33/64) ≤ F n (7/12) :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le base (by norm_num))
    have rm : F n (31/64) ≤ F n (2/3) :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le base (by norm_num))
    have rl : F n (5/12) ≤ F n (2/3) :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le base (by norm_num))
    simp only [right, middle, long, W, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have ca : m/a ≤ n := (Nat.div_le_self m a).trans hm
    have middleBound (h : F n (33/64) < m/a) : a ≤ F n (31/64) :=
      divisorBound n m a hn hm ha (33/64) (31/64) (by norm_num) h
    have longBound (h : F n (7/12) < m/a) : a ≤ F n (5/12) :=
      divisorBound n m a hn hm ha (7/12) (5/12) (by norm_num) h
    by_cases hFull : F n (1/3) < a ∧ a ≤ F n (2/3) ∧
        max (F n (1/16)) (F n (33/64)) < m/a ∧ m/a ≤ n
    · by_cases hShort : m/a ≤ F n (7/12)
      · have hMid : F n (1/3) < a ∧ a ≤ F n (31/64) ∧
            max (F n (1/16)) (F n (33/64)) < m/a ∧ m/a ≤ F n (7/12) :=
          ⟨hFull.1, middleBound ((le_max_right _ _).trans_lt hFull.2.2.1), hFull.2.2.1, hShort⟩
        have hNoLong : ¬(F n (1/3) < a ∧ a ≤ F n (5/12) ∧
            max (F n (1/16)) (F n (7/12)) < m/a ∧ m/a ≤ n) := by omega
        simp only [ite_eq_left hFull, ite_eq_left hMid, ite_eq_right hNoLong, add_zero]
      · have hLongBand : F n (1/3) < a ∧ a ≤ F n (5/12) ∧
            max (F n (1/16)) (F n (7/12)) < m/a ∧ m/a ≤ n := by
          refine ⟨hFull.1, longBound (lt_of_not_ge hShort), ?_, ca⟩
          omega
        have hNoMid : ¬(F n (1/3) < a ∧ a ≤ F n (31/64) ∧
            max (F n (1/16)) (F n (33/64)) < m/a ∧ m/a ≤ F n (7/12)) := by omega
        simp only [ite_eq_left hFull, ite_eq_left hLongBand, ite_eq_right hNoMid, zero_add]
    · have hNoMid : ¬(F n (1/3) < a ∧ a ≤ F n (31/64) ∧
          max (F n (1/16)) (F n (33/64)) < m/a ∧ m/a ≤ F n (7/12)) := by omega
      have hNoLong : ¬(F n (1/3) < a ∧ a ≤ F n (5/12) ∧
          max (F n (1/16)) (F n (7/12)) < m/a ∧ m/a ≤ n) := by omega
      simp only [ite_eq_right hFull, ite_eq_right hNoMid, ite_eq_right hNoLong, add_zero]

  have measurableD (n : ℕ) : MeasurableSet (D n) := by
    let arcs (q a : ℕ) : Set ℝ := if 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q then
      {t | |t-(a : ℝ)/q| ≤ (↑(256 * F n (1/3) * (Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q : ℝ)*n)}
      else ∅
    have union : D n = ⋃ q : ℕ, ⋃ a : ℕ, arcs q a := by
      ext t
      simp only [D, Set.mem_ofPred_eq, Set.mem_iUnion, arcs]
      constructor
      · rintro ⟨q, a, hq, hB, ha, hc, ht⟩
        refine ⟨q, a, ?_⟩
        rw [ite_eq_left (show 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q from ⟨hq, hB, ha, hc⟩)]
        exact ht
      · rintro ⟨q, a, ht⟩
        split at ht
        · rename_i h
          exact ⟨q, a, h.1, h.2.1, h.2.2.1, h.2.2.2, ht⟩
        · exact (Set.notMem_empty t ht).elim
    rw [union]
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    unfold arcs
    split
    · exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
    · exact MeasurableSet.empty

  have continuousS (n : ℕ) (w : ℕ → ℝ) : Continuous (S n w) := by
    unfold S P
    fun_prop
  have integrableJ (n : ℕ) (v : ℕ → ℝ) :
      IntervalIntegrable ((D n)ᶜ.indicator (fun x => S n (left n) x * S n v x *
        P (-(n : ℝ)*x))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hc : Continuous (fun x => S n (left n) x * S n v x * P (-(n : ℝ)*x)) := by
      apply ((continuousS n (left n)).mul (continuousS n v)).mul
      unfold P
      fun_prop
    exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
      (measurableD n).compl

  have splitIntegral (n : ℕ) (hn : 1 ≤ n) :
      J n (right n) = J n (middle n) + J n (long n) := by
    have splitSeries (t : ℝ) : S n (right n) t = S n (middle n) t + S n (long n) t := by
      unfold S
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro m hm
      have hm' : m ≤ n := ((mem_Ioo.mp hm).2.le).trans (Nat.sub_le _ _)
      rw [splitWeight n m hn hm', Complex.ofReal_add, add_mul]
    unfold J
    rw [← intervalIntegral.integral_add (integrableJ n (middle n)) (integrableJ n (long n))]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ (D n)ᶜ <;> simp [ht, splitSeries, mul_add, add_mul]

  intro ε hε
  obtain ⟨N₁, h₁⟩ := hMiddle (ε/2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hLong (ε/2) (by positivity)
  refine ⟨max 1 (max N₁ N₂), fun n hn he => ?_⟩
  rw [splitIntegral n (by omega), Complex.add_re]
  exact (abs_add_le _ _).trans (by
    linarith only [h₁ n (by omega) he, h₂ n (by omega) he])
