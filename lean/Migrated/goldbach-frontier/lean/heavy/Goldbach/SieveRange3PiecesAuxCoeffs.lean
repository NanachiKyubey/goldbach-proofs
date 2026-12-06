import Goldbach.SieveRange3PiecesAuxIntervals

/-! Support and the interval coefficient budget for the Type I multipliers. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (one_lt_x abs_mu_le_one mem_prod_I)

namespace SieveRange3Pieces

private theorem cell_factor_bound {n q : ℕ} (hn : 1 < n) (hq : 0 < q) :
    (q : ℝ) ≤ (n : ℝ) ^ (((sr3Cell n q : ℝ) + 1) / 960) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn'
  have hcell : 960 * Real.log q ≤ ((sr3Cell n q : ℝ) + 1) * Real.log n :=
    ((div_lt_iff₀ (Real.log_pos hn')).mp (Nat.lt_floor_add_one _)).le
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr hq) (Real.rpow_pos_of_pos hn0 _)).mp
  rw [Real.log_rpow hn0]
  linarith only [hcell]

private theorem product_cell_bound {n : ℕ} (hn : 1 < n) (l : List ℕ)
    (hl : ∀ q ∈ l, 0 < q) :
    (l.prod : ℝ) ≤ (n : ℝ) ^ ((((l.map (sr3Cell n)).sum + l.length : ℕ) : ℝ) / 960) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.prod_cons, Nat.cast_mul]
    calc
      _ ≤ (n : ℝ) ^ (((sr3Cell n q : ℝ) + 1) / 960) *
          (n : ℝ) ^ ((((l.map (sr3Cell n)).sum + l.length : ℕ) : ℝ) / 960) :=
        mul_le_mul (cell_factor_bound hn (hl q (by simp)))
          (ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))) (Nat.cast_nonneg _)
          (Real.rpow_nonneg hn0.le _)
      _ = _ := by
        rw [← Real.rpow_add hn0]
        congr 1
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]
        ring

private theorem divisor_level {X n d : ℕ} (hX : 4 ≤ X) (hn : n ∈ srI X)
    (hc : sr3Coeff X n d ≠ 0) : (d : ℝ) ≤ x X ^ sr3Level := by
  have hx := one_lt_x (show 3 ≤ X by omega)
  have hnlo := (mem_Ioc.mp hn).1
  have hn' : 1 < n := by omega
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnX : (n : ℝ) ≤ x X := Nat.cast_le.mpr
    ((mem_Ioc.mp hn).2.trans (Nat.div_le_self _ _))
  have hlevel : 0 ≤ sr3Level := by norm_num [sr3Level]
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hc (by simp [sr3Coeff])
  by_cases hd1 : d = 1
  · simpa [hd1] using Real.one_le_rpow hx.le hlevel
  by_cases hm : Squarefree d ∧ sr3Num (d.primeFactorsList.map (sr3Cell n)) ≠ 0
  · have helig := (num_eligible hm.2).2
    rw [List.length_map] at helig
    calc
      _ = (d.primeFactorsList.prod : ℝ) := by rw [Nat.prod_primeFactorsList hd0]
      _ ≤ _ := (product_cell_bound hn' _ (fun _ => Nat.pos_of_mem_primeFactorsList)).trans
        ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn'.le) (by
          unfold sr3Level
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr helig) (by norm_num))).trans
          (Real.rpow_le_rpow hn0.le hnX hlevel))
  by_cases hr : d.Prime ∧ sr3Root X d
  · obtain ⟨hdp, j, hj, hjI⟩ := hr
    have hsq : d ^ 2 ≤ X :=
      (pow_le_pow_right₀ (Nat.one_le_of_lt hdp.pos) (mem_Icc.mp hj).1).trans
        ((mem_Ioc.mp hjI).2.trans (Nat.div_le_self _ _))
    calc
      _ ≤ x X ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) (zero_lt_one.trans hx).le]
        change (d : ℝ) ^ 2 ≤ (X : ℝ)
        exact_mod_cast hsq
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [sr3Level])
  by_cases hs : d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (sr3Cell n d.sqrt + 1) ≤ 549
  · have hcell : (2 : ℝ) * ((sr3Cell n d.sqrt : ℝ) + 1) ≤ 549 := by exact_mod_cast hs.2.2
    calc
      _ = (d.sqrt : ℝ) ^ 2 := by exact_mod_cast hs.2.1.symm
      _ ≤ ((n : ℝ) ^ (((sr3Cell n d.sqrt : ℝ) + 1) / 960)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (cell_factor_bound hn' hs.1.pos) _
      _ ≤ (n : ℝ) ^ sr3Level := by
        rw [← Real.rpow_mul_natCast hn0.le]
        apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn'.le)
        norm_num [sr3Level]
        linarith only [hcell]
      _ ≤ _ := Real.rpow_le_rpow hn0.le hnX hlevel
  have hm0 : (if Squarefree d then (sr3Num (d.primeFactorsList.map (sr3Cell n)) : ℝ) / 10000
      else 0) = 0 := by
    split_ifs with hf
    · have hnum : sr3Num (d.primeFactorsList.map (sr3Cell n)) = 0 :=
        not_ne_iff.mp (fun h => hm ⟨hf, h⟩)
      simp [hnum]
    · rfl
  exact False.elim (hc (by simp [sr3Coeff, hd1, hr, hs, hm0]))

theorem small_abs (X : ℕ) (p : SRParams3) (d : ℕ) : |sr3Small X p d| ≤ 1 := by
  rw [sr3Small]
  split
  · exact abs_mu_le_one _
  · norm_num

private theorem multiplier_support {X k u : ℕ} {p : SRParams3} (hX : 4 ≤ X)
    (hu : k * u ∈ srI X) (hc : sr3TypeICoeff X p k u ≠ 0) :
    (k : ℝ) ≤ x X ^ (sr3Level + srR p.primeSide) := by
  have hx : 0 < x X := zero_lt_one.trans (one_lt_x (show 3 ≤ X by omega))
  by_contra! hlt
  apply hc
  unfold sr3TypeICoeff
  suffices (∑ d ∈ k.divisors, sr3Coeff X (k * u) d * sr3Small X p (k / d)) = 0 by rw [this, mul_zero]
  refine sum_eq_zero fun d hd => ?_
  by_contra hne
  have hnz := mul_ne_zero_iff.mp hne
  have hdH := divisor_level hX hu hnz.1
  have heD : ((k / d : ℕ) : ℝ) ≤ srD X p.primeSide := by
    by_contra! h
    exact hnz.2 (if_neg fun hs => (not_lt_of_ge h.le) hs.2)
  have hprod : (k : ℝ) = (d : ℝ) * ↑(k / d : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  rw [hprod, Real.rpow_add hx] at hlt
  exact hlt.not_ge (mul_le_mul hdH heD (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _))

private def scalePart (a : ℝ) (v : IntervalPart) : IntervalPart := (v.1, a * v.2)

private theorem sum_map_mul {ι : Type*} (l : List ι) (f : ι → ℝ) (a : ℝ) :
    (l.map (fun i => a * f i)).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem partSum_scale (parts : List IntervalPart) (a : ℝ) (u : ℕ) :
    partSum (parts.map (scalePart a)) u = a * partSum parts u := by
  have h (v : IntervalPart) : partValue u (scalePart a v) = a * partValue u v := by
    change (if v.1.1 < u ∧ u ≤ v.1.2 then a * v.2 else 0) =
      a * (if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0)
    split_ifs <;> simp
  unfold partSum
  rw [List.map_map]
  change (parts.map fun v => partValue u (scalePart a v)).sum = _
  simp only [h, sum_map_mul]

private theorem partMass_scale (parts : List IntervalPart) (a : ℝ) :
    partMass (parts.map (scalePart a)) = |a| * partMass parts := by
  unfold partMass
  rw [List.map_map]
  change (parts.map fun v => |a * v.2|).sum = _
  simp only [abs_mul, sum_map_mul]

private theorem sum_map_flatMap {ι : Type*} (l : List ι) (f : ι → List IntervalPart)
    (g : IntervalPart → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun i => ((f i).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

end SieveRange3Pieces

open SieveRange3Pieces

theorem sr3_typeI_coeff_of : sr3_typeI_coeff := by
  refine ⟨coeffBudget, coeffBudget_pos, fun p => ⟨4, by omega, ?_⟩⟩
  intro X hX k hk
  have hk1 := (mem_Icc.mp hk).1
  let U := Ioc (X / 4 / k) (X / 2 / k)
  change (∀ u ∈ U, sr3TypeICoeff X p k u ≠ 0 →
      (k : ℝ) ≤ x X ^ (sr3Level + srR p.primeSide)) ∧
      ∃ parts, partMass parts ≤ coeffBudget * Real.log (x X) * (1 + (k.divisors.card : ℝ)) ^ 3 ∧
      ∀ u ∈ U, sr3TypeICoeff X p k u = partSum parts u
  refine ⟨fun u hu => multiplier_support hX ((mem_prod_I hk1).mpr hu), ?_⟩
  have pick (d : ℕ) : ∃ parts : List IntervalPart, partMass parts ≤ coeffBudget ∧
      (d ∣ k → ∀ u, partSum parts u = if k * u ∈ srI X then sr3Coeff X (k * u) d else 0) := by
    by_cases hd : d ∣ k
    · obtain ⟨parts, hm, hs⟩ := coeff_intervals hX hk1 hd
      exact ⟨parts, hm, fun _ => hs⟩
    · exact ⟨[], by simpa [partMass] using coeffBudget_pos.le, fun h => (hd h).elim⟩
  choose cuts hmass hcut using pick
  let a := fun d => Real.log (x X) * sr3Small X p (k / d)
  let parts := k.divisors.toList.flatMap fun d => (cuts d).map (scalePart (a d))
  refine ⟨parts, ?_, ?_⟩
  · have hlog := Real.log_nonneg (one_lt_x (show 3 ≤ X by omega)).le
    have ha (d : ℕ) : |a d| ≤ Real.log (x X) := by
      dsimp only [a]
      rw [abs_mul, abs_of_nonneg hlog]
      exact mul_le_of_le_one_right hlog (small_abs X p _)
    have hparts : partMass parts = ∑ d ∈ k.divisors, partMass ((cuts d).map (scalePart (a d))) := by
      simp only [partMass, parts, sum_map_flatMap, sum_map_toList]
    rw [hparts]
    calc
      _ ≤ ∑ _d ∈ k.divisors, Real.log (x X) * coeffBudget :=
        sum_le_sum fun d _ => by
          rw [partMass_scale]
          exact mul_le_mul (ha d) (hmass d) (List.sum_nonneg fun v hv => by
            obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
            exact abs_nonneg w.2) hlog
      _ = coeffBudget * Real.log (x X) * k.divisors.card := by
        rw [sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        let c : ℝ := k.divisors.card
        have hc0 : 0 ≤ c := Nat.cast_nonneg _
        have hc1 : 1 ≤ 1 + c := by linarith
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg coeffBudget_pos.le hlog)
        calc
          c ≤ (1 + c) ^ 1 := by simp
          _ ≤ (1 + c) ^ 3 := pow_le_pow_right₀ hc1 (by decide)
  · intro u hu
    have hi := (mem_prod_I hk1).mpr hu
    have hparts : partSum parts u = ∑ d ∈ k.divisors, partSum ((cuts d).map (scalePart (a d))) u := by
      simp only [partSum, parts, sum_map_flatMap, sum_map_toList]
    rw [hparts, sr3TypeICoeff, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [partSum_scale, hcut d (Nat.dvd_of_mem_divisors hd) u, if_pos hi]
    dsimp only [a]
    ring

end
end Goldbach
