import Goldbach.DoubleSieve4PiecesAuxIntervals

/-! Support and the interval coefficient budget for the Type I multipliers, for either weight. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

open SieveRangePieces (one_lt_x abs_mu_le_one)

namespace DoubleSieve4Pieces

private theorem cell_factor_bound {n q : ℕ} (hn : 1 < n) (hq : 0 < q) :
    (q : ℝ) ≤ (n : ℝ) ^ (((ds4Cell n q : ℝ) + 1) / 641) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn'
  have hcell : 641 * Real.log q ≤ ((ds4Cell n q : ℝ) + 1) * Real.log n :=
    ((div_lt_iff₀ (Real.log_pos hn')).mp (Nat.lt_floor_add_one _)).le
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr hq) (Real.rpow_pos_of_pos hn0 _)).mp
  rw [Real.log_rpow hn0]
  linarith only [hcell]

/-- Exact eligibility `d ^ 641 ≤ n ^ 362` is the statement `d ≤ n ^ (362/641)`. -/
private theorem eligible_bound {n d : ℕ} (hn : 0 < n) (h : d ^ 641 ≤ n ^ 362) :
    (d : ℝ) ≤ (n : ℝ) ^ ((362 : ℝ) / 641) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h' : (d : ℝ) ^ 641 ≤ (n : ℝ) ^ 362 := by exact_mod_cast h
  refine le_of_pow_le_pow_left₀ (n := 641) (by norm_num) (Real.rpow_nonneg hn0.le _) ?_
  calc
    (d : ℝ) ^ 641 ≤ (n : ℝ) ^ 362 := h'
    _ = ((n : ℝ) ^ ((362 : ℝ) / 641)) ^ 641 := by
      rw [← Real.rpow_mul_natCast hn0.le]
      have h17 : ((362 : ℝ) / 641) * ((641 : ℕ) : ℝ) = ((362 : ℕ) : ℝ) := by norm_num
      rw [h17, Real.rpow_natCast]

private theorem divisor_level {τ : DSTable} {plus : Bool} {X n d : ℕ} (hX : 4 ≤ X)
    (hn : n ∈ dsIv plus X) (hc : ds4Coeff τ plus X n d ≠ 0) : (d : ℝ) ≤ x X ^ ds4Level := by
  have hx := one_lt_x (show 3 ≤ X by omega)
  have hnlo := (mem_Ioc.mp hn).1
  have hge := lo_ge plus X
  have hn' : 1 < n := by omega
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnX : (n : ℝ) ≤ x X := Nat.cast_le.mpr (iv_le hn)
  have hlevel : 0 ≤ ds4Level := by norm_num [ds4Level]
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hc (by simp [ds4Coeff])
  by_cases hd1 : d = 1
  · simpa [hd1] using Real.one_le_rpow hx.le hlevel
  by_cases hm : Squarefree d ∧ d ^ 641 ≤ n ^ 362
  · calc
      _ ≤ (n : ℝ) ^ ((362 : ℝ) / 641) := eligible_bound (by omega) hm.2
      _ ≤ (x X) ^ ((362 : ℝ) / 641) :=
        Real.rpow_le_rpow hn0.le hnX (by norm_num)
      _ = _ := by norm_num [ds4Level]
  by_cases hr : d.Prime ∧ dsRoot X d
  · obtain ⟨hdp, j, hj, hjI⟩ := hr
    have hsq : d ^ 2 ≤ X :=
      (pow_le_pow_right₀ (Nat.one_le_of_lt hdp.pos) (mem_Icc.mp hj).1).trans
        (mem_Ioc.mp hjI).2
    calc
      _ ≤ x X ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) (zero_lt_one.trans hx).le]
        change (d : ℝ) ^ 2 ≤ (X : ℝ)
        exact_mod_cast hsq
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [ds4Level])
  by_cases hs : d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n d.sqrt + 1) ≤ 362
  · have hcell : (2 : ℝ) * ((ds4Cell n d.sqrt : ℝ) + 1) ≤ 362 := by exact_mod_cast hs.2.2
    calc
      _ = (d.sqrt : ℝ) ^ 2 := by exact_mod_cast hs.2.1.symm
      _ ≤ ((n : ℝ) ^ (((ds4Cell n d.sqrt : ℝ) + 1) / 641)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (cell_factor_bound hn' hs.1.pos) _
      _ ≤ (n : ℝ) ^ ds4Level := by
        rw [← Real.rpow_mul_natCast hn0.le]
        apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn'.le)
        norm_num [ds4Level]
        linarith only [hcell]
      _ ≤ _ := Real.rpow_le_rpow hn0.le hnX hlevel
  exact False.elim (hc (by simp [ds4Coeff, hd1, hm, hr, hs]))

theorem small_abs (X : ℕ) (p : DS4Params) (d : ℕ) : |ds4Small X p d| ≤ 1 := by
  rw [ds4Small]
  split
  · exact abs_mu_le_one _
  · norm_num

private theorem multiplier_support {τ : DSTable} {plus : Bool} {X k u : ℕ} {p : DS4Params}
    (hX : 4 ≤ X) (hu : k * u ∈ dsIv plus X) (hc : ds4TypeICoeff τ plus X p k u ≠ 0) :
    (k : ℝ) ≤ x X ^ (ds4Level + srR p.primeSide) := by
  have hx : 0 < x X := zero_lt_one.trans (one_lt_x (show 3 ≤ X by omega))
  by_contra! hlt
  apply hc
  unfold ds4TypeICoeff
  suffices (∑ d ∈ k.divisors, ds4Coeff τ plus X (k * u) d * ds4Small X p (k / d)) = 0 by
    rw [this, mul_zero]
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

def scalePart (a : ℝ) (v : IntervalPart) : IntervalPart := (v.1, a * v.2)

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

end DoubleSieve4Pieces

open DoubleSieve4Pieces

theorem ds4_typeI_coeff_of : ds4_typeI_coeff := by
  refine ⟨coeffBudget, coeffBudget_pos, fun τ hτ plus p => ⟨4, by omega, ?_⟩⟩
  intro X hX k hk
  have hk1 := (mem_Icc.mp hk).1
  let U := Ioc (dsLo plus X / k) (dsHi plus X / k)
  change (∀ u ∈ U, ds4TypeICoeff τ plus X p k u ≠ 0 →
      (k : ℝ) ≤ x X ^ (ds4Level + srR p.primeSide)) ∧
      ∃ parts, partMass parts ≤ coeffBudget * Real.log (x X) * (1 + (k.divisors.card : ℝ)) ^ 3 ∧
      ∀ u ∈ U, ds4TypeICoeff τ plus X p k u = partSum parts u
  refine ⟨fun u hu => multiplier_support hX ((mem_prod_iv hk1).mpr hu), ?_⟩
  have pick (d : ℕ) : ∃ parts : List IntervalPart, partMass parts ≤ coeffBudget ∧
      (d ∣ k → ∀ u, partSum parts u =
        if k * u ∈ dsIv plus X then ds4Coeff τ plus X (k * u) d else 0) := by
    by_cases hd : d ∣ k
    · obtain ⟨parts, hm, hs⟩ := coeff_intervals hτ plus hX hk1 hd
      exact ⟨parts, hm, fun _ => hs⟩
    · exact ⟨[], by simpa [partMass] using coeffBudget_pos.le, fun h => (hd h).elim⟩
  choose cuts hmass hcut using pick
  let a := fun d => Real.log (x X) * ds4Small X p (k / d)
  let parts := k.divisors.toList.flatMap fun d => (cuts d).map (scalePart (a d))
  refine ⟨parts, ?_, ?_⟩
  · have hlog := Real.log_nonneg (one_lt_x (show 3 ≤ X by omega)).le
    have ha (d : ℕ) : |a d| ≤ Real.log (x X) := by
      dsimp only [a]
      rw [abs_mul, abs_of_nonneg hlog]
      exact mul_le_of_le_one_right hlog (small_abs X p _)
    have hparts : partMass parts =
        ∑ d ∈ k.divisors, partMass ((cuts d).map (scalePart (a d))) := by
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
    have hi := (mem_prod_iv hk1).mpr hu
    have hparts : partSum parts u =
        ∑ d ∈ k.divisors, partSum ((cuts d).map (scalePart (a d))) u := by
      simp only [partSum, parts, sum_map_flatMap, sum_map_toList]
    rw [hparts, ds4TypeICoeff, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [partSum_scale, hcut d (Nat.dvd_of_mem_divisors hd) u, if_pos hi]
    dsimp only [a]
    ring

end
end Goldbach
