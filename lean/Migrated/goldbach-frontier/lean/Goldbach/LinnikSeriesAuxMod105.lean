import Goldbach.LinnikSeriesAuxOrbit

/-!
# Module G, part 2: the modulus-105 certificate

Structurally recursive convolution tables on residues, their identification with the tuple
counts of `LinnikSeriesAuxOrbit`, and the kernel-checked integer certificate.
-/

namespace Goldbach.LkG

open Finset Goldbach.Linnik

/-! ### Computable convolution tables -/

/-- One convolution step on residues `0, …, d-1`: add one orbit element `2^(a+1)`, `a < o`. -/
def tabStep (o d : ℕ) (L : List ℕ) : List ℕ :=
  (List.range d).map fun r =>
    ((List.range o).map fun a => L.getD ((r + (d - 1) * (2 ^ (a + 1) % d)) % d) 0).sum

/-- The point mass at residue zero. -/
def tabInit (d : ℕ) : List ℕ := (List.range d).map fun r => if r = 0 then 1 else 0

/-- `k`-fold convolution table: entry `r` counts `t : Fin k → Fin o` with `powSum t ≡ r`. -/
def tab (o d : ℕ) : ℕ → List ℕ
  | 0 => tabInit d
  | k + 1 => tabStep o d (tab o d k)

/-- The combined integer numerator of the joint signed mean, scaled by `15 * 12^k`. -/
def jointW (k r : ℕ) : ℕ :=
  15 * 12 ^ k * (tab 1 1 k).getD (r % 1) 0 + 15 * 6 ^ k * (tab 2 3 k).getD (r % 3) 0 +
  5 * 3 ^ k * (tab 4 5 k).getD (r % 5) 0 + 3 * 4 ^ k * (tab 3 7 k).getD (r % 7) 0 +
  5 * 3 ^ k * (tab 4 15 k).getD (r % 15) 0 + 3 * 2 ^ k * (tab 6 21 k).getD (r % 21) 0 +
  (tab 12 35 k).getD (r % 35) 0 + (tab 12 105 k).getD (r % 105) 0

/-- The kernel-checked certificate: all 105 residues. -/
theorem jointW_check : (List.range 105).all (fun r =>
    decide (40344 * jointW 3 r + 9000 * jointW 2 r + 5353989520 ≤ 15625 * jointW 4 r)) = true := by
  decide +kernel

/-- Equality at residue 17. -/
theorem jointW_17 : 15625 * jointW 4 17 = 40344 * jointW 3 17 + 9000 * jointW 2 17 + 5353989520 := by
  decide +kernel

lemma jointW_le (r : ℕ) (hr : r < 105) :
    40344 * jointW 3 r + 9000 * jointW 2 r + 5353989520 ≤ 15625 * jointW 4 r := by
  have h := jointW_check
  rw [List.all_eq_true] at h
  have := h r (List.mem_range.mpr hr)
  simpa using this

/-! ### Identification of the tables with the tuple counts -/

lemma getD_map_range (f : ℕ → ℕ) {d r : ℕ} (hr : r < d) :
    ((List.range d).map f).getD r 0 = f r := by
  rw [List.getD_eq_getElem _ _ (by simpa using hr)]
  simp

lemma list_sum_map_range (f : ℕ → ℕ) (o : ℕ) :
    ((List.range o).map f).sum = ∑ a ∈ range o, f a := by
  induction o with
  | zero => simp
  | succ o ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
    simp

lemma cast_shift {d : ℕ} (hd : 0 < d) (r a : ℕ) :
    ((((r + (d - 1) * (2 ^ (a + 1) % d)) % d : ℕ)) : ZMod d) = (r : ZMod d) - 2 ^ (a + 1) := by
  have h1 : ((d - 1 : ℕ) : ZMod d) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]
    simp
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, h1, ZMod.natCast_mod]
  push_cast
  ring

lemma tab_eq_cnt {o d : ℕ} (hd : 0 < d) :
    ∀ k r, r < d → (tab o d k).getD r 0 = cnt o k d (r : ZMod d) := by
  intro k
  induction k with
  | zero =>
    intro r hr
    simp only [tab, tabInit]
    rw [getD_map_range _ hr, cnt_zero]
    by_cases h0 : r = 0
    · subst h0
      simp
    · rw [if_neg h0, if_neg]
      rw [ZMod.natCast_eq_zero_iff]
      intro h
      exact h0 (Nat.eq_zero_of_dvd_of_lt h hr)
  | succ k ih =>
    intro r hr
    simp only [tab, tabStep]
    rw [getD_map_range _ hr, list_sum_map_range, cnt_succ, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun a _ => ?_
    rw [ih _ (Nat.mod_lt _ hd), cast_shift hd]

lemma orbitProb_tab {d o : ℕ} (hd : 0 < d) (ho : ord d = o) (k n : ℕ) :
    orbitProb k d n = ((tab o d k).getD (n % d) 0 : ℝ) / (o : ℝ) ^ k := by
  unfold orbitProb
  rw [residueProb_eq, ho]
  unfold prob
  rw [← ZMod.natCast_mod n d, ← tab_eq_cnt hd k _ (Nat.mod_lt _ hd)]

/-! ### Orders and weights of the eight divisors of 105 -/

lemma ord_eq_of {d o : ℕ} (hd : d ≠ 1) (ho : 0 < o) (h1 : (2 : ZMod d) ^ o = 1)
    (h2 : ∀ m < o, 0 < m → (2 : ZMod d) ^ m ≠ 1) : ord d = o := by
  unfold ord
  rw [if_neg hd]
  exact (orderOf_eq_iff ho).mpr ⟨h1, h2⟩

lemma ord_1 : ord 1 = 1 := by simp [ord]
lemma ord_3 : ord 3 = 2 := ord_eq_of (by decide) (by decide) (by decide) (by decide)
lemma ord_5 : ord 5 = 4 := ord_eq_of (by decide) (by decide) (by decide) (by decide)
lemma ord_7 : ord 7 = 3 := ord_eq_of (by decide) (by decide) (by decide) (by decide)
lemma ord_15 : ord 15 = 4 := ord_eq_of (by decide) (by decide) (by decide) (by decide)
lemma ord_21 : ord 21 = 6 := ord_eq_of (by decide) (by decide) (by decide) (by decide)
lemma ord_35 : ord 35 = 12 := ord_eq_of (by decide) (by decide) (by decide) (by decide)
lemma ord_105 : ord 105 = 12 := ord_eq_of (by decide) (by decide) (by decide) (by decide)

lemma hWeight_1' : hWeight 1 = 1 := by
  simp [hWeight, eligible]

lemma hWeight_3 : hWeight 3 = 1 := by
  unfold hWeight eligible
  rw [if_pos ⟨by decide, by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]⟩]
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  norm_num

lemma hWeight_5 : hWeight 5 = 1 / 3 := by
  unfold hWeight eligible
  rw [if_pos ⟨by decide, by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]⟩]
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  norm_num

lemma hWeight_7 : hWeight 7 = 1 / 5 := by
  unfold hWeight eligible
  rw [if_pos ⟨by decide, by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]⟩]
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  norm_num

lemma hWeight_15 : hWeight 15 = 1 / 3 := by
  unfold hWeight eligible
  rw [if_pos ⟨by decide, by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]⟩]
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  norm_num

lemma hWeight_21 : hWeight 21 = 1 / 5 := by
  unfold hWeight eligible
  rw [if_pos ⟨by decide, by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]⟩]
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  norm_num

lemma hWeight_35 : hWeight 35 = 1 / 15 := by
  unfold hWeight eligible
  rw [if_pos ⟨by decide, by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]⟩]
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  norm_num

lemma hWeight_105 : hWeight 105 = 1 / 15 := by
  unfold hWeight eligible
  rw [if_pos ⟨by decide, by
    rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]⟩]
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  norm_num

lemma divisors_105 : Nat.divisors 105 = {1, 3, 5, 7, 15, 21, 35, 105} := by
  simp [Nat.divisors_ofNat]

lemma orbit_d_eq {d o : ℕ} (hd : 0 < d) (hdvd : d ∣ 105) (ho : ord d = o) (k n : ℕ) :
    orbitProb k d n = ((tab o d k).getD (n % 105 % d) 0 : ℝ) / (o : ℝ) ^ k := by
  rw [orbitProb_tab hd ho, Nat.mod_mod_of_dvd n hdvd]

/-- The joint signed orbit mean as an explicit rational combination of the tables. -/
lemma joint_eq (n : ℕ) : joint n =
    ((15625 * jointW 4 (n % 105) : ℕ) - (40344 * jointW 3 (n % 105) : ℕ) -
      (9000 * jointW 2 (n % 105) : ℕ) : ℝ) / 4860000000 := by
  unfold joint
  rw [divisors_105]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  have e1 := orbit_d_eq (d := 1) (o := 1) (by norm_num) (by norm_num) ord_1
  have e3 := orbit_d_eq (d := 3) (o := 2) (by norm_num) (by norm_num) ord_3
  have e5 := orbit_d_eq (d := 5) (o := 4) (by norm_num) (by norm_num) ord_5
  have e7 := orbit_d_eq (d := 7) (o := 3) (by norm_num) (by norm_num) ord_7
  have e15 := orbit_d_eq (d := 15) (o := 4) (by norm_num) (by norm_num) ord_15
  have e21 := orbit_d_eq (d := 21) (o := 6) (by norm_num) (by norm_num) ord_21
  have e35 := orbit_d_eq (d := 35) (o := 12) (by norm_num) (by norm_num) ord_35
  have e105 := orbit_d_eq (d := 105) (o := 12) (by norm_num) (by norm_num) ord_105
  simp only [e1, e3, e5, e7, e15, e21, e35, e105, hWeight_1', hWeight_3, hWeight_5, hWeight_7,
    hWeight_15, hWeight_21, hWeight_35, hWeight_105]
  unfold jointW linear bias
  push_cast
  ring

/-- The certificate `lk_mod105`. -/
theorem mod105_main : lk_mod105 := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · rw [joint_eq, jointMin]
    have h := jointW_le (n % 105) (Nat.mod_lt _ (by norm_num))
    have h' : (40344 * jointW 3 (n % 105) + 9000 * jointW 2 (n % 105) + 5353989520 : ℝ) ≤
        15625 * jointW 4 (n % 105) := by exact_mod_cast h
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [joint_eq, jointMin]
    have h' : (15625 * jointW 4 17 : ℝ) =
        40344 * jointW 3 17 + 9000 * jointW 2 17 + 5353989520 := by exact_mod_cast jointW_17
    rw [show (17 : ℕ) % 105 = 17 by norm_num]
    push_cast
    rw [h']
    ring
  · unfold orderTerm
    rw [divisors_105]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton]
    simp only [hWeight_1', hWeight_3, hWeight_5, hWeight_7, hWeight_15, hWeight_21, hWeight_35,
      hWeight_105, ord_1, ord_3, ord_5, ord_7, ord_15, ord_21, ord_35, ord_105]
    norm_num

end Goldbach.LkG
