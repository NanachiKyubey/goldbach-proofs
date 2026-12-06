import GoldbachBridge.Cube
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Linarith

namespace GoldbachBridge

/-- The centered hinge from two ordered prime logarithms returns the smaller
one. This is the limiting short-divisor weight for a semiprime. -/
theorem two_hinge_formula {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    iterDiff [a,b] (fun x => max ((a+b)/2 - x) 0) 0 = a := by
  simp only [iterDiff, stepDiff, zero_add, sub_zero, max_def]
  grind

set_option maxHeartbeats 1600000 in
/-- The four-factor centered hinge is always nonpositive. Its size is
explicit, including the case in which the largest step dominates the others. -/
theorem four_hinge_formula {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) :
    iterDiff [a,b,c,d] (fun x => max ((a+b+c+d)/2 - x) 0) 0 =
      -min (2*a) (max (a+b+c-d) 0) := by
  simp only [iterDiff, stepDiff, zero_add, sub_zero, max_def, min_def]
  by_cases hbig : a+b+c ≤ d
  · grind
  · by_cases hmid : a+d ≤ b+c <;> grind

/-- The closed formula on the actual arithmetic divisor sum of a product of
four distinct primes, recorded in increasing order. -/
theorem four_prime_divisor_hinge {p q r s : ℕ}
    (hp : ∀ k ∈ [p,q,r,s], Nat.Prime k) (hd : [p,q,r,s].Nodup)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) :
    let a := Real.log (p : ℝ)
    let b := Real.log (q : ℝ)
    let c := Real.log (r : ℝ)
    let d := Real.log (s : ℝ)
    divisorFunctional [p,q,r,s].prod (fun x => max ((a+b+c+d)/2-x) 0) =
      -min (2*a) (max (a+b+c-d) 0) := by
  intro a b c d
  let f (x : ℝ) := max ((a+b+c+d)/2-x) 0
  have h := divisorFunctional_prime_list [p,q,r,s] (n := 1) one_ne_zero hp hd
    (fun k _ => Nat.coprime_one_right k) f
  have h₁ (g : ℝ → ℝ) : divisorFunctional 1 g = g 0 := by simp [divisorFunctional, muReal]
  simp only [Nat.mul_one, h₁] at h
  rw [show divisorFunctional [p,q,r,s].prod (fun x => max ((a+b+c+d)/2-x) 0) =
    iterDiff [a,b,c,d] f 0 from h]
  have pp := hp p (by simp)
  have pq := hp q (by simp)
  have pr := hp r (by simp)
  apply four_hinge_formula
  · exact Real.log_nonneg (by exact_mod_cast pp.one_le)
  · exact Real.log_le_log (by exact_mod_cast pp.pos) (by exact_mod_cast hpq)
  · exact Real.log_le_log (by exact_mod_cast pq.pos) (by exact_mod_cast hqr)
  · exact Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast hrs)

/-- The six-factor hinge has both signs at the center. These two evaluations
show why the favorable four-factor sign cannot be used at every even order. -/
theorem six_hinge_opposite_signs :
    iterDiff [1,1,1,1,1,1] (fun x : ℝ => max (3-x) 0) 0 = 6 ∧
    iterDiff [1,1,1,1,1,3] (fun x : ℝ => max (4-x) 0) 0 = -2 := by
  norm_num [iterDiff, stepDiff, max_def]

/-- Subset sums in a half-open interval of width b form an antichain when
every summand is at least b. This is the Sperner step in the all-orders
bound for the centered divisor profile. -/
theorem weightedSubsetSlice_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (t b : ℝ) (hb : 0 ≤ b) (hw : ∀ i, b ≤ w i) :
    ((Finset.univ : Finset (Finset ι)).filter (fun s =>
      t ≤ ∑ i ∈ s, w i ∧ ∑ i ∈ s, w i < t+b)).card ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  apply IsAntichain.sperner
  intro s hs v hv hne hsv
  obtain ⟨i,hiv,his⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hsv hne)
  have hsub : insert i s ⊆ v := Finset.insert_subset hiv hsv
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub
    (fun j _ _ => hb.trans (hw j))
  rw [Finset.sum_insert his] at hsum
  have hl := (Finset.mem_filter.mp hs).2.1
  have hu := (Finset.mem_filter.mp hv).2.2
  linarith [hw i]

end GoldbachBridge
