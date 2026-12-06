import Goldbach.DoubleSieve4MeanAuxCells

/-! # Double sieve 4, module M2m: subintervals `(βx, γx]`, the divisor swap and the cofactor counts

Parameterized copy of `DoubleSieveMeanAuxSwap` for the interval `(⌊βx⌋, ⌊γx⌋]` in place of
`(X/4, X/2]` (`I : Iv` with `1/4 ≤ β < γ ≤ 1`) and the exact eligibility `d ^ 641 ≤ n ^ 362`.
The sum over divisors `d` runs over `Icc 1 X`: every divisor of an integer `n ≤ ⌊γx⌋ ≤ X`. -/

namespace Goldbach.Ds4M2m

open Finset
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

/-- A subinterval `(βx, γx]` of the range `(x/4, x]`. -/
structure Iv where
  β : ℝ
  γ : ℝ
  lo : 1 / 4 ≤ β
  lt : β < γ
  hi : γ ≤ 1

namespace Iv

/-- The lower endpoint `⌊β x⌋`. -/
def A (I : Iv) (X : ℕ) : ℕ := ⌊I.β * x X⌋₊

/-- The upper endpoint `⌊γ x⌋`. -/
def B (I : Iv) (X : ℕ) : ℕ := ⌊I.γ * x X⌋₊

/-- The interval `(⌊β x⌋, ⌊γ x⌋]`. -/
def J (I : Iv) (X : ℕ) : Finset ℕ := Ioc (I.A X) (I.B X)

/-- Its normalizing length `(γ - β) x`. -/
def len (I : Iv) (X : ℕ) : ℝ := (I.γ - I.β) * x X

lemma beta_pos (I : Iv) : 0 < I.β := by
  have := I.lo
  linarith

lemma gamma_pos (I : Iv) : 0 < I.γ := I.beta_pos.trans I.lt

lemma sub_pos' (I : Iv) : 0 < I.γ - I.β := sub_pos.mpr I.lt

end Iv

lemma x_nonneg (X : ℕ) : 0 ≤ x X := Nat.cast_nonneg X

lemma x_pos {X : ℕ} (hX : 0 < X) : 0 < x X := Nat.cast_pos.mpr hX

lemma x_gt_one {X : ℕ} (hX : 1 < X) : 1 < x X := by
  unfold x
  exact_mod_cast hX

lemma Iv.len_pos (I : Iv) {X : ℕ} (hX : 0 < X) : 0 < I.len X :=
  mul_pos I.sub_pos' (x_pos hX)

lemma Iv.A_le_B (I : Iv) (X : ℕ) : I.A X ≤ I.B X :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_right I.lt.le (x_nonneg X))

lemma Iv.B_le (I : Iv) (X : ℕ) : I.B X ≤ X := by
  unfold Iv.B
  calc ⌊I.γ * x X⌋₊ ≤ ⌊x X⌋₊ :=
        Nat.floor_le_floor (mul_le_of_le_one_left (x_nonneg X) I.hi)
    _ = X := Nat.floor_natCast X

lemma Iv.lt_of_mem {I : Iv} {X n : ℕ} (hn : n ∈ I.J X) : I.β * x X < n := by
  have h := (mem_Ioc.mp hn).1
  have h0 : 0 ≤ I.β * x X := mul_nonneg I.beta_pos.le (x_nonneg X)
  exact (Nat.floor_lt h0).mp h

lemma Iv.le_of_mem {I : Iv} {X n : ℕ} (hn : n ∈ I.J X) : (n : ℝ) ≤ I.γ * x X := by
  have h := (mem_Ioc.mp hn).2
  have h0 : 0 ≤ I.γ * x X := mul_nonneg I.gamma_pos.le (x_nonneg X)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le h0)

/-- Elements of `J` lie in `(x/4, x]`. -/
lemma Iv.quarter_lt {I : Iv} {X n : ℕ} (hn : n ∈ I.J X) : x X / 4 < n := by
  have h := I.lt_of_mem hn
  have h2 : x X / 4 ≤ I.β * x X := by
    have := mul_le_mul_of_nonneg_right I.lo (x_nonneg X)
    linarith
  linarith

lemma Iv.le_x {I : Iv} {X n : ℕ} (hn : n ∈ I.J X) : (n : ℝ) ≤ x X :=
  (I.le_of_mem hn).trans (mul_le_of_le_one_left (x_nonneg X) I.hi)

lemma Iv.le_nat {I : Iv} {X n : ℕ} (hn : n ∈ I.J X) : n ≤ X :=
  (mem_Ioc.mp hn).2.trans (I.B_le X)

lemma Iv.gt_one {I : Iv} {X n : ℕ} (hX : 8 ≤ X) (hn : n ∈ I.J X) : 1 < n := by
  have h := I.quarter_lt hn
  have hx : (8 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have : (1 : ℝ) < n := by linarith
  exact_mod_cast this

lemma mem_prod_J (I : Iv) {X k s : ℕ} (hk : 0 < k) :
    k * s ∈ I.J X ↔ s ∈ Ioc (I.A X / k) (I.B X / k) := by
  simp only [Iv.J, mem_Ioc, Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk,
    Nat.mul_comm s k]

lemma phi_mul {z d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    srPhi z (d * m) = srPhi z d * srPhi z m := by
  have hdm : 0 < d * m := Nat.mul_pos hd hm
  have key : (0 < d * m ∧ ∀ q ∈ (d * m).primeFactors, z ≤ q) ↔
      (0 < d ∧ ∀ q ∈ d.primeFactors, z ≤ q) ∧ (0 < m ∧ ∀ q ∈ m.primeFactors, z ≤ q) := by
    rw [Nat.primeFactors_mul hd.ne' hm.ne', Finset.forall_mem_union]
    tauto
  unfold srPhi
  by_cases h1 : 0 < d ∧ ∀ q ∈ d.primeFactors, z ≤ q <;>
    by_cases h2 : 0 < m ∧ ∀ q ∈ m.primeFactors, z ≤ q
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
  · rw [if_neg (fun h => h2 (key.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]

lemma phi_nonneg (z n : ℕ) : 0 ≤ srPhi z n := by
  unfold srPhi
  split_ifs <;> norm_num

lemma phi_le_one (z n : ℕ) : srPhi z n ≤ 1 := by
  unfold srPhi
  split_ifs <;> norm_num

lemma phi_cases (z n : ℕ) : srPhi z n = 0 ∨ srPhi z n = 1 := by
  unfold srPhi
  split_ifs <;> simp

lemma cofactor_interval (I : Iv) (X q : ℕ) :
    sr2Interval (x X / (q : ℝ)) I.β I.γ = Ioc (I.A X / q) (I.B X / q) := by
  have hfloor (c : ℝ) : ⌊c * (x X / (q : ℝ))⌋₊ = ⌊c * x X⌋₊ / q := by
    rw [show c * (x X / (q : ℝ)) = (c * x X) / (q : ℝ) by ring, Nat.floor_div_natCast]
  simp only [sr2Interval, Iv.A, Iv.B, hfloor]

/-- The rough cofactor count of a divisor. -/
def rc (I : Iv) (X d : ℕ) : ℝ := sr2RoughCount X ds4Theta (x X / d) I.β I.γ

lemma rc_nonneg (I : Iv) (X d : ℕ) : 0 ≤ rc I X d := by
  unfold rc sr2RoughCount
  exact sum_nonneg fun _ _ => phi_nonneg _ _

lemma rc_le (I : Iv) (X d : ℕ) : rc I X d ≤ I.len X / d + 1 := by
  unfold rc sr2RoughCount sr2Interval
  refine (sum_le_sum fun _ _ => phi_le_one _ _).trans ?_
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  have hy : 0 ≤ x X / (d : ℝ) := div_nonneg (x_nonneg X) (Nat.cast_nonneg d)
  have h1 : (⌊I.γ * (x X / d)⌋₊ : ℝ) ≤ I.γ * (x X / d) :=
    Nat.floor_le (mul_nonneg I.gamma_pos.le hy)
  have h2 : I.β * (x X / d) < (⌊I.β * (x X / d)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : ⌊I.β * (x X / d)⌋₊ ≤ ⌊I.γ * (x X / d)⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right I.lt.le hy)
  have hsub : ((⌊I.γ * (x X / d)⌋₊ - ⌊I.β * (x X / d)⌋₊ : ℕ) : ℝ) =
      (⌊I.γ * (x X / d)⌋₊ : ℝ) - (⌊I.β * (x X / d)⌋₊ : ℝ) := Nat.cast_sub hle
  have hlen : I.len X / d = (I.γ - I.β) * (x X / d) := by
    unfold Iv.len
    ring
  rw [hlen]
  nlinarith

/-- Multiples of `d` in `J`, with a weight depending on the multiple, against the cofactor
interval. -/
lemma sum_multiples_phi_weight (I : Iv) (X d : ℕ) (hd : 0 < d) (w : ℕ → ℝ) :
    ∑ n ∈ (I.J X).filter (d ∣ ·), srPhi (sr2Z X ds4Theta) n * w n =
      srPhi (sr2Z X ds4Theta) d *
        ∑ m ∈ Ioc (I.A X / d) (I.B X / d), srPhi (sr2Z X ds4Theta) m * w (d * m) := by
  rw [mul_sum]
  refine sum_nbij' (fun n => n / d) (fun k => d * k) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
    apply (mem_prod_J I hd).mp
    rwa [Nat.mul_div_cancel' hdiv]
  · intro k hk
    exact mem_filter.mpr ⟨(mem_prod_J I hd).mpr hk, dvd_mul_right _ _⟩
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun k _ => Nat.mul_div_cancel_left k hd
  · intro n hn
    obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
    have hn0 : 0 < n := by
      have := (mem_Ioc.mp hnI).1
      omega
    have hq0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hdiv) hd
    conv_lhs => rw [← Nat.mul_div_cancel' hdiv]
    rw [phi_mul hd hq0]
    ring

lemma sum_multiples_phi (I : Iv) (X d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (I.J X).filter (d ∣ ·), srPhi (sr2Z X ds4Theta) n =
      srPhi (sr2Z X ds4Theta) d * rc I X d := by
  have h := sum_multiples_phi_weight I X d hd (fun _ => 1)
  simp only [mul_one] at h
  rw [h, rc, sr2RoughCount, cofactor_interval]

/-- The divisor swap: an interval sum of rough weights against a divisor sum. -/
lemma divisor_swap (I : Iv) (X : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (F : ℕ → ℝ) :
    ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n * ∑ d ∈ n.divisors.filter Q, F d =
      ∑ d ∈ (Icc 1 X).filter Q, F d * (srPhi (sr2Z X ds4Theta) d * rc I X d) := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := (Icc 1 X).filter Q) (s' := fun d => (I.J X).filter (d ∣ ·))]
  · refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    rw [← sum_multiples_phi I X d hd0, mul_sum]
    exact sum_congr rfl fun n _ => by ring
  · intro n d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨hn, ⟨hdn, hn0⟩, hQ⟩
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn
      have hpos := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
      exact ⟨⟨hn, hdn⟩, ⟨hpos, hle.trans (I.le_nat hn)⟩, hQ⟩
    · rintro ⟨⟨hn, hdn⟩, -, hQ⟩
      have hn0 : n ≠ 0 := by
        have := (mem_Ioc.mp hn).1
        omega
      exact ⟨hn, ⟨hdn, hn0⟩, hQ⟩

/-- The eligible rough cofactor count of a divisor `d`: the rough cofactors `m` of the interval
with `d ^ 641 ≤ (d m) ^ 362`, i.e. `d ≤ (d m) ^ (362 / 641)`. -/
def rcE (I : Iv) (X d : ℕ) : ℝ :=
  ∑ m ∈ Ioc (I.A X / d) (I.B X / d),
    srPhi (sr2Z X ds4Theta) m * (if d ^ 641 ≤ (d * m) ^ 362 then 1 else 0)

lemma rcE_nonneg (I : Iv) (X d : ℕ) : 0 ≤ rcE I X d := by
  unfold rcE
  refine sum_nonneg fun m _ => mul_nonneg (phi_nonneg _ _) ?_
  split_ifs <;> norm_num

lemma rcE_le_rc (I : Iv) (X d : ℕ) : rcE I X d ≤ rc I X d := by
  unfold rcE rc sr2RoughCount
  rw [cofactor_interval]
  refine sum_le_sum fun m _ => ?_
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]
    exact phi_nonneg _ _

/-- The divisor swap with the eligibility `d ^ 641 ≤ n ^ 362` of the divisor in the multiple. -/
lemma divisor_swap_elig (I : Iv) (X : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (F : ℕ → ℝ) :
    ∑ n ∈ I.J X, srPhi (sr2Z X ds4Theta) n *
        ∑ d ∈ n.divisors.filter (fun d => Q d ∧ d ^ 641 ≤ n ^ 362), F d =
      ∑ d ∈ (Icc 1 X).filter Q, F d * (srPhi (sr2Z X ds4Theta) d * rcE I X d) := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := (Icc 1 X).filter Q)
    (s' := fun d => ((I.J X).filter (d ∣ ·)).filter (fun n => d ^ 641 ≤ n ^ 362))]
  · refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have h := sum_multiples_phi_weight I X d hd0 (fun n => if d ^ 641 ≤ n ^ 362 then 1 else 0)
    have h' : srPhi (sr2Z X ds4Theta) d * rcE I X d =
        ∑ n ∈ (I.J X).filter (d ∣ ·),
          srPhi (sr2Z X ds4Theta) n * (if d ^ 641 ≤ n ^ 362 then 1 else 0) := by
      rw [h, rcE]
    rw [h', mul_sum, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  · intro n d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨hn, ⟨hdn, hn0⟩, hQ, hel⟩
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn
      have hpos := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
      exact ⟨⟨⟨hn, hdn⟩, hel⟩, ⟨hpos, hle.trans (I.le_nat hn)⟩, hQ⟩
    · rintro ⟨⟨⟨hn, hdn⟩, hel⟩, -, hQ⟩
      have hn0 : n ≠ 0 := by
        have := (mem_Ioc.mp hn).1
        omega
      exact ⟨hn, ⟨hdn, hn0⟩, hQ, hel⟩

end

end Goldbach.Ds4M2m
