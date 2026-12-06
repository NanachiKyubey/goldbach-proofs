import GoldbachBridge.PairProbe
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual finite sums for the last two estimates. The cutoffs can be rounded
from the real exponents in the paper. No analytic estimate is an axiom. -/
namespace GoldbachBridge.RoughReflection

open Finset

structure Cuts where
  y : ℕ
  v : ℕ
  w : ℕ
  terminal : ℕ
  z : ℕ
  T : ℕ
  S : ℕ
  W : ℕ
  quarticLo : ℕ
  quarticHi : ℕ
  smallLo : ℕ
  smallHi : ℕ

def bandWeight (a b h n : ℕ) : ℝ :=
  if a ≤ n.minFac ∧ n.minFac < b ∧ n.primeFactorsList.length ≤ h then 1 else 0

def actualWeight (c : Cuts) (n : ℕ) : ℝ :=
  bandWeight c.y c.v 5 n + bandWeight c.v c.w 4 n + bandWeight c.w c.terminal 3 n

/-- The density on the actual finite cofactor interval, with integral endpoints. -/
noncomputable def rowDensity (N r h : ℕ) : ℝ :=
  let row := (central N).filter (r ∣ ·)
  ((row.filter fun n => r ≤ (n/r).minFac ∧ (n/r).primeFactorsList.length ≤ h-1).card : ℝ) /
    row.card

noncomputable def rowModel (N W a b h n : ℕ) : ℝ :=
  ((W : ℝ) / W.totient) * ∑ r ∈ n.primeFactors, if a ≤ r ∧ r < b ∧ ¬ r ∣ N ∧
    (n/r).Coprime W then rowDensity N r h else 0

noncomputable def modelWeight (N : ℕ) (c : Cuts) (n : ℕ) : ℝ :=
  rowModel N c.W c.y c.v 5 n + rowModel N c.W c.v c.w 4 n +
    rowModel N c.W c.w c.terminal 3 n

noncomputable def reflected (N : ℕ) (w : ℕ → ℝ) (f : ℕ → ℤ) : ℝ :=
  ∑ m ∈ central N, w (N-m) * (f m : ℝ)

def longPairProbe (c : Cuts) (m : ℕ) : ℤ :=
  ∑ s ∈ (orderedPairs c.T m).filter (fun s => c.S < s.1*s.2),
    orderedPairScore c.z c.T s.1 s.2 (m/(s.1*s.2))

def quarticBox (c : Cuts) (m : ℕ) : Bool :=
  m.primeFactorsList.length == 4 &&
    m.primeFactorsList.all (fun p => decide (c.quarticLo ≤ p ∧ p ≤ c.quarticHi))

def threeSmallQuartic (c : Cuts) (m : ℕ) : Bool :=
  m.primeFactorsList.length == 4 &&
    (m.primeFactorsList.take 3).all (fun p => decide (c.smallLo ≤ p ∧ p ≤ c.smallHi))

def furtherFactors (c : Cuts) (m : ℕ) : Bool :=
  decide (4 ≤ m.primeFactorsList.length) && !(quarticBox c m || threeSmallQuartic c m)

def openAt (c : Cuts) (m : ℕ) : ℤ :=
  if m.Coprime c.W then
    longPairProbe c m + (if furtherFactors c m then halfTail c.z c.T m - pairProbe c.z c.T m else 0)
  else 0

def accountedAt (c : Cuts) (m : ℕ) : ℤ :=
  if m.Coprime c.W then
    halfApprox c.z c.T m + (pairProbe c.z c.T m - longPairProbe c m) +
      (if furtherFactors c m then 0 else halfTail c.z c.T m - pairProbe c.z c.T m)
  else signAt c.z m

theorem pointwise_split (c : Cuts) (m : ℕ) :
    signAt c.z m = accountedAt c m + openAt c m := by
  unfold accountedAt openAt
  by_cases hc : m.Coprime c.W
  · simp only [if_pos hc]
    by_cases hf : furtherFactors c m = true
    · simp only [if_pos hf, halfTail]
      ring
    · simp only [if_neg hf, halfTail]
      ring
  · simp only [if_neg hc, add_zero]

noncomputable def baseline (N : ℕ) (c : Cuts) : ℝ :=
  reflected N (modelWeight N c) (signAt c.z) +
    reflected N (fun n => actualWeight c n - modelWeight N c n) (accountedAt c)

noncomputable def openLoss (N : ℕ) (c : Cuts) : ℝ :=
  reflected N (fun n => actualWeight c n - modelWeight N c n) (openAt c)

private theorem kept_as_reflected (N z a b h : ℕ) :
    (kept (central N) N z a b h : ℝ) = reflected N (bandWeight a b h) (signAt z) := by
  unfold kept reflected
  push_cast
  apply Finset.sum_congr rfl
  intro m _
  by_cases hcond : a ≤ (N-m).minFac ∧ (N-m).minFac < b ∧ (N-m).primeFactorsList.length ≤ h <;>
    simp [bandWeight, hcond]

/-- Identity with the three original bands and the concrete local density model. -/
theorem three_kept_eq_baseline_add_open (N : ℕ) (c : Cuts) :
    (kept (central N) N c.z c.y c.v 5 : ℝ) +
    (kept (central N) N c.z c.v c.w 4 : ℝ) +
    (kept (central N) N c.z c.w c.terminal 3 : ℝ) = baseline N c + openLoss N c := by
  rw [kept_as_reflected, kept_as_reflected, kept_as_reflected, baseline, openLoss]
  unfold reflected
  repeat rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have he : (signAt c.z m : ℝ) = (accountedAt c m : ℝ) + (openAt c m : ℝ) := by
    exact_mod_cast pointwise_split c m
  rw [he]
  unfold actualWeight
  ring

/-- Constituents discarded before the new signed estimate. The integers inside
the cast use the exact multiplicity cutoffs and include the terminal loss. -/
def discardedLoss (N : ℕ) (c : Cuts) : ℤ :=
  discarded (central N) N c.z c.y c.v 5 + discarded (central N) N c.z c.v c.w 4 +
  discarded (central N) N c.z c.w c.terminal 3 + loss (central N) N c.z c.terminal c.z

/-- Fully specified finite sufficient criterion. The written analytic bounds
supply the start and baseline asymptotically; openLoss is the remaining question. -/
theorem goldbach_of_long_pairs_and_four_factors {N : ℕ} (c : Cuts) {U : ℝ} (hU : 0 < U)
    (hyv : c.y ≤ c.v) (hvw : c.v ≤ c.w) (hwt : c.w ≤ c.terminal) (htz : c.terminal ≤ c.z)
    (hstart : (6059/5000 : ℝ)*U ≤ (excess (central N) N c.z c.y : ℝ))
    (hbase : baseline N c + (discardedLoss N c : ℝ) ≤ (1034/1000 : ℝ)*U)
    (hopen : openLoss N c ≤ (173/1000 : ℝ)*U) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p+q = N := by
  have hwz := hwt.trans htz
  apply goldbach_of_loss_lt (central N) N c.z c.y (central_reflect N) (hyv.trans (hvw.trans hwz))
  rw [loss_add _ _ _ _ c.v _ hyv (hvw.trans hwz), loss_add _ _ _ _ c.w _ hvw hwz,
      loss_add _ _ _ _ c.terminal _ hwt htz]
  have hr (a b h : ℕ) : (loss (central N) N c.z a b : ℝ) ≤
      (kept (central N) N c.z a b h : ℝ) + (discarded (central N) N c.z a b h : ℝ) := by
    exact_mod_cast loss_le_kept_add (central N) N c.z a b h
  unfold discardedLoss at hbase
  push_cast at hbase
  exact_mod_cast (show (loss (central N) N c.z c.y c.v : ℝ) +
    ((loss (central N) N c.z c.v c.w : ℝ) + ((loss (central N) N c.z c.w c.terminal : ℝ) +
      (loss (central N) N c.z c.terminal c.z : ℝ))) < (excess (central N) N c.z c.y : ℝ) by
      linarith [hr c.y c.v 5, hr c.v c.w 4, hr c.w c.terminal 3, three_kept_eq_baseline_add_open N c])

/-- Rigorous constants for the two four-prime ranges. -/
theorem quartic_costs :
    9 * (858/1000 : ℝ) / (1-Real.log 2) * (Real.log (11/9))^3 / (24 * (9/40)) < 19/500 ∧
    (128/6 : ℝ) * (Real.log (19/17))^3 < 3/100 := by
  have h₂ : Real.log 2 < 694/1000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := (694/1000 : ℝ)) (by norm_num) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h₁₁ : Real.log (11/9) < 201/1000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := (201/1000 : ℝ)) (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h₁₉ : Real.log (19/17) < 1113/10000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := (1113/10000 : ℝ)) (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hp₁₁ := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ (11/9 : ℝ) by norm_num)) h₁₁.le 3
  have hp₁₉ := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ (19/17 : ℝ) by norm_num)) h₁₉.le 3
  have hpos : 0 < 1 - Real.log 2 := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (mul_pos hpos (by norm_num))]
    linarith only [hp₁₁, h₂]
  · linarith only [hp₁₉]

/-- A family of genuine interior points of Maynard, Proposition 5.1, for
the two-prime modulus test and a three-prime term of the marked sequence. -/
theorem maynard_transfer_family {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ < 1/90) :
    let a := 1/20 + 3*δ/2
    let b := 9/20 - δ/2
    let v := 19/40 - 3*δ/4
    let t := (9/40 : ℝ)
    let y := 1-t-v
    a+b = 1/2+δ ∧ 6*δ < a ∧ a < 1/10-3*δ ∧ b+2*δ < v ∧ v < 1/2-3*δ ∧
      a < 1/3 ∧ 1/3 < b ∧ b < 1-a-b ∧ 1-a-b < 1/2 ∧
      1/6 < t ∧ t < 1/4 ∧ t < y ∧ y < b ∧ b < v := by
  dsimp
  constructor
  · ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The concrete positive-width cell in the paper, allowing all independent
endpoint choices. An extra 1/10000 in the modulus exponent absorbs W and dyadic rounding. -/
theorem maynard_transfer_box {a b e t y s : ℝ}
    (ha : 648/10000 ≤ a ∧ a ≤ 652/10000) (hb : 4448/10000 ≤ b ∧ b ≤ 4452/10000)
    (he : 0 ≤ e ∧ e ≤ 1/10000) (ht : 2248/10000 ≤ t ∧ t ≤ 2252/10000)
    (hy : 3073/10000 ≤ y ∧ y ≤ 3077/10000) (hs : |s-(1-t-y)| ≤ 1/10000) :
    let δ := a+b+e-1/2
    5096/10000 ≤ a+b ∧ a+b ≤ 5104/10000 ∧ 6*δ < a ∧ a < 1/10-3*δ ∧
      b+e+2*δ < s ∧ s < 1/2-3*δ := by
  rcases ha with ⟨_, _⟩
  rcases hb with ⟨_, _⟩
  rcases he with ⟨_, _⟩
  rcases ht with ⟨_, _⟩
  rcases hy with ⟨_, _⟩
  rcases abs_le.mp hs with ⟨_, _⟩
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end GoldbachBridge.RoughReflection
