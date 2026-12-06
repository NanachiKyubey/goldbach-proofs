import GoldbachBridge.FourCycle
import GoldbachBridge.SignedRows

namespace GoldbachBridge
open Finset

/-- Share a mark between the eligible prime divisors. Only the eligible primes
need occur to the first power. The weight on a factorization depends on its cofactor. -/
theorem cofactor_mark_partition (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ)
    (hsimple : ∀ p ∈ primeMarks s n, ¬ p ∣ n / p) :
    (∑ p ∈ primeMarks s n, 1 / (1 + ((primeMarks s (n / p)).card : ℝ))) =
    (if (primeMarks s n).Nonempty then 1 else 0) := by
  classical
  by_cases h : (primeMarks s n).Nonempty
  · rw [if_pos h]
    have hc : ((primeMarks s n).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr h).ne'
    calc
      _ = ∑ _p ∈ primeMarks s n, (1 : ℝ) / (primeMarks s n).card := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hps, hd⟩ := Finset.mem_filter.mp hp
        have hm := primeMarks_mul s hs hps (n / p)
        rw [Nat.mul_div_cancel' hd] at hm
        have hnot : p ∉ primeMarks s (n / p) :=
          fun hmem => hsimple p hp (Finset.mem_filter.mp hmem).2
        rw [hm, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, add_comm]
      _ = 1 := by simp [hc]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

namespace RoughReflection

/-- Localize the row index into arbitrary blocks before eliminating the
cofactor weight. The right side contains only unweighted two-form correlations. -/
theorem block_pair_dispersion {ι κ β : Type*} (blocks : Finset β) (cols : Finset κ)
    (rows : β → Finset ι) (M : ι → κ → ℝ) (b : κ → ℝ) :
    (∑ v ∈ blocks, ∑ k ∈ cols, b k * ∑ r ∈ rows v, M r k)^2 ≤
      ((blocks.card : ℝ) * ∑ k ∈ cols, (b k)^2) *
      ∑ v ∈ blocks, ∑ w ∈ (rows v) ×ˢ (rows v), ∑ k ∈ cols, M w.1 k * M w.2 k := by
  classical
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (blocks ×ˢ cols)
    (fun x => b x.2) (fun x => ∑ r ∈ rows x.1, M r x.2)
  simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul] at hc
  have he (v : β) : (∑ k ∈ cols, (∑ r ∈ rows v, M r k)^2) =
       ∑ w ∈ (rows v) ×ˢ (rows v), ∑ k ∈ cols, M w.1 k * M w.2 k := by
    simpa using gram_expansion cols (rows v) (fun k r => M r k) (fun _ => 1)
  simpa only [he] using hc

/-- One Cauchy inequality over blocks with different column dyads.
In particular the diagonal budget is paid just once across all scales. -/
theorem all_blocks_dispersion {ι κ β : Type*} (blocks : Finset β)
    (cols : β → Finset κ) (rows : β → Finset ι)
    (M : β → ι → κ → ℝ) (b : β → κ → ℝ) :
    (∑ v ∈ blocks, ∑ k ∈ cols v, b v k * ∑ r ∈ rows v, M v r k)^2 ≤
      (∑ v ∈ blocks, ∑ k ∈ cols v, (b v k)^2) *
      ∑ v ∈ blocks, ∑ w ∈ (rows v) ×ˢ (rows v), ∑ k ∈ cols v, M v w.1 k * M v w.2 k := by
  classical
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (blocks.sigma (α := fun _ => κ) cols)
    (fun x => b x.1 x.2) (fun x => ∑ r ∈ rows x.1, M x.1 r x.2)
  have he (v : β) : (∑ k ∈ cols v, (∑ r ∈ rows v, M v r k)^2) =
       ∑ w ∈ (rows v) ×ˢ (rows v), ∑ k ∈ cols v, M v w.1 k * M v w.2 k := by
    simpa using gram_expansion (cols v) (rows v) (fun k r => M v r k) (fun _ => 1)
  simpa only [Finset.sum_sigma, he] using hc

/-- Only the positive part of the unordered off-diagonal correlations can
increase the block bound. No sign assumption on the matrix entries is needed. -/
theorem unordered_correlation_upper {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (C : ι → ι → ℝ) (sym : ∀ i j, C i j = C j i) :
    (∑ w ∈ S ×ˢ S, C w.1 w.2) ≤ (∑ i ∈ S, C i i) +
      2 * ∑ i ∈ S, ∑ j ∈ S, if i < j then max (C i j) 0 else 0 := by
  classical
  let D (i j : ι) : ℝ := if i < j then max (C i j) 0 else 0
  have hswap : (∑ i ∈ S, ∑ j ∈ S, D j i) = ∑ i ∈ S, ∑ j ∈ S, D i j :=
    Finset.sum_comm
  rw [Finset.sum_product]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ((if i=j then C i i else 0) + D i j + D j i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [D, h, h.ne, not_lt_of_gt h]
      · simp [h, D]
      · simp [D, h, h.ne', not_lt_of_gt h, ← sym i j]
    _ = _ := by
      simp only [Finset.sum_add_distrib, hswap]
      have hd : (∑ i ∈ S, ∑ j ∈ S, if i=j then C i i else 0) = ∑ i ∈ S, C i i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [hi]
      rw [hd]
      change _ = _ + 2 * ∑ i ∈ S, ∑ j ∈ S, D i j
      ring

/-- The resultant bounds every common divisor of the two sampled values. -/
theorem local_pair_resultant {N r s k g : ℤ} (h₁ : g ∣ N-r*k) (h₂ : g ∣ N-s*k) :
    g ∣ N*(s-r) := by
  have he : N*(s-r) = s*(N-r*k) - r*(N-s*k) := by ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

/-- All moduli on one short-divisor axis admit the same integer shift after
multiplication by the other slope. No inverse depending on the divisor remains. -/
theorem fixed_shift_progression {N r s a m : ℤ} (hcop : IsCoprime r s) (hs : s ≠ 0) :
    (∃ k : ℤ, m = N-s*k ∧ a ∣ N-r*k) ↔ s*a ∣ r*m-N*(r-s) := by
  constructor
  · rintro ⟨k, rfl, v, hv⟩
    refine ⟨v, ?_⟩
    linear_combination s * hv
  · rintro ⟨v, hv⟩
    obtain ⟨x, y, hxy⟩ := hcop
    have hd : s ∣ N-m := by
      refine ⟨x*(N-a*v)+y*(N-m), ?_⟩
      linear_combination -(N-m)*hxy - x*hv
    obtain ⟨k, hk⟩ := hd
    refine ⟨k, by linarith only [hk], v, ?_⟩
    apply mul_left_cancel₀ hs
    linear_combination hv + r*hk

/-- Complete local Möbius polynomial at a prime where both slopes are units.
The joint term is present precisely at a zero of the resultant. -/
theorem complete_field_pair {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (r s n : F) (hr : r ≠ 0) (hs : s ≠ 0) (X Y : ℝ) :
    (∑ k : F, (1 - (if r*k = n then X else 0)) *
      (1 - (if s*k = n then Y else 0))) =
    Fintype.card F - X - Y + (if n*(s-r) = 0 then X*Y else 0) := by
  classical
  have eqr (k : F) : r*k = n ↔ k = n/r := by
    rw [eq_div_iff hr, mul_comm]
  have eqs (k : F) : s*k = n ↔ k = n/s := by
    rw [eq_div_iff hs, mul_comm]
  have joint : (n/r = n/s) ↔ n*(s-r) = 0 := by
    rw [div_eq_div_iff hr hs, mul_sub, sub_eq_zero]
  have term (k : F) :
     (1 - (if r*k = n then X else 0)) * (1 - (if s*k = n then Y else 0)) =
       1 - (if k = n/r then X else 0) - (if k = n/s then Y else 0) +
       (if k = n/r then (if n/r = n/s then X*Y else 0) else 0) := by
    simp only [eqr, eqs]
    by_cases h : k = n/r
    · subst k
      split_ifs <;> ring
    · simp [h]
  simp_rw [term]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, joint]

/-- Exact cancellation of the one-variable terms in the regular Euler factor. -/
theorem regular_pair_euler (x y : ℝ) (hx : 1-x ≠ 0) (hy : 1-y ≠ 0) :
    (1-x-y) / ((1-x)*(1-y)) = 1 - (x*y) / ((1-x)*(1-y)) := by
  field_simp
  ring

/-- Upper edge of the one-active-anchor conductor on the larger rectangle,
and the edge when the two divisors both have q cutoffs on the narrow rectangle. -/
theorem one_anchor_edges :
    (3345/10000 : ℚ) + 2*(1/2-3285/10000) + 3225/10000 = 1 ∧
    (3340/10000 : ℚ) + 2*(1/2-3335/10000) + 333/1000 = 1 := by norm_num

end RoughReflection
end GoldbachBridge
