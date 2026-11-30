import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Cuts.Taskeafb446f2231782e11229ff9 : (∀ (x1 : ℕ) (x2 : ℕ → ℝ) (x3 : ℝ), (0 : ℝ) ≤ x3 → (∀ (x5 : ℕ), Nat.Prime x5 → x3 ≤ x2 x5) → (2 : ℝ) * x3 ^ (2 : ℕ) * ↑{x6 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x1 - x6) ∧ x6 < x1 - x6}.card ≤ ∑ x6 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x6, x2 x6 * if Nat.Prime (x1 - x6) then x2 (x1 - x6) else (0 : ℝ)) := by
  intro n w c hc hw
  let small := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p < n - p)
  let large := small.image (fun p => n - p)
  let primes := (Finset.range (n + 1)).filter Nat.Prime
  let weight (p : ℕ) := w p * if (n - p).Prime then w (n - p) else 0
  change 2 * c ^ 2 * (small.card : ℝ) ≤ ∑ p ∈ primes, weight p
  have hsmall {p : ℕ} (hp : p ∈ small) :
      p ≤ n ∧ p.Prime ∧ (n - p).Prime ∧ p < n - p := by
    obtain ⟨hrange, hprime, hpartner, hlt⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hrange), hprime, hpartner, hlt⟩
  have hlarge {p : ℕ} (hp : p ∈ large) :
      p ≤ n ∧ p.Prime ∧ (n - p).Prime ∧ n - p < p := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨han, hpa, hqa, hlt⟩ := hsmall ha
    have hreflect : n - (n - a) = a := by omega
    exact ⟨Nat.sub_le _ _, hqa, hreflect.symm ▸ hpa, hreflect.symm ▸ hlt⟩
  have hdisj : Disjoint small large := by
    apply Finset.disjoint_left.mpr
    intro p hs hl
    exact (not_lt_of_gt (hsmall hs).2.2.2) (hlarge hl).2.2.2
  have hcard : large.card = small.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' := (hsmall ha).1
    have hb' := (hsmall hb).1
    change n - a = n - b at hab
    omega
  have hpair {p : ℕ} (hp : p ∈ small ∪ large) : p ≤ n ∧ p.Prime ∧ (n - p).Prime := by
    rcases Finset.mem_union.mp hp with hs | hl
    · obtain ⟨hle, hprime, hpartner, _⟩ := hsmall hs
      exact ⟨hle, hprime, hpartner⟩
    · obtain ⟨hle, hprime, hpartner, _⟩ := hlarge hl
      exact ⟨hle, hprime, hpartner⟩
  have hsub : small ∪ large ⊆ primes := by
    intro p hp
    obtain ⟨hle, hprime, _⟩ := hpair hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hprime⟩
  have hnonneg {p : ℕ} (hp : p ∈ primes) : 0 ≤ weight p := by
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    by_cases hq : (n - p).Prime
    · simpa only [weight, ite_eq_left hq] using
        mul_nonneg (hc.trans (hw p hp')) (hc.trans (hw _ hq))
    · simp [weight, hq]
  calc
    _ = ∑ _ ∈ small ∪ large, c ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_union_of_disjoint hdisj, hcard, Nat.cast_add]
      ring
    _ ≤ ∑ p ∈ small ∪ large, weight p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_, hprime, hpartner⟩ := hpair hp
      simp only [pow_two, weight, ite_eq_left hpartner]
      exact mul_le_mul (hw p hprime) (hw _ hpartner) hc (hc.trans (hw p hprime))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ hp _ => hnonneg hp)
