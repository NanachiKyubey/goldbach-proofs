import Mathlib

/-!
# Cut of `L-goldbach-window-thin-basis`

The frozen task asks for one sparse prime reservoir `B` (at most `C * sqrt X` elements up to `X`)
that serves as one end of a prime pair for almost every even target in every short window.

The exception set is split by *why* a target is missed, not by range.  Two independent
analytic inputs are isolated, and the reservoir existence is separated as a third premise.

* `h₁` (reservoir, elementary): a sparse set of primes exists, with at most `C * sqrt X`
  elements up to `X`.
* `h₂` (Goldbach input): inside a short window, the even targets that are not a sum of two
  primes at all are few.
* `h₃` (membership input): for any sparse prime set `B`, the even targets that are a sum of
  two primes but never with the prime end inside `B` are few.

Combination: a missed target either has no prime pair at all, or it has one whose prime end
lies outside `B`.  The two failure modes are disjoint, so the frozen exception set sits
inside the union of the two analytic sets and its size is bounded by the sum of the two
bounds.  The reservoir from `h₁` is the `B` used in `h₃`.

Sources: the task brief and the frozen statement.  No outside proof modules are imported;
the assembly is an elementary inclusion plus a union count.
-/

theorem Conjectures.Cuts.Cut23e0f16c2cc1dceca9762f8a
    (h₁ : ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → ((B ∩ (Finset.Icc 1 X : Set ℕ)).ncard : ℝ) ≤ C*Real.sqrt (X:ℝ)))
    (h₂ : ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (({n : ℕ | Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n} ∩ (Finset.Icc (X-H) X : Set ℕ)).ncard : ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A)
    (h₃ : ∀ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) → (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → ((B ∩ (Finset.Icc 1 X : Set ℕ)).ncard : ℝ) ≤ C*Real.sqrt (X:ℝ)) → (∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (({n : ℕ | Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n} ∩ (Finset.Icc (X-H) X : Set ℕ)).ncard : ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A)) :
    (by
  classical
  exact ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → (((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card:ℝ)≤C*Real.sqrt (X:ℝ)) ∧ ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n)).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) := by
  classical
  rcases h₁ with ⟨B, hPrime, hThin⟩
  refine ⟨B, hPrime, ?_, ?_⟩
  · rcases hThin with ⟨C, hCpos, hThin'⟩
    refine ⟨C, hCpos, fun X hX => ?_⟩
    have hcard : ((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card
        = (B ∩ (Finset.Icc 1 X : Set ℕ)).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp
      tauto
    rw [hcard]
    exact hThin' X hX
  · intro ε hε A
    rcases h₂ ε hε A with ⟨C₂, hC₂, T₂, hT₂⟩
    rcases h₃ B hPrime hThin ε hε A with ⟨C₃, hC₃, T₃, hT₃⟩
    refine ⟨C₂ + C₃, by linarith, max T₂ T₃, ?_⟩
    intro X H hTX hHX hHlo
    let FA : Finset ℕ := (Finset.Icc (X - H) X).filter
      (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)
    let FC : Finset ℕ := (Finset.Icc (X - H) X).filter
      (fun n : ℕ => Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
        ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n)
    let FB : Finset ℕ := (Finset.Icc (X - H) X).filter
      (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n)
    have hsub : FB ⊆ FA ∪ FC := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnEven, hnNoB⟩
      by_cases hp : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
      · refine Finset.mem_union_right _ ?_
        exact Finset.mem_filter.mpr ⟨hnIcc, hnEven, hp, hnNoB⟩
      · refine Finset.mem_union_left _ ?_
        exact Finset.mem_filter.mpr ⟨hnIcc, hnEven, hp⟩
    have hcard : FB.card ≤ FA.card + FC.card := by
      have hle := Finset.card_le_card hsub
      have hu := Finset.card_union_le FA FC
      omega
    have hcardA : FA.card = ({n : ℕ | Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n} ∩ (Finset.Icc (X-H) X : Set ℕ)).ncard := by
      dsimp only [FA]
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp
      tauto
    have hcardC : FC.card = ({n : ℕ | Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n} ∩ (Finset.Icc (X-H) X : Set ℕ)).ncard := by
      dsimp only [FC]
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp
      tauto
    have hbA : (FA.card : ℝ) ≤ C₂ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
      rw [hcardA]
      exact hT₂ X H (le_trans (le_max_left _ _) hTX) hHX hHlo
    have hbC : (FC.card : ℝ) ≤ C₃ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
      rw [hcardC]
      exact hT₃ X H (le_trans (le_max_right _ _) hTX) hHX hHlo
    have hlog : 0 ≤ Real.log (X : ℝ) := by
      rcases Nat.eq_zero_or_pos X with rfl | hX
      · simp [Real.log_zero]
      · have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hX
        exact Real.log_nonneg hX1
    have hden : 0 < 1 + Real.log (X : ℝ) := by linarith
    have hsum : C₂ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A + C₃ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A
        = (C₂ + C₃) * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by ring
    calc (FB.card : ℝ) ≤ (FA.card : ℝ) + (FC.card : ℝ) := by exact_mod_cast hcard
      _ ≤ C₂ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A + C₃ * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A :=
        by linarith [hbA, hbC]
      _ = (C₂ + C₃) * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := hsum
