import Mathlib
import Conjectures.Cuts.Task40c151268594e2beee2123b5

open scoped BigOperators

-- child 1 zh: 对充分大的 X，减去五个正指数二幂后始终得不到素数或半素数的奇数 m ≤ X，个数小于 (X,2X] 内奇素数个数的一半。
-- child 1 en: Eventually the odd inputs up to X with no prime or semiprime remainder after subtracting five positive powers of two number less than half the odd primes in (X,2X].
-- child 2 zh: 对充分大的 X，有半素数余项却没有素数余项的奇数 m ≤ X，个数小于 (X,2X] 内奇素数个数的一半，余项同样由减去五个正指数二幂得到。
-- child 2 en: Eventually the odd inputs up to X admitting a semiprime remainder but no prime remainder after subtracting five positive powers of two number less than half the odd primes in (X,2X].

theorem Conjectures.Cuts.Cutd65a13b220506d71319c9560
    (hDry :
      let nearCount := fun m : ℕ => ((Finset.range (m + 1)).filter (fun t =>
        5 ≤ t ∧ t.bitIndices.length ≤ 5 ∧ 2 * t ≤ m ∧
        ((m - 2 * t).Prime ∨ (m - 2 * t).primeFactorsList.length = 2))).card
      let primeBand := fun X : ℕ => (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ Odd p)
      let dry := fun X : ℕ => (Finset.range (X + 1)).filter (fun m => Odd m ∧ nearCount m = 0)
      ∃ X₁ : ℕ, ∀ X ≥ X₁, 2 * (dry X).card < (primeBand X).card)
    (hComposite :
      let nearCount := fun m : ℕ => ((Finset.range (m + 1)).filter (fun t =>
        5 ≤ t ∧ t.bitIndices.length ≤ 5 ∧ 2 * t ≤ m ∧
        ((m - 2 * t).Prime ∨ (m - 2 * t).primeFactorsList.length = 2))).card
      let hitCount := fun m : ℕ => ((Finset.range (m + 1)).filter (fun t =>
        5 ≤ t ∧ t.bitIndices.length ≤ 5 ∧ 2 * t ≤ m ∧ (m - 2 * t).Prime)).card
      let primeBand := fun X : ℕ => (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ Odd p)
      let compositeOnly := fun X : ℕ => (Finset.range (X + 1)).filter
        (fun m => Odd m ∧ 0 < nearCount m ∧ hitCount m = 0)
      ∃ X₂ : ℕ, ∀ X ≥ X₂, 2 * (compositeOnly X).card < (primeBand X).card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ x1 ≤ x2) := by
  let nearCount := fun m : ℕ => ((Finset.range (m + 1)).filter (fun t =>
    5 ≤ t ∧ t.bitIndices.length ≤ 5 ∧ 2 * t ≤ m ∧
    ((m - 2 * t).Prime ∨ (m - 2 * t).primeFactorsList.length = 2))).card
  let hitCount := fun m : ℕ => ((Finset.range (m + 1)).filter (fun t =>
    5 ≤ t ∧ t.bitIndices.length ≤ 5 ∧ 2 * t ≤ m ∧ (m - 2 * t).Prime)).card
  let primeBand := fun X : ℕ => (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ Odd p)
  let dry := fun X : ℕ => (Finset.range (X + 1)).filter (fun m => Odd m ∧ nearCount m = 0)
  let compositeOnly := fun X : ℕ => (Finset.range (X + 1)).filter
    (fun m => Odd m ∧ 0 < nearCount m ∧ hitCount m = 0)
  have doublePowerSum {k : ℕ} (a : Fin k → ℕ) :
      (∑ i : Fin k, (2 : ℕ) ^ (a i + 1)) = 2 * ∑ i : Fin k, (2 : ℕ) ^ a i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, Nat.mul_comm]
  obtain ⟨X₁, h₁⟩ := hDry
  obtain ⟨X₂, h₂⟩ := hComposite
  refine ⟨2 * max X₁ X₂, ?_⟩
  intro N hN hEven
  let X := N / 2
  have hNX : N = 2 * X := by
    obtain ⟨v, hv⟩ := hEven
    dsimp [X]
    omega
  have hLarge : max X₁ X₂ ≤ X := by omega
  have bounds (p : ℕ) (hp : p ∈ primeBand X) : X < p ∧ p ≤ N ∧ p.Prime ∧ Odd p := by
    have hm := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ioc.mp hm.1
    exact ⟨hi.1, hNX ▸ hi.2, hm.2⟩
  by_cases found : ∃ p ∈ primeBand X, 0 < hitCount (N - p)
  · obtain ⟨p, hp, hpos⟩ := found
    obtain ⟨hpX, hpN, hpp, _⟩ := bounds p hp
    obtain ⟨t, hmem⟩ := Finset.card_pos.mp hpos
    obtain ⟨ht, hbits, hsumLe, hq⟩ := (Finset.mem_filter.mp hmem).2
    let q := N - p - 2 * t
    change q.Prime at hq
    obtain ⟨a, ha⟩ := (Conjectures.Cuts.Task40c151268594e2beee2123b5 t 5).2 ⟨hbits, ht⟩
    have hs : N = p + q + ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1) := by
      rw [doublePowerSum, ← ha]
      dsimp [q]
      omega
    have hdiff : N - (p + ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1)) = q := by omega
    have hexp (i : Fin 5) : a i ≤ N := by
      have hterm : (2 : ℕ) ^ (a i + 1) ≤ ∑ j : Fin 5, (2 : ℕ) ^ (a j + 1) :=
        Finset.single_le_sum (f := fun j : Fin 5 => (2 : ℕ) ^ (a j + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hpow := (a i + 1).lt_two_pow_self
      omega
    refine ⟨Finset.card_pos.mpr ?_, hN⟩
    refine ⟨(p, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hpp, ?_⟩⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (hexp i)))
    · change Nat.Prime (N - (p + ∑ i : Fin 5, (2 : ℕ) ^ (a i + 1)))
      rwa [hdiff]
  · exfalso
    have hreflect : (primeBand X).card ≤ (dry X ∪ compositeOnly X).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ => N - p)
      · intro p hp
        obtain ⟨hpX, hpN, _, hpOdd⟩ := bounds p hp
        have hRange : N - p ∈ Finset.range (X + 1) := Finset.mem_range.mpr (by omega)
        have hOdd : Odd (N - p) := Nat.Even.sub_odd hpN hEven hpOdd
        have hMiss : hitCount (N - p) = 0 :=
          Nat.eq_zero_of_not_pos (fun h => found ⟨p, hp, h⟩)
        by_cases hNear : 0 < nearCount (N - p)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hRange, hOdd, hNear, hMiss⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hRange, hOdd, Nat.eq_zero_of_not_pos hNear⟩)
      · intro p hp q hq heq
        have hpN := (bounds p hp).2.1
        have hqN := (bounds q hq).2.1
        change N - p = N - q at heq
        omega
    have hsum := hreflect.trans (Finset.card_union_le _ _)
    have hd : 2 * (dry X).card < (primeBand X).card := h₁ X ((le_max_left X₁ X₂).trans hLarge)
    have hc : 2 * (compositeOnly X).card < (primeBand X).card := h₂ X ((le_max_right X₁ X₂).trans hLarge)
    omega
