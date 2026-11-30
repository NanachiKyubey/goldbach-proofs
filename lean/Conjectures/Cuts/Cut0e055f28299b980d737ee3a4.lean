import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

open ArithmeticFunction

theorem Conjectures.Cuts.Cut0e055f28299b980d737ee3a4 :
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p < q → ∀ f : ℕ → ℕ → ℝ,
      (∑ d ∈ (p * q).divisors with Nat.Prime d ∧ Nat.Prime (p * q / d),
        f d (p * q / d)) = f p q + f q p) →
    (∀ X : ℕ,
      (∑ a ∈ (Nat.primesLE X).product (Nat.primesLE X) with
        a.1 < a.2 ∧ a.1 * a.2 ≤ X ∧ Nat.Prime (a.1 * a.2 + 2),
        2 * Real.log (a.1 : ℝ) * Real.log (a.2 : ℝ) *
          Real.log (((a.1 * a.2 : ℕ) : ℝ) + 2)) ≤ 1000 * (X : ℝ)) →
    ∀ (x1 : ℕ), (∑ x2 ∈ Finset.range (x1 + (1 : ℕ)) with ¬Nat.Prime x2, ↑(ArithmeticFunction.moebius x2) * (ArithmeticFunction.vonMangoldt x2 * Real.log ↑x2 + ∑ x3 ∈ x2.divisors, ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x2 / x3)) * if Nat.Prime (x2 + (2 : ℕ)) then Real.log (↑x2 + (2 : ℝ)) else (0 : ℝ)) ≤ (1000 : ℝ) * ↑x1 := by
  intro twoOrders kernelBound X
  let corr (n : ℕ) := ∑ d ∈ n.divisors, vonMangoldt d * vonMangoldt (n / d)
  let weight (n : ℕ) := (moebius n : ℝ) * (vonMangoldt n * Real.log (n : ℝ) + corr n) *
    (if Nat.Prime (n + 2) then Real.log ((n : ℝ) + 2) else 0)
  let pool := (Finset.range (X + 1)).filter (fun n => ¬ Nat.Prime n)
  let pairs := ((Nat.primesLE X).product (Nat.primesLE X)).filter (fun a =>
    a.1 < a.2 ∧ a.1 * a.2 ≤ X ∧ Nat.Prime (a.1 * a.2 + 2))
  let prodKey (a : ℕ × ℕ) := a.1 * a.2
  have lambdaZero {n : ℕ} (hs : Squarefree n) (hn : ¬ Nat.Prime n) : vonMangoldt n = 0 :=
    vonMangoldt_eq_zero_iff.mpr (fun h => hn (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, h⟩))
  have trim {n : ℕ} (hs : Squarefree n) : corr n =
      ∑ d ∈ n.divisors with Nat.Prime d ∧ Nat.Prime (n / d), vonMangoldt d * vonMangoldt (n / d) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd out
    have dvd := Nat.dvd_of_mem_divisors hd
    by_cases hp : Nat.Prime d
    · have hq : ¬ Nat.Prime (n / d) := fun h => out (Finset.mem_filter.mpr ⟨hd, hp, h⟩)
      have dq : n / d ∣ n := ⟨d, (Nat.div_mul_cancel dvd).symm⟩
      rw [lambdaZero (hs.squarefree_of_dvd dq) hq, mul_zero]
    · rw [lambdaZero (hs.squarefree_of_dvd dvd) hp, zero_mul]
  have inPair {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hlt : p < q)
      (hx : p * q ≤ X) (ht : Nat.Prime (p * q + 2)) : (p, q) ∈ pairs := by
    have pos := Nat.mul_pos hp.pos hq.pos
    have bp : p ≤ p * q := Nat.le_of_dvd pos ⟨q, rfl⟩
    have bq : q ≤ p * q := Nat.le_of_dvd pos ⟨p, Nat.mul_comm p q⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨bp.trans hx, hp⟩, Nat.mem_primesLE.mpr ⟨bq.trans hx, hq⟩⟩, hlt, hx, ht⟩
  have facts {a : ℕ × ℕ} (ha : a ∈ pairs) : Nat.Prime a.1 ∧ Nat.Prime a.2 ∧
      a.1 < a.2 ∧ prodKey a ≤ X ∧ Nat.Prime (prodKey a + 2) := by
    obtain ⟨hs, hl, hx, ht⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hs
    exact ⟨(Nat.mem_primesLE.mp h₁).2, (Nat.mem_primesLE.mp h₂).2, hl, hx, ht⟩
  have firstLe {p q r s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
      (hl : p < q) (he : p * q = r * s) : p ≤ r := by
    have dv : r ∣ p * q := ⟨s, he⟩
    rcases hr.dvd_mul.mp dv with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm.le
    · exact hl.le.trans (((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm.le)
  have unique : Set.InjOn prodKey (pairs : Set (ℕ × ℕ)) := by
    rintro ⟨p, q⟩ hpq ⟨r, s⟩ hrs he
    obtain ⟨hp, hq, hl, _, _⟩ := facts hpq
    obtain ⟨hr, hs, hl', _, _⟩ := facts hrs
    change p * q = r * s at he
    have eq : p = r := le_antisymm (firstLe hp hq hr hl he) (firstLe hr hs hp hl' he.symm)
    subst r
    exact Prod.ext rfl (Nat.mul_left_cancel hp.pos he)
  have sub : pairs.image prodKey ⊆ pool := by
    intro n h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp, hq, _, hx, _⟩ := facts ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx), Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  have vanish (n : ℕ) (hn : n ∈ pool) (hout : n ∉ pairs.image prodKey) : weight n = 0 := by
    obtain ⟨hrange, hnp⟩ := Finset.mem_filter.mp hn
    have hx : n ≤ X := Nat.le_of_lt_succ (Finset.mem_range.mp hrange)
    by_cases hunit : n = 1
    · subst n
      simp [weight, corr]
    by_cases hshift : Nat.Prime (n + 2)
    · by_cases hs : Squarefree n
      · have zeroCorr : corr n = 0 := by
          rw [trim hs]
          apply Finset.sum_eq_zero
          intro d hd
          obtain ⟨hd, hp, hq⟩ := Finset.mem_filter.mp hd
          have he : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hs' : Squarefree (d * (n / d)) := by rw [he]; exact hs
          have hne := (Nat.coprime_primes hp hq).mp (Nat.coprime_of_squarefree_mul hs')
          exfalso
          apply hout
          rcases lt_or_gt_of_ne hne with hl | hl
          · exact Finset.mem_image.mpr ⟨(d, n / d), inPair hp hq hl (he.le.trans hx)
              (by rw [he]; exact hshift), he⟩
          · have other : (n / d) * d = n := (Nat.mul_comm _ _).trans he
            exact Finset.mem_image.mpr ⟨(n / d, d), inPair hq hp hl (other.le.trans hx)
              (by rw [other]; exact hshift), other⟩
        simp [weight, lambdaZero hs hnp, zeroCorr]
      · simp [weight, moebius_eq_zero_of_not_squarefree hs]
    · simp [weight, hshift]
  have value (a : ℕ × ℕ) (ha : a ∈ pairs) : weight (prodKey a) =
      2 * Real.log (a.1 : ℝ) * Real.log (a.2 : ℝ) * Real.log ((prodKey a : ℝ) + 2) := by
    obtain ⟨p, q⟩ := a
    obtain ⟨hp, hq, hl, _, ht⟩ := facts ha
    have cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hl.ne
    have hs : Squarefree (p * q) := (Nat.squarefree_mul cop).mpr ⟨hp.squarefree, hq.squarefree⟩
    have hm : moebius (p * q) = 1 := calc
      _ = moebius p * moebius q := isMultiplicative_moebius.map_mul_of_coprime cop
      _ = _ := by simp [moebius_apply_prime hp, moebius_apply_prime hq]
    have hc : corr (p * q) = vonMangoldt p * vonMangoldt q + vonMangoldt q * vonMangoldt p :=
      (trim hs).trans (twoOrders p q hp hq hl (fun d e => vonMangoldt d * vonMangoldt e))
    have ht' : Nat.Prime (p * q + 2) := ht
    change weight (p * q) = 2 * Real.log (p : ℝ) * Real.log (q : ℝ) * Real.log (((p * q : ℕ) : ℝ) + 2)
    have hΛ : vonMangoldt (p * q) = 0 := lambdaZero hs (Nat.not_prime_mul hp.ne_one hq.ne_one)
    simp only [weight, hm, Int.cast_one, hΛ, zero_mul, zero_add, one_mul, hc, if_pos ht',
      vonMangoldt_apply_prime (show Nat.Prime p from hp), vonMangoldt_apply_prime (show Nat.Prime q from hq)]
    ring
  change pool.sum weight ≤ 1000 * (X : ℝ)
  calc
    _ = (pairs.image prodKey).sum weight := (Finset.sum_subset sub vanish).symm
    _ = ∑ a ∈ pairs, weight (prodKey a) := Finset.sum_image unique
    _ = ∑ a ∈ pairs, 2 * Real.log (a.1 : ℝ) * Real.log (a.2 : ℝ) * Real.log ((prodKey a : ℝ) + 2) :=
      Finset.sum_congr rfl value
    _ ≤ _ := kernelBound X
