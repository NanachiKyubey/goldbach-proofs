import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith

-- child 1 zh: 若整数 m 至少为二、最小素因子至少为 z 且 m 小于 z 的四次方，排除三个按序素数之积后，m 是素数或两个素数的积，允许重因子。
-- child 1 en: An integer at least two with least prime factor at least z and size below the fourth power of z is prime or semiprime once products of three ordered primes are excluded, with multiplicities allowed.
-- child 2 zh: 在起点为零的短窗口中，选取四次方超过 N 的筛限，使补数的最小素因子达到筛限的候选数扣除三个素因子项后仍满足原归一化下界。
-- child 2 en: In an origin window choose a sieve threshold whose fourth power exceeds N so that the rough complement count minus its three-prime portion meets the normalized lower bound.

theorem Conjectures.Cuts.Cuta902caa28513547d5f6ab7f4
    (hfactor : ∀ m z : ℕ, 2 ≤ m → z ≤ m.minFac → m < z^4 →
      ¬ (∃ a b d : ℕ, a.Prime ∧ b.Prime ∧ d.Prime ∧ a ≤ b ∧ b ≤ d ∧ a*b*d = m) →
      (m.Prime ∨ m.minFac.Prime ∧ (m/m.minFac).Prime))
    (hsieve : let C₀ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → Even N → H ≤ N →
        (N:ℝ)^(817/1000 : ℝ) ≤ H → ∃ z : ℕ, N < z^4 ∧
        let rough := (Finset.Icc 0 H).filter fun p => p.Prime ∧ 2 ≤ N-p ∧ z ≤ (N-p).minFac
        let three := rough.filter fun p => (N-p).primeFactorsList.length = 3
        let D : ℝ := ∏ p ∈ N.primeFactors with 2 < p, ((p:ℝ)-1)/((p:ℝ)-2)
        c*C₀*D*(H:ℝ)/(Real.log (N:ℝ))^2 ≤ (rough.card:ℝ) - (three.card:ℝ)) :
    (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   x5 = (0 : ℕ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (Nat.Prime (x4 - x13) ∨ Nat.Prime (x4 - x13).minFac ∧ Nat.Prime ((x4 - x13) / (x4 - x13).minFac))};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ)) := by
  classical
  intro C₀
  obtain ⟨c, hc, N₀, hs⟩ := hsieve
  refine ⟨c, hc, N₀, ?_⟩
  intro N A H hN hEven _ hEnd hScale hA
  subst A
  simp only [Nat.zero_add] at hEnd ⊢
  obtain ⟨z, hz, hlower⟩ := hs N H hN hEven hEnd hScale
  let R := (Finset.Icc 0 H).filter fun p => p.Prime ∧ 2 ≤ N-p ∧ z ≤ (N-p).minFac
  let T := fun p : ℕ => (N-p).primeFactorsList.length = 3
  let S := (Finset.Icc 0 H).filter fun p => p.Prime ∧ ((N-p).Prime ∨ (N-p).minFac.Prime ∧ ((N-p)/(N-p).minFac).Prime)
  have hsub : (R.filter fun p => ¬ T p) ⊆ S := by
    intro p hp
    obtain ⟨hpR, hnot⟩ := Finset.mem_filter.mp hp
    obtain ⟨hin, hprime, htwo, hrough⟩ := Finset.mem_filter.mp hpR
    refine Finset.mem_filter.mpr ⟨hin,hprime,hfactor (N-p) z htwo hrough ((Nat.sub_le N p).trans_lt hz) ?_⟩
    rintro ⟨a,b,d,ha,hb,hd,_,_,hp⟩
    apply hnot
    change (N-p).primeFactorsList.length = 3
    have hlist : [a,b,d].Perm (N-p).primeFactorsList := by
      apply Nat.primeFactorsList_unique
      · simpa [Nat.mul_assoc] using hp
      · intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> assumption
    exact hlist.length_eq.symm
  have count := Finset.card_le_card hsub
  have splitCount := R.card_filter_add_card_filter_not T
  apply hlower.trans
  change (R.card : ℝ) - ((R.filter T).card : ℝ) ≤ (S.card : ℝ)
  have balance : ((R.filter T).card : ℝ) + ((R.filter fun p => ¬ T p).card : ℝ) = (R.card : ℝ) := by exact_mod_cast splitCount
  have bound : ((R.filter fun p => ¬ T p).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast count
  linarith only [balance, bound]
