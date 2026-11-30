import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

-- child 1 zh: 对任意正截点 D，控制至 M 含大于 D 的整数平方因子的正整数个数，上界为 M 除以 D。
-- child 1 en: At most M divided by D positive integers through M are divisible by the square of an integer strictly greater than positive D.
-- child 2 zh: 在原移位范围与局部条件下，除幂节省的例外外，两个移位数均满足粗糙性且各有至多两个不同素因子的素数表示多于两侧平方污染上界。
-- child 2 en: Outside a power-saving exceptional set, obtain more rough shifted prime pairs with at most two distinct prime factors on each side than the two square-divisor error bounds.

theorem Conjectures.Cuts.Cute15b02afa5c22df7356fa0f3
    (hSquares : ∀ M D : ℕ, 0 < D → ∀ V : Finset ℕ, V ⊆ Icc 1 M →
      (∀ m ∈ V, ∃ d : ℕ, D < d ∧ d^2 ∣ m) → V.card ≤ M/D)
    (hSieve : let ok := fun (n : ℕ) (h k : ℤ) => ∀ l : ℕ, Nat.Prime l →
        ∃ a : ℤ, ¬ (l : ℤ) ∣ a*(a+h)*((n : ℤ)-a)*((n : ℤ)-a+k)
      let rough := fun (X D : ℕ) (t : ℤ) => 1 < t ∧ t.toNat ≤ 2*X ∧
        t.toNat.primeFactors.card ≤ 2 ∧ ∀ l ∈ t.toNat.primeFactors, D < l
      ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, ∀ h k : ℤ,
        h ≠ 0 → k ≠ 0 → Even h → Even k → (h.natAbs:ℝ) ≤ (Real.log (X:ℝ))^H →
        (k.natAbs:ℝ) ≤ (Real.log (X:ℝ))^H →
        let D := max 1 ⌊(X:ℝ)^(1/10 : ℝ)⌋₊
        ∀ A : Finset ℕ, A ⊆ Icc 4 X →
          (∀ n ∈ A, Even n ∧ ok n h k ∧ ∀ P : Finset ℕ, P ⊆ range (n+1) →
            (∀ p ∈ P, p.Prime ∧ (n-p).Prime ∧ rough X D ((p:ℤ)+h) ∧ rough X D (((n-p:ℕ):ℤ)+k)) →
            P.card ≤ 2*((2*X)/D)) → (A.card:ℝ) ≤ (X:ℝ)^(1-δ)) :
    (let ok := fun (n : ℕ) (h k : ℤ) => ∀ l : ℕ, Nat.Prime l → ∃ a : ℤ, ¬ (l : ℤ) ∣ a*(a+h)*((n : ℤ)-a)*((n : ℤ)-a+k); let good := fun (n : ℕ) (h k : ℤ) => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ 1 < (p : ℤ)+h ∧ 1 < (q : ℤ)+k ∧ ((p : ℤ)+h).toNat.primeFactorsList.length ≤ 2 ∧ ((q : ℤ)+k).toNat.primeFactorsList.length ≤ 2; ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k → (h.natAbs : ℝ) ≤ (Real.log (X : ℝ))^H → (k.natAbs : ℝ) ≤ (Real.log (X : ℝ))^H → let bad := fun n : ℕ => Even n ∧ ok n h k ∧ ¬good n h k; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ (X : ℝ)^(1-δ)) := by
  classical
  intro ok good H
  obtain ⟨δ, hδ, hδ', T, hs⟩ := hSieve H
  refine ⟨δ, hδ, hδ', T, ?_⟩
  intro X hTX h k hh hk eh ek lh lk bad
  have hbnd := hs X hTX h k hh hk eh ek lh lk
  let D := max 1 ⌊(X:ℝ)^(1/10 : ℝ)⌋₊
  let rough := fun (X D : ℕ) (t : ℤ) => 1 < t ∧ t.toNat ≤ 2*X ∧
        t.toNat.primeFactors.card ≤ 2 ∧ ∀ l ∈ t.toNat.primeFactors, D < l
  let V := (Finset.Icc 1 (2*X)).filter (fun m => ∃ d : ℕ, D < d ∧ d^2 ∣ m)
  have hv : V.card ≤ (2*X)/D := hSquares (2*X) D (by dsimp [D]; omega) V
    (filter_subset _ _) (fun m hm => (mem_filter.mp hm).2)
  have goodFactors (t : ℤ) (ht : rough X D t) (htV : t.toNat ∉ V) :
      t.toNat.primeFactorsList.length ≤ 2 := by
    obtain ⟨ht1, htX, hf, hr⟩ := ht
    have hsf : Squarefree t.toNat := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro l hl hd
      apply htV
      have hpos : 0 < t.toNat := by omega
      have hmem : l ∈ t.toNat.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hl, dvd_trans (dvd_mul_right l l) hd, hpos.ne'⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,htX⟩,l,hr l hmem,by simpa [sq] using hd⟩
    simpa only [← Nat.toFinset_factors, List.toFinset_card_of_nodup hsf.nodup_primeFactorsList] using hf
  let instBad : DecidablePred bad := Classical.decPred bad
  apply hbnd
  · exact filter_subset _ _
  · intro n hn
    obtain ⟨_, he, ho, hfail⟩ := mem_filter.mp hn
    refine ⟨he,ho,?_⟩
    intro P hP hspec
    let u := fun p : ℕ => ((p : ℤ)+h).toNat
    let v := fun p : ℕ => (((n-p : ℕ):ℤ)+k).toNat
    let A := P.filter (fun p => u p ∈ V)
    let B := P.filter (fun p => v p ∈ V)
    have spec {p : ℕ} (hp : p ∈ P) :
        p ≤ n ∧ p.Prime ∧ (n-p).Prime ∧ rough X D ((p:ℤ)+h) ∧ rough X D (((n-p:ℕ):ℤ)+k) := by
      exact ⟨Nat.lt_succ_iff.mp (mem_range.mp (hP hp)), hspec p hp⟩
    have hcover : P ⊆ A ∪ B := by
      intro p hp
      obtain ⟨hpn,hpP,hqP,hu,hv'⟩ := spec hp
      by_contra hnAB
      have hnotu : u p ∉ V := fun h => hnAB (mem_union_left _ <| mem_filter.mpr ⟨hp,h⟩)
      have hnotv : v p ∉ V := fun h => hnAB (mem_union_right _ <| mem_filter.mpr ⟨hp,h⟩)
      exact hfail ⟨p,n-p,hpP,hqP,by omega,hu.1,hv'.1,goodFactors _ hu hnotu,goodFactors _ hv' hnotv⟩
    have hA : A.card ≤ V.card := by
      apply card_le_card_of_injOn u (fun p hp => (mem_filter.mp hp).2)
      intro p hp q hq heq
      have hp1 := (spec (mem_filter.mp hp).1).2.2.2.1.1
      have hq1 := (spec (mem_filter.mp hq).1).2.2.2.1.1
      dsimp [u] at heq
      omega
    have hB : B.card ≤ V.card := by
      apply card_le_card_of_injOn v (fun p hp => (mem_filter.mp hp).2)
      intro p hp q hq heq
      obtain ⟨hpN,_,_,_,hpR⟩ := spec (mem_filter.mp hp).1
      obtain ⟨hqN,_,_,_,hqR⟩ := spec (mem_filter.mp hq).1
      have hp1 := hpR.1
      have hq1 := hqR.1
      dsimp [v] at heq
      omega
    have hun := (card_le_card hcover).trans (card_union_le A B)
    change P.card ≤ 2*((2*X)/D)
    omega
