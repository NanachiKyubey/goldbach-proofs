import GoldbachBridge.CompositeCorrelation
import GoldbachBridge.PrimeIntervalCount

namespace GoldbachBridge.RoughReflection

open Finset

private theorem count_ordered_central_pairs (E : Finset (ℕ × ℕ)) (T : Finset ℕ)
    (hs : ∀ e ∈ E, e.1 + e.2 ∈ T ∧ e.1 ∈ central (e.1+e.2) ∧ e.1.Prime ∧ e.2.Prime) :
    (E.card : ℝ) ≤ ∑ Y ∈ T, reflectedSum Y primeIndicator primeIndicator := by
  let target (e : ℕ × ℕ) := e.1+e.2
  let P (Y : ℕ) := (central Y).filter fun p => p.Prime ∧ (Y-p).Prime
  have maps : Set.MapsTo target (↑E) (↑T) := fun e he => (hs e he).1
  have bound (Y : ℕ) : (E.filter (fun e => target e = Y)).card ≤ (P Y).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨p,q⟩ he
      obtain ⟨he,ht⟩ := mem_filter.mp he
      obtain ⟨_,hc,hp,hq⟩ := hs (p,q) he
      change p+q = Y at ht
      rw [← ht]
      exact mem_filter.mpr ⟨hc,hp,by simpa using hq⟩
    · rintro ⟨p,q⟩ he ⟨r,s⟩ hf hfst
      have h₁ : p+q = Y := (mem_filter.mp he).2
      have h₂ : r+s = Y := (mem_filter.mp hf).2
      change p = r at hfst
      exact Prod.ext hfst (by omega)
  have count (Y : ℕ) : reflectedSum Y primeIndicator primeIndicator = (P Y).card := by
    calc
      _ = ∑ p ∈ central Y, if p.Prime ∧ (Y-p).Prime then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro p _
        by_cases hp : p.Prime <;> by_cases hq : (Y-p).Prime <;> simp [primeIndicator,hp,hq]
      _ = _ := by rw [← sum_filter]; simp [P]
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  exact sum_le_sum (fun Y _ => (Nat.cast_le.mpr (bound Y)).trans_eq (count Y).symm)

/-- The total number of actual ordered central Goldbach pairs on the even
targets in `(X,8X]` is at least `X²/(2 (log X)²)` on every sufficiently
large scale. Both dyadic halves of the prime interval contribute. -/
theorem central_prime_pair_mean_two :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      (X : ℝ)^2 ≤ (∑ Y ∈ (Ioc X (8*X)).filter Even, reflectedSum Y primeIndicator primeIndicator) *
        (2*(Real.log X)^2) := by
  obtain ⟨L₀,hinterval⟩ := prime_interval_count_lower
  refine ⟨max 2 ⌈L₀⌉₊,?_⟩
  intro X hX
  have hX₂ : 2 ≤ X := (le_max_left _ _).trans hX
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let S := primesInQuadInterval X
  let A := S.filter (· ≤ 2*X)
  let B := S.filter (fun p => ¬ p ≤ 2*X)
  let E := (A ×ˢ A) ∪ (B ×ˢ B)
  let T := (Ioc X (8*X)).filter Even
  have primeBounds {p : ℕ} (hp : p ∈ S) : X < p ∧ p ≤ 4*X ∧ p.Prime := by
    obtain ⟨hl,hu,h⟩ := (mem_primesInQuadInterval (Nat.cast_nonneg X)).mp hp
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu,h⟩
  have near {p q : ℕ} (h : (p,q) ∈ E) : p ∈ S ∧ q ∈ S ∧ p ≤ 2*q ∧ q ≤ 2*p := by
    rcases mem_union.mp h with h | h
    · obtain ⟨hp,hq⟩ := mem_product.mp h
      obtain ⟨hp,hpu⟩ := mem_filter.mp hp
      obtain ⟨hq,hqu⟩ := mem_filter.mp hq
      have hpl := (primeBounds hp).1
      have hql := (primeBounds hq).1
      exact ⟨hp,hq,by omega,by omega⟩
    · obtain ⟨hp,hq⟩ := mem_product.mp h
      obtain ⟨hp,hpl⟩ := mem_filter.mp hp
      obtain ⟨hq,hql⟩ := mem_filter.mp hq
      have hpu := (primeBounds hp).2.1
      have hqu := (primeBounds hq).2.1
      exact ⟨hp,hq,by omega,by omega⟩
  have hcost : (E.card : ℝ) ≤ ∑ Y ∈ T, reflectedSum Y primeIndicator primeIndicator := by
    apply count_ordered_central_pairs
    rintro ⟨p,q⟩ he
    obtain ⟨hp,hq,hpq,hqp⟩ := near he
    obtain ⟨hpl,hpu,hp⟩ := primeBounds hp
    obtain ⟨hql,hqu,hq⟩ := primeBounds hq
    have hsum : Even (p+q) :=
      (hp.odd_of_ne_two (by omega)).add_odd (hq.odd_of_ne_two (by omega))
    have hc : p ∈ central (p+q) := by simp only [central, mem_filter, mem_range]; omega
    exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hsum⟩,hc,hp,hq⟩
  have disj : Disjoint (A ×ˢ A) (B ×ˢ B) := by
    apply disjoint_left.mpr
    exact fun _ ha hb => (mem_filter.mp (mem_product.mp hb).1).2 ((mem_filter.mp (mem_product.mp ha).1).2)
  have hE : (E.card : ℝ) = (A.card : ℝ)^2 + (B.card : ℝ)^2 := by
    exact_mod_cast (by simp [E, card_union_of_disjoint disj, card_product, pow_two] :
      E.card = A.card^2+B.card^2)
  have hS : (A.card : ℝ) + (B.card : ℝ) = S.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) (· ≤ 2*X))
  have hsquares : (S.card : ℝ)^2 ≤ 2*E.card := by
    rw [← hS, hE]
    nlinarith only [sq_nonneg ((A.card : ℝ)-(B.card : ℝ))]
  have hprimes : (X : ℝ) ≤ (S.card : ℝ)*Real.log X := (div_le_iff₀ hL).mp
    (hinterval X ((Nat.le_ceil L₀).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hX))))
  calc
    (X : ℝ)^2 ≤ ((S.card : ℝ)*Real.log X)^2 := pow_le_pow_left₀ (by positivity) hprimes 2
    _ = (S.card : ℝ)^2*(Real.log X)^2 := mul_pow ..
    _ ≤ (2*(E.card : ℝ))*(Real.log X)^2 := mul_le_mul_of_nonneg_right hsquares (sq_nonneg _)
    _ = (E.card : ℝ)*(2*(Real.log X)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost (by positivity)

/-- A convenient weaker normalization of the same central prime-pair mean. -/
theorem central_prime_pair_mean :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      (X : ℝ)^2 ≤ (∑ Y ∈ (Ioc X (8*X)).filter Even, reflectedSum Y primeIndicator primeIndicator) *
        (4*(Real.log X)^2) := by
  obtain ⟨T,hT⟩ := central_prime_pair_mean_two
  exact ⟨T, fun X hX => by linarith only [hT X hX, sq_nonneg (X : ℝ)]⟩

end GoldbachBridge.RoughReflection
