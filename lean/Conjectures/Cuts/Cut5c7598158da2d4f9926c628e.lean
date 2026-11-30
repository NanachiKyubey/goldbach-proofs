import Mathlib

open Finset

-- child 1 zh: 普通对数素数权的二元卷积在相同归一化下满足几乎处处的奇异级数渐近式。
-- child 1 en: Establish the ordinary log-prime binary asymptotic with the same normalized exceptional count.
-- child 2 zh: 单侧使用补偿权减普通权所得的差，另一侧使用普通权，控制卷积的相对误差例外集。
-- child 2 en: Control the normalized exceptional count for the convolution of one compensated error with the ordinary prime weight.
-- child 3 zh: 对两个独立指数，控制两侧补偿权各自减去普通权后所得交叉卷积的相对误差例外集。
-- child 3 en: Control the normalized exceptional count for the convolution of the two compensated errors at independent exponents.

theorem Conjectures.Cuts.Cut5c7598158da2d4f9926c628e
    (hBase :
      let w : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
      let s : ℕ → ℝ := fun n =>
        let c : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1
        2 * c * ∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∀ E ⊆ Icc 4 X, (∀ n ∈ E, Even n ∧ ε * s n * (n : ℝ) <
          |(∑ p ∈ range (n + 1), w p * w (n - p)) - s n * (n : ℝ)|) →
        (E.card : ℝ) ≤ ε * (X : ℝ))
    (hOne :
      let w : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
      let sparse : ℝ → ℕ → ℝ := fun g =>
        Set.indicator {p : ℕ | Nat.Prime p ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p}
          (fun p => (p : ℝ) ^ (1 - g) * Real.log (p : ℝ) / g)
      let d := fun (g : ℝ) (p : ℕ) => sparse g p - w p
      let s : ℕ → ℝ := fun n =>
        let c : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1
        2 * c * ∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
      ∀ g : ℝ, 9 / 10 ≤ g → g ≤ 1 →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
          ∀ E ⊆ Icc 4 X, (∀ n ∈ E, Even n ∧ ε * s n * (n : ℝ) <
            |∑ p ∈ range (n + 1), d g p * w (n - p)|) →
          (E.card : ℝ) ≤ ε * (X : ℝ))
    (hCross :
      let w : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
      let sparse : ℝ → ℕ → ℝ := fun g =>
        Set.indicator {p : ℕ | Nat.Prime p ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p}
          (fun p => (p : ℝ) ^ (1 - g) * Real.log (p : ℝ) / g)
      let d := fun (g : ℝ) (p : ℕ) => sparse g p - w p
      let s : ℕ → ℝ := fun n =>
        let c : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1
        2 * c * ∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
      ∀ u v : ℝ, 9 / 10 ≤ u → u ≤ 1 → 9 / 10 ≤ v → v ≤ 1 →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
          ∀ E ⊆ Icc 4 X, (∀ n ∈ E, Even n ∧ ε * s n * (n : ℝ) <
            |∑ p ∈ range (n + 1), d u p * d v (n - p)|) →
          (E.card : ℝ) ≤ ε * (X : ℝ)) :
    (let ps := fun (g : ℝ) (p : ℕ) => ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊=p; let c₀ : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1-1/((l : ℝ)-1)^2 else 1; let sing := fun n : ℕ => 2*c₀*∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2); ∀ u v : ℝ, 9/10 ≤ u → u ≤ 1 → 9/10 ≤ v → v ≤ 1 → let w := fun (g : ℝ) (p : ℕ) => @ite ℝ (Nat.Prime p ∧ ps g p) (Classical.propDecidable _) ((p : ℝ)^(1-g)*Real.log (p : ℝ)/g) 0; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let bad := fun n : ℕ => Even n ∧ ε*sing n*(n : ℝ) < |(∑ p ∈ Finset.range (n+1), w u p*w v (n-p))-sing n*(n : ℝ)|; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ ε*(X : ℝ)) := by
  let w : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
  let sparse : ℝ → ℕ → ℝ := fun g =>
    Set.indicator {p : ℕ | Nat.Prime p ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p}
      (fun p => (p : ℝ) ^ (1 - g) * Real.log (p : ℝ) / g)
  let d := fun (g : ℝ) (p : ℕ) => sparse g p - w p
  let s : ℕ → ℝ := fun n =>
    let c : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1
    2 * c * ∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
  let conv := fun (f g : ℕ → ℝ) (n : ℕ) => ∑ p ∈ range (n + 1), f p * g (n - p)
  let exceptions := fun (f : ℕ → ℝ) (ε : ℝ) (X : ℕ) =>
    @Finset.filter ℕ (fun n => Even n ∧ ε * s n * (n : ℝ) < |f n|)
      (Classical.decPred _) (Icc 4 X)
  let fits := fun (f : ℕ → ℝ) => ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ((exceptions f ε X).card : ℝ) ≤ ε * (X : ℝ)
  have fromSubsets {f : ℕ → ℝ}
      (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∀ E ⊆ Icc 4 X, (∀ n ∈ E, Even n ∧ ε * s n * (n : ℝ) < |f n|) →
          (E.card : ℝ) ≤ ε * (X : ℝ)) : fits f := by
    intro ε hε
    obtain ⟨N, h⟩ := hf ε hε
    refine ⟨N, fun X hX => h X hX (exceptions f ε X) ?_ ?_⟩
    · intro n hn
      exact ((@mem_filter ℕ _ (Classical.decPred _) _ _).mp hn).1
    · intro n hn
      exact ((@mem_filter ℕ _ (Classical.decPred _) _ _).mp hn).2
  have addFits {f g : ℕ → ℝ} (hf : fits f) (hg : fits g) :
      fits (fun n => f n + g n) := by
    classical
    intro ε hε
    let η : ℝ := ε / 2
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨Nf, hf⟩ := hf η hη
    obtain ⟨Ng, hg⟩ := hg η hη
    refine ⟨max Nf Ng, ?_⟩
    intro X hX
    let A := exceptions f η X
    let B := exceptions g η X
    let E := exceptions (fun n => f n + g n) ε X
    have hsub : E ⊆ A ∪ B := by
      intro n hn
      obtain ⟨hnX, hnEven, hnBad⟩ := (@mem_filter ℕ _ (Classical.decPred _) _ _).mp hn
      by_contra hnot
      simp only [mem_union, not_or] at hnot
      have h₁ : |f n| ≤ η * s n * (n : ℝ) :=
        le_of_not_gt fun h => hnot.1 ((@mem_filter ℕ _ (Classical.decPred _) _ _).mpr ⟨hnX, hnEven, h⟩)
      have h₂ : |g n| ≤ η * s n * (n : ℝ) :=
        le_of_not_gt fun h => hnot.2 ((@mem_filter ℕ _ (Classical.decPred _) _ _).mpr ⟨hnX, hnEven, h⟩)
      have hgood : |f n + g n| ≤ ε * s n * (n : ℝ) := calc
        _ ≤ |f n| + |g n| := abs_add_le _ _
        _ ≤ η * s n * (n : ℝ) + η * s n * (n : ℝ) := add_le_add h₁ h₂
        _ = _ := by dsimp [η]; ring
      exact (not_lt_of_ge hgood) hnBad
    have hc : E.card ≤ A.card + B.card :=
      (card_le_card hsub).trans (card_union_le A B)
    change (E.card : ℝ) ≤ ε * (X : ℝ)
    calc
      _ ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hc
      _ ≤ η * (X : ℝ) + η * (X : ℝ) :=
        (add_le_add (hf X ((le_max_left _ _).trans hX)) (hg X ((le_max_right _ _).trans hX)))
      _ = _ := by dsimp [η]; ring

  have convolution_comm (f g : ℕ → ℝ) (n : ℕ) :
      conv f g n = conv g f n := by
    change (∑ p ∈ range (n + 1), f p * g (n - p)) =
      ∑ p ∈ range (n + 1), g p * f (n - p)
    refine sum_nbij' (fun p => n - p) (fun p => n - p) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      exact mem_range.mpr (by omega)
    · intro p hp
      exact mem_range.mpr (by omega)
    · intro p hp
      have hp' := mem_range.mp hp
      omega
    · intro p hp
      have hp' := mem_range.mp hp
      omega
    · intro p hp
      have hp' := mem_range.mp hp
      rw [show n - (n - p) = p by omega, mul_comm]

  have expandErrors (u v : ℝ) (n : ℕ) :
      ((conv w w n - s n * (n : ℝ)) +
        conv (d u) w n) +
      (conv (d v) w n +
        conv (d u) (d v) n) =
      conv (sparse u) (sparse v) n - s n * (n : ℝ) := by
    rw [convolution_comm (d v) w n]
    have hconv : conv (sparse u) (sparse v) n =
        conv w w n +
          conv (d u) w n +
          conv w (d v) n +
          conv (d u) (d v) n := by
      dsimp [conv, d]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [hconv]
    ring
  change ∀ u v : ℝ, 9 / 10 ≤ u → u ≤ 1 → 9 / 10 ≤ v → v ≤ 1 →
    fits (fun n =>
      conv (sparse u) (sparse v) n - s n * (n : ℝ))
  intro u v hu₁ hu₂ hv₁ hv₂
  let f := fun n => conv w w n - s n * (n : ℝ)
  let g := conv (d u) w
  let h := conv (d v) w
  let k := conv (d u) (d v)
  have hfits : fits (fun n => (f n + g n) + (h n + k n)) :=
    addFits (addFits (fromSubsets hBase) (fromSubsets (hOne u hu₁ hu₂)))
      (addFits (fromSubsets (hOne v hv₁ hv₂)) (fromSubsets (hCross u v hu₁ hu₂ hv₁ hv₂)))
  have heq : (fun n => (f n + g n) + (h n + k n)) =
      (fun n => conv (sparse u) (sparse v) n - s n * (n : ℝ)) :=
    funext (expandErrors u v)
  rwa [← heq]
