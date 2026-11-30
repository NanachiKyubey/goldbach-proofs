import Mathlib

open Finset

-- child 1 zh: 普通对数素数权的二元卷积满足几乎处处的奇异级数渐近式，例外集按 εX 计数。
-- child 1 en: The ordinary log-prime binary convolution satisfies the singular-series asymptotic with an exceptional count bounded by epsilon times X.
-- child 2 zh: 两个独立 Piatetski-Shapiro 指数下，两侧补偿权相对普通权的全部修正项（含单侧与交叉卷积）的例外集按 εX 计数。
-- child 2 en: At two independent Piatetski-Shapiro exponents, the full correction of the compensated weights against the ordinary weight, including both one-sided and the mixed convolution, has an exceptional count bounded by epsilon times X.

theorem Conjectures.Cuts.Cut218d855612afdaffe0ceaada
    (hMain :
      let W : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
      let sing : ℕ → ℝ := fun n =>
        2 * (∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1)
          * ∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∀ E ⊆ Icc 4 X, (∀ n ∈ E, Even n ∧
          ε * sing n * (n : ℝ) <
            |(∑ p ∈ range (n + 1), W p * W (n - p)) - sing n * (n : ℝ)|) →
          (E.card : ℝ) ≤ ε * (X : ℝ))
    (hCorr :
      let W : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
      let sparse : ℝ → ℕ → ℝ := fun g =>
        Set.indicator {p : ℕ | Nat.Prime p ∧ ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ) ^ (1 / g)⌋₊ = p}
          (fun p => (p : ℝ) ^ (1 - g) * Real.log (p : ℝ) / g)
      let D : ℝ → ℕ → ℝ := fun g p => sparse g p - W p
      let sing : ℕ → ℝ := fun n =>
        2 * (∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1)
          * ∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
      ∀ u v : ℝ, 9 / 10 ≤ u → u ≤ 1 → 9 / 10 ≤ v → v ≤ 1 →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
          ∀ E ⊆ Icc 4 X, (∀ n ∈ E, Even n ∧
            ε * sing n * (n : ℝ) <
              |((∑ p ∈ range (n + 1), D u p * W (n - p)) +
                (∑ p ∈ range (n + 1), W p * D v (n - p))) +
                (∑ p ∈ range (n + 1), D u p * D v (n - p))|) →
            (E.card : ℝ) ≤ ε * (X : ℝ)) :
    (let ps := fun (g : ℝ) (p : ℕ) => ∃ j : ℕ, 0 < j ∧ ⌊(j : ℝ)^(1/g)⌋₊=p; let c₀ : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1-1/((l : ℝ)-1)^2 else 1; let sing := fun n : ℕ => 2*c₀*∏ l ∈ n.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2); ∀ u v : ℝ, 9/10 ≤ u → u ≤ 1 → 9/10 ≤ v → v ≤ 1 → let w := fun (g : ℝ) (p : ℕ) => @ite ℝ (Nat.Prime p ∧ ps g p) (Classical.propDecidable _) ((p : ℝ)^(1-g)*Real.log (p : ℝ)/g) 0; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let bad := fun n : ℕ => Even n ∧ ε*sing n*(n : ℝ) < |(∑ p ∈ Finset.range (n+1), w u p*w v (n-p))-sing n*(n : ℝ)|; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ ε*(X : ℝ)) := by
  classical
  intro ps c₀ sing u v hu1 hu2 hv1 hv2
  let W : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
  let w : ℝ → ℕ → ℝ := fun g =>
    Set.indicator {p : ℕ | Nat.Prime p ∧ ps g p}
      (fun p => (p : ℝ) ^ (1 - g) * Real.log (p : ℝ) / g)
  let D : ℝ → ℕ → ℝ := fun g p => w g p - W p
  let conv : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ :=
    fun f g n => ∑ p ∈ range (n + 1), f p * g (n - p)
  let badSet : (ℕ → ℝ) → ℝ → ℕ → Finset ℕ := fun f ε X =>
    @Finset.filter ℕ (fun n => Even n ∧ ε * sing n * (n : ℝ) < |f n|)
      (Classical.decPred _) (Icc 4 X)
  have toSubsets {f : ℕ → ℝ}
      (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∀ E ⊆ Icc 4 X, (∀ n ∈ E, Even n ∧ ε * sing n * (n : ℝ) < |f n|) →
          (E.card : ℝ) ≤ ε * (X : ℝ)) :
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ((badSet f ε X).card : ℝ) ≤ ε * (X : ℝ) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun X hX => hN X hX (badSet f ε X) ?_ ?_⟩
    · intro n hn
      exact ((@mem_filter ℕ _ (Classical.decPred _) _ _).mp hn).1
    · intro n hn
      exact ((@mem_filter ℕ _ (Classical.decPred _) _ _).mp hn).2
  have unionBudget {f g : ℕ → ℝ}
      (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ((badSet f ε X).card : ℝ) ≤ ε * (X : ℝ))
      (hg : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ((badSet g ε X).card : ℝ) ≤ ε * (X : ℝ)) :
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ((badSet (fun n => f n + g n) ε X).card : ℝ) ≤ ε * (X : ℝ) := by
    intro ε hε
    let η : ℝ := ε / 2
    have hηpos : 0 < η := by dsimp [η]; positivity
    obtain ⟨Nf, hfN⟩ := hf η hηpos
    obtain ⟨Ng, hgN⟩ := hg η hηpos
    refine ⟨max Nf Ng, fun X hX => ?_⟩
    let A : Finset ℕ := badSet f η X
    let B : Finset ℕ := badSet g η X
    let E : Finset ℕ := badSet (fun n => f n + g n) ε X
    have hsub : E ⊆ A ∪ B := by
      intro n hn
      obtain ⟨hnX, hnEven, hnBad⟩ := (@mem_filter ℕ _ (Classical.decPred _) _ _).mp hn
      by_contra hnot
      simp only [mem_union, not_or] at hnot
      have h1 : |f n| ≤ η * sing n * (n : ℝ) :=
        le_of_not_gt fun hbad =>
          hnot.1 ((@mem_filter ℕ _ (Classical.decPred _) _ _).mpr ⟨hnX, hnEven, hbad⟩)
      have h2 : |g n| ≤ η * sing n * (n : ℝ) :=
        le_of_not_gt fun hbad =>
          hnot.2 ((@mem_filter ℕ _ (Classical.decPred _) _ _).mpr ⟨hnX, hnEven, hbad⟩)
      have hgood : |f n + g n| ≤ ε * sing n * (n : ℝ) := by
        calc |f n + g n| ≤ |f n| + |g n| := abs_add_le _ _
          _ ≤ η * sing n * (n : ℝ) + η * sing n * (n : ℝ) := add_le_add h1 h2
          _ = ε * sing n * (n : ℝ) := by dsimp [η]; ring
      exact absurd hgood (not_le_of_gt hnBad)
    have hc : E.card ≤ A.card + B.card :=
      (card_le_card hsub).trans (card_union_le A B)
    have hA : (A.card : ℝ) ≤ η * (X : ℝ) := hfN X ((le_max_left _ _).trans hX)
    have hB : (B.card : ℝ) ≤ η * (X : ℝ) := hgN X ((le_max_right _ _).trans hX)
    calc ((E.card : ℝ)) ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hc
      _ ≤ η * (X : ℝ) + η * (X : ℝ) := add_le_add hA hB
      _ = ε * (X : ℝ) := by dsimp [η]; ring
  intro w
  have hmain := toSubsets (f := fun n => conv W W n - sing n * (n : ℝ)) hMain
  have hcorr := toSubsets
    (f := fun n => (conv (D u) W n + conv W (D v) n) + conv (D u) (D v) n)
    (hCorr u v hu1 hu2 hv1 hv2)
  have hsum := unionBudget hmain hcorr
  have split (n : ℕ) :
      (∑ p ∈ range (n + 1), w u p * w v (n - p)) =
        conv W W n + ((conv (D u) W n + conv W (D v) n) + conv (D u) (D v) n) := by
    have key : ∀ p : ℕ, w u p * w v (n - p) =
        W p * W (n - p) + (D u p * W (n - p) + W p * D v (n - p)) + D u p * D v (n - p) := by
      intro p
      show w u p * w v (n - p) =
        W p * W (n - p) + ((w u p - W p) * W (n - p) + W p * (w v (n - p) - W (n - p)))
          + (w u p - W p) * (w v (n - p) - W (n - p))
      ring
    dsimp [conv]
    calc (∑ p ∈ range (n + 1), w u p * w v (n - p))
        = ∑ p ∈ range (n + 1),
            (W p * W (n - p) + (D u p * W (n - p) + W p * D v (n - p)) + D u p * D v (n - p)) := by
          exact sum_congr rfl fun p _ => key p
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]; ring
  intro ε hε
  obtain ⟨N, hN⟩ := hsum ε hε
  refine ⟨N, fun X hX => ?_⟩
  have heq : (fun n => (∑ p ∈ range (n + 1), w u p * w v (n - p)) - sing n * (n : ℝ)) =
      (fun n => (conv W W n - sing n * (n : ℝ)) +
        ((conv (D u) W n + conv W (D v) n) + conv (D u) (D v) n)) := by
    funext n
    rw [split n]
    ring
  show ((badSet (fun n => (∑ p ∈ range (n + 1), w u p * w v (n - p)) - sing n * (n : ℝ))
    ε X).card : ℝ) ≤ ε * (X : ℝ)
  rw [heq]
  exact hN X hX
