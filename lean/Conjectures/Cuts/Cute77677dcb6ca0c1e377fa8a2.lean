import Mathlib

open Finset

-- child 1 zh: 原点短窗的载体下界：计入素数或半素数补数，以及三个素因子都至少为 N 的 73/800 次幂的补数。
-- child 1 en: Lower bound in origin windows for prime or semiprime complements together with triples whose factors are all at least N to the power 73/800.
-- child 2 zh: 对某个固定倍数带宽，去掉含五次粗糙近因子对的三因子补数后，其余三因子补数至多占载体的一个固定小于一的比例。
-- child 2 en: For some fixed dyadic band, triples outside the fifth-rough close-pair set occupy at most a fixed fraction strictly below one of the carrier.
-- child 3 zh: 对每个固定倍数带宽，五次粗糙近因子对的计数对所有原点短窗一致地小于主项尺度的任意给定正比例。
-- child 3 en: For each fixed dyadic band, the fifth-rough close-pair count is uniformly smaller than any prescribed positive fraction of the main-term scale in origin windows.
theorem Conjectures.Cuts.Cute77677dcb6ca0c1e377fa8a2
    (mass : ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → Even N → H ≤ N → (N:ℝ)^(817/1000:ℝ) ≤ H →
        let G := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ((N-p).Prime ∨ ((N-p).minFac.Prime ∧ ((N-p)/(N-p).minFac).Prime)))
        let T := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ∃ q ∈ Finset.range (N+1), ∃ r ∈ Finset.range (N+1), ∃ s ∈ Finset.range (N+1),
          q.Prime ∧ r.Prime ∧ s.Prime ∧ N-p=q*r*s ∧
          N^73 ≤ q^800 ∧ N^73 ≤ r^800 ∧ N^73 ≤ s^800)
        let D : ℝ := ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t:ℝ)-1)/((t:ℝ)-2)
        a*D*H ≤ ((G ∪ T).card:ℝ)*(Real.log N)^2)
    (remainder : ∃ d : ℝ, 0 < d ∧ ∃ j N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → Even N → H ≤ N → (N:ℝ)^(817/1000:ℝ) ≤ H →
        let G := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ((N-p).Prime ∨ ((N-p).minFac.Prime ∧ ((N-p)/(N-p).minFac).Prime)))
        let T := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ∃ q ∈ Finset.range (N+1), ∃ r ∈ Finset.range (N+1), ∃ s ∈ Finset.range (N+1),
          q.Prime ∧ r.Prime ∧ s.Prime ∧ N-p=q*r*s ∧
          N^73 ≤ q^800 ∧ N^73 ≤ r^800 ∧ N^73 ≤ s^800)
        let M := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ∃ q ∈ Finset.range (N+1), ∃ r ∈ Finset.range (N+1), ∃ s ∈ Finset.range (N+1),
          q.Prime ∧ r.Prime ∧ s.Prime ∧ q < r ∧ r ≤ 2^j*q ∧
          N-p=q*r*s ∧ N<q^5 ∧ N<s^5)
        (((T \ M).card:ℝ) + d*((G ∪ T).card:ℝ)) ≤ ((G ∪ T).card:ℝ))
    (closePairs : ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → Even N → H ≤ N → (N:ℝ)^(817/1000:ℝ) ≤ H →
        let M := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ∃ q ∈ Finset.range (N+1), ∃ r ∈ Finset.range (N+1), ∃ s ∈ Finset.range (N+1),
          q.Prime ∧ r.Prime ∧ s.Prime ∧ q < r ∧ r ≤ 2^j*q ∧
          N-p=q*r*s ∧ N<q^5 ∧ N<s^5)
        let D : ℝ := ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t:ℝ)-1)/((t:ℝ)-2)
        (M.card:ℝ)*(Real.log N)^2 ≤ ε*D*H) :
    (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   x5 = (0 : ℕ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (Nat.Prime (x4 - x13) ∨ Nat.Prime (x4 - x13).minFac ∧ Nat.Prime ((x4 - x13) / (x4 - x13).minFac))};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ)) := by
  classical
  intro C₀
  obtain ⟨a, ha, n₁, hmass⟩ := mass
  obtain ⟨d, hd, j, n₂, hrem⟩ := remainder
  obtain ⟨n₃, hnear⟩ := closePairs (d*a/2) (by positivity) j
  let Z := max 1 C₀
  have hZ : 0 < Z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(d*a/2)/Z, by positivity, max 2 (max n₁ (max n₂ n₃)), ?_⟩
  intro N A H hmin he _ hAH hlen hA
  subst A
  simp only [zero_add] at hAH
  let G := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ((N-p).Prime ∨ ((N-p).minFac.Prime ∧ ((N-p)/(N-p).minFac).Prime)))
  let T := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ∃ q ∈ Finset.range (N+1), ∃ r ∈ Finset.range (N+1), ∃ s ∈ Finset.range (N+1),
          q.Prime ∧ r.Prime ∧ s.Prime ∧ N-p=q*r*s ∧
          N^73 ≤ q^800 ∧ N^73 ≤ r^800 ∧ N^73 ≤ s^800)
  let M := (Finset.Icc 0 (0+H)).filter (fun p => p.Prime ∧ ∃ q ∈ Finset.range (N+1), ∃ r ∈ Finset.range (N+1), ∃ s ∈ Finset.range (N+1),
          q.Prime ∧ r.Prime ∧ s.Prime ∧ q < r ∧ r ≤ 2^j*q ∧
          N-p=q*r*s ∧ N<q^5 ∧ N<s^5)
  let D : ℝ := ∏ t ∈ N.primeFactors.filter (fun t => 2 < t), ((t:ℝ)-1)/((t:ℝ)-2)
  let L := Real.log (N:ℝ)
  have h₁ : a*D*H ≤ ((G ∪ T).card:ℝ)*L^2 := hmass N H (by omega) he hAH hlen
  have h₂ : ((T \ M).card:ℝ) + d*((G ∪ T).card:ℝ) ≤ ((G ∪ T).card:ℝ) :=
    hrem N H (by omega) he hAH hlen
  have h₃ : (M.card:ℝ)*L^2 ≤ (d*a/2)*D*H := hnear N H (by omega) he hAH hlen
  have hcover : T ⊆ (T \ M) ∪ M := by
    intro p hp
    by_cases hm : p ∈ M
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hm⟩)
  have hcard : ((G ∪ T).card:ℝ) ≤ (G.card:ℝ) + ((T \ M).card:ℝ) + (M.card:ℝ) := by
    have hT := (card_le_card hcover).trans (card_union_le _ _)
    exact_mod_cast (show (G ∪ T).card ≤ G.card + (T \ M).card + M.card by
      have hGT := card_union_le G T
      omega)
  have hs : d*((G ∪ T).card:ℝ) ≤ (G.card:ℝ)+(M.card:ℝ) := by linarith only [h₂,hcard]
  have hgood : (d*a/2)*D*H ≤ (G.card:ℝ)*L^2 := by
    have hlow := mul_le_mul_of_nonneg_left h₁ hd.le
    have hupp := mul_le_mul_of_nonneg_right hs (sq_nonneg L)
    linarith only [hlow,hupp,h₃]
  have hD : 0 ≤ D := by
    apply prod_nonneg
    intro p hp
    have h2 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have hc : (d*a/2)/Z*C₀ ≤ d*a/2 := by
    calc
      _ ≤ (d*a/2)/Z*Z := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = _ := div_mul_cancel₀ _ hZ.ne'
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  change (d*a/2)/Z*C₀*D*H/L^2 ≤ (G.card:ℝ)
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hD) (Nat.cast_nonneg H)).trans hgood
