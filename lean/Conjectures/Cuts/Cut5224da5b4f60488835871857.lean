import Mathlib

-- child 1 zh: 对任意固定因子比上限 K，互补数也是素数的中央半素数计数相对于终筛体积趋零，统一覆盖所有充分大的偶数。
-- child 1 en: For every fixed factor ratio cap, central semiprimes with prime complement contribute a vanishing fraction of the terminal sieve volume uniformly along even targets.
-- child 2 zh: 对某个固定 K 至少为二，控制因子比超过 K 的粗糙半素数与素数表示，在保留原近对角费用后给终筛预算留下固定正比例余量。
-- child 2 en: For one fixed cap of at least two, bound the rough semiprime and prime representations with larger factor ratio and leave a positive fraction of terminal volume after the original near-diagonal charge.

theorem Conjectures.Cuts.Cut5224da5b4f60488835871857
  (hBalanced : let I := fun n : ℕ => Finset.Icc ((n+2)/3) (2*n/3)
    let V := fun n : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n *
      ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬p ∣ n, (1-2/(p:ℝ))
    ∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n ≥ T, Even n →
      (((I n).filter (fun u => u.minFac.Prime ∧ (u/u.minFac).Prime ∧
        (n-u).Prime ∧ u/u.minFac ≤ K*u.minFac)).card:ℝ) ≤ ε*V n)
  (hUnbalanced : let I := fun n : ℕ => Finset.Icc ((n+2)/3) (2*n/3)
    let V := fun n : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n *
      ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬p ∣ n, (1-2/(p:ℝ))
    let Z := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    ∃ K : ℕ, 2 ≤ K ∧ ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ δ ≤ 1 ∧ ∃ T : ℕ,
      ∀ n ≥ T, 12 ≤ n → Even n →
      (((I n).filter (fun u => Z n < u.minFac ∧ u.minFac.Prime ∧ (u/u.minFac).Prime ∧
        (n-u).Prime ∧ K*u.minFac < u/u.minFac)).card:ℝ) +
        128*δ*(n:ℝ)/(Real.log (n:ℝ))^2 ≤ (16/25-η:ℝ)*V n) : (
have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → ℝ := fun (x3 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x4 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x3.sqrt) with ¬x4 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x4 : ℝ)); ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ x4 ≤ (1 : ℝ) ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (12 : ℕ) ≤ x6 → Even x6 → (↑{x10 ∈ x1 x6 | x2 x6 < x10.minFac ∧ Nat.Prime x10.minFac ∧ Nat.Prime (x10 / x10.minFac) ∧ Nat.Prime (x6 - x10) ∧ ((1 : ℝ) + x4) * (↑x10.minFac : ℝ) < (↑(x10 / x10.minFac) : ℝ)}.card : ℝ) + (128 : ℝ) * x4 * (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ) ≤ (16 / 25 : ℝ) * x3 x6
) := by
  classical
  intro I Z V
  obtain ⟨K,hK,η,δ,hη,hδ,hδ1,T,hT⟩ := hUnbalanced
  obtain ⟨M,hM⟩ := hBalanced K hK η hη
  refine ⟨δ,hδ,hδ1,max M T,?_⟩
  intro n hn h12 he
  let B := (I n).filter (fun u => u.minFac.Prime ∧ (u/u.minFac).Prime ∧
    (n-u).Prime ∧ u/u.minFac ≤ K*u.minFac)
  let U := (I n).filter (fun u => Z n < u.minFac ∧ u.minFac.Prime ∧ (u/u.minFac).Prime ∧
    (n-u).Prime ∧ K*u.minFac < u/u.minFac)
  let F := (I n).filter (fun u => Z n < u.minFac ∧ u.minFac.Prime ∧ (u/u.minFac).Prime ∧
    (n-u).Prime ∧ (1+δ)*(u.minFac:ℝ) < ((u/u.minFac:ℕ):ℝ))
  have cov : F ⊆ B ∪ U := by
    intro u hu
    obtain ⟨hi,hz,hr,hs,hq,_⟩ := Finset.mem_filter.mp hu
    by_cases h : u/u.minFac ≤ K*u.minFac
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hr,hs,hq,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hz,hr,hs,hq,lt_of_not_ge h⟩)
  have cf : (F.card:ℝ) ≤ (B.card:ℝ) + U.card := by
    exact_mod_cast (Finset.card_le_card cov).trans (Finset.card_union_le B U)
  have cb : (B.card:ℝ) ≤ η*V n := hM n (by omega) he
  have cu : (U.card:ℝ) + 128*δ*n/(Real.log (n:ℝ))^2 ≤ (16/25-η:ℝ)*V n :=
    hT n (by omega) h12 he
  change (F.card:ℝ) + _ ≤ _
  linarith only [cf,cb,cu]
