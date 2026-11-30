import Mathlib

-- child 1 zh: 对任意正预算 ε，存在固定正指数宽度 θ，使中央区间中最小素因子超过 n 的 1/2−θ 次幂且互补数为素数的半素数，最终至多占终筛体积的 ε。
-- child 1 en: For each positive budget choose a fixed positive exponent width so that the central semiprimes with least factor above n to one half minus that width and with prime complement eventually cost at most that fraction of terminal volume.
-- child 2 zh: 在立方根上界之外、平方根以下任意固定幂次距离的因子范围内控制同一混合表示计数，误差余量与指数宽度无关，并保留原近对角费用。
-- child 2 en: Bound mixed representations with least factor above the cube-root cutoff but a fixed power below the square root. Keep the same positive margin and near-diagonal charge across fixed exponent widths.

theorem Conjectures.Cuts.Cut95a80d5b534a827991d809ac
  (hEdge : let I := fun n : ℕ => Finset.Icc ((n+2)/3) (2*n/3)
    let V := fun n : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n *
      ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬p ∣ n, (1-2/(p:ℝ))
    ∀ ε : ℝ, 0<ε → ∃ θ : ℝ, 0<θ ∧ θ≤1/6 ∧ ∃ T : ℕ, ∀ n ≥ T, Even n →
      (((I n).filter (fun u => u.minFac.Prime ∧ (u/u.minFac).Prime ∧
        (n-u).Prime ∧ (n:ℝ)^(1/2-θ:ℝ) < (u.minFac:ℝ))).card:ℝ) ≤ ε*V n)
  (hCore : let I := fun n : ℕ => Finset.Icc ((n+2)/3) (2*n/3)
    let V := fun n : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n *
      ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬p ∣ n, (1-2/(p:ℝ))
    let Z := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    ∃ η δ : ℝ, 0<η ∧ 0<δ ∧ δ≤1 ∧ ∀ θ : ℝ, 0<θ → θ≤1/6 → ∃ T : ℕ,
      ∀ n ≥ T, 12≤n → Even n →
      (((I n).filter (fun u => Z n < u.minFac ∧ u.minFac.Prime ∧ (u/u.minFac).Prime ∧
        (n-u).Prime ∧ (u.minFac:ℝ) ≤ (n:ℝ)^(1/2-θ:ℝ))).card:ℝ) +
        128*δ*(n:ℝ)/(Real.log (n:ℝ))^2 ≤ (16/25-η:ℝ)*V n) : (
have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℝ := fun (x2 : ℕ) => (↑(x1 x2).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x3 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x3 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x3 : ℝ)); have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊; ∃ (x4 : ℕ), (2 : ℕ) ≤ x4 ∧ ∃ (x5 : ℝ) (x6 : ℝ), (0 : ℝ) < x5 ∧ (0 : ℝ) < x6 ∧ x6 ≤ (1 : ℝ) ∧ ∃ (x7 : ℕ), ∀ x8 ≥ x7, (12 : ℕ) ≤ x8 → Even x8 → (↑{x12 ∈ x1 x8 | x3 x8 < x12.minFac ∧ Nat.Prime x12.minFac ∧ Nat.Prime (x12 / x12.minFac) ∧ Nat.Prime (x8 - x12) ∧ x4 * x12.minFac < x12 / x12.minFac}.card : ℝ) + (128 : ℝ) * x6 * (↑x8 : ℝ) / Real.log (↑x8 : ℝ) ^ (2 : ℕ) ≤ ((16 / 25 : ℝ) - x5) * x2 x8
) := by
  classical
  intro I V Z
  obtain ⟨η,δ,hη,hδ,hd,hC⟩ := hCore
  obtain ⟨θ,hθ,hθ6,T,hT⟩ := hEdge (η/2) (by positivity)
  obtain ⟨M,hM⟩ := hC θ hθ hθ6
  refine ⟨2,by decide,η/2,δ,by positivity,hδ,hd,max T M,?_⟩
  intro n hn h12 he
  let F := (I n).filter (fun u => Z n < u.minFac ∧ u.minFac.Prime ∧ (u/u.minFac).Prime ∧
    (n-u).Prime ∧ 2*u.minFac < u/u.minFac)
  let A := (I n).filter (fun u => Z n < u.minFac ∧ u.minFac.Prime ∧ (u/u.minFac).Prime ∧
    (n-u).Prime ∧ (u.minFac:ℝ) ≤ (n:ℝ)^(1/2-θ:ℝ))
  let B := (I n).filter (fun u => u.minFac.Prime ∧ (u/u.minFac).Prime ∧
    (n-u).Prime ∧ (n:ℝ)^(1/2-θ:ℝ) < (u.minFac:ℝ))
  have sub : F ⊆ A ∪ B := by
    intro u hu
    obtain ⟨hi,hz,hp,hq,hm,_⟩ := Finset.mem_filter.mp hu
    by_cases h : (u.minFac:ℝ) ≤ (n:ℝ)^(1/2-θ:ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hz,hp,hq,hm,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hp,hq,hm,lt_of_not_ge h⟩)
  have hf : (F.card:ℝ) ≤ (A.card:ℝ) + B.card := by
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  have ha : (A.card:ℝ) + 128*δ*n/(Real.log (n:ℝ))^2 ≤ (16/25-η:ℝ)*V n :=
    hM n (by omega) h12 he
  have hb : (B.card:ℝ) ≤ (η/2)*V n := hT n (by omega) he
  change (F.card:ℝ) + _ ≤ (16/25-η/2:ℝ)*V n
  linarith only [hf,ha,hb]
