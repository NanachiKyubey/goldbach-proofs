import Mathlib

-- child 1 zh: 对每个正的相对宽度 δ 不超过 1，中央窗口内两个素因子之比不超过 1+δ 的半素数（含平方）最终至多为 128δn/log²n，无需限制互补数的素性。
-- child 1 en: For every fixed relative width δ between zero and one, bound central semiprimes with factor ratio at most one plus δ, including squares, by 128δn over log squared n without a complementary primality hypothesis.
-- child 2 zh: 选定一个正的相对宽度，只估计素因子相互分开的粗糙半素数与素数的表示，并从原 16/25 终筛预算中预留 128δn/log²n。
-- child 2 en: At one positive relative width bound the separated rough semiprime and prime representations, reserving the explicit near-diagonal allowance in the original terminal sieve budget.

theorem Conjectures.Cuts.Cutbb729298ec8dbcd201cdf752
  (hNear : let I := fun n : ℕ => Finset.Icc ((n+2)/3) (2*n/3)
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (((I n).filter (fun u => u.minFac.Prime ∧ (u/u.minFac).Prime ∧
        ((u/u.minFac : ℕ):ℝ) ≤ (1+δ)*(u.minFac:ℝ))).card:ℝ) ≤
          128*δ*(n:ℝ)/(Real.log (n:ℝ))^2)
  (hFar : let I := fun n : ℕ => Finset.Icc ((n+2)/3) (2*n/3)
    let Z := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let V := fun n : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n *
      ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬p ∣ n, (1-2/(p:ℝ))
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 12 ≤ n → Even n →
      (((I n).filter (fun u => Z n < u.minFac ∧ u.minFac.Prime ∧ (u/u.minFac).Prime ∧
        (n-u).Prime ∧ (1+δ)*(u.minFac:ℝ) < ((u/u.minFac : ℕ):ℝ))).card:ℝ) +
        128*δ*(n:ℝ)/(Real.log (n:ℝ))^2 ≤ (16/25:ℝ)*V n) : (
have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (12 : ℕ) ≤ x6 → Even x6 → (↑{x10 ∈ x3 x6 | Nat.Prime (x6 - x10)}.card : ℝ) ≤ (16 / 25 : ℝ) * x4 x6
) := by
  classical
  intro I Z A V
  obtain ⟨δ,hδ,hδ1,F,hF⟩ := hFar
  obtain ⟨T,hT⟩ := hNear δ hδ hδ1
  refine ⟨max F T,?_⟩
  intro n hn h12 he
  let short := (I n).filter (fun u => u.minFac.Prime ∧ (u/u.minFac).Prime ∧
    ((u/u.minFac:ℕ):ℝ) ≤ (1+δ)*(u.minFac:ℝ))
  let far := (I n).filter (fun u => Z n < u.minFac ∧ u.minFac.Prime ∧ (u/u.minFac).Prime ∧
    (n-u).Prime ∧ (1+δ)*(u.minFac:ℝ) < ((u/u.minFac:ℕ):ℝ))
  have hsub : (A n).filter (fun u => (n-u).Prime) ⊆ short ∪ far := by
    intro u hu
    obtain ⟨hA,hq⟩ := Finset.mem_filter.mp hu
    obtain ⟨hI,hZ,hr,hs⟩ := Finset.mem_filter.mp hA
    by_cases h : ((u/u.minFac:ℕ):ℝ) ≤ (1+δ)*(u.minFac:ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI,hr,hs,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI,hZ,hr,hs,hq,lt_of_not_ge h⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le short far)
  have hl : (short.card:ℝ) ≤ 128*δ*(n:ℝ)/(Real.log (n:ℝ))^2 := hT n (by omega)
  have hu : (far.card:ℝ) + 128*δ*(n:ℝ)/(Real.log (n:ℝ))^2 ≤ (16/25:ℝ)*V n :=
    hF n (by omega) h12 he
  calc
    _ ≤ (short.card:ℝ) + far.card := by exact_mod_cast hcard
    _ ≤ _ := by linarith
