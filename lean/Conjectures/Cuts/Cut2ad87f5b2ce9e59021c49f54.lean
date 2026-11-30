import Mathlib

-- child 1 en: Sharpen the lower sieve remainder at the early cutoff n to the power 1/U to one thirty-second of the terminal model, uniformly for sufficiently large U.
-- child 1 zh: 对充分大的 U，在早截断 n 的 1/U 次幂处把下界筛余项收紧至终端模型的三十二分之一。
-- child 2 en: At the first hit by a prime between the early and quarter-root cutoffs, bound the total loss by the model difference plus one thirty-second of the terminal model.
-- child 2 zh: 对最小素因子介于早截断和四次方根截断的候选，证明损失总数至多等于模型差加终端模型的三十二分之一。
theorem Conjectures.Cuts.Cut2ad87f5b2ce9e59021c49f54
    (early :
      have I : ℕ → Finset ℕ := fun (n : ℕ) => Finset.Icc ((n+2)/3) ((2*n)/3)
      have V : ℕ → ℕ → ℝ := fun (n z : ℕ) =>
        ((I n).card : ℝ) * n.totient / n *
          Finset.prod (((Finset.Icc 2 z).filter Nat.Prime).filter (fun (p : ℕ) => ¬p ∣ n))
            (fun (p : ℕ) => 1 - 2 / (p : ℝ))
      have Z : ℕ → ℕ → ℕ := fun (n U : ℕ) => ⌊(n : ℝ)^(1/(U : ℝ))⌋₊
      have F : ℕ → ℕ → Finset ℕ := fun (n z : ℕ) =>
        (I n).filter (fun (u : ℕ) => u.Coprime n ∧ z < (u*(n-u)).minFac)
      ∃ U₀ : ℕ, 8 ≤ U₀ ∧ ∀ U : ℕ, U₀ ≤ U → ∃ N : ℕ, 64 ≤ N ∧
        ∀ n : ℕ, N ≤ n → Even n → V n (Z n U) - V n n.sqrt / 32 ≤ (F n (Z n U)).card)
    (loss :
      have I : ℕ → Finset ℕ := fun (n : ℕ) => Finset.Icc ((n+2)/3) ((2*n)/3)
      have V : ℕ → ℕ → ℝ := fun (n z : ℕ) =>
        ((I n).card : ℝ) * n.totient / n *
          Finset.prod (((Finset.Icc 2 z).filter Nat.Prime).filter (fun (p : ℕ) => ¬p ∣ n))
            (fun (p : ℕ) => 1 - 2 / (p : ℝ))
      have Z : ℕ → ℕ → ℕ := fun (n U : ℕ) => ⌊(n : ℝ)^(1/(U : ℝ))⌋₊
      ∃ U₀ : ℕ, 8 ≤ U₀ ∧ ∀ U : ℕ, U₀ ≤ U → ∃ N : ℕ, 64 ≤ N ∧
        ∀ n : ℕ, N ≤ n → Even n →
          (((I n).filter (fun (u : ℕ) => u.Coprime n ∧
            Z n U < (u*(n-u)).minFac ∧ (u*(n-u)).minFac ≤ Z n 4)).card : ℝ)
            ≤ V n (Z n U) - V n (Z n 4) + V n n.sqrt / 32) :  (∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) < x2 → x1 ≤ x2 → Even x2 → (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ))) / (16 : ℝ) ≤ (↑{x6 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x6.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x6 * (x2 - x6)).minFac}.card : ℝ)) := by
  classical
  dsimp only at early loss
  obtain ⟨U₁, hU₁, h₁⟩ := early
  obtain ⟨U₂, hU₂, h₂⟩ := loss
  let U := max U₁ U₂
  obtain ⟨N₁, hN₁, h₁⟩ := h₁ U (le_max_left _ _)
  obtain ⟨N₂, hN₂, h₂⟩ := h₂ U (le_max_right _ _)
  refine ⟨max N₁ N₂, by omega, ?_⟩
  intro n hn hN he
  let I := Finset.Icc ((n+2)/3) ((2*n)/3)
  let V := fun (z : ℕ) => (I.card : ℝ) * n.totient / n *
    Finset.prod (((Finset.Icc 2 z).filter Nat.Prime).filter (fun p => ¬p ∣ n))
      (fun p => 1 - 2 / (p : ℝ))
  let z₀ := ⌊(n : ℝ)^(1/(U : ℝ))⌋₊
  let z₁ := ⌊(n : ℝ)^(1/4 : ℝ)⌋₊
  let F := fun (z : ℕ) => I.filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)
  let L := I.filter (fun u => u.Coprime n ∧ z₀ < (u*(n-u)).minFac ∧ (u*(n-u)).minFac ≤ z₁)
  have hU : 8 ≤ U := hU₁.trans (le_max_left _ _)
  have hUReal : (4 : ℝ) ≤ U := by exact_mod_cast (show 4 ≤ U by omega)
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hz : z₀ ≤ z₁ := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hnReal
      (one_div_le_one_div_of_le (by norm_num) hUReal)
  have union : F z₁ ∪ L = F z₀ := by
    ext u
    simp only [F, L, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hu, hc, ht⟩ | ⟨hu, hc, ht, _⟩)
      · exact ⟨hu, hc, hz.trans_lt ht⟩
      · exact ⟨hu, hc, ht⟩
    · rintro ⟨hu, hc, ht⟩
      by_cases hb : z₁ < (u*(n-u)).minFac
      · exact Or.inl ⟨hu, hc, hb⟩
      · exact Or.inr ⟨hu, hc, ht, le_of_not_gt hb⟩
  have separate : Disjoint (F z₁) L := by
    apply Finset.disjoint_left.mpr
    intro u ha hb
    exact (not_lt_of_ge (Finset.mem_filter.mp hb).2.2.2) (Finset.mem_filter.mp ha).2.2
  have count : ((F z₁).card : ℝ) + L.card = (F z₀).card := by
    exact_mod_cast (Finset.card_union_of_disjoint separate).symm.trans (congrArg Finset.card union)
  have a := h₁ n ((le_max_left _ _).trans hN) he
  have b := h₂ n ((le_max_right _ _).trans hN) he
  change V z₀ - V n.sqrt / 32 ≤ ((F z₀).card : ℝ) at a
  change (L.card : ℝ) ≤ V z₀ - V z₁ + V n.sqrt / 32 at b
  change V z₁ - V n.sqrt / 16 ≤ ((F z₁).card : ℝ)
  linarith only [a, b, count]
