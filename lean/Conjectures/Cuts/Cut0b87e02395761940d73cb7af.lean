import Mathlib

-- child 1 zh: 在每个充分大的偶数平方根窗，对每个 j 用同一输出频率 n+2j 比较两端的截断、权重、遮罩和分母，所致误差的均方趋零。
-- child 1 en: At each offset j, compare the two envelopes at the same output frequency n+2j. Their mean-square discrepancy vanishes in every large even square-root window.
-- child 2 zh: 在同样的平方根窗，冻结左端点的截断、权重、遮罩和分母，将输出频率从 n 移至 n+2j，所致误差的均方趋零。
-- child 2 en: Freeze the left endpoint's truncation, weights, mask and normalization. The shift from frequency n to n+2j has vanishing mean-square discrepancy in each such window.

theorem Conjectures.Cuts.Cut0b87e02395761940d73cb7af
    (hEnvelope :
      let power (n : ℕ) (p : ℝ) : ℕ := ⌊(n : ℝ) ^ p⌋₊
      let small (n : ℕ) := power n (1 / 16)
      let phase (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let weight (s lo hi k : ℕ) : ℝ :=
        ∑ a ∈ k.divisors with lo < a ∧ a ≤ hi ∧ small s < k / a,
          (∑ d ∈ a.divisors with small s < d,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (k / a)
      let band (s lo hi : ℕ) (u : ℝ) : ℂ :=
        ∑ k ∈ Finset.range (s + 1), (weight s lo hi k : ℂ) * phase ((k : ℝ) * u)
      let arcs (s : ℕ) : Set ℝ := {u | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ power s (1 / 3) ∧
        a ≤ q ∧ a.Coprime q ∧ |u - (a : ℝ) / (q : ℝ)| ≤
          ((256 * power s (1 / 3) * Nat.log 2 (s + 2) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (s : ℝ))}
      let coeff : ℕ → ℕ → ℂ := fun (s t : ℕ) =>
        (∫ u : ℝ in (0 : ℝ)..1, (arcs s)ᶜ.indicator (fun x =>
          band s (small s) (power s (1 / 4)) x * band s (power s (1 / 3)) (power s (2 / 3)) x *
            phase (-(t : ℝ) * x)) u) / (s : ℂ)
      ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        (∑ j ∈ Finset.range (n.sqrt + 1),
          ‖coeff (n + 2*j) (n + 2*j) - coeff n (n + 2*j)‖ ^ 2) ≤ η * ((n.sqrt + 1 : ℕ) : ℝ))
    (hPhase :
      let power (n : ℕ) (p : ℝ) : ℕ := ⌊(n : ℝ) ^ p⌋₊
      let small (n : ℕ) := power n (1 / 16)
      let phase (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let weight (s lo hi k : ℕ) : ℝ :=
        ∑ a ∈ k.divisors with lo < a ∧ a ≤ hi ∧ small s < k / a,
          (∑ d ∈ a.divisors with small s < d,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (k / a)
      let band (s lo hi : ℕ) (u : ℝ) : ℂ :=
        ∑ k ∈ Finset.range (s + 1), (weight s lo hi k : ℂ) * phase ((k : ℝ) * u)
      let arcs (s : ℕ) : Set ℝ := {u | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ power s (1 / 3) ∧
        a ≤ q ∧ a.Coprime q ∧ |u - (a : ℝ) / (q : ℝ)| ≤
          ((256 * power s (1 / 3) * Nat.log 2 (s + 2) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (s : ℝ))}
      let coeff : ℕ → ℕ → ℂ := fun (s t : ℕ) =>
        (∫ u : ℝ in (0 : ℝ)..1, (arcs s)ᶜ.indicator (fun x =>
          band s (small s) (power s (1 / 4)) x * band s (power s (1 / 3)) (power s (2 / 3)) x *
            phase (-(t : ℝ) * x)) u) / (s : ℂ)
      ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        (∑ j ∈ Finset.range (n.sqrt + 1),
          ‖coeff n (n + 2*j) - coeff n n‖ ^ 2) ≤ η * ((n.sqrt + 1 : ℕ) : ℝ)) :
    (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊;
     have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ);
     have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I);
     have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8);
     have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8);
     have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))};
     have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8;
     have x8 : ℕ → ℂ := fun (x8 : ℕ) => x7 x8 / (↑x8 : ℂ);
     have x9 : ℕ → Finset ℕ := fun (x9 : ℕ) => Finset.range (x9.sqrt + (1 : ℕ));
     ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → x13.sqrt + (1 : ℕ) < (2 : ℕ) * {x16 ∈ x9 x13 | ‖x8 (x13 + (2 : ℕ) * x16) - x8 x13‖ ≤ x10}.card) := by
  classical
  let coeff : ℕ → ℕ → ℂ :=
    let power (n : ℕ) (p : ℝ) : ℕ := ⌊(n : ℝ) ^ p⌋₊
    let small (n : ℕ) := power n (1 / 16)
    let phase (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let weight (s lo hi k : ℕ) : ℝ :=
      ∑ a ∈ k.divisors with lo < a ∧ a ≤ hi ∧ small s < k / a,
        (∑ d ∈ a.divisors with small s < d,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (k / a)
    let band (s lo hi : ℕ) (u : ℝ) : ℂ :=
      ∑ k ∈ Finset.range (s + 1), (weight s lo hi k : ℂ) * phase ((k : ℝ) * u)
    let arcs (s : ℕ) : Set ℝ := {u | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ power s (1 / 3) ∧
      a ≤ q ∧ a.Coprime q ∧ |u - (a : ℝ) / (q : ℝ)| ≤
        ((256 * power s (1 / 3) * Nat.log 2 (s + 2) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (s : ℝ))}
    fun (s t : ℕ) =>
      (∫ u : ℝ in (0 : ℝ)..1, (arcs s)ᶜ.indicator (fun x =>
        band s (small s) (power s (1 / 4)) x * band s (power s (1 / 3)) (power s (2 / 3)) x *
          phase (-(t : ℝ) * x)) u) / (s : ℂ)
  change ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (∑ j ∈ Finset.range (n.sqrt + 1),
        ‖coeff (n + 2*j) (n + 2*j) - coeff n (n + 2*j)‖ ^ 2) ≤ η * ((n.sqrt + 1 : ℕ) : ℝ) at hEnvelope
  change ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (∑ j ∈ Finset.range (n.sqrt + 1),
        ‖coeff n (n + 2*j) - coeff n n‖ ^ 2) ≤ η * ((n.sqrt + 1 : ℕ) : ℝ) at hPhase
  have goodPart (W : Finset ℕ) (d : ℕ → ℝ) (t : ℝ) (ht : 0 < t) (hW : W.Nonempty)
      (hEnergy : (∑ j ∈ W, d j ^ 2) ≤ (t ^ 2 / 8) * (W.card : ℝ)) :
      3 * W.card < 4 * (W.filter (fun j => d j ≤ t)).card := by
    let bad := W.filter (fun j => ¬ d j ≤ t)
    have hBound : (bad.card : ℝ) * t ^ 2 ≤ (t ^ 2 / 8) * (W.card : ℝ) := by
      calc
        (bad.card : ℝ) * t ^ 2 = ∑ j ∈ bad, t ^ 2 := by simp
        _ ≤ ∑ j ∈ bad, d j ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hjt : t < d j := not_le.mp (Finset.mem_filter.mp hj).2
          simpa only [pow_two] using mul_self_le_mul_self ht.le hjt.le
        _ ≤ ∑ j ∈ W, d j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => sq_nonneg (d j))
        _ ≤ _ := hEnergy
    have hScaled : ((8 * bad.card : ℕ) : ℝ) * t ^ 2 ≤ (W.card : ℝ) * t ^ 2 := by
      push_cast
      linarith only [hBound]
    have hCount : 8 * bad.card ≤ W.card := by
      exact_mod_cast (le_of_mul_le_mul_right hScaled (sq_pos_of_pos ht))
    have hSplit : (W.filter (fun j => d j ≤ t)).card + bad.card = W.card :=
      Finset.card_filter_add_card_filter_not (s := W) (fun j => d j ≤ t)
    have hPos : 0 < W.card := Finset.card_pos.mpr hW
    omega
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    n.sqrt + 1 < 2 * ((Finset.range (n.sqrt + 1)).filter
      (fun j => ‖coeff (n + 2*j) (n + 2*j) - coeff n n‖ ≤ ε)).card
  intro ε hε
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hη : 0 < t ^ 2 / 8 := by positivity
  obtain ⟨N, hN⟩ := hEnvelope (t ^ 2 / 8) hη
  obtain ⟨M, hM⟩ := hPhase (t ^ 2 / 8) hη
  refine ⟨max N M, ?_⟩
  intro n hn heven
  let W := Finset.range (n.sqrt + 1)
  let drift (j : ℕ) := ‖coeff (n + 2*j) (n + 2*j) - coeff n (n + 2*j)‖
  let shift (j : ℕ) := ‖coeff n (n + 2*j) - coeff n n‖
  let G := W.filter (fun j => drift j ≤ t)
  let H := W.filter (fun j => shift j ≤ t)
  let stable := W.filter (fun j => ‖coeff (n + 2*j) (n + 2*j) - coeff n n‖ ≤ ε)
  change n.sqrt + 1 < 2 * stable.card
  have hW : W.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have wCard : W.card = n.sqrt + 1 := Finset.card_range _
  have hD : 3 * W.card < 4 * G.card := by
    apply goodPart W drift t ht hW
    rw [wCard]
    exact hN n (le_trans (le_max_left N M) hn) heven
  have hP : 3 * W.card < 4 * H.card := by
    apply goodPart W shift t ht hW
    rw [wCard]
    exact hM n (le_trans (le_max_right N M) hn) heven
  have hInter : G ∩ H ⊆ stable := by
    intro j hj
    obtain ⟨hg, hh⟩ := Finset.mem_inter.mp hj
    obtain ⟨hw, hd⟩ := Finset.mem_filter.mp hg
    have hp := (Finset.mem_filter.mp hh).2
    refine Finset.mem_filter.mpr ⟨hw, ?_⟩
    calc
      ‖coeff (n + 2*j) (n + 2*j) - coeff n n‖ ≤ drift j + shift j := by
        simpa only [dist_eq_norm] using
          dist_triangle (coeff (n + 2*j) (n + 2*j)) (coeff n (n + 2*j)) (coeff n n)
      _ ≤ t + t := add_le_add hd hp
      _ = ε := add_halves ε
  have hUnion : (G ∪ H).card ≤ W.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hCount := Finset.card_union_add_card_inter G H
  have hStable := Finset.card_le_card hInter
  omega
