import Mathlib

-- child 1 zh: 在平方根尺度的偶数窗口上，仅对上截断值在下一偶数处不变的行证明混合 B13 均方衰减。
-- child 1 en: Prove the mixed B13 square-root window mean bound on rows whose upper cutoff is unchanged at the next even target.
-- child 2 zh: 在同一平方根尺度的窗口上，仅对上截断值在下一偶数处跳变的行证明相同的均方衰减。
-- child 2 en: Prove the same square-root window mean bound on rows whose upper cutoff changes at the next even target.

theorem Conjectures.Cuts.Cut01911c371f05a44470a4c36b
    (hStable : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊;
      have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ);
      have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I);
      have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8);
      have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8);
      have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))};
      have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8;
      have x8 : ℕ → ℝ := fun (x8 : ℕ) => (‖x7 x8‖ / (↑x8 : ℝ)) ^ (2 : ℕ);
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Even n →
        (∑ j ∈ (Finset.range (n.sqrt + 2)).filter (fun j => x1 (n + 2 * j + 2) (2 / 3 : ℝ) = x1 (n + 2 * j) (2 / 3 : ℝ)),
          x8 (n + 2 * j)) ≤ C * (n : ℝ) ^ (-(13 / 512 : ℝ)) * ((n.sqrt + 2 : ℕ) : ℝ)))
    (hJump : (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊;
      have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ);
      have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I);
      have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8);
      have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8);
      have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))};
      have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8;
      have x8 : ℕ → ℝ := fun (x8 : ℕ) => (‖x7 x8‖ / (↑x8 : ℝ)) ^ (2 : ℕ);
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Even n →
        (∑ j ∈ (Finset.range (n.sqrt + 2)).filter (fun j => ¬ (x1 (n + 2 * j + 2) (2 / 3 : ℝ) = x1 (n + 2 * j) (2 / 3 : ℝ))),
          x8 (n + 2 * j)) ≤ C * (n : ℝ) ^ (-(13 / 512 : ℝ)) * ((n.sqrt + 2 : ℕ) : ℝ))) :
    (have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊;
      have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (1 / 16 : ℝ);
      have x3 : ℝ → ℂ := fun (x3 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x3) : ℂ) * Complex.I);
      have x4 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x4 x5 x6 x7 : ℕ) => ∑ x8 ∈ x7.divisors with x5 < x8 ∧ x8 ≤ x6 ∧ x2 x4 < x7 / x8, (∑ x9 ∈ x8.divisors with x2 x4 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x7 / x8);
      have x5 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x5 x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x5 + (1 : ℕ)), (↑(x4 x5 x6 x7 x9) : ℂ) * x3 ((↑x9 : ℝ) * x8);
      have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x1 x6 (1 / 3 : ℝ) ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x1 x6 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))};
      have x7 : ℕ → ℂ := fun (x7 : ℕ) => ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x7)ᶜ.indicator (fun (x9 : ℝ) => x5 x7 (x2 x7) (x1 x7 (1 / 4 : ℝ)) x9 * x5 x7 (x1 x7 (1 / 3 : ℝ)) (x1 x7 (2 / 3 : ℝ)) x9 * x3 (-(↑x7 : ℝ) * x9)) x8;
      have x8 : ℕ → ℝ := fun (x8 : ℕ) => (‖x7 x8‖ / (↑x8 : ℝ)) ^ (2 : ℕ);
      have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => (∑ x11 ∈ Finset.range (x10 + (1 : ℕ)), x8 (x9 + (2 : ℕ) * x11)) / (↑(x10 + (1 : ℕ)) : ℝ); ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n H : ℕ, T ≤ n → Even n → n ≤ H^2 → H ≤ n → x9 n H ≤ C*(n : ℝ)^(-(13/512 : ℝ))) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9
  let decay (m : ℕ) : ℝ := (m : ℝ) ^ (-(13 / 512 : ℝ))
  have hNonneg (m : ℕ) : 0 ≤ x8 m := by
    dsimp only [x8]
    exact sq_nonneg _
  obtain ⟨C₁, hC₁, T₁, h₁⟩ := hStable
  obtain ⟨C₂, hC₂, T₂, h₂⟩ := hJump
  let C := C₁ + C₂
  have hC : 0 < C := add_pos hC₁ hC₂
  let T := max 2 (max T₁ T₂)
  have hT₁ : T₁ ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT₂ : T₂ ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRoot (m : ℕ) (hm : T ≤ m) (he : Even m) :
      (∑ j ∈ Finset.range (m.sqrt + 2), x8 (m + 2 * j)) ≤
        C * decay m * ((m.sqrt + 2 : ℕ) : ℝ) := by
    have hs := h₁ m (hT₁.trans hm) he
    have hj := h₂ m (hT₂.trans hm) he
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m.sqrt + 2))
      (fun j => x1 (m + 2 * j + 2) (2 / 3 : ℝ) = x1 (m + 2 * j) (2 / 3 : ℝ))]
    calc
      _ ≤ C₁ * decay m * ((m.sqrt + 2 : ℕ) : ℝ) +
          C₂ * decay m * ((m.sqrt + 2 : ℕ) : ℝ) := add_le_add hs hj
      _ = _ := by dsimp only [C]; ring
  refine ⟨8 * C, by positivity, T, ?_⟩
  intro n H hn he hLength hH
  have hnTwo : 2 ≤ n := (le_max_left 2 (max T₁ T₂)).trans hn
  let k := n.sqrt + 1
  let L := H + 1
  let P := L / k + 1
  let B := 4 * C * decay n
  have hk : 0 < k := Nat.succ_pos _
  have hkL : k ≤ L := by
    exact Nat.succ_le_succ (by simpa using Nat.sqrt_le_sqrt hLength)
  have hkSquare : n < k ^ 2 := Nat.lt_succ_sqrt' n
  have hProd : P * k = L / k * k + k := by
    simp only [P, Nat.add_mul, Nat.one_mul]
  have hCover : L ≤ P * k := by
    have hRem := Nat.mod_lt L hk
    have hSum := Nat.mod_add_div L k
    rw [Nat.mul_comm k] at hSum
    omega
  have hPadding : P * k ≤ 2 * L := by
    have hDiv := Nat.div_mul_le_self L k
    omega
  have hB : 0 ≤ B := by dsimp only [B, decay]; positivity
  have hBlock (j : ℕ) (hj : j < P) :
      (∑ i ∈ Finset.range k, x8 (n + 2 * (j * k + i))) ≤ B * (k : ℝ) := by
    let m := n + 2 * (j * k)
    have hStart : j * k ≤ L := calc
      j * k ≤ L / k * k := Nat.mul_le_mul_right k (by simpa only [P, Nat.lt_succ_iff] using hj)
      _ ≤ L := Nat.div_mul_le_self L k
    have hm : n ≤ m := by dsimp only [m]; omega
    have hmFour : m ≤ 4 * n := by dsimp only [m, L] at *; omega
    have heM : Even m := by
      obtain ⟨a, ha⟩ := he
      exact ⟨a + j * k, by dsimp only [m]; omega⟩
    have hmSqrt : m.sqrt ≤ 2 * k := by
      have hb : m ≤ (2 * k) ^ 2 := by nlinarith
      simpa using Nat.sqrt_le_sqrt hb
    have hShort : k ≤ m.sqrt + 2 := by
      have := Nat.sqrt_le_sqrt hm
      dsimp only [k]
      omega
    have hLong : m.sqrt + 2 ≤ 4 * k := by omega
    have hDecay : decay m ≤ decay n := by
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast hm) (by norm_num)
    have hLenCast : ((m.sqrt + 2 : ℕ) : ℝ) ≤ (4 : ℝ) * (k : ℝ) := by
      exact_mod_cast hLong
    calc
      (∑ i ∈ Finset.range k, x8 (n + 2 * (j * k + i))) =
          ∑ i ∈ Finset.range k, x8 (m + 2 * i) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        dsimp only [m]
        ring
      _ ≤ ∑ i ∈ Finset.range (m.sqrt + 2), x8 (m + 2 * i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hShort)
          (fun i _ _ => hNonneg _)
      _ ≤ C * decay m * ((m.sqrt + 2 : ℕ) : ℝ) := hRoot m (hn.trans hm) heM
      _ ≤ C * decay n * (4 * (k : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hDecay hC.le) hLenCast (by positivity)
          (by dsimp only [decay]; positivity)
      _ = B * (k : ℝ) := by dsimp only [B]; ring
  have hPacked (q : ℕ) (hq : q ≤ P) :
      (∑ i ∈ Finset.range (q * k), x8 (n + 2 * i)) ≤ B * ((q * k : ℕ) : ℝ) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add]
      calc
        _ ≤ B * ((q * k : ℕ) : ℝ) + B * (k : ℝ) := by
          exact add_le_add (ih (by omega)) (hBlock q (by omega))
        _ = _ := by push_cast; ring
  have hLpos : 0 < (L : ℝ) := by dsimp only [L]; positivity
  change (∑ i ∈ Finset.range L, x8 (n + 2 * i)) / (L : ℝ) ≤ 8 * C * decay n
  apply (div_le_iff₀ hLpos).2
  calc
    (∑ i ∈ Finset.range L, x8 (n + 2 * i)) ≤
        ∑ i ∈ Finset.range (P * k), x8 (n + 2 * i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hCover)
        (fun i _ _ => hNonneg _)
    _ ≤ B * ((P * k : ℕ) : ℝ) := hPacked P le_rfl
    _ ≤ B * (2 * (L : ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hPadding) hB
    _ = _ := by dsimp only [B]; ring
