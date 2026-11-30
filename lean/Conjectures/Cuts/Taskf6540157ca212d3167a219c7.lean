import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Mathlib

theorem Conjectures.Cuts.Taskf6540157ca212d3167a219c7 : (have x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ [x2 : DecidablePred x1], ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∀ (x7 : ℕ), x5 ≤ x7 ^ (2 : ℕ) → x7 ≤ x5 → x5 ^ (9 : ℕ) ≤ x7 ^ (10 : ℕ) → ↑(Finset.filter x1 (Finset.Icc x5 (x5 + x7))).card ≤ (1 / 2 : ℝ) * ↑x7 ^ ((1 : ℝ) - x3)) := by
  dsimp only
  intro badDec
  let bad : ℕ → Prop := fun n =>
    Nat.mod n 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
  letI : DecidablePred bad := badDec
  refine ⟨1 / 10, by norm_num, by norm_num, ?_⟩
  obtain ⟨X₀, hX₀⟩ := Conjectures.Goldbach.BinaryShiftExceptionUnion
  refine ⟨max X₀ (10 ^ 100), ?_⟩
  intro X hX H hHsq hHX hpow
  have hX₀X : X₀ ≤ X := (le_max_left _ _).trans hX
  have hXbig : (10 : ℕ) ^ 100 ≤ X := (le_max_right _ _).trans hX
  let G : ℕ → ℕ := fun m =>
    ((Finset.range (m + 1)).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card
  let L : ℕ := Nat.log 2 X / 2
  let E : Finset ℕ := (Finset.Ico X (2 * X)).filter
    (fun n => Even n ∧ 0 <
      ((Finset.Icc 1 L).filter (fun e => G (n - 2 ^ e) = 0)).card)
  have hE := hX₀ X hX₀X
  change E.card ^ 5 ≤ X ^ 4 at hE
  let S : Finset ℕ := (Finset.Icc X (X + H)).filter bad
  let A : Finset ℕ := S.filter (fun m => m + 2 < 2 * X)
  let B : Finset ℕ := S.filter (fun m => ¬ m + 2 < 2 * X)
  have hpart : A.card + B.card = S.card := by
    change (S.filter (fun m => m + 2 < 2 * X)).card +
      (S.filter (fun m => ¬ m + 2 < 2 * X)).card = S.card
    exact Finset.card_filter_add_card_filter_not (s := S) (p := fun m => m + 2 < 2 * X)
  have htail : B.card ≤ 3 := by
    have hsub : B ⊆ Finset.Icc (2 * X - 2) (2 * X) := by
      intro m hm
      dsimp [B, S] at hm
      have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
      have hnot : ¬ m + 2 < 2 * X := (Finset.mem_filter.mp hm).2
      dsimp [S] at hmS
      have hmI : m ∈ Finset.Icc X (X + H) := (Finset.mem_filter.mp hmS).1
      rw [Finset.mem_Icc] at hmI ⊢
      omega
    calc
      B.card ≤ (Finset.Icc (2 * X - 2) (2 * X)).card := Finset.card_le_card hsub
      _ = 3 := by
        rw [Nat.card_Icc]
        have : 2 ≤ X := by omega
        omega
  let emb : ℕ ↪ ℕ := ⟨fun m => m + 2, by
    intro a b hab
    exact Nat.add_right_cancel hab⟩
  have hmap : A.map emb ⊆ E := by
    intro n hn
    rcases Finset.mem_map.mp hn with ⟨m, hm, rfl⟩
    change m + 2 ∈ E
    dsimp [A, S] at hm
    have hmA := Finset.mem_filter.mp hm
    have hmS := Finset.mem_filter.mp hmA.1
    have hbadm : bad m := hmS.2
    have hmI := Finset.mem_Icc.mp hmS.1
    have hmEven : Even m := by
      have hm2 : Nat.mod m 2 = 0 := by
        calc
          Nat.mod m 2 = Nat.mod (Nat.mod m 6) 2 :=
            (Nat.mod_mod_of_dvd m (by norm_num : 2 ∣ 6)).symm
          _ = Nat.mod 4 2 := by
            rw [show Nat.mod m 6 = 4 from hbadm.1]
          _ = 0 := by norm_num
      exact even_iff_two_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr hm2)
    have hG0 : G m = 0 := by
      dsimp [G]
      rw [Finset.card_filter_eq_zero_iff]
      intro p hp hpp
      apply hbadm.2
      refine ⟨p, m - p, hpp.1, hpp.2, ?_⟩
      exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    have hL1 : 1 ≤ L := by
      dsimp [L]
      have h4 : (4 : ℕ) ≤ X := by omega
      have hlog : 2 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by simpa using h4)
      omega
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_Ico]
      constructor <;> omega
    · constructor
      · exact hmEven.add (even_two)
      · apply Finset.card_pos.mpr
        refine ⟨1, ?_⟩
        rw [Finset.mem_filter]
        constructor
        · rw [Finset.mem_Icc]
          omega
        · have hshift : m + 2 - 2 ^ 1 = m := by omega
          rw [hshift]
          exact hG0
  have hAcard : A.card ≤ E.card := by
    calc
      A.card = (A.map emb).card := (Finset.card_map emb).symm
      _ ≤ E.card := Finset.card_le_card hmap
  have hEreal : ((E.card : ℝ) ^ 5) ≤ (X : ℝ) ^ 4 := by
    exact_mod_cast hE
  have hEcount : (E.card : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) := by
    by_contra hnot
    push_neg at hnot
    have hXnonneg : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    have hpow5 : ((X : ℝ) ^ (4 / 5 : ℝ)) ^ 5 < (E.card : ℝ) ^ 5 := by
      exact pow_lt_pow_left₀ hnot (Real.rpow_nonneg hXnonneg _) (by norm_num)
    have hxpow : ((X : ℝ) ^ (4 / 5 : ℝ)) ^ 5 = (X : ℝ) ^ 4 := by
      rw [← Real.rpow_mul_natCast hXnonneg]
      norm_num
    linarith
  have hScard : (S.card : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) + 3 := by
    have hcard : S.card ≤ E.card + 3 := by
      rw [← hpart]
      exact Nat.add_le_add hAcard htail
    have hcardR : (S.card : ℝ) ≤ (E.card : ℝ) + 3 := by exact_mod_cast hcard
    linarith
  have hXreal : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := by omega
    exact_mod_cast this
  have hHreal : (0 : ℝ) < (H : ℝ) := by
    have : 0 < H := by
      by_contra h
      have : H = 0 := by omega
      subst this
      simp at hHsq
      omega
    exact_mod_cast this
  have hH81 : (X : ℝ) ^ (81 / 100 : ℝ) ≤ (H : ℝ) ^ (9 / 10 : ℝ) := by
    have hpowR : (X : ℝ) ^ (9 : ℕ) ≤ (H : ℝ) ^ (10 : ℕ) := by
      exact_mod_cast hpow
    have hraised := Real.rpow_le_rpow (show (0 : ℝ) ≤ (X : ℝ) ^ 9 by positivity) hpowR
      (by norm_num : (0 : ℝ) ≤ 9 / 100)
    have hleft : ((X : ℝ) ^ 9) ^ (9 / 100 : ℝ) = (X : ℝ) ^ (81 / 100 : ℝ) := by
      rw [← Real.rpow_natCast (X : ℝ) 9]
      rw [← Real.rpow_mul hXreal.le]
      norm_num
    have hright : ((H : ℝ) ^ 10) ^ (9 / 100 : ℝ) = (H : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_natCast (H : ℝ) 10]
      rw [← Real.rpow_mul hHreal.le]
      norm_num
    rw [← hleft, ← hright]
    exact hraised
  have hHsqrt : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
    have hHsqR : (X : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hHsq
    simpa [Real.sqrt_eq_rpow] using
      (Real.sqrt_le_iff.mpr (show (0 : ℝ) ≤ (H : ℝ) ∧ (X : ℝ) ≤ (H : ℝ) ^ 2 from
        ⟨hHreal.le, hHsqR⟩))
  have hXpow81 : (0 : ℝ) < (X : ℝ) ^ (81 / 100 : ℝ) :=
    Real.rpow_pos_of_pos hXreal _
  have hHpowpos : (0 : ℝ) < (H : ℝ) ^ (9 / 10 : ℝ) :=
    Real.rpow_pos_of_pos hHreal _
  have hXpowdecay : (X : ℝ) ^ (-(1 / 100 : ℝ)) ≤ (1 / 10 : ℝ) := by
    have hbase : ((10 : ℝ) ^ 100) ^ (-(1 / 100 : ℝ)) = (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 100,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    have hXbase : ((10 : ℝ) ^ 100) ≤ (X : ℝ) := by
      exact_mod_cast hXbig
    calc
      (X : ℝ) ^ (-(1 / 100 : ℝ)) ≤ (((10 : ℝ) ^ 100) ^ (-(1 / 100 : ℝ))) := by
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hXbase (by norm_num)
      _ = (1 / 10 : ℝ) := hbase
  have hXpowFactor : (X : ℝ) ^ (4 / 5 : ℝ) ≤
      (1 / 10 : ℝ) * (H : ℝ) ^ (9 / 10 : ℝ) := by
    have hsplit : (X : ℝ) ^ (4 / 5 : ℝ) =
        (X : ℝ) ^ (-(1 / 100 : ℝ)) * (X : ℝ) ^ (81 / 100 : ℝ) := by
      rw [← Real.rpow_add hXreal]
      norm_num
    rw [hsplit]
    gcongr
  have hthree : (3 : ℝ) ≤ (2 / 5 : ℝ) * (H : ℝ) ^ (9 / 10 : ℝ) := by
    have hH50 : (10 : ℝ) ^ 50 ≤ (H : ℝ) := by
      have h10pow : (10 : ℝ) ^ 100 ≤ (X : ℝ) := by exact_mod_cast hXbig
      have hsqrtLow : (10 : ℝ) ^ 50 ≤ Real.sqrt (X : ℝ) := by
        apply (Real.le_sqrt (by positivity) hXreal.le).mpr
        calc
          ((10 : ℝ) ^ 50) ^ 2 = (10 : ℝ) ^ 100 := by ring
          _ ≤ (X : ℝ) := h10pow
      have hHsqrtSqrt : Real.sqrt (X : ℝ) ≤ (H : ℝ) := by
        simpa [Real.sqrt_eq_rpow] using hHsqrt
      exact hsqrtLow.trans hHsqrtSqrt
    have hlow : (10 : ℝ) ^ 45 ≤ (H : ℝ) ^ (9 / 10 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hH50 (by norm_num : (0 : ℝ) ≤ 9 / 10)
      have hcalc : ((10 : ℝ) ^ 50) ^ (9 / 10 : ℝ) = (10 : ℝ) ^ 45 := by
        rw [← Real.rpow_natCast (10 : ℝ) 50,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        norm_num
      simpa [hcalc] using this
    nlinarith
  have hgoal : (S.card : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) ^ (9 / 10 : ℝ) := by nlinarith
  convert hgoal using 1
  norm_num
