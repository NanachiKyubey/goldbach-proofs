import Conjectures.Goldbach.BinaryShiftExceptionUnion

/-!
# L-goldbach-cut-36be5cd937a02576f000cc6b

Montgomery-Vaughan type power saving for the Goldbach exceptional set, obtained
from the accepted theorem Conjectures.Goldbach.BinaryShiftExceptionUnion.

That theorem gives, for all large X, a fifth-power bound on the number of even
targets in the dyadic block [X, 2X) for which one of the small binary shifts
fails.  Taking the shift e = 1 shows that at most X^(4/5) even n in [X, 2X-2)
fail to be a sum of two primes.  Splitting the range at N/2 and summing the
dyadic blocks by strong induction gives a constant C with at most C N^(4/5)
exceptional even numbers up to N, which is the required statement with
delta = 1/5.

Adapted from the accepted proof Conjectures.Goldbach.GoldbachTwinsDensityOne,
which performs the same shift-one extraction from the same theorem.
-/


namespace Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux


open Finset

/-- Number of prime pairs representing m. -/
noncomputable def G (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

/-- The set of the statement. -/
noncomputable def S (N : ℕ) : Finset ℕ :=
  Finset.filter
    (fun x6 => (4 : ℕ) ≤ x6 ∧ Even x6 ∧
      ∀ x7 ∈ Finset.range (x6 + (1 : ℕ)), ¬(Nat.Prime x7 ∧ Nat.Prime (x6 - x7)))
    (Finset.Icc (1 : ℕ) N)

/-- Even targets up to N with no prime pair. -/
noncomputable def T (N : ℕ) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) N).filter (fun n => Even n ∧ G n = 0)

/-- The dyadic set of the shift-union theorem. -/
noncomputable def E (X : ℕ) : Finset ℕ :=
  (Finset.Ico X (2 * X)).filter (fun n => Even n ∧
    0 < ((Finset.Icc 1 (Nat.log 2 X / 2)).filter (fun e => G (n - 2 ^ e) = 0)).card)

/-- The block of targets above N/2 up to N. -/
noncomputable def B (N : ℕ) : Finset ℕ :=
  (Finset.Ioc (N / 2) N).filter (fun n => Even n ∧ G n = 0)

lemma S_subset_T (N : ℕ) : S N ⊆ T N := by
  intro n hn
  rw [S, Finset.mem_filter] at hn
  rcases hn with ⟨hnI, h4, heven, hno⟩
  rw [T, Finset.mem_filter]
  refine ⟨hnI, heven, ?_⟩
  rw [G, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  exact hno p hp

lemma E_card_le {X₀ : ℕ} (hU : ∀ X : ℕ, X₀ ≤ X → ((E X).card) ^ 5 ≤ X ^ 4) (X : ℕ)
    (hX : X₀ ≤ X) :
    ((E X).card : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 5) := by
  have h1 : ((E X).card : ℝ) ^ (5 : ℕ) ≤ (X : ℝ) ^ (4 : ℕ) := by exact_mod_cast hU X hX
  have h2 : (((E X).card : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) ≤ ((X : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 5) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hc : (0 : ℝ) ≤ ((E X).card : ℝ) := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
  rw [← Real.rpow_natCast, ← Real.rpow_natCast] at h2
  rw [← Real.rpow_mul hc] at h2
  rw [← Real.rpow_mul hX] at h2
  norm_num at h2
  exact h2

lemma block_le {X0 : ℕ} (hE : ∀ X : ℕ, X0 ≤ X → ((E X).card : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 5))
    (hX0 : 4 ≤ X0) (N : ℕ) (hN : X0 ≤ N / 2 + 3) :
    ((B N).card : ℝ) ≤ ((N / 2 + 3 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) := by
  have hL1 : 1 ≤ Nat.log 2 (N / 2 + 3) / 2 := by
    have hmono : Nat.log 2 4 ≤ Nat.log 2 (N / 2 + 3) := Nat.log_mono_right (by omega)
    have h4 : Nat.log 2 4 = 2 := by decide
    omega
  have hsub : B N ⊆ (E (N / 2 + 3)).image (fun m => m - 2) := by
    intro n hn
    rw [B, Finset.mem_filter] at hn
    rcases hn with ⟨hnI, heven, hG⟩
    rw [Finset.mem_Ioc] at hnI
    apply Finset.mem_image.mpr
    refine ⟨n + 2, ?_, ?_⟩
    · rw [E, Finset.mem_filter]
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        omega
      · obtain ⟨r, hr⟩ := heven
        exact ⟨r + 1, by omega⟩
      · have hmem : (1 : ℕ) ∈
            (Finset.Icc 1 (Nat.log 2 (N / 2 + 3) / 2)).filter (fun e => G (n + 2 - 2 ^ e) = 0) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩, ?_⟩
          have hsub2 : n + 2 - 2 ^ (1 : ℕ) = n := by omega
          rw [hsub2]
          exact hG
        exact Finset.card_pos.mpr ⟨1, hmem⟩
    · omega
  have h1 : (B N).card ≤ (E (N / 2 + 3)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le)
  have h2 : ((E (N / 2 + 3)).card : ℝ) ≤ ((N / 2 + 3 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) :=
    hE (N / 2 + 3) hN
  have h3 : ((B N).card : ℝ) ≤ ((E (N / 2 + 3)).card : ℝ) := by exact_mod_cast h1
  exact h3.trans h2

lemma T_split (N : ℕ) : T N ⊆ T (N / 2) ∪ B N := by
  intro n hn
  rw [T, Finset.mem_filter] at hn
  rcases hn with ⟨hnI, hcond⟩
  rw [Finset.mem_Icc] at hnI
  by_cases h : n ≤ N / 2
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnI.1, h⟩, hcond⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_le h, hnI.2⟩, hcond⟩)

theorem exists_bound (hU : ∃ X₀ : ℕ, ∀ X ≥ X₀, ((E X).card) ^ 5 ≤ X ^ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ((T N).card : ℝ) ≤ C * (N : ℝ) ^ ((4 : ℝ) / 5) := by
  obtain ⟨X₀, hU⟩ := hU
  let X0 : ℕ := max X₀ 4
  have hE : ∀ X : ℕ, X0 ≤ X → ((E X).card : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 5) := by
    intro X hX
    exact E_card_le hU X ((le_max_left _ _).trans hX)
  have hX0 : 4 ≤ X0 := le_max_right _ _
  let N0 : ℕ := max 30 (2 * X0)
  let a : ℝ := (1 / 2 : ℝ) ^ ((4 : ℝ) / 5)
  let b : ℝ := (3 / 5 : ℝ) ^ ((4 : ℝ) / 5)
  have ha1 : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  let C : ℝ := max ((N0 : ℝ) ^ ((1 : ℝ) / 5)) (b / (1 - a))
  have hCpos : 0 < C := lt_of_lt_of_le (div_pos hb0 (by linarith)) (le_max_right _ _)
  have hCb : b / (1 - a) ≤ C := le_max_right _ _
  have hCN : (N0 : ℝ) ^ ((1 : ℝ) / 5) ≤ C := le_max_left _ _
  have hkey : C * a + b ≤ C := by
    have h1 : b ≤ C * (1 - a) := by
      have h2 := mul_le_mul_of_nonneg_right hCb (by linarith : (0 : ℝ) ≤ 1 - a)
      rwa [div_mul_cancel₀ b (by linarith : (1 : ℝ) - a ≠ 0)] at h2
    have h3 : C * (1 - a) = C - C * a := by ring
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hT0 : T 0 = ∅ := by
        rw [T]
        have : (Finset.Icc (1 : ℕ) 0) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this, Finset.filter_empty]
      rw [hT0, Finset.card_empty, Nat.cast_zero,
        Real.zero_rpow (by norm_num : (4 : ℝ) / 5 ≠ 0), mul_zero]
    · rcases Nat.lt_or_ge N N0 with hlt | hge
      · have hcard : (T N).card ≤ N := by
          calc (T N).card ≤ (Finset.Icc (1 : ℕ) N).card := Finset.card_filter_le _ _
            _ ≤ N := by rw [Nat.card_Icc]; omega
        have hNle : (N : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast Nat.le_of_lt hlt
        have hNpos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        have hsplit : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((4 : ℝ) / 5) := by
          rw [← Real.rpow_add hNpos']
          norm_num
        have hmono : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N0 : ℝ) ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow (Nat.cast_nonneg N) hNle (by norm_num)
        have hN4 : (0 : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (Nat.cast_nonneg N) _
        have hbound : (N : ℝ) ≤ C * (N : ℝ) ^ ((4 : ℝ) / 5) := by
          calc (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((4 : ℝ) / 5) := hsplit
            _ ≤ (N0 : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((4 : ℝ) / 5) :=
                mul_le_mul_of_nonneg_right hmono hN4
            _ ≤ C * (N : ℝ) ^ ((4 : ℝ) / 5) := mul_le_mul_of_nonneg_right hCN hN4
        have hc : ((T N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
        linarith
      · have h30 : 30 ≤ N := (le_max_left _ _).trans hge
        have hX0le : X0 ≤ N / 2 := by
          have := (le_max_right 30 (2 * X0)).trans hge
          omega
        have hcardT : (T N).card ≤ (T (N / 2)).card + (B N).card :=
          (Finset.card_le_card (T_split N)).trans (Finset.card_union_le _ _)
        have ih' : ((T (N / 2)).card : ℝ) ≤ C * ((N / 2 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) :=
          ih (N / 2) (by omega)
        have hblk : ((B N).card : ℝ) ≤ ((N / 2 + 3 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) :=
          block_le hE hX0 N (by omega)
        have hhalfcast : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
          have h2 : (N / 2 : ℕ) * 2 ≤ N := Nat.div_mul_le_self N 2
          have h3 : ((N / 2 : ℕ) : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast h2
          linarith
        have hle1 : ((N / 2 + 3 : ℕ) : ℝ) ≤ (N : ℝ) / 2 + 3 := by
          push_cast
          linarith
        have hle2 : (N : ℝ) / 2 + 3 ≤ (3 / 5 : ℝ) * (N : ℝ) := by
          have : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h30
          linarith
        have hN4 : (0 : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (Nat.cast_nonneg N) _
        have hrpow : ((N / 2 + 3 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) ≤ b * (N : ℝ) ^ ((4 : ℝ) / 5) := by
          calc ((N / 2 + 3 : ℕ) : ℝ) ^ ((4 : ℝ) / 5)
              ≤ ((3 / 5 : ℝ) * (N : ℝ)) ^ ((4 : ℝ) / 5) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (hle1.trans hle2) (by norm_num)
            _ = b * (N : ℝ) ^ ((4 : ℝ) / 5) := by
                rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
        have hhalf : ((N / 2 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) ≤ a * (N : ℝ) ^ ((4 : ℝ) / 5) := by
          calc ((N / 2 : ℕ) : ℝ) ^ ((4 : ℝ) / 5)
              ≤ ((N : ℝ) / 2) ^ ((4 : ℝ) / 5) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hhalfcast (by norm_num)
            _ = a * (N : ℝ) ^ ((4 : ℝ) / 5) := by
                have hshow : (N : ℝ) / 2 = (1 / 2 : ℝ) * (N : ℝ) := by ring
                rw [hshow, Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
        have hc1 : ((T N).card : ℝ) ≤ ((T (N / 2)).card : ℝ) + ((B N).card : ℝ) := by
          exact_mod_cast hcardT
        have hstep : ((T N).card : ℝ) ≤ C * (a * (N : ℝ) ^ ((4 : ℝ) / 5)) + b * (N : ℝ) ^ ((4 : ℝ) / 5) := by
          have : C * ((N / 2 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) ≤ C * (a * (N : ℝ) ^ ((4 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left hhalf (le_of_lt hCpos)
          linarith
        calc ((T N).card : ℝ)
            ≤ C * (a * (N : ℝ) ^ ((4 : ℝ) / 5)) + b * (N : ℝ) ^ ((4 : ℝ) / 5) := hstep
          _ = (C * a + b) * (N : ℝ) ^ ((4 : ℝ) / 5) := by ring
          _ ≤ C * (N : ℝ) ^ ((4 : ℝ) / 5) := mul_le_mul_of_nonneg_right hkey hN4

end Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux

theorem Conjectures.Cuts.Task36be5cd937a02576f000cc6b :
∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (1 : ℕ) x4 | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ∀ x7 ∈ Finset.range (x6 + (1 : ℕ)), ¬(Nat.Prime x7 ∧ Nat.Prime (x6 - x7))}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) := by
  obtain ⟨X₀, hU⟩ := Conjectures.Goldbach.BinaryShiftExceptionUnion
  have hU' : ∀ X : ℕ, X₀ ≤ X →
      ((Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux.E X).card) ^ 5 ≤ X ^ 4 := by
    intro X hX
    have h := hU X hX
    dsimp only at h
    exact h
  obtain ⟨C, hCpos, hC⟩ :=
    Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux.exists_bound ⟨X₀, hU'⟩
  refine ⟨1 / 5, by norm_num, by norm_num, C, hCpos, 1, ?_⟩
  intro x4 _
  have hS : (Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux.S x4).card ≤
      (Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux.T x4).card :=
    Finset.card_le_card (Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux.S_subset_T x4)
  have h2 : ((Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux.S x4).card : ℝ) ≤
      ((Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux.T x4).card : ℝ) := by exact_mod_cast hS
  have h3 := hC x4
  have h4 : ((Conjectures.Cuts.Task36be5cd937a02576f000cc6b_aux.S x4).card : ℝ) ≤
      C * (x4 : ℝ) ^ ((4 : ℝ) / 5) := by linarith
  have hhexp : (1 : ℝ) - 1 / 5 = (4 : ℝ) / 5 := by norm_num
  rw [hhexp]
  exact h4
