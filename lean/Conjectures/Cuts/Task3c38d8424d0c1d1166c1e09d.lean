import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

namespace Conjectures.Cuts.Task3c38d8424d0c1d1166c1e09d_aux

/-- The Goldbach representation count of `m`. -/
private def gcount (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

/-- A target with no prime pair has representation count zero. -/
private lemma gcount_eq_zero_of_not {m : ℕ}
    (h : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m) : gcount m = 0 := by
  unfold gcount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_range] at hp
  rintro ⟨hpp, hqp⟩
  exact h ⟨p, m - p, hpp, hqp, by omega⟩

/-- A multiple of six stays even after the shift by two. -/
private lemma even_shift_of_mod_six {m : ℕ} (h : m % 6 = 0) : Even (m + 2) := by
  have h2 : m % 2 = 0 := by omega
  refine ⟨m / 2 + 1, ?_⟩
  omega

/-- Fifth root of a fifth-power bound. -/
private lemma card_le_rpow {a b : ℕ} (h : a ^ 5 ≤ b ^ 4) :
    (a : ℝ) ≤ (b : ℝ) ^ (4 / 5 : ℝ) := by
  have hc : (a : ℝ) ^ (5 : ℕ) ≤ (b : ℝ) ^ (4 : ℕ) := by
    have hc' : ((a ^ 5 : ℕ) : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_pow] using hc'
  have hroot : ((a : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) ≤ ((b : ℝ) ^ (4 : ℕ)) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hc (by norm_num)
  have h1 : ((a : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = (a : ℝ) := by
    rw [← Real.rpow_natCast (a : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg a)]
    have he : ((5 : ℕ) : ℝ) * (1 / 5) = 1 := by norm_num
    rw [he, Real.rpow_one]
  have h2 : ((b : ℝ) ^ (4 : ℕ)) ^ (1 / 5 : ℝ) = (b : ℝ) ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_natCast (b : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg b)]
    have he : ((4 : ℕ) : ℝ) * (1 / 5) = 4 / 5 := by norm_num
    rw [he]
  rw [h1, h2] at hroot
  exact hroot

end Conjectures.Cuts.Task3c38d8424d0c1d1166c1e09d_aux

theorem Conjectures.Cuts.Task3c38d8424d0c1d1166c1e09d :
    ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 : ℕ | x6 ∈ Finset.Icc x4 ((2 : ℕ) * x4) ∧ x6 % (6 : ℕ) = (0 : ℕ) ∧ ¬∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ x7 + x8 = x6}.ncard ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) := by
  classical
  obtain ⟨X₀, hX₀⟩ := Conjectures.Goldbach.BinaryShiftExceptionUnion
  refine ⟨1 / 5, 4, by norm_num, by norm_num, by norm_num, max X₀ 4, ?_⟩
  intro x4 hx4
  obtain ⟨hX0, hx4ge4⟩ := max_le_iff.mp hx4
  have hx4ge1 : 1 ≤ x4 := by omega
  let G : ℕ → ℕ := fun m =>
    ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card
  let L : ℕ := Nat.log 2 x4 / 2
  let E : Finset ℕ := (Finset.Ico x4 (2 * x4)).filter (fun n => Even n ∧
    0 < ((Finset.Icc 1 L).filter (fun e => G (n - 2 ^ e) = 0)).card)
  have h5 : E.card ^ 5 ≤ x4 ^ 4 := hX₀ x4 hX0
  have hlog : 2 ≤ Nat.log 2 x4 := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    omega
  have hL : 1 ≤ Nat.log 2 x4 / 2 := by omega
  set T : Finset ℕ := (Finset.Icc x4 (2 * x4)).filter (fun n => n % 6 = 0 ∧
    ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) with hTdef
  have hT : ∀ {m : ℕ}, m ∈ T → m ∈ Finset.Icc x4 (2 * x4) ∧ m % 6 = 0 ∧
      ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m := by
    intro m hm
    rw [hTdef] at hm
    exact Finset.mem_filter.mp hm
  have hset : {x6 : ℕ | x6 ∈ Finset.Icc x4 ((2 : ℕ) * x4) ∧ x6 % (6 : ℕ) = (0 : ℕ) ∧
      ¬∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ x7 + x8 = x6} = (↑T : Set ℕ) := by
    rw [hTdef]
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
  have hT1 : (T.filter (fun m => m + 2 < 2 * x4)).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun m => m + 2) ?_ ?_
    · intro m hm
      obtain ⟨hmT, hlt⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmIcc, hm6, hmno⟩ := hT hmT
      obtain ⟨hml, hmu⟩ := Finset.mem_Icc.mp hmIcc
      have hev : Even (m + 2) :=
        Conjectures.Cuts.Task3c38d8424d0c1d1166c1e09d_aux.even_shift_of_mod_six hm6
      have hGm : G m = 0 :=
        Conjectures.Cuts.Task3c38d8424d0c1d1166c1e09d_aux.gcount_eq_zero_of_not hmno
      have hsub : m + 2 - 2 ^ 1 = m := by omega
      have hmem : m + 2 ∈ (Finset.Ico x4 (2 * x4)).filter (fun n => Even n ∧
          0 < ((Finset.Icc 1 L).filter (fun e => G (n - 2 ^ e) = 0)).card) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hev, ?_⟩
        refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩⟩
        show G (m + 2 - 2 ^ 1) = 0
        rw [hsub]
        exact hGm
      exact hmem
    · intro a _ b _ hab
      dsimp only at hab
      omega
  have hT2 : (T.filter (fun m => ¬ m + 2 < 2 * x4)).card ≤ 3 := by
    have hsub : T.filter (fun m => ¬ m + 2 < 2 * x4) ⊆ Finset.Icc (2 * x4 - 2) (2 * x4) := by
      intro m hm
      obtain ⟨hmT, hlt⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmIcc, _, _⟩ := hT hmT
      obtain ⟨hml, hmu⟩ := Finset.mem_Icc.mp hmIcc
      exact Finset.mem_Icc.mpr ⟨by omega, hmu⟩
    calc (T.filter (fun m => ¬ m + 2 < 2 * x4)).card
        ≤ (Finset.Icc (2 * x4 - 2) (2 * x4)).card := Finset.card_le_card hsub
      _ = 3 := by
          rw [Nat.card_Icc]
          omega
  have hcard : T.card ≤ E.card + 3 := by
    have hsplit : (T.filter (fun m => m + 2 < 2 * x4)).card +
        (T.filter (fun m => ¬ m + 2 < 2 * x4)).card = T.card :=
      Finset.card_filter_add_card_filter_not (s := T) (fun m => m + 2 < 2 * x4)
    omega
  have hE : (E.card : ℝ) ≤ (x4 : ℝ) ^ (4 / 5 : ℝ) :=
    Conjectures.Cuts.Task3c38d8424d0c1d1166c1e09d_aux.card_le_rpow h5
  have hcardr : (T.card : ℝ) ≤ (E.card : ℝ) + 3 := by
    have hc : ((T.card : ℕ) : ℝ) ≤ ((E.card + 3 : ℕ) : ℝ) := by exact_mod_cast hcard
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hc
  have hx4r : (1 : ℝ) ≤ (x4 : ℝ) := by exact_mod_cast hx4ge1
  have hrpow1 : (1 : ℝ) ≤ (x4 : ℝ) ^ (4 / 5 : ℝ) := Real.one_le_rpow hx4r (by norm_num)
  have hfin : (T.card : ℝ) ≤ 4 * (x4 : ℝ) ^ (4 / 5 : ℝ) := by linarith
  rw [hset, Set.ncard_coe_finset]
  have hexp : (1 : ℝ) - (1 / 5 : ℝ) = 4 / 5 := by norm_num
  rw [hexp]
  exact hfin
