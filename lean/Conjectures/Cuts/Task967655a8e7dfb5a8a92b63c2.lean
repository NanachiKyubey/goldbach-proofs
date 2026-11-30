import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable def lowPhase (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ))

noncomputable def lowPair (b k : ℕ) (D : ℕ → Finset ℕ) (T : Finset ℕ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1, (∏ i : Fin k, ∑ d ∈ D i, lowPhase (d * b ^ (i : ℕ)) x) *
    Star.star (∑ t ∈ T, lowPhase t x)

noncomputable def lowSlice (b k : ℕ) (D : ℕ → Finset ℕ) (T : Finset ℕ)
    (j : Fin k) (d : ℕ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1, lowPhase (d * b ^ (j : ℕ)) x *
    (∏ i ∈ Finset.univ.erase j, ∑ a ∈ D i, lowPhase (a * b ^ (i : ℕ)) x) *
    Star.star (∑ t ∈ T, lowPhase t x)

theorem lowPair_update (b k : ℕ) (D : ℕ → Finset ℕ) (T : Finset ℕ)
    (j : Fin k) (S : Finset ℕ) :
    lowPair b k (Function.update D j.val S) T = ∑ d ∈ S, lowSlice b k D T j d := by
  classical
  unfold lowPair lowSlice
  have hc (n : ℕ) : Continuous (lowPhase n) := by unfold lowPhase; fun_prop
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k =>
      ∑ d ∈ Function.update D j.val S i.val, lowPhase (d * b ^ (i : ℕ)) x) (Finset.mem_univ j)]
    simp only [Function.update_self]
    have he : (∏ i ∈ Finset.univ.erase j, ∑ a ∈ Function.update D j.val S i.val,
          lowPhase (a * b ^ (i : ℕ)) x) =
        ∏ i ∈ Finset.univ.erase j, ∑ a ∈ D i, lowPhase (a * b ^ (i : ℕ)) x := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h))]
    rw [he, Finset.sum_mul, Finset.sum_mul]
  · intro d hd
    apply Continuous.intervalIntegrable
    fun_prop

open scoped BigOperators

private theorem selectDigitPair (s : Finset ℕ) (f : ℕ → ℂ) (hs : 2 ≤ s.card) :
    ∃ t : Finset ℕ, t ⊆ s ∧ t.card = 2 ∧
      2 * ‖∑ a ∈ s, f a‖ ≤ (s.card : ℝ) * ‖∑ a ∈ t, f a‖ := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases heq : s.card = 2
    · exact ⟨s, Finset.Subset.rfl, heq, by simp [heq]⟩
    let z := ∑ a ∈ s, f a
    have hcard : 1 ≤ s.card := by omega
    have hsum : ∑ a ∈ s, (z - f a) = (s.card - 1) • z := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub hcard, Nat.cast_one]
      change (s.card : ℂ) * z - z = _
      ring
    have hnorm := norm_sum_le s (fun a => z - f a)
    rw [hsum, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hnorm
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hex : ∃ a ∈ s, ((s.card - 1 : ℕ) : ℝ) * ‖z‖ ≤
        (s.card : ℝ) * ‖z - f a‖ := by
      apply Finset.exists_le_of_sum_le hne
      simpa [← Finset.mul_sum, nsmul_eq_mul] using
        (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card))
    obtain ⟨a, ha, hdel⟩ := hex
    have herase : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
    have hval : ∑ b ∈ s.erase a, f b = z - f a :=
      eq_sub_of_add_eq (Finset.sum_erase_add s f ha)
    obtain ⟨t, hts, ht, hbest⟩ := ih (s.erase a) (Finset.erase_ssubset ha) (by omega)
    refine ⟨t, hts.trans (Finset.erase_subset _ _), ht, ?_⟩
    rw [herase, hval] at hbest
    have hcpos : (0 : ℝ) < ((s.card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s.card - 1)
    apply le_of_mul_le_mul_left (a := ((s.card - 1 : ℕ) : ℝ)) _ hcpos
    change _ * (2 * ‖z‖) ≤ _
    calc
      _ = 2 * (((s.card - 1 : ℕ) : ℝ) * ‖z‖) := by ring
      _ ≤ 2 * ((s.card : ℝ) * ‖z - f a‖) := by gcongr
      _ = (s.card : ℝ) * (2 * ‖z - f a‖) := by ring
      _ ≤ (s.card : ℝ) * (((s.card - 1 : ℕ) : ℝ) * ‖∑ b ∈ t, f b‖) :=
        mul_le_mul_of_nonneg_left hbest (Nat.cast_nonneg _)
      _ = _ := by ring

theorem lowBoxIteration (k : ℕ) (D : ℕ → Finset ℕ) (F : (ℕ → Finset ℕ) → ℂ)
    (hD : ∀ i < k, 2 ≤ (D i).card)
    (step : ∀ (E : ℕ → Finset ℕ) (j : Fin k), 2 ≤ (E j).card →
      ∃ S ⊆ E j, S.card = 2 ∧ (2 : ℝ) * ‖F E‖ ≤ ((E j).card : ℝ) * ‖F (Function.update E j.val S)‖) :
    ∃ E : ℕ → Finset ℕ, (∀ i < k, E i ⊆ D i ∧ (E i).card = 2) ∧
      (2 : ℝ)^k * ‖F D‖ ≤ (↑(∏ i : Fin k, (D i).card) : ℝ) * ‖F E‖ := by
  classical
  have partialBox (m : ℕ) (hm : m ≤ k) :
      ∃ E : ℕ → Finset ℕ, (∀ i < m, E i ⊆ D i ∧ (E i).card = 2) ∧
        (∀ i, m ≤ i → E i = D i) ∧ (2 : ℝ)^m * ‖F D‖ ≤
          (∏ i ∈ Finset.range m, ((D i).card : ℝ)) * ‖F E‖ := by
    induction m with
    | zero => exact ⟨D, by simp, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨E, hprev, htail, hscore⟩ := ih (by omega)
      have hmk : m < k := by omega
      have hEq : E m = D m := htail m le_rfl
      obtain ⟨S, hS, hcard, hlocal⟩ := step E ⟨m, hmk⟩ (by simpa only [hEq] using hD m hmk)
      change (2 : ℝ) * ‖F E‖ ≤ ((E m).card : ℝ) * ‖F (Function.update E m S)‖ at hlocal
      rw [hEq] at hlocal
      refine ⟨Function.update E m S, ?_, ?_, ?_⟩
      · intro i hi
        by_cases heq : i = m
        · subst i
          simpa only [Function.update_self, ← hEq] using And.intro hS hcard
        · simpa only [Function.update_of_ne heq] using hprev i (by omega)
      · intro i hi
        rw [Function.update_of_ne (by omega : i ≠ m)]
        exact htail i (by omega)
      · rw [pow_succ, Finset.prod_range_succ]
        calc
          (2 : ℝ)^m * 2 * ‖F D‖ = 2 * (2^m * ‖F D‖) := by ring
          _ ≤ 2 * ((∏ i ∈ Finset.range m, ((D i).card : ℝ)) * ‖F E‖) :=
            mul_le_mul_of_nonneg_left hscore (by norm_num)
          _ = (∏ i ∈ Finset.range m, ((D i).card : ℝ)) * (2 * ‖F E‖) := by ring
          _ ≤ (∏ i ∈ Finset.range m, ((D i).card : ℝ)) *
              (((D m).card : ℝ) * ‖F (Function.update E m S)‖) :=
            mul_le_mul_of_nonneg_left hlocal (by positivity)
          _ = _ := by rw [mul_assoc]
  obtain ⟨E, hE, _, hscore⟩ := partialBox k le_rfl
  refine ⟨E, hE, ?_⟩
  rw [Finset.prod_fin_eq_prod_range, Nat.cast_prod]
  have hprod : (∏ i ∈ Finset.range k, (↑(if _h : i < k then (D i).card else 1) : ℝ)) =
      ∏ i ∈ Finset.range k, ((D i).card : ℝ) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  rwa [hprod]

theorem Conjectures.Cuts.Task967655a8e7dfb5a8a92b63c2 : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); have x2 : ℕ → ℕ → (ℕ → Finset ℕ) → Finset ℕ → ℂ := fun (x2 x3 : ℕ) (x4 : ℕ → Finset ℕ) (x5 : Finset ℕ) => ∫ (x6 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x7 : Fin x3, ∑ x8 ∈ x4 (↑x7 : ℕ), x1 (x8 * x2 ^ (↑x7 : ℕ)) x6) * Star.star (∑ x7 ∈ x5, x1 x7 x6); ∀ (x3 x4 : ℕ), (2 : ℕ) ≤ x3 → ∀ (x6 : ℕ → Finset ℕ), (∀ x7 < x4, x6 x7 ⊆ Finset.range x3 ∧ (2 : ℕ) ≤ (x6 x7).card) → ∀ (x8 : Finset ℕ), ∃ (x9 : ℕ → Finset ℕ), (∀ x10 < x4, x9 x10 ⊆ x6 x10 ∧ (x9 x10).card = (2 : ℕ)) ∧ (2 : ℝ) ^ x4 * ‖x2 x3 x4 x6 x8‖ ≤ (↑(∏ x10 : Fin x4, (x6 (↑x10 : ℕ)).card) : ℝ) * ‖x2 x3 x4 x9 x8‖) := by
  classical
  intro phase pairing b k _ D hD T
  apply lowBoxIteration k D (fun E => lowPair b k E T) (fun i hi => (hD i hi).2)
  intro E j hj
  obtain ⟨S, hsub, hcard, hnorm⟩ := selectDigitPair (E j) (lowSlice b k E T j) hj
  refine ⟨S, hsub, hcard, ?_⟩
  have hsum := lowPair_update b k E T j (E j)
  rw [Function.update_eq_self] at hsum
  rw [hsum, lowPair_update]
  exact hnorm
