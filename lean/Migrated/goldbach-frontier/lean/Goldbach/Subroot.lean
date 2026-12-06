import Goldbach.Defs2
import Goldbach.SubrootAux1

/-!
# Goldbach.Subroot: sub-square-root exceptional sets

The deduction

`energy bound + progression bound + dense progression from energy ⟹ #E_X ≤ C √X exp(-(log X)^η)`

for an abstract family of finite sets `E X ⊆ [X, 2X]` (`subroot_abstract`), instantiated for
sums (`sumSubrootBound_of`) and for differences (`diffSubrootBound_of`).

Sketch, with `M = #E_X`, `t = log X`, `L = log (2X)`, `η = 1 / (2 (c + 1))`.  Suppose
`M > √X exp(-t^η)`.

* (i) The cast `ℕ → ℤ` does not decrease the additive energy (`addEnergy_le_cast`), so the
  energy bound (used only for the full set `A = E_X`) gives `M³ ≤ K · E(A')` with
  `K = max 2 (C_E √X L^{B_E} / M)`, `A'` the integer copy of `E_X`; and `log K ≤ 2 t^η`.
* (ii) The additive-combinatorial hypothesis gives `a`, `d ≠ 0`, `H ≥ 1`.  Its progression
  `{a + d j : j < H}` meets `A'` in at most as many points as some progression of natural
  numbers with positive step and `H` terms meets `E_X` (`prog_count`: start at the smallest
  value hit), hence in at most `C_P H^{2/3} L^{B_P}` points.
* (iii)–(v) Then `log H ≤ 7 c t^η`, `log M ≤ 8 c² 3^c t^{1/2}`, while `log M > t/4`:
  contradiction for large `t` (`Subroot.core_false` in `SubrootAux1`).

Small `X` are absorbed into the constant, using `#E_X ≤ X + 1`.

The additive-combinatorial hypothesis `DenseProgressionFromEnergy` is used exactly as stated in
`Defs2`: once, for the integer copy of `E_X`, with the above `K`.  Nothing else about the sets
`E X` is used; in particular the argument contains no number theory.

Mathlib only (plus `Goldbach.Defs2`).
-/

namespace Goldbach

open Finset
open scoped Classical

namespace Subroot

/-- Casting a finite set of natural numbers into the integers does not decrease the additive
energy (it preserves it, but only this inequality is needed). -/
theorem addEnergy_le_cast (A : Finset ℕ) :
    Finset.addEnergy A A ≤
      Finset.addEnergy (A.image (Nat.cast : ℕ → ℤ)) (A.image (Nat.cast : ℕ → ℤ)) := by
  unfold Finset.addEnergy
  refine Finset.card_le_card_of_injOn
    (fun x : (ℕ × ℕ) × ℕ × ℕ => (((x.1.1 : ℤ), (x.1.2 : ℤ)), ((x.2.1 : ℤ), (x.2.2 : ℤ)))) ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hx
    refine ⟨⟨⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩,
      Finset.mem_image_of_mem _ h3, Finset.mem_image_of_mem _ h4⟩, ?_⟩
    exact_mod_cast h5
  · rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ _ ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ _ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    simp only [Prod.mk.injEq]
    exact h

/-- An integer progression `a + d j`, `j < H`, with `d ≠ 0` meets the integer copy of a set
`S` of natural numbers in at most as many points as some progression of natural numbers
`n₀ + d' j`, `j < H`, with positive step `d'` meets `S`.  (Start at the smallest value hit;
the step is `|d|` and the new index is `|j - j₀|`.) -/
theorem prog_count (S : Finset ℕ) (a d : ℤ) (H : ℕ) (hd : d ≠ 0) :
    ∃ n₀ d' : ℕ, 0 < d' ∧
      ((range H).filter (fun j : ℕ => a + d * (j : ℤ) ∈ S.image (Nat.cast : ℕ → ℤ))).card ≤
        ((range H).filter (fun j : ℕ => n₀ + d' * j ∈ S)).card := by
  rcases ((range H).filter
      (fun j : ℕ => a + d * (j : ℤ) ∈ S.image (Nat.cast : ℕ → ℤ))).eq_empty_or_nonempty with
    hempty | hne
  · exact ⟨0, 1, Nat.one_pos, by rw [hempty, Finset.card_empty]; exact Nat.zero_le _⟩
  · obtain ⟨j₀, hj₀, hmin⟩ :=
      Finset.exists_min_image _ (fun j : ℕ => a + d * (j : ℤ)) hne
    obtain ⟨hj₀H, hj₀mem⟩ := Finset.mem_filter.mp hj₀
    obtain ⟨n₀, hn₀S, hn₀⟩ := Finset.mem_image.mp hj₀mem
    have hj₀H' : j₀ < H := Finset.mem_range.mp hj₀H
    have key : ∀ j ∈ (range H).filter
        (fun j : ℕ => a + d * (j : ℤ) ∈ S.image (Nat.cast : ℕ → ℤ)),
        d * ((j : ℤ) - j₀) = (d.natAbs : ℤ) * ((((j : ℤ) - j₀).natAbs : ℕ) : ℤ) := by
      intro j hj
      have hle : a + d * (j₀ : ℤ) ≤ a + d * (j : ℤ) := hmin j hj
      have hnn : 0 ≤ d * ((j : ℤ) - j₀) := by rw [mul_sub]; linarith
      rw [Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul, abs_of_nonneg hnn]
    refine ⟨n₀, d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
    refine Finset.card_le_card_of_injOn (fun j : ℕ => ((j : ℤ) - j₀).natAbs) ?_ ?_
    · intro j hj
      have hj' := Finset.mem_coe.mp hj
      obtain ⟨hjH, hjmem⟩ := Finset.mem_filter.mp hj'
      obtain ⟨m, hmS, hm⟩ := Finset.mem_image.mp hjmem
      have hjH' : j < H := Finset.mem_range.mp hjH
      have hval : ((n₀ + d.natAbs * ((j : ℤ) - j₀).natAbs : ℕ) : ℤ) = (m : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, ← key j hj', hn₀, hm]; ring
      have hnat : n₀ + d.natAbs * ((j : ℤ) - j₀).natAbs = m := Nat.cast_injective hval
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
      · show ((j : ℤ) - j₀).natAbs < H
        omega
      · show n₀ + d.natAbs * ((j : ℤ) - j₀).natAbs ∈ S
        rw [hnat]; exact hmS
    · intro j hj j' hj' hjj'
      have hjj : ((j : ℤ) - j₀).natAbs = ((j' : ℤ) - j₀).natAbs := hjj'
      have h1 : d * ((j : ℤ) - j₀) = d * ((j' : ℤ) - j₀) := by
        rw [key j (Finset.mem_coe.mp hj), key j' (Finset.mem_coe.mp hj'), hjj]
      have h2 := mul_left_cancel₀ hd h1
      omega

/-- The case of large `X`: beyond the threshold of `exists_threshold`,
`#E_X ≤ √X exp(-(log X)^η)`. -/
theorem large_case (E : ℕ → Finset ℕ) {CE CP c η : ℝ} {BE BP : ℕ}
    (hCE : 0 < CE) (hCP : 0 < CP) (hc : 1 ≤ c) (hη : η = 1 / (2 * (c + 1)))
    (hE : ∀ X : ℕ, 3 ≤ X →
      (((E X).card : ℝ)) ^ 4 ≤
        CE * Real.sqrt X * (Real.log (2 * X)) ^ BE * (Finset.addEnergy (E X) (E X) : ℝ))
    (hP : ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      (((range H).filter (fun j => n₀ + d * j ∈ E X)).card : ℝ) ≤
        CP * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ BP)
    (hAC : ∀ (A : Finset ℤ) (K : ℝ), A.Nonempty → 2 ≤ K →
      ((A.card : ℝ)) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
      ∃ (a d : ℤ) (H : ℕ), d ≠ 0 ∧ 1 ≤ H ∧
        Real.log (A.card : ℝ) ≤ c * (1 + Real.log K) ^ c * (1 + Real.log (H : ℝ)) ∧
        (H : ℝ) ≤ K ^ c * (((range H).filter (fun j : ℕ => a + d * (j : ℤ) ∈ A)).card : ℝ))
    {X : ℕ} (hX : 3 ≤ X) (ht1 : 1 ≤ Real.log X)
    (hb : Real.log CE + BE * Real.log (Real.log X + Real.log 2) ≤ Real.log X ^ η)
    (hcc : 3 * Real.log CP + 3 * BP * Real.log (Real.log X + Real.log 2) ≤ Real.log X ^ η)
    (hd : 4 ≤ Real.log X ^ (1 / 2 : ℝ))
    (he : 4 * (8 * c ^ 2 * (3 : ℝ) ^ c) ≤ Real.log X ^ (1 / 2 : ℝ)) :
    ((E X).card : ℝ) ≤ Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  by_contra hcon
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hS : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ((E X).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log X + Real.log 2 := ⟨_, rfl⟩
  rw [← hMdef] at hcon
  rw [← hLdef] at hb hcc
  have hlt : Real.sqrt X * Real.exp (-(Real.log X) ^ η) < M := not_le.mp hcon
  have hM0 : 0 < M := lt_trans (mul_pos hS (Real.exp_pos _)) hlt
  have hne : (E X).Nonempty := by
    rw [← Finset.card_pos]
    have h : (0 : ℝ) < ((E X).card : ℝ) := by rw [← hMdef]; exact hM0
    exact_mod_cast h
  have hcardN : ((E X).image (Nat.cast : ℕ → ℤ)).card = (E X).card :=
    Finset.card_image_of_injective _ Nat.cast_injective
  have hcard : ((((E X).image (Nat.cast : ℕ → ℤ)).card : ℕ) : ℝ) = M := by
    rw [hcardN, hMdef]
  have hL : Real.log (2 * (X : ℝ)) = L := by
    rw [hLdef, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXpos.ne', add_comm]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hen := hE X hX
  rw [hL, ← hMdef] at hen
  have hen' : (Finset.addEnergy (E X) (E X) : ℝ) ≤
      (Finset.addEnergy ((E X).image (Nat.cast : ℕ → ℤ))
        ((E X).image (Nat.cast : ℕ → ℤ)) : ℝ) := by
    exact_mod_cast addEnergy_le_cast (E X)
  have hEn0 : (0 : ℝ) ≤ (Finset.addEnergy ((E X).image (Nat.cast : ℕ → ℤ))
      ((E X).image (Nat.cast : ℕ → ℤ)) : ℝ) := Nat.cast_nonneg _
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max 2 (CE * Real.sqrt X * L ^ BE / M) := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by rw [hKdef]; exact le_max_left _ _
  have h3 : ((((E X).image (Nat.cast : ℕ → ℤ)).card : ℕ) : ℝ) ^ 3 ≤
      K * (Finset.addEnergy ((E X).image (Nat.cast : ℕ → ℤ))
        ((E X).image (Nat.cast : ℕ → ℤ)) : ℝ) := by
    rw [hcard]
    have h1 : M ^ 3 ≤ CE * Real.sqrt X * L ^ BE / M *
        (Finset.addEnergy ((E X).image (Nat.cast : ℕ → ℤ))
          ((E X).image (Nat.cast : ℕ → ℤ)) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM0]
      calc M ^ 3 * M = M ^ 4 := by ring
        _ ≤ CE * Real.sqrt X * L ^ BE * (Finset.addEnergy (E X) (E X) : ℝ) := hen
        _ ≤ CE * Real.sqrt X * L ^ BE *
            (Finset.addEnergy ((E X).image (Nat.cast : ℕ → ℤ))
              ((E X).image (Nat.cast : ℕ → ℤ)) : ℝ) :=
          mul_le_mul_of_nonneg_left hen'
            (mul_nonneg (mul_nonneg hCE.le hS.le) (pow_nonneg hL0.le _))
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hEn0)
    rw [hKdef]; exact le_max_right _ _
  obtain ⟨a, d, H, hd0, hH1, hlogM, hHle⟩ :=
    hAC ((E X).image (Nat.cast : ℕ → ℤ)) K (hne.image _) hK2 h3
  rw [hcard] at hlogM
  obtain ⟨n₀, d', hd', hcount⟩ := prog_count (E X) a d H hd0
  have hPX := hP X n₀ d' H hX hd'
  rw [hL] at hPX
  have hHr : (H : ℝ) ≤ K ^ c * (CP * (H : ℝ) ^ (2 / 3 : ℝ) * L ^ BP) := by
    refine hHle.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _))
    exact ((Nat.cast_le (α := ℝ)).mpr hcount).trans hPX
  exact core_false hc hη hCE hCP ht1 hLdef hb hcc hd he hS (Real.log_sqrt hXpos.le) hlt hKdef
    (by exact_mod_cast hH1) hlogM hHr

/-- The abstract deduction: a family of finite sets `E X ⊆ [X, 2X]` with large additive energy
(only the energy of the full set `E X` is needed) and sparse on every arithmetic progression
has `#E_X ≤ C √X exp(-(log X)^η)`, given the additive-combinatorial hypothesis
`DenseProgressionFromEnergy`.  Here `η = 1 / (2 (c + 1))` with `c` the constant of that
hypothesis. -/
theorem subroot_abstract (E : ℕ → Finset ℕ) (hsub : ∀ X, E X ⊆ Icc X (2 * X))
    (hE : ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((E X).card : ℝ)) ^ 4 ≤
        C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy (E X) (E X) : ℝ))
    (hP : ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      (((range H).filter (fun j => n₀ + d * j ∈ E X)).card : ℝ) ≤
        C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B)
    (hAC : DenseProgressionFromEnergy) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      ((E X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  obtain ⟨CE, BE, hCE, hE⟩ := hE
  obtain ⟨CP, BP, hCP, hP⟩ := hP
  obtain ⟨c, hc, hAC⟩ := hAC
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (2 * (c + 1)) := ⟨_, rfl⟩
  have hηpos : 0 < η := by
    rw [hη]; exact one_div_pos.mpr (by linarith)
  obtain ⟨t₀, ht₀1, ht₀⟩ := exists_threshold c CE CP BE BP η hηpos
  have he1 : 0 < Real.exp (t₀ + t₀ ^ η) := Real.exp_pos _
  refine ⟨1 + 2 * Real.exp (t₀ + t₀ ^ η), η, by linarith, hηpos, ?_⟩
  intro X hX
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hS1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX1
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  by_cases hlarge : t₀ ≤ Real.log X
  · obtain ⟨hb, hcc, hd, he⟩ := ht₀ _ hlarge
    have h := large_case E hCE hCP hc hη hE hP hAC hX (ht₀1.trans hlarge) hb hcc hd he
    have hnn : 0 ≤ Real.sqrt X * Real.exp (-(Real.log X) ^ η) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc ((E X).card : ℝ) ≤ Real.sqrt X * Real.exp (-(Real.log X) ^ η) := h
      _ = 1 * (Real.sqrt X * Real.exp (-(Real.log X) ^ η)) := (one_mul _).symm
      _ ≤ (1 + 2 * Real.exp (t₀ + t₀ ^ η)) *
            (Real.sqrt X * Real.exp (-(Real.log X) ^ η)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (1 + 2 * Real.exp (t₀ + t₀ ^ η)) * Real.sqrt X *
            Real.exp (-(Real.log X) ^ η) := by ring
  · have hsmall : Real.log X < t₀ := not_le.mp hlarge
    have hcardle : ((E X).card : ℝ) ≤ (X : ℝ) + 1 := by
      have h1 : (E X).card ≤ X + 1 := by
        have h2 := Finset.card_le_card (hsub X)
        rw [Nat.card_Icc] at h2
        omega
      exact_mod_cast h1
    have hXexp : (X : ℝ) ≤ Real.exp t₀ := by
      calc (X : ℝ) = Real.exp (Real.log X) := (Real.exp_log hXpos).symm
        _ ≤ Real.exp t₀ := Real.exp_le_exp.mpr hsmall.le
    have hpow : Real.log X ^ η ≤ t₀ ^ η := Real.rpow_le_rpow hlog0 hsmall.le hηpos.le
    have hexp : Real.exp (-(t₀ ^ η)) ≤ Real.exp (-(Real.log X) ^ η) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsplit : Real.exp (t₀ + t₀ ^ η) * Real.exp (-(t₀ ^ η)) = Real.exp t₀ := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((E X).card : ℝ) ≤ (X : ℝ) + 1 := hcardle
      _ ≤ 2 * Real.exp t₀ := by linarith
      _ = 2 * Real.exp (t₀ + t₀ ^ η) * 1 * Real.exp (-(t₀ ^ η)) := by
          rw [← hsplit]; ring
      _ ≤ (1 + 2 * Real.exp (t₀ + t₀ ^ η)) * Real.sqrt X *
            Real.exp (-(Real.log X) ^ η) :=
          mul_le_mul (mul_le_mul (by linarith) hS1 zero_le_one (by linarith)) hexp
            (Real.exp_pos _).le (mul_nonneg (by linarith) (Real.sqrt_nonneg _))

end Subroot

/-- Sums: the energy bound, the progression bound and the additive-combinatorial hypothesis
give `#sumFailures X ≤ C √X exp(-(log X)^η)`. -/
theorem sumSubrootBound_of (hE : SumEnergyBound) (hP : ProgressionSumBound)
    (hAC : DenseProgressionFromEnergy) : SumSubrootBound := by
  obtain ⟨C, B, hC, hE⟩ := hE
  exact Subroot.subroot_abstract sumFailures (fun _ => Finset.filter_subset _ _)
    ⟨C, B, hC, fun X hX => hE X (sumFailures X) hX Finset.Subset.rfl⟩ hP hAC

/-- Differences: the same deduction for `diffFailuresAt`. -/
theorem diffSubrootBound_of (hE : DiffEnergyBound) (hP : ProgressionDiffBound)
    (hAC : DenseProgressionFromEnergy) : DiffSubrootBound := by
  obtain ⟨C, B, hC, hE⟩ := hE
  exact Subroot.subroot_abstract diffFailuresAt (fun _ => Finset.filter_subset _ _)
    ⟨C, B, hC, fun X hX => hE X (diffFailuresAt X) hX Finset.Subset.rfl⟩ hP hAC

end Goldbach
