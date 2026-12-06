import Goldbach.EnergyKTriples

/-!
# Rank-one closing for the `2k`-th moment

For large `X` no set `A` of Goldbach failures is nonempty with `x^a E_k(A) ≤ m^(2k)`. The good
rows of one piece give a common nonzero quotient `h` with `|h| N ≤ kX`. For `d = |h|` this gives
`d ≤ X` (as `N ≥ x^r ≥ k`) and `d/X ≤ k/N ≤ Λ/N` (as `Λ = 2x^(21ξ) ≥ k`), so the window
occupancy of the high shell applies with the same width as for `k = 1`, and the comparison of
the witness count with the occupancy bound forces `N ≤ 128 C x^(2δ+46ξ) < x^r`.
-/

namespace Goldbach.EnergyK

open Finset
open scoped Classical

private lemma witnessCount_natAbs (modulus : ℕ) (Θ : Finset ℕ) (h : ℤ) (width : ℝ) :
    witnessCount modulus Θ (h.natAbs : ℤ) width = witnessCount modulus Θ h width := by
  rw [Int.natCast_natAbs]
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
  · simp only [witnessCount, abs_of_neg hh, Int.cast_neg, neg_mul,
      PowerSavingRankRange.torusDist_neg]

private lemma rank_scales {X : ℕ} (hx : 0 < x X) (p : PSExponents) :
    Λ X p = 2 * x X ^ (21 * ξ p) ∧ ω X p = x X ^ (-21 * ξ p) / 4 := by
  constructor
  · rw [Λ, Dv, v, mul_div_assoc, ← Real.rpow_sub hx]
    congr 2
    ring
  · rw [ω, Dv, v, div_mul_eq_div_div_swap, ← Real.rpow_sub hx]
    congr 2
    ring

private lemma rank_gap (p : PSExponents) : 0 < r p - 2 * δ p - 46 * ξ p := by
  have hm := p.margin
  unfold rangeGap at hm
  unfold r u a c δ ξ s
  linarith only [hm, p.s_pos]

private lemma rank_length_bound {X N : ℕ} (p : PSExponents) (hx : 0 < x X) (hN : 0 < (N : ℝ))
    {C count : ℝ} (hC : 0 < C) (hlog : L X ^ 4 ≤ x X ^ ξ p)
    (hlower : (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p) / 64 ≤ count)
    (hupper : count ≤ C * (P X : ℝ) * x X * L X ^ 4 * fineWidth X N p / V X p ^ 2) :
    (N : ℝ) ≤ 128 * C * x X ^ (2 * δ p + 46 * ξ p) := by
  have hΛ := (rank_scales hx p).1
  have hV : V X p ^ 2 = x X ^ (3 / 2 - 2 * δ p) := by
    rw [V, ← Real.rpow_mul_natCast hx.le]
    congr 1
    unfold dStar w a c δ
    push_cast
    ring
  have hnum : x X * x X ^ ξ p * x X ^ (21 * ξ p) = x X ^ (1 + 22 * ξ p) := calc
    _ = x X ^ (1 : ℝ) * x X ^ ξ p * x X ^ (21 * ξ p) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have hratio : x X * x X ^ ξ p * x X ^ (21 * ξ p) / V X p ^ 2 =
      x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) := by
    rw [hV, hnum, ← Real.rpow_sub hx]
    congr 1
    ring
  have hb : count ≤ (2 * C) * (P X : ℝ) * x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) / (N : ℝ) := calc
    _ ≤ C * (P X : ℝ) * x X * L X ^ 4 * fineWidth X N p / V X p ^ 2 := hupper
    _ ≤ C * (P X : ℝ) * x X * x X ^ ξ p * (2 * x X ^ (21 * ξ p) / (N : ℝ)) / V X p ^ 2 := by
      rw [fineWidth, hΛ]
      gcongr
    _ = (2 * C) * (P X : ℝ) * (x X * x X ^ ξ p * x X ^ (21 * ξ p) / V X p ^ 2) / (N : ℝ) := by
      ring
    _ = _ := by rw [hratio]
  have hsplit : x X ^ (-1 / 2 + 2 * δ p + 22 * ξ p) =
      x X ^ (-1 / 2 - 24 * ξ p) * x X ^ (2 * δ p + 46 * ξ p) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hcompare := (le_div_iff₀ hN).mp (hlower.trans hb)
  rw [hsplit] at hcompare
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  apply le_of_mul_le_mul_right _
    (show 0 < (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p) / 64 by positivity)
  convert hcompare using 1 <;> ring

/-- For large `X` no nonempty set of Goldbach failures has `x^a E_k(A) ≤ |A|^(2k)`. -/
theorem rank_no_targets_k (H : DirichletLZerosOnLine) (p : PSExponents) (k : ℕ) (hk : 1 ≤ k) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → ∀ A : Finset ℕ, ¬ EnergyTargets X A p k := by
  obtain ⟨Xs, hXs, hshell⟩ := shell_mass_k H p k
  obtain ⟨Xh, _, hhigh⟩ := high_shell_k p k
  obtain ⟨Xg, _, hgood⟩ := good_piece_k H p k
  obtain ⟨Xq, _, hcommon⟩ := common_quotients_k p k hk
  obtain ⟨C, hC, hoccupancy⟩ := GeneralTargets.rank_occupancy H
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of 1 (ξ p) 4 (PowerSavingShell.xi_pos p)
  obtain ⟨Xp, _, hpower⟩ :=
    PowerSavingProgressions.eventually_rpow_gt (128 * C) _ (by positivity) (rank_gap p)
  have hδ : 0 < δ p := by unfold δ; linarith only [p.c_pos, p.s_pos]
  have hr : 0 < r p := by linarith only [rank_gap p, hδ, PowerSavingShell.xi_pos p]
  obtain ⟨Xk, _, hkr⟩ := PowerSavingProgressions.eventually_rpow_gt k (r p) (Nat.cast_nonneg k) hr
  obtain ⟨XΛ, _, hkΛ⟩ := PowerSavingProgressions.eventually_rpow_gt k (21 * ξ p)
    (Nat.cast_nonneg k) (by linarith only [PowerSavingShell.xi_pos p])
  let X₁ := max Xs (max Xh (max Xg (max Xq (max Xl (max Xp (max Xk XΛ))))))
  refine ⟨X₁, hXs.trans (le_max_left _ _), ?_⟩
  intro X hX A hA
  simp only [X₁, max_le_iff] at hX
  obtain ⟨hXs', hXh', hXg', hXq', hXl', hXp', hXk', hXΛ'⟩ := hX
  have hX3 : 3 ≤ X := hXs.trans hXs'
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  obtain ⟨hShell, hmass⟩ := hshell X hXs' A hA
  obtain ⟨hE, hlargeStep⟩ := hhigh X hXh' A hShell hmass
  let E := highShellK X A p k
  have hEs : E ⊆ ℋK X A p k := highShellK_subset_shellK X A p k
  obtain ⟨T, hT, hcount⟩ := hgood X hXg' A E hA hShell hEs hE
  let Θ := 𝒢_TK X A k T E p
  have hΘE : Θ ⊆ E := filter_subset _ _
  have hR : 0 < (Θ.card : ℝ) :=
    (show 0 < goodCountLower X p by unfold goodCountLower P; positivity).trans_le hcount
  have hΘne : Θ.Nonempty := card_pos.mp (Nat.cast_pos.mp hR)
  have hrow : ∀ j ∈ Θ, W_TK X A k T p ≤ pieceRowK X A k T j := fun _ hj => (mem_filter.mp hj).2
  obtain ⟨htriples, hquotient⟩ := hcommon X hXq' A T Θ hA hT hΘne hrow
  have hm := m_pos_of_targets hA
  have hv : 0 < v X p := Real.rpow_pos_of_pos hx _
  have htriplesne : (commonTriplesK X A k T.N Θ p).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp
      ((show 0 < v X p * m A ^ (2 * k) / 4 by positivity).trans_le htriples))
  obtain ⟨triple, htriple⟩ := htriplesne
  let h := quotMap tupleSum triple
  obtain ⟨hh, hhN, hwitness⟩ := hquotient h (mem_image_of_mem _ htriple)
  let d := h.natAbs
  let width := fineWidth X T.N p
  have hd : 1 ≤ d := Int.natAbs_pos.mpr hh
  have hN : 1 ≤ T.N := hT.2.1
  have hNr : 0 < (T.N : ℝ) := Nat.cast_pos.mpr hN
  have hNk : (k : ℝ) ≤ T.N := (hkr X hXk').le.trans hT.2.2.2.1
  have hkN : k ≤ T.N := by exact_mod_cast hNk
  have hdN : d * T.N ≤ k * X := by
    have hcast : (d : ℤ) * (T.N : ℤ) ≤ (k : ℤ) * (X : ℤ) := by
      simpa only [d, Int.natCast_natAbs] using hhN
    exact_mod_cast hcast
  have hdX : d ≤ X := by
    have hle : d * T.N ≤ X * T.N :=
      hdN.trans (by rw [mul_comm X]; exact Nat.mul_le_mul_right X hkN)
    exact Nat.le_of_mul_le_mul_right hle hN
  obtain ⟨hΛ, hω⟩ := rank_scales hx p
  have hΛk : (k : ℝ) ≤ Λ X p := by
    rw [hΛ]
    have h1 := (hkΛ X hXΛ').le
    have h2 : (0 : ℝ) ≤ x X ^ (21 * ξ p) := Real.rpow_nonneg hx.le _
    linarith
  have hdwidth : (d : ℝ) / x X ≤ width := by
    have hdN' : (d : ℝ) * (T.N : ℝ) ≤ (k : ℝ) * x X := by unfold x; exact_mod_cast hdN
    have hratio : (d : ℝ) / x X ≤ (k : ℝ) / (T.N : ℝ) := by
      rw [div_le_div_iff₀ hx hNr]
      linarith
    exact hratio.trans (div_le_div_of_nonneg_right hΛk hNr.le)
  have hbig : (P X : ℝ) * x X ^ (-1 / 2 - 24 * ξ p) / 64 ≤
      (witnessCount (P X) E (d : ℤ) width : ℝ) := calc
    _ = ω X p * goodCountLower X p := by
      rw [hω, goodCountLower, show -1 / 2 - 24 * ξ p = -21 * ξ p + (-1 / 2 - 3 * ξ p) by ring,
        Real.rpow_add hx]
      ring
    _ ≤ ω X p * (Θ.card : ℝ) := mul_le_mul_of_nonneg_left hcount (by rw [hω]; positivity)
    _ ≤ (witnessCount (P X) Θ h width : ℝ) := hwitness
    _ ≤ _ := by
      rw [← witnessCount_natAbs (P X) Θ h width]
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hΘE))
  have hsmall := hoccupancy X p E d width hX3 (hEs.trans (shellK_subset_grid X A p k))
    hd hdX (fun j hj => hlargeStep j hj d hd hdX)
  rw [max_eq_left hdwidth] at hsmall
  have hlogs : L X ^ 4 ≤ x X ^ ξ p := by simpa using hlog X hXl'
  have hlength := rank_length_bound p hx hNr hC hlogs hbig hsmall
  have hlarge : 128 * C * x X ^ (2 * δ p + 46 * ξ p) < x X ^ r p := calc
    _ < x X ^ (r p - 2 * δ p - 46 * ξ p) * x X ^ (2 * δ p + 46 * ξ p) :=
      mul_lt_mul_of_pos_right (hpower X hXp') (Real.rpow_pos_of_pos hx _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  exact (not_lt_of_ge (hT.2.2.2.1.trans hlength)) hlarge

end Goldbach.EnergyK
