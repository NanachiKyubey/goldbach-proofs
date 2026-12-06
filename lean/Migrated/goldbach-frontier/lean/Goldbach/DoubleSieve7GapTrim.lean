import Goldbach.DoubleSieve7GapGeometry
import Goldbach.DoubleSieve6MeanBoundary
import Goldbach.DoubleSieve6GapGuard
import Batteries.Tactic.OpenPrivate

/-! At a fixed mesh, all unmarked closed cells stay a positive distance
from the original gate. A common refinement puts the trim strip inside
the two guards, so their limiting masses also pay for the trim. -/

namespace Goldbach.DS7

open Finset Filter DS6
open DS6.Pieces (knotExponent)
open scoped Classical

noncomputable section

open private closedTypes_coord from Goldbach.DoubleSieve6ProfilesCells
open private TypeBoundedMeasurable.smul from Goldbach.DoubleSieve6MeanBoundary

def guardGrid (g : DS6.Grid) : DS6.Grid := geometryGrid g g.shortLimit

theorem guardGrid_valid {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t) (ht : t ≤ 1 / 6) :
    (guardGrid g).Valid t :=
  geometryGrid_valid hg ht (short_le_denominator hg)

/-- Every point of the half-open strip belongs to a marked cell whenever
the point belongs to the closed enlarged cell used for that label. -/
def TrimCovered (g : DS6.Grid) (J N : ℕ) : Prop :=
  ∀ k ≤ 7, ∀ (j : FineCell J k) (u : Fin k → ℝ), u ∈ enlargedCell (guardGrid g) j →
    ¬cellMarked (guardGrid g) j → ∀ i,
      ¬(knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤ u i ∧
        u i < knotExponent g g.shortLimit)

private theorem enlargedCell_compact (g : DS6.Grid) {J k : ℕ} (j : FineCell J k) :
    IsCompact (enlargedCell g j) := by
  have hLower : IsClosed {u : Fin k → ℝ | ∀ i, (g.exponent : ℝ) ≤ u i} := by
    have h : IsClosed (⋂ i : Fin k, {u : Fin k → ℝ | (g.exponent : ℝ) ≤ u i}) :=
      isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    convert h using 1
    ext u
    simp
  have hClosed : IsClosed (closedTypes g k) :=
    isClosed_monotone.inter ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).inter hLower)
  let l (i : Fin k) := fineLo J (j i) - 2 / J
  let r (i : Fin k) := fineHi J (j i) + 2 / J
  have he : enlargedCell g j = Set.Icc l r ∩ closedTypes g k := by
    ext u
    change (_ ∧ ∀ i, l i ≤ u i ∧ u i ≤ r i) ↔ ((_ ∧ _) ∧ _)
    rw [forall_and, and_comm]
    rfl
  rw [he]
  exact isCompact_Icc.inter_right hClosed

theorem eventually_trimCovered {g : DS6.Grid} (hg : 0 < g.denominator) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, TrimCovered g J N := by
  let ok (k : ℕ) (j : FineCell J k) (i : Fin k) (N : ℕ) :=
    ∀ u ∈ enlargedCell (guardGrid g) j, ¬cellMarked (guardGrid g) j →
      ¬(knotExponent (trimGrid N g) (trimGrid N g).shortLimit ≤ u i ∧
        u i < knotExponent g g.shortLimit)
  have hEach (k : Fin 8) (j : FineCell J k) (i : Fin k) : ∀ᶠ N in atTop, ok k j i N := by
    by_cases hm : cellMarked (guardGrid g) j
    · exact Eventually.of_forall fun _ _ _ hu => (hu hm).elim
    by_cases hne : (enlargedCell (guardGrid g) j).Nonempty
    · let d (u : Fin k → ℝ) := |u i - knotExponent g g.shortLimit|
      have hcont : Continuous d := ((continuous_apply i).sub continuous_const).abs
      obtain ⟨v, hv, hmin⟩ := (enlargedCell_compact _ j).exists_isMinOn hne hcont.continuousOn
      have hd : 0 < d v := by
        apply abs_pos.mpr
        intro he
        have hG : 0 < (g.denominator : ℝ) := Nat.cast_pos.mpr hg
        have hEq := (eq_div_iff hG.ne').mp (sub_eq_zero.mp he :
          v i = (g.shortLimit : ℝ) / g.denominator)
        let wall : (guardGrid g).Wall k :=
          ⟨({i}, g.shortLimit), by
            apply mem_union_right
            apply mem_image.mpr
            exact ⟨(i, g.shortLimit), mem_product.mpr ⟨mem_univ _, List.mem_toFinset.mpr
              (geometryGrid_singleton_mem _ _)⟩, rfl⟩⟩
        apply hm
        refine ⟨v, hv, wall, ?_⟩
        change (g.denominator : ℝ) * (∑ a ∈ ({i} : Finset (Fin k)), v a) = _
        simpa [wall, mul_comm] using hEq
      obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (1 / d v))
      filter_upwards [eventually_ge_atTop n] with N hN u hu _ hstrip
      have hNr : 0 < (N : ℝ) :=
        zero_lt_one.trans ((le_max_left ..).trans_lt (hn.trans_le (Nat.cast_le.mpr hN)))
      have hSmall : 1 / (N : ℝ) < d v := by
        have hh := (div_lt_iff₀ hd).mp
          ((le_max_right ..).trans_lt (hn.trans_le (Nat.cast_le.mpr hN)))
        exact (div_lt_iff₀ hNr).mpr (by simpa [mul_comm] using hh)
      refine (not_lt_of_ge (show d v ≤ d u from hmin hu)) ?_
      have hdist := trimGrid_loss_le (Nat.cast_pos.mp hNr) hg
      dsimp only [d]
      rw [abs_of_neg (sub_neg.mpr hstrip.2)]
      linarith [hstrip.1]
    · exact Eventually.of_forall fun _ u hu => (hne ⟨u, hu⟩).elim
  have hAll : ∀ᶠ N : ℕ in atTop, ∀ k : Fin 8, ∀ j : FineCell J k, ∀ i : Fin k, ok k j i N :=
    eventually_all.mpr fun k => eventually_all.mpr fun j => eventually_all.mpr fun i => hEach k j i
  filter_upwards [hAll] with N hN k hk j u hu hm i
  exact hN ⟨k, by omega⟩ j i u hu hm

theorem trimScore_eq_of_unmarked {g : DS6.Grid} (hg : 0 < g.denominator)
    {J N k : ℕ} (hN : 0 < N) (hCover : TrimCovered g J N) (hk : k ≤ 7)
    (D : Table) {j : FineCell J k} {u : Fin k → ℝ}
    (hu : u ∈ enlargedCell (guardGrid g) j) (hm : ¬cellMarked (guardGrid g) j) :
    D.score (trimGrid N g) (.composite k u) = D.score g (.composite k u) :=
  trimGrid_score_eq hN hg D u (hCover k hk j u hu hm)

theorem trimMean_error {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    (ht : (1 / 8 : ℚ) < t) (ht' : t < 1 / 7) {J N : ℕ} (hJ : 0 < J) (hN : 0 < N)
    (hCover : TrimCovered g J N) (D : Table) {B : ℝ}
    (hB : ScoreBound (D.score g) B) (hTrim : ScoreBound (D.score (trimGrid N g)) B) :
    |typeMean t (D.score (trimGrid N g)) - typeMean t (D.score g)| ≤
      2 * B * typeMean t (boundaryScore (guardGrid g) J) := by
  let G := guardGrid g
  have hV := guardGrid_valid hg (ht'.le.trans (by norm_num))
  have ht₀ : 0 ≤ (G.exponent : ℝ) := by
    rw [show G.exponent = t from hV.exponent_eq]
    exact_mod_cast (show (0 : ℚ) ≤ t by linarith)
  have hBoundary : TypeBoundedMeasurable (boundaryScore G J) :=
    ⟨1, zero_le_one, fun k _ => ⟨boundaryScore_measurable G J k, fun u => by
      change |(if cellMarked G (fineCellOf J u) then (1 : ℝ) else 0)| ≤ 1
      split_ifs <;> norm_num⟩⟩
  have hh := typeMean_abs_sub_le hV ht ht'
    (ChamberScore.typeBoundedMeasurable (trimGrid_chamberScore hN hg D))
    (ChamberScore.typeBoundedMeasurable (table_chamberScore hg D))
    (TypeBoundedMeasurable.smul hBoundary (2 * B))
    (by simp [Table.score, boundaryScore]) (fun k hk u hu => by
      let v := DS5Plan.closeSlice u
      have hk' : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
      have hClosed : v ∈ closedTypes G (k + 1) := by
        refine ⟨hu.1, DS5Profile.closeAt_sum 1 u, ?_⟩
        rw [show G.exponent = t from hV.exponent_eq]
        exact hu.2
      have hCell : v ∈ enlargedCell G (fineCellOf J v) :=
        mem_enlargedCell_of_close hJ hClosed (closedTypes_coord ht₀ hClosed)
          (fun i => by simp [show 0 ≤ (2 : ℝ) / J by positivity])
      change |D.score (trimGrid N g) (.composite (k + 1) v) - D.score g (.composite (k + 1) v)| ≤
        2 * B * (if cellMarked G (fineCellOf J v) then (1 : ℝ) else 0)
      split_ifs with hm
      · rw [mul_one]
        exact (abs_sub _ _).trans ((add_le_add (hTrim.2.2 _ hk' _) (hB.2.2 _ hk' _)).trans_eq (by ring))
      · rw [trimScore_eq_of_unmarked hg.denominator_pos hN hCover hk' D hCell hm]
        simp)
  simpa only [typeMean_smul] using hh

end

end Goldbach.DS7
