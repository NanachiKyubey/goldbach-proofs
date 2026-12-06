import Goldbach.DoubleSieve6PiecesWeights
import Goldbach.DoubleSieve6PiecesEstimates

/-! Freezing changes only the relative gates of the bare two-prefix term.
Walls at zero or at least one need no exceptional set on proper divisors. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open scoped Classical

noncomputable section

def movingWalls (g : Grid) : Finset ℝ :=
  (((g.shortLimit :: (g.primeKnots ++ g.sideKnots)).toFinset).image (knotExponent g)).filter
    fun γ => 0 < γ ∧ γ < 1

theorem movingWalls_lt_one (g : Grid) : ∃ β < (1 : ℝ),
    ∀ γ ∈ movingWalls g, 0 < γ ∧ γ ≤ β := by
  let S := insert (0 : ℝ) (movingWalls g)
  have hne : S.Nonempty := insert_nonempty _ _
  refine ⟨S.max' hne, ?_, fun γ hγ => ⟨(mem_filter.mp hγ).2.1, le_max' S γ (mem_insert_of_mem hγ)⟩⟩
  rcases mem_insert.mp (max'_mem S hne) with he | hm
  · rw [he]
    norm_num
  · exact (mem_filter.mp hm).2.2

private theorem frozen_knot {g : Grid} (hH : 0 < g.denominator) {b X n d : ℕ}
    {ξ lo hi : ℝ} (hX : 3 ≤ X) (hn : n ∈ Icc 1 (Y X)) (hd : d ∈ n.divisors)
    (hlo : x X / 16 ≤ lo) (hhi : hi ≤ 4 * x X) (hnI : (n : ℝ) ∈ Set.Ioc lo hi)
    (hwidth : hi - lo ≤ x X ^ (1 - ξ)) (hlo1 : 1 < lo) (hdlo : (d : ℝ) < lo)
    (hb : b ∈ g.shortLimit :: (g.primeKnots ++ g.sideKnots))
    (hoff : ∀ γ ∈ movingWalls g, n ∉ wall X γ ξ 1) :
    ((b : ℝ) ≤ g.denominator * relative n d) ↔
      (b : ℝ) ≤ g.denominator * relative lo d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (mem_Icc.mp hn).1
  have hn1 := hlo1.trans hnI.1
  rw [knot_le_iff g hH hn1 hd0, knot_le_iff g hH hlo1 hd0]
  let γ := knotExponent g b
  have hγ : 0 ≤ γ := by unfold γ knotExponent; positivity
  rcases eq_or_lt_of_le hγ with he | hpos
  · simp only [← show γ = knotExponent g b from rfl, ← he, Real.rpow_zero]
  · by_cases hγ1 : γ < 1
    · have hmem : γ ∈ movingWalls g :=
        mem_filter.mpr ⟨mem_image.mpr ⟨b, List.mem_toFinset.mpr hb, rfl⟩, hpos, hγ1⟩
      exact (frozen_cut_iff_off_wall hX hpos hn hd hlo hhi hnI
        (by simpa using hwidth) (hoff γ hmem)).1
    · have hl : lo ≤ lo ^ γ :=
        (Real.rpow_one lo).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le hlo1.le (le_of_not_gt hγ1))
      have hr : (n : ℝ) ≤ (n : ℝ) ^ γ :=
        (Real.rpow_one (n : ℝ)).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le hn1.le (le_of_not_gt hγ1))
      exact iff_of_false (not_le_of_gt ((hdlo.trans hnI.1).trans_le hr))
        (not_le_of_gt (hdlo.trans_le hl))

private theorem frozen_bin (g : Grid) (knots : List ℕ) (n : ℕ) (lo : ℝ) (d : ℕ)
    (h : ∀ b ∈ knots, ((b : ℝ) ≤ g.denominator * relative n d) ↔
      (b : ℝ) ≤ g.denominator * relative lo d) :
    g.bin knots (relative n d) = g.bin knots (relative lo d) := by
  rw [bin_eq_filter, bin_eq_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro b hb
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using h b hb

theorem pairedColumn_frozen {g : Grid} (hH : 0 < g.denominator) (D : Table)
    {X n p u v : ℕ} {ξ lo hi : ℝ} (hX : 3 ≤ X) (hn : n ∈ Icc 1 (Y X)) (hp : p.Prime)
    (hprod : p * u * v = n) (hlo : x X / 16 ≤ lo) (hhi : hi ≤ 4 * x X)
    (hnI : (n : ℝ) ∈ Set.Ioc lo hi) (hwidth : hi - lo ≤ x X ^ (1 - ξ))
    (hlo1 : 1 < lo) (hnlo : (n : ℝ) < 2 * lo)
    (hoff : ∀ γ ∈ movingWalls g, n ∉ wall X γ ξ 1) :
    pairedColumn g D n p u v = pairedColumn g D lo p u v := by
  by_cases huv : 1 < u ∧ 1 < v
  · have htest (d a b : ℕ) (ha : 1 < a) (hb : 0 < b) (hprod' : d * a * b = n) :
        ∀ q ∈ g.shortLimit :: (g.primeKnots ++ g.sideKnots),
          ((q : ℝ) ≤ g.denominator * relative n d) ↔
            (q : ℝ) ≤ g.denominator * relative lo d := by
      have hd : d ∈ n.divisors := Nat.mem_divisors.mpr
        ⟨⟨a * b, by rw [← hprod', Nat.mul_assoc]⟩, (show 0 < n from (mem_Icc.mp hn).1).ne'⟩
      have h2 : 2 * d ≤ n := by
        rw [← hprod', Nat.mul_assoc, Nat.mul_comm 2 d]
        exact Nat.mul_le_mul_left _ (ha.trans_le (Nat.le_mul_of_pos_right _ hb))
      have h2' : 2 * (d : ℝ) ≤ n := by exact_mod_cast h2
      exact fun q hq => frozen_knot hH hX hn hd hlo hhi hnI hwidth hlo1 (by linarith) hq hoff
    have hprime := htest p u (v : ℕ) huv.1 (Nat.zero_lt_one.trans huv.2) hprod
    have hleft := htest u p v hp.one_lt (Nat.zero_lt_one.trans huv.2)
      (by rw [Nat.mul_comm u p, hprod])
    have hright := htest v p u hp.one_lt (Nat.zero_lt_one.trans huv.1)
      (by rw [← hprod]; ac_rfl)
    have hcut : below g g.shortLimit n p ↔ below g g.shortLimit lo p := by
      simpa only [below, not_le] using not_congr (hprime g.shortLimit (List.mem_cons_self ..))
    have hcell : g.primeCell (relative n p) = g.primeCell (relative lo p) := by
      unfold Grid.primeCell
      rw [frozen_bin _ _ _ _ _ (fun b hb => hprime b (by simp only [List.mem_cons, List.mem_append]; tauto))]
    have hl : g.bin g.sideKnots (relative n u) = g.bin g.sideKnots (relative lo u) :=
      frozen_bin _ _ _ _ _ (fun b hb => hleft b (by simp only [List.mem_cons, List.mem_append]; tauto))
    have hr : g.bin g.sideKnots (relative n v) = g.bin g.sideKnots (relative lo v) :=
      frozen_bin _ _ _ _ _ (fun b hb => hright b (by simp only [List.mem_cons, List.mem_append]; tauto))
    simp only [pairedColumn, splitMark, hcut, hcell, hl, hr]
  · have h₁ : ¬(below g g.shortLimit n p ∧ 1 < u ∧ 1 < v) := fun h => huv h.2
    have h₂ : ¬(below g g.shortLimit lo p ∧ 1 < u ∧ 1 < v) := fun h => huv h.2
    simp only [pairedColumn, h₁, h₂, if_false]

/-- The DS5 mesh clipped to the exact original support. Each selected product
lies in the original sharp interval, including at mesh boundaries. -/
theorem clipped_freezing_mesh {X : ℕ} (hX : 3 ≤ X) {lo hi ξ : ℝ} (hξ : 0 < ξ)
    (hlo : x X / 8 ≤ lo) (hhi : hi ≤ 2 * x X) (hI : lo ≤ hi) :
    ∃ (N : ℕ) (ends : Fin N → ℝ × ℝ), (N : ℝ) ≤ 3 * x X ^ ξ ∧
      (∀ j, lo ≤ (ends j).1 ∧ (ends j).2 ≤ hi ∧
        (ends j).2 - (ends j).1 ≤ x X ^ (1 - ξ)) ∧
      ∀ n : ℝ, n ∈ Set.Ioc lo hi ↔ ∃! j : Fin N, n ∈ Set.Ioc (ends j).1 (ends j).2 := by
  obtain ⟨N, raw, hN, hBounds, hcover⟩ := freezing_mesh hX hξ hlo hhi hI
  let ends (j : Fin N) := (max lo (raw j).1, min hi (raw j).2)
  refine ⟨N, ends, hN, fun j => ⟨le_max_left _ _, min_le_left _ _, ?_⟩, ?_⟩
  · exact (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans (hBounds j).2.2
  · intro n
    constructor
    · intro hn
      have he (j : Fin N) : n ∈ Set.Ioc (ends j).1 (ends j).2 ↔
          n ∈ Set.Ioc (raw j).1 (raw j).2 := by
        simp [ends, hn.1, hn.2]
      simpa only [he] using (hcover n).mp hn
    · rintro ⟨j, hj, _⟩
      exact ⟨(le_max_left _ _).trans_lt hj.1, hj.2.trans (min_le_left _ _)⟩

end

end Goldbach.DS6.Pieces
