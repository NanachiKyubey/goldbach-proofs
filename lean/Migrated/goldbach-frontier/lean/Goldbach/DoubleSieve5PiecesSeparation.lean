import Goldbach.DoubleSieve5Defs
import Goldbach.SieveRangePiecesAuxModes
import Batteries.Tactic.OpenPrivate

/-! Exact discrete Fourier expansions of the integer interval and least-prime tests. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace DS5Pieces

open private modes modes_norm modes_invert weights_sum
  from Goldbach.PowerSavingBoxesAuxModes
open private mode_pos modes_log least_le phi_eq_cmp from Goldbach.SieveRangePiecesAuxModes

/-- The interval `(lo,hi]` restricted to the short dyad, including the empty interval. -/
def windowMode (N lo hi j : ℕ) : ℂ :=
  modes (U_N N) (min (max lo hi) (2 * N)) j - modes (U_N N) (min lo (2 * N)) j

def windowPhase (N j s : ℕ) : ℂ := e ((j : ℝ) * s / U_N N)

theorem windowMode_bound {N lo hi j : ℕ} (hj : j < U_N N) :
    ‖windowMode N lo hi j‖ ≤ 2 * modeWeight N j := by
  unfold windowMode
  rw [two_mul (modeWeight N j)]
  exact (norm_sub_le _ _).trans
    (add_le_add
      (modes_norm ps_interval_geom_of N (min (max lo hi) (2 * N)) j
        (Nat.lt_succ_of_le (min_le_right _ _)) hj)
      (modes_norm ps_interval_geom_of N (min lo (2 * N)) j
        (Nat.lt_succ_of_le (min_le_right _ _)) hj))

theorem windowMode_invert {N lo hi s : ℕ} (hs : s ≤ 2 * N) :
    (if lo < s ∧ s ≤ hi then (1 : ℂ) else 0) =
      ∑ j ∈ range (U_N N), windowMode N lo hi j * windowPhase N j s := by
  have hN : 0 < U_N N := by unfold U_N; omega
  have hsu : s < U_N N := by unfold U_N; omega
  simp only [windowMode, windowPhase, sub_mul, sum_sub_distrib,
    modes_invert _ _ _ hN (show min (max lo hi) (2 * N) < U_N N by unfold U_N; omega) hsu,
    modes_invert _ _ _ hN (show min lo (2 * N) < U_N N by unfold U_N; omega) hsu, le_min_iff,
    hs, and_true]
  by_cases hlo : s ≤ lo
  · simp [hlo, hlo.trans (le_max_left _ _), not_lt_of_ge hlo]
  · have hmax : s ≤ max lo hi ↔ s ≤ hi := by omega
    simp [hlo, hmax, lt_of_not_ge hlo]

theorem modeWeight_pos {N j : ℕ} (hj : j < U_N N) : 0 < modeWeight N j :=
  mode_pos _ _ hj.le

theorem windowMode_mass {X N : ℕ} (hX : 3 ≤ X) (hN : N ≤ Y X) :
    (∑ j ∈ range (U_N N), modeWeight N j) ≤ 12 * L X := by
  apply (weights_sum N).trans (modes_log hX ?_ ?_)
  · unfold U_N
    omega
  · unfold U_N srCmpMod
    omega

theorem comparisonMode_mass {X : ℕ} (hX : 3 ≤ X) :
    (∑ j ∈ range (srCmpMod X), ‖srCmpCoeff X j‖) ≤ 12 * L X :=
  ((sr_compare_modes_of X hX).1).trans (modes_log hX (by unfold srCmpMod; omega) le_rfl)

theorem least_le_bound {X n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y X) :
    srLeast X n ≤ Y X + 1 := least_le hn hnY

theorem rough_eq_compare {X n z : ℕ} (hn : 1 ≤ n) (hz : z ≤ Y X + 1) :
    (srPhi z n : ℂ) = if z ≤ srLeast X n then 1 else 0 := phi_eq_cmp hn hz

/-- The two frequency indices are common to all long-side tuples. -/
theorem window_compare_expansion {X N lo hi q r s : ℕ} (hX : 3 ≤ X)
    (hs : s ≤ 2 * N) (hq : q ≤ Y X + 1) (hr : r ≤ Y X + 1) :
    (if lo < s ∧ s ≤ hi ∧ r ≤ q then (1 : ℂ) else 0) =
      ∑ j ∈ range (U_N N), ∑ h ∈ range (srCmpMod X),
        (windowMode N lo hi j * srPhase X h q) *
          (windowPhase N j s * (starRingEnd ℂ) (srPhase X h r)) * srCmpCoeff X h := by
  calc
    _ = (if lo < s ∧ s ≤ hi then (1 : ℂ) else 0) * (if r ≤ q then 1 else 0) := by
      by_cases h₁ : lo < s ∧ s ≤ hi <;> by_cases h₂ : r ≤ q <;> simp [h₁, h₂]
    _ = _ := by
      rw [windowMode_invert hs, (sr_compare_modes_of X hX).2 _ _ hq hr, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun h _ => by ring

end DS5Pieces

open DS5Pieces

theorem ds5_separated_modes : DS5Plan.separation := by
  refine ⟨288, by norm_num, ?_⟩
  intro X lo hi r q hX hq hr
  let N := Y X
  let I := Fin (U_N N) × Fin (srCmpMod X)
  let c : I → ℂ := fun i => (2 * modeWeight N i.1 : ℝ) * srCmpCoeff X i.2
  let a : I → ℕ → ℂ := fun i k =>
    windowMode N (lo k) (hi k) i.1 / (2 * modeWeight N i.1 : ℝ) * srPhase X i.2 (q k)
  let b : I → ℕ → ℂ := fun i s =>
    windowPhase N i.1 s * (starRingEnd ℂ) (srPhase X i.2 (r s))
  let f := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, c ∘ f, a ∘ f, b ∘ f, ?_, ?_, ?_⟩
  · change (∑ i, ‖c (f i)‖) ≤ _
    rw [f.sum_comp (fun i => ‖c i‖)]
    have hL := SieveRangePieces.one_le_L hX
    calc
      _ = 2 * (∑ j ∈ range (U_N N), modeWeight N j) *
          (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) := by
        rw [Fintype.sum_prod_type]
        calc
          _ = ∑ j : Fin (U_N N), (2 * modeWeight N j) *
              (∑ h : Fin (srCmpMod X), ‖srCmpCoeff X h‖) := by
            refine sum_congr rfl fun j _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun h _ => ?_
            have hw : 0 < 2 * modeWeight N (j : ℕ) :=
              mul_pos (by norm_num) (modeWeight_pos j.isLt)
            dsimp only [c]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
          _ = _ := by
            rw [← sum_mul, ← mul_sum, Fin.sum_univ_eq_sum_range (fun j => modeWeight N j),
              Fin.sum_univ_eq_sum_range (fun h => ‖srCmpCoeff X h‖)]
      _ ≤ (2 * (12 * L X)) * (12 * L X) := by
        apply mul_le_mul _ (comparisonMode_mass hX) (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_left (windowMode_mass hX (show N ≤ Y X from le_rfl))
          (by norm_num)
      _ = _ := by ring
  · intro i n
    have hw : 0 < 2 * modeWeight N (f i).1 :=
      mul_pos (by norm_num) (modeWeight_pos (f i).1.isLt)
    constructor
    · change ‖windowMode N (lo n) (hi n) (f i).1 /
          ((2 * modeWeight N (f i).1 : ℝ) : ℂ) * srPhase X (f i).2 (q n)‖ ≤ 1
      rw [norm_mul, show ‖srPhase X (f i).2 (q n)‖ = 1 by simp [srPhase, Exc.norm_e],
        mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, div_le_iff₀ hw,
        one_mul]
      exact windowMode_bound (f i).1.isLt
    · simp [b, windowPhase, srPhase, Exc.norm_e]
  · intro s k hs hk
    change _ = ∑ i, c (f i) * a (f i) k * b (f i) s
    rw [f.sum_comp (fun i => c i * a i k * b i s)]
    rw [window_compare_expansion hX (by omega : s ≤ 2 * N) (hq k hk).2.2 (hr s hs)]
    simp only [I, Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun h _ => ?_
    dsimp only [c, a, b]
    have hw : (↑(2 * modeWeight N (j : ℕ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) (modeWeight_pos j.isLt)).ne'
    field_simp [hw]

end
end Goldbach
