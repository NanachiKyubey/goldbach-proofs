import Goldbach.DoubleSieve6PiecesFreezing
import Goldbach.DoubleSieve6PiecesPairPrefix

/-! The bare two-prefix piece has one global freezing error. Its bound uses
the full coefficients on the wall support. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open scoped Classical

noncomputable section

theorem prefix_abs_le_of_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (z : ℕ) (D : ℝ) :
    |unstopped z D d| ≤ (n.divisors.card : ℝ) :=
  (abs_unstopped_le_divisors z D d).trans
    (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd)))

theorem pairedUnstoppedAt_abs_le (g : Grid) (D : Table) (hD : D.Valid) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (ref : ℕ → ℕ → ℝ) {X n : ℕ} (hX : 3 ≤ X) (hn : 0 < n) :
    |pairedUnstoppedAt g D p I ref X n| ≤
      2 * coefficientBudget D * L X * (n.divisors.card : ℝ) ^ 4 := by
  have hscale : (1 : ℝ) ≤ D.scale := by exact_mod_cast (show 1 ≤ D.scale from hD)
  have hl : 0 ≤ Real.log (x X) := Real.log_nonneg (SieveRangePieces.one_lt_x hX).le
  have hL := (SieveRangePieces.one_le_L hX).trans' zero_le_one
  have hC := (coefficientBudget_pos D).le
  let z := sr2Z (Y X) p.t
  let U := unstopped z (x X ^ p.r)
  unfold pairedUnstoppedAt
  split_ifs
  · dsimp only
    rw [abs_mul, abs_of_nonneg (div_nonneg hl (Nat.cast_nonneg _))]
    have hb := abs_prime_divisor_sum_le hn
      (fun q u => pairedColumn g D (ref X n) q u (n / q / u) * srPhi z q * (U u * U (n / q / u)))
      (show 0 ≤ 2 * coefficientBudget D * (n.divisors.card : ℝ) ^ 2 by positivity)
      (fun q hq u hu => by
        have hq' := Nat.dvd_of_mem_primeFactors hq
        have hu' := Nat.dvd_of_mem_divisors hu
        have hud := hu'.trans (Nat.div_dvd_of_dvd hq')
        have hvd := (Nat.div_dvd_of_dvd hu').trans (Nat.div_dvd_of_dvd hq')
        simp only [abs_mul]
        calc
          _ ≤ 2 * coefficientBudget D * 1 *
              ((n.divisors.card : ℝ) * (n.divisors.card : ℝ)) := by
            gcongr
            · exact paired_abs_le _ _ _ _ _ _
            · exact DS6.Pieces.phi_abs_le _ _
            · exact prefix_abs_le_of_dvd hn hud _ _
            · exact prefix_abs_le_of_dvd hn hvd _ _
          _ = _ := by ring)
    calc
      _ ≤ L X * ((n.divisors.card : ℝ) ^ 2 *
          (2 * coefficientBudget D * (n.divisors.card : ℝ) ^ 2)) :=
        mul_le_mul ((div_le_self hl hscale).trans (SieveRangePieces.log_x_le_L hX)) hb (abs_nonneg _) hL
      _ = _ := by ring
  · rw [abs_zero]
    positivity

/-- A reference for each output, with the exact clipped interval and its
width available on the support of the weight. -/
def FreezingReference (I : ℕ → ℝ × ℝ) (ref : ℕ → ℕ → ℝ) (ξ : ℝ) : Prop :=
  sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X), outputTest (I X) n →
    ∃ hi : ℝ, x X / 16 ≤ ref X n ∧ hi ≤ 4 * x X ∧ (n : ℝ) ∈ Set.Ioc (ref X n) hi ∧
      hi - ref X n ≤ x X ^ (1 - ξ) ∧ 1 < ref X n ∧ (n : ℝ) < 2 * ref X n

structure OutputMesh (I : ℕ → ℝ × ℝ) (ξ : ℝ) where
  count : ℕ → ℕ
  ends : ∀ X : ℕ, Fin (count X) → ℝ × ℝ
  size : ∀ X, 3 ≤ X → (count X : ℝ) ≤ 3 * x X ^ ξ
  bounds : ∀ X, 3 ≤ X → ∀ j : Fin (count X),
    (I X).1 ≤ (ends X j).1 ∧ (ends X j).2 ≤ (I X).2 ∧
      (ends X j).2 - (ends X j).1 ≤ x X ^ (1 - ξ)
  cover : ∀ X, 3 ≤ X → ∀ a : ℝ, a ∈ Set.Ioc (I X).1 (I X).2 ↔
    ∃! j : Fin (count X), a ∈ Set.Ioc (ends X j).1 (ends X j).2

def OutputMesh.reference {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) (X n : ℕ) : ℝ :=
  if h : ∃ j : Fin (M.count X), (n : ℝ) ∈ Set.Ioc (M.ends X j).1 (M.ends X j).2 then
    (M.ends X h.choose).1 else n

theorem OutputMesh.reference_eq {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ) {X n : ℕ}
    (hX : 3 ≤ X) (j : Fin (M.count X))
    (hI : (n : ℝ) ∈ Set.Ioc (I X).1 (I X).2)
    (hj : (n : ℝ) ∈ Set.Ioc (M.ends X j).1 (M.ends X j).2) :
    M.reference X n = (M.ends X j).1 := by
  have he : ∃ i : Fin (M.count X), (n : ℝ) ∈ Set.Ioc (M.ends X i).1 (M.ends X i).2 := ⟨j, hj⟩
  rw [OutputMesh.reference, dif_pos he]
  obtain ⟨i, _, huniq⟩ := (M.cover X hX n).mp hI
  rw [huniq _ he.choose_spec, huniq _ hj]

theorem choose_output_mesh (I : ℕ → ℝ × ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (hI : ∀ X, 3 ≤ X → x X / 8 ≤ (I X).1 ∧ (I X).1 ≤ (I X).2 ∧ (I X).2 ≤ 2 * x X) :
    Nonempty (OutputMesh I ξ) := by
  have hex (X : ℕ) : ∃ (N : ℕ) (ends : Fin N → ℝ × ℝ), (3 ≤ X → (N : ℝ) ≤ 3 * x X ^ ξ) ∧
      (3 ≤ X → ∀ j, (I X).1 ≤ (ends j).1 ∧ (ends j).2 ≤ (I X).2 ∧
        (ends j).2 - (ends j).1 ≤ x X ^ (1 - ξ)) ∧
      (3 ≤ X → ∀ a : ℝ, a ∈ Set.Ioc (I X).1 (I X).2 ↔
        ∃! j : Fin N, a ∈ Set.Ioc (ends j).1 (ends j).2) := by
    by_cases hX : 3 ≤ X
    · obtain ⟨lo, hle, hi⟩ := hI X hX
      obtain ⟨N, ends, hsize, hBounds, hcover⟩ := clipped_freezing_mesh hX hξ lo hi hle
      exact ⟨N, ends, fun _ => hsize, fun _ => hBounds, fun _ => hcover⟩
    · exact ⟨0, Fin.elim0, fun h => (hX h).elim, fun h => (hX h).elim, fun h => (hX h).elim⟩
  choose N ends hsize hBounds hcover using hex
  exact ⟨⟨N, ends, hsize, hBounds, hcover⟩⟩

theorem OutputMesh.freezingReference {I : ℕ → ℝ × ℝ} {ξ : ℝ} (M : OutputMesh I ξ)
    (hξ : 0 < ξ)
    (hI : ∀ X, 3 ≤ X → x X / 8 ≤ (I X).1 ∧ (I X).2 ≤ 2 * x X) :
    FreezingReference I M.reference ξ := by
  obtain ⟨X₀, hX₀, hwidth⟩ := eventually_scaled_rpow_le 16 (u := 1 - ξ) (v := 1)
    (by linarith)
  refine ⟨max X₀ 16, by omega, ?_⟩
  intro X hX n _ hout
  have hX3 : 3 ≤ X := by omega
  have hX16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast (show 16 ≤ X by omega)
  have hW : x X ^ (1 - ξ) ≤ x X / 16 := by
    have h := hwidth X (show X₀ ≤ X by omega)
    change 16 * x X ^ (1 - ξ) ≤ x X ^ (1 : ℝ) at h
    rw [Real.rpow_one] at h
    linarith only [h]
  have hIn : (n : ℝ) ∈ Set.Ioc (I X).1 (I X).2 := hout.2
  obtain ⟨j, hj, _⟩ := (M.cover X hX3 n).mp hIn
  rw [M.reference_eq hX3 j hIn hj]
  obtain ⟨hlo, hhi, hlen⟩ := M.bounds X hX3 j
  have hlo' := (hI X hX3).1.trans hlo
  have hhi' := hhi.trans (hI X hX3).2
  exact ⟨(M.ends X j).2, by linarith only [hlo', hX16], by linarith only [hhi', hX16], hj,
    hlen, by linarith only [hlo', hX16], by linarith only [hlo', hlen, hW, hj.2, hX16]⟩

def freezingError (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (ref : ℕ → ℕ → ℝ) : DSWeight :=
  fun X n => pairedUnstopped g D p I X n - pairedUnstoppedAt g D p I ref X n

theorem freezingError_thin (g : Grid) (hH : 0 < g.denominator) (D : Table) (hD : D.Valid)
    (p : RangeParams) (I : ℕ → ℝ × ℝ) (ref : ℕ → ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (href : FreezingReference I ref ξ) : Thin (dsWhat (freezingError g D p I ref)) p := by
  obtain ⟨β, hβ, hwalls⟩ := movingWalls_lt_one g
  apply freezing_error_of_divisor_bound _ p (movingWalls g) hξ le_rfl hβ hwalls
    (C := 4 * coefficientBudget D) (by positivity [coefficientBudget_pos D]) 4
  · obtain ⟨X₀, hX₀, hr⟩ := href
    refine ⟨X₀, hX₀, fun X hX n hn hw => ?_⟩
    have hout : outputTest (I X) n := by
      by_contra h
      exact hw (by simp [freezingError, pairedUnstopped, pairedUnstoppedAt, h])
    obtain ⟨hi, hlo, hhi, hnI, hwidth, hr1, hnlo⟩ := hr X hX n hn hout
    by_contra! hoff
    apply hw
    unfold freezingError pairedUnstopped pairedUnstoppedAt
    simp only [if_pos hout]
    apply sub_eq_zero.mpr
    congr 1
    refine sum_congr rfl fun q hq => sum_congr rfl fun u hu => ?_
    have hq' := Nat.dvd_of_mem_primeFactors hq
    have hu' := Nat.dvd_of_mem_divisors hu
    have hprod : q * u * (n / q / u) = n := by
      rw [mul_assoc, Nat.mul_div_cancel' hu', Nat.mul_div_cancel' hq']
    rw [pairedColumn_frozen hH D (hX₀.trans hX) hn (Nat.prime_of_mem_primeFactors hq)
      hprod hlo hhi hnI hwidth hr1 hnlo hoff]
  · refine ⟨3, le_rfl, fun X hX n hn => ?_⟩
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    unfold freezingError pairedUnstopped
    calc
      _ ≤ |pairedUnstoppedAt g D p I (fun _ n => n) X n| +
          |pairedUnstoppedAt g D p I ref X n| := abs_sub _ _
      _ ≤ _ := (add_le_add (pairedUnstoppedAt_abs_le g D hD p I _ hX hn0)
        (pairedUnstoppedAt_abs_le g D hD p I ref hX hn0)).trans_eq (by ring)

end

end Goldbach.DS6.Pieces
