import Goldbach.DoubleSieve5PiecesFreezing
import Goldbach.SieveRangeLevelsAuxFourier

/-! A disjoint mesh of the physical support and a divisor-bounded global error. -/

namespace Goldbach.DS5Pieces
open Finset
open scoped Classical
noncomputable section

/-- Additive intervals of width at most `X^(1-ξ)` give the required mesh on a
fixed-ratio support. The right endpoint is included in exactly one interval. -/
theorem freezing_mesh {X : ℕ} (hX : 3 ≤ X) {lo hi ξ : ℝ} (hξ : 0 < ξ)
    (hlo : x X / 8 ≤ lo) (hhi : hi ≤ 2 * x X) (hlohi : lo ≤ hi) :
    ∃ (N : ℕ) (ends : Fin N → ℝ × ℝ), (N : ℝ) ≤ 3 * x X ^ ξ ∧
      (∀ j, x X / 16 ≤ (ends j).1 ∧ (ends j).2 ≤ 4 * x X ∧
        (ends j).2 - (ends j).1 ≤ x X ^ (1 - ξ)) ∧
      ∀ n : ℝ, n ∈ Set.Ioc lo hi ↔ ∃! j : Fin N, n ∈ Set.Ioc (ends j).1 (ends j).2 := by
  have hx := SieveRangePieces.one_lt_x hX
  have hx0 := zero_lt_one.trans hx
  let W := x X ^ (1 - ξ)
  let N := ⌈(hi - lo) / W⌉₊
  let E : Fin N → ℝ × ℝ := fun j => (lo + (j.val : ℝ) * W, min hi (lo + ((j.val : ℝ) + 1) * W))
  have hW : 0 < W := Real.rpow_pos_of_pos hx0 _
  have hhi0 : 0 ≤ lo := (div_nonneg hx0.le (by norm_num)).trans hlo
  have hN : (N : ℝ) ≤ 3 * x X ^ ξ := by
    have hone : 1 ≤ x X ^ ξ := Real.one_le_rpow hx.le hξ.le
    have hxW : x X / W = x X ^ ξ := by
      dsimp only [W]
      calc
        _ = x X ^ (1 : ℝ) / x X ^ (1 - ξ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hx0, sub_sub_cancel]
    calc
      _ ≤ (hi - lo) / W + 1 := (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hlohi) hW.le)).le
      _ ≤ (2 * x X) / W + 1 := by
        gcongr
        linarith
      _ ≤ _ := by rw [mul_div_assoc, hxW]; linarith
  refine ⟨N, E, hN, ?_, ?_⟩
  · intro j
    change x X / 16 ≤ lo + (j.val : ℝ) * W ∧ min hi (lo + ((j.val : ℝ) + 1) * W) ≤ 4 * x X ∧ _
    have hj : 0 ≤ (j.val : ℝ) * W := by positivity
    refine ⟨by linarith, (min_le_left _ _).trans (by linarith), ?_⟩
    have he := min_le_right hi (lo + ((j.val : ℝ) + 1) * W)
    change min hi (lo + ((j.val : ℝ) + 1) * W) - (lo + (j.val : ℝ) * W) ≤ W
    linarith only [he]
  · intro n
    constructor
    · intro hn
      let t := (n - lo) / W
      let C := ⌈t⌉₊
      have ht : 0 < t := div_pos (sub_pos.mpr hn.1) hW
      have hC : 1 ≤ C := by
        have hC' : t ≤ (C : ℝ) := Nat.le_ceil _
        by_contra! hC
        have h : C = 0 := by omega
        rw [h, Nat.cast_zero] at hC'
        exact ht.not_ge hC'
      have hCN : C ≤ N := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [hn.2]) hW.le)
      let j : Fin N := ⟨C - 1, by omega⟩
      have hleft : ((C - 1 : ℕ) : ℝ) < t := by
        by_contra! h
        exact (show ¬ C ≤ C - 1 by omega) (Nat.ceil_le.mpr h)
      have hright : t ≤ (C : ℝ) := Nat.le_ceil _
      have hends : (C : ℝ) = (j.val : ℝ) + 1 := by
        exact_mod_cast (show C = j.val + 1 by dsimp [j]; omega)
      have hj : n ∈ Set.Ioc (E j).1 (E j).2 := by
        change lo + (j.val : ℝ) * W < n ∧ n ≤ min hi (lo + ((j.val : ℝ) + 1) * W)
        have hl := (lt_div_iff₀ hW).mp hleft
        have hr := (div_le_iff₀ hW).mp hright
        change (↑(C - 1 : ℕ) : ℝ) * W < n - lo at hl
        change n - lo ≤ (C : ℝ) * W at hr
        rw [hends] at hr
        exact ⟨by change lo + (↑(C - 1 : ℕ) : ℝ) * W < n; linarith only [hl],
          le_min hn.2 (by linarith only [hr])⟩
      refine ⟨j, hj, ?_⟩
      intro k hk
      apply Fin.ext
      by_contra hne
      have hnj := hj
      have hnk := hk
      change lo + (j.val : ℝ) * W < n ∧ n ≤ min hi (lo + ((j.val : ℝ) + 1) * W) at hnj
      change lo + (k.val : ℝ) * W < n ∧ n ≤ min hi (lo + ((k.val : ℝ) + 1) * W) at hnk
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show k.val + 1 ≤ j.val by omega)
        have hcap := mul_le_mul_of_nonneg_right hstep hW.le
        linarith only [(le_min_iff.mp hnk.2).2, hnj.1, hcap]
      · have hstep : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val by omega)
        have hcap := mul_le_mul_of_nonneg_right hstep hW.le
        linarith only [(le_min_iff.mp hnj.2).2, hnk.1, hcap]
    · rintro ⟨j, hj, _⟩
      change lo + (j.val : ℝ) * W < n ∧ n ≤ min hi (lo + ((j.val : ℝ) + 1) * W) at hj
      exact ⟨(le_add_of_nonneg_right (by positivity : 0 ≤ (j.val : ℝ) * W)).trans_lt hj.1,
        (le_min_iff.mp hj.2).1⟩

theorem divisor_log_subpower {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (l : ℕ) :
    sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X), C * L X * (n.divisors.card : ℝ) ^ l ≤ x X ^ ε := by
  let ν := ε / (2 * ((l : ℝ) + 1))
  have hν : 0 < ν := by dsimp [ν]; positivity
  obtain ⟨Xd, hXd, hd⟩ := sr_divisor_budget_of ν hν
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of C (ε / 2) 1 (by positivity)
  refine ⟨max Xd Xl, hXd.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hx := SieveRangePieces.one_lt_x (hXd.trans ((le_max_left _ _).trans hX))
  have hx0 := zero_lt_one.trans hx
  have hnX : n ≤ 4 * X := (mem_Icc.mp hn).2.trans (by unfold Y; omega)
  have hh := hd X (by omega) n (mem_Icc.mp hn).1 hnX
  have hh' : C * L X ≤ x X ^ (ε / 2) := by simpa [abs_of_pos hC] using hl X (show Xl ≤ X by omega)
  have hpow : ν * (l : ℝ) ≤ ε / 2 := by
    dsimp [ν]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε]
  calc
    _ ≤ x X ^ (ε / 2) * (x X ^ ν) ^ l :=
      mul_le_mul hh' (pow_le_pow_left₀ (Nat.cast_nonneg _) hh _) (by positivity) (by positivity)
    _ = x X ^ (ε / 2 + ν * l) := by rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hpow])

/-- A single discarded polynomial whose coefficients have already been summed
over all prefix and factorization choices. -/
theorem freezing_error_of_divisor_bound (W : DSWeight) (p : DS5Plan.Params) (G : Finset ℝ)
    {ξ K β C : ℝ} (hξ : 0 < ξ) (hK : 1 ≤ K) (hβ : β < 1)
    (hG : ∀ g ∈ G, 0 < g ∧ g ≤ β) (hC : 0 < C) (l : ℕ)
    (hsupp : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      W X n ≠ 0 → ∃ g ∈ G, n ∈ wall X g ξ K)
    (hcoef : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X),
      |W X n| ≤ C * L X * (n.divisors.card : ℝ) ^ l) :
    DS5Plan.Thin (fun X _ => dsWhat W X) p := by
  apply freezing_error_thin W p G hξ hK hβ hG hsupp
  intro ε hε
  obtain ⟨Xb, hXb, hb⟩ := hcoef
  obtain ⟨Xd, _, hd⟩ := divisor_log_subpower hC hε l
  refine ⟨1, by norm_num, max Xb Xd, hXb.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  rw [one_mul]
  exact (hb X (by omega) n hn).trans (hd X (by omega) n hn)

end
end Goldbach.DS5Pieces
