import Mathlib
import Conjectures.Goldbach.DyadicCellShortPrimeFloor

/-!
# Cut `L-goldbach-cut-3b5d730214cde39610e5bf3f`

Premise 2/2 of `L-goldbach-cut-1a9440c032dad8895d89bc0e`: the odd-character
interference budget

`sum over odd x4 in [N / 3, 2N / 3] of (2 w x4 + 2 w (N - x4) - 4) <= (19 / 24) N`

on the dyadic scale `N = 2 ^ x2`, where `w m = log m` for `m` prime and `0` otherwise.

Method.  With `m = floor (N / 3)` every admissible `x4` (and, by the reflection
`x4 |-> N - x4`, also `N - x4`) lies in `Ioc m (2m + 1)`, so both logarithmic
sums are at most the prime weight of that interval, and the reflected sum is
reindexed by the involution.  The prime weight of `Ioc m (2m)` is bounded by
`psi (2m) - psi (m) <= m + m / 100` with the retuned pointwise short-interval
explicit formula (`x ^ (3 / 4) <= h <= x`), and the odd integers of `Ioc m (2m)`
number at least `m / 2`.  The leftover `2m + 1` contributes at most `log (2N)`,
which is absorbed by the slack `(19 / 24 - 17 / 25) N`.

The retuned budgets (`1 / 400` in place of `1 / 16`) are adapted from the
accepted proof of the sibling cut `L-goldbach-cut-18e52fc2df7589fa986d789e`
(`proofs/L-goldbach-cut-18e52fc2df7589fa986d789e/w107-1795924944.lean`), which
uses the same host module `Conjectures.Goldbach.DyadicCellShortPrimeFloor`.
-/

open Filter Finset
open scoped BigOperators Classical Topology

namespace Conjectures.Cuts.Task3b5d730214cde39610e5bf3f_aux

open GoldbachOC103
open Vx V7e V86 V1e V6i

/-! ## Retuned pointwise budget
(adapted from `Conjectures.Cuts.Task18e52fc2df7589fa986d789e_aux`) -/

structure TightBudgets (D L H X : ℝ) : Prop where
  scale_ge_four : 4 ≤ X
  log_ge_one : 1 ≤ Real.log X
  smoothing_ge_one : 1 ≤ X^(2/3 : ℝ)
  smoothing_le_half : X^(2/3 : ℝ) ≤ X/2
  split_ge_two : 2 ≤ X^(5/16 : ℝ)
  split_le_scale : X^(5/16 : ℝ) ≤ X
  low_budget : 2*L/(Real.log X)^4 ≤ 1/400
  high_budget :
    576*H*X^2*(Real.log X)^14/
      (X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2) ≤ X^(3/4 : ℝ)/400
  residual_budget :
    D*(X^(2/3 : ℝ)*Real.log X +
      Real.sqrt X*Real.log X/X^(2/3 : ℝ) +
      X^2*Real.log X/(X^(2/3 : ℝ)*X)) ≤ X^(3/4 : ℝ)/400

theorem eventual_tight_budgets (D L H : ℝ) (hD : 0 ≤ D) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → TightBudgets D L H X := by
  have hd := eventually_power_log_bound (2/3) 1 2 1 0 (by norm_num) (by norm_num)
  have hr := eventually_power_log_bound (2/3) (3/4) (3*D) (1/400) 1
    (by norm_num) (by norm_num)
  have hh := eventually_power_log_bound (17/24) (3/4) (576*H) (1/400) 14
    (by norm_num) (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5/16)).eventually_ge_atTop 2
  have he : ∀ᶠ X : ℝ in atTop, TightBudgets D L H X := by
    filter_upwards [hd, hr, hh, ht, eventually_ge_atTop (4 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (800*L))]
      with X hδ hres hhi hV hX hlog
    have hX1 : 1 ≤ X := by linarith
    have hXp : 0 < X := by linarith
    have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hlog
    have hL800 : 800*L ≤ Real.log X := (le_max_right _ _).trans hlog
    have hLp : 0 < Real.log X := by linarith
    refine ⟨hX, hL1, Real.one_le_rpow hX1 (by norm_num), ?_, hV, ?_, ?_, ?_, ?_⟩
    · have h := hδ.2
      norm_num only [pow_zero, mul_one, Real.rpow_one, one_mul] at h
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by
        simpa only [mul_comm] using h)
    · exact (Real.rpow_le_rpow_of_exponent_le hX1
        (by norm_num : (5/16 : ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
    · apply (div_le_iff₀ (pow_pos hLp 4)).mpr
      have hp : Real.log X ≤ (Real.log X)^4 := by
        simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 4)
      have h2 : 2 * L ≤ (1/400 : ℝ) * Real.log X := by linarith
      calc
        2 * L ≤ (1/400 : ℝ) * Real.log X := h2
        _ ≤ (1/400 : ℝ) * (Real.log X)^4 :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
    · have hid := high_packet_power_identity X hXp
      have heq : 576*H*X^2*(Real.log X)^14/
          (X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2)=
            576*H*X^(17/24 : ℝ)*(Real.log X)^14 := by
        calc
          _ = (576*H)*(X^2/(X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2))*(Real.log X)^14 := by ring
          _ = _ := by rw [hid]
      rw [heq]
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, one_mul] using hhi.2
    · calc
        _ ≤ D*(3*X^(2/3 : ℝ)*Real.log X) :=
          mul_le_mul_of_nonneg_left (smoothing_residual_le X hX1) hD
        _ ≤ X^(3/4 : ℝ)/400 := by
          simpa only [pow_one, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, one_mul]
            using hres.2
  exact eventually_atTop.mp he

theorem tight_principal_window (hzero : ActualZeroWeightBounds) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ h : ℕ,
      X^(3/4 : ℝ) ≤ (h : ℝ) → (h : ℝ) ≤ X →
      ‖V42 h X‖ ≤ (h : ℝ)/100 := by
  obtain ⟨C, hC, Xz, hz⟩ := hzero
  obtain ⟨D, hD, hpoint⟩ := V10s
  obtain ⟨Xb, hb⟩ := eventual_tight_budgets D C C hD.le
  refine ⟨max Xz Xb, ?_⟩
  intro X hX h hlower hupper
  have hbud := hb X ((le_max_right _ _).trans hX)
  have hX4 := hbud.scale_ge_four
  have hXpos : 0 < X := by linarith
  have hδ : 0 < X^(2/3 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hV : 0 < X^(5/16 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨hlo, hcount⟩ := hz X ((le_max_left _ _).trans hX) hX4
    hbud.log_ge_one hbud.split_ge_two hbud.split_le_scale
  let S := V3b X
  let A := S.filter (fun c => |c.val.1.im| ≤ X^(5/16 : ℝ))
  let R := S.filter (fun c => ¬ |c.val.1.im| ≤ X^(5/16 : ℝ))
  let K := C*(Real.log X)^14/(X^(5/16 : ℝ)*Real.sqrt (X^(5/16 : ℝ)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hS : ∀ c ∈ S, |c.val.1.im| ≤ X := by
    intro c hc
    exact (V5l X c).mp hc
  have hlow : (∑ c ∈ A, X^(c.val.1.re-1)) ≤ C/(Real.log X)^4 :=
    hlo A (fun c hc => (mem_filter.mp hc).2)
  have hhigh : ∀ v : ℝ, X^(5/16 : ℝ) ≤ v →
      (∑ c ∈ R.filter (fun c => |c.val.1.im| ≤ v), X^(c.val.1.re-1)) ≤
        K*v*Real.sqrt v := by
    intro v hv
    exact weight_count_clamp R X (X^(5/16 : ℝ)) K v hV hbud.split_le_scale hK hv
      (fun c hc => hS c (mem_filter.mp hc).1) hcount
  have hpacket := smoothed_packet_of_weight_bounds S (fun c => c.val.1)
    X X h (X^(2/3 : ℝ)) (X^(5/16 : ℝ)) (C/(Real.log X)^4) K
    (by linarith) le_rfl (by linarith) hh hupper hδ hbud.smoothing_le_half hV hK
    (fun c _ => c.property.1.1) (fun c _ => c.property.1.2.1.le) hlow hhigh
  have hLowBudget : 2*(h : ℝ)*(C/(Real.log X)^4) ≤ (h : ℝ)/400 := by
    calc
      _ = (h : ℝ)*(2*C/(Real.log X)^4) := by ring
      _ ≤ (h : ℝ)*(1/400) := mul_le_mul_of_nonneg_left hbud.low_budget hh
      _ = _ := by ring
  have hHighBudget : 576*X^2*K/(X^(2/3 : ℝ)*Real.sqrt (X^(5/16 : ℝ))) ≤
      (h : ℝ)/400 := by
    dsimp only [K]
    rw [high_coefficient_normalization C X (X^(5/16 : ℝ)) (X^(2/3 : ℝ)) hV hδ]
    exact hbud.high_budget.trans (div_le_div_of_nonneg_right hlower (by norm_num))
  have hPacketBudget :
      ‖V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
        (X^(2/3 : ℝ)) X‖ ≤ (h : ℝ)/200 := by
    linarith
  have hres := hpoint X X (X^(2/3 : ℝ)) X h hX4
    ⟨le_rfl, by linarith⟩ hupper hbud.smoothing_ge_one hbud.smoothing_le_half
    (by linarith)
  have hResidualBudget :
      ‖V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ ≤ (h : ℝ)/400 := by
    exact hres.trans (hbud.residual_budget.trans
      (div_le_div_of_nonneg_right hlower (by norm_num)))
  have hnorm : ‖V42 h X‖ ≤
      ‖V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ +
      ‖V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ := by
    simpa only [add_sub_cancel_right] using
      norm_sub_le (V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X)
        (V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X)
  linarith

theorem uniform_nat_window_tight :
    ∃ M : ℕ, ∀ x h : ℕ, M ≤ x →
      (x : ℝ)^(3/4 : ℝ) ≤ (h : ℝ) → h ≤ x →
      ‖V42 h (x : ℝ)‖ ≤ (h : ℝ)/100 := by
  obtain ⟨X₀, hX₀⟩ := tight_principal_window actual_zero_weight_bounds
  obtain ⟨M, hM⟩ := exists_nat_ge X₀
  refine ⟨M, ?_⟩
  intro x h hx hlower hupper
  exact hX₀ x (hM.trans (by exact_mod_cast hx)) h hlower (by exact_mod_cast hupper)

theorem tight_psi_window :
    ∃ M : ℕ, ∀ x h : ℕ, M ≤ x →
      (x : ℝ)^(3/4 : ℝ) ≤ (h : ℝ) → h ≤ x →
      |(Chebyshev.psi ((x : ℝ) + (h : ℝ)) - Chebyshev.psi (x : ℝ)) - (h : ℝ)| ≤
        (h : ℝ)/100 := by
  obtain ⟨M, hM⟩ := uniform_nat_window_tight
  refine ⟨M, fun x h hx hl hu => ?_⟩
  rw [← GoldbachR11WindowBridge.norm_actual_principal_window_eq_abs_psi]
  exact hM x h hx hl hu

/-! ## Prime logarithmic weight -/

noncomputable def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

theorem w_nonneg (p : ℕ) : 0 ≤ w p := by
  dsimp [w]
  split_ifs with h
  · refine Real.log_nonneg ?_
    have h2 : 2 ≤ p := h.two_le
    exact_mod_cast (by omega : 1 ≤ p)
  · norm_num

theorem w_le_mangoldt (p : ℕ) : w p ≤ (ArithmeticFunction.vonMangoldt p : ℝ) := by
  dsimp [w]
  by_cases hp : Nat.Prime p
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime]
  · simp [hp]

/-! ## Integer bookkeeping on the central third -/

/-- An integer `x` with `N ≤ 3x ≤ 2N` lies in `Ioc (N / 3) (2 * (N / 3) + 1)`. -/
lemma mem_interval {N x : ℕ} (h3 : ¬ 3 ∣ N) (hlo : N ≤ 3 * x) (hhi : 3 * x ≤ 2 * N) :
    N / 3 < x ∧ x ≤ 2 * (N / 3) + 1 := by
  have hdm := Nat.div_add_mod N 3
  have hmod := Nat.mod_lt N (by norm_num : (0 : ℕ) < 3)
  have hne : 3 * x ≠ N := by
    intro h
    exact h3 (by rw [← h]; exact dvd_mul_right 3 x)
  refine ⟨?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    omega
  · omega

lemma le_of_mem {N x : ℕ} (h3 : ¬ 3 ∣ N) (hlo : N ≤ 3 * x) (hhi : 3 * x ≤ 2 * N) :
    x ≤ N := by
  have hb := (mem_interval h3 hlo hhi).2
  have hdm := Nat.div_add_mod N 3
  have hmod := Nat.mod_lt N (by norm_num : (0 : ℕ) < 3)
  omega

/-- The reflection `x ↦ N - x` keeps the central third. -/
lemma sub_mem_interval {N x : ℕ} (h3 : ¬ 3 ∣ N) (hlo : N ≤ 3 * x) (hhi : 3 * x ≤ 2 * N) :
    N / 3 < N - x ∧ N - x ≤ 2 * (N / 3) + 1 := by
  have hmul : 3 * (N - x) = 3 * N - 3 * x := Nat.mul_sub 3 N x
  have h1 : N ≤ 3 * (N - x) := by omega
  have h2 : 3 * (N - x) ≤ 2 * N := by omega
  exact mem_interval h3 h1 h2

/-- At least `m / 2` odd integers sit in `Ioc m (2m)`. -/
lemma card_odd_Ioc (m : ℕ) :
    m / 2 ≤ ((Finset.Ioc m (2 * m)).filter (fun x => x % 2 = 1)).card := by
  have hdm := Nat.div_add_mod m 2
  have hmod := Nat.mod_lt m (by norm_num : (0 : ℕ) < 2)
  have hinj : Function.Injective (fun j : ℕ => m + 1 + m % 2 + 2 * j) := by
    intro a b h
    dsimp only at h
    omega
  have hsub : (Finset.range (m / 2)).image (fun j : ℕ => m + 1 + m % 2 + 2 * j) ⊆
      (Finset.Ioc m (2 * m)).filter (fun x => x % 2 = 1) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  calc m / 2 = ((Finset.range (m / 2)).image
        (fun j : ℕ => m + 1 + m % 2 + 2 * j)).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-- The odd integers of `Ioc (N / 3) (2 * (N / 3))` are admissible. -/
lemma odd_Ioc_subset {N x : ℕ} (h3 : ¬ 3 ∣ N)
    (hx : x ∈ (Finset.Ioc (N / 3) (2 * (N / 3))).filter (fun x => x % 2 = 1)) :
    x ∈ (Finset.range (N + 1)).filter
      (fun x => N ≤ 3 * x ∧ 3 * x ≤ 2 * N ∧ x % 2 = 1) := by
  have hdm := Nat.div_add_mod N 3
  have hmod := Nat.mod_lt N (by norm_num : (0 : ℕ) < 3)
  have h1 : N / 3 < x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1
  have h2 : x ≤ 2 * (N / 3) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).2
  have h3x : x % 2 = 1 := (Finset.mem_filter.mp hx).2
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end Conjectures.Cuts.Task3b5d730214cde39610e5bf3f_aux

open Conjectures.Cuts.Task3b5d730214cde39610e5bf3f_aux

theorem Conjectures.Cuts.Task3b5d730214cde39610e5bf3f :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ∑ x4 ∈ Finset.range ((2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x4 ∧ (3 : ℕ) * x4 ≤ (2 : ℕ) * (2 : ℕ) ^ x2 ∧ x4 % (2 : ℕ) = (1 : ℕ), ((((2 : ℝ) * if Nat.Prime x4 then Real.log ↑x4 else (0 : ℝ)) + (2 : ℝ) * if Nat.Prime ((2 : ℕ) ^ x2 - x4) then Real.log ↑((2 : ℕ) ^ x2 - x4) else (0 : ℝ)) - (4 : ℝ)) ≤ (19 / 24 : ℝ) * (2 : ℝ) ^ x2 := by
  obtain ⟨M, hwin⟩ := tight_psi_window
  refine ⟨max (M + 2) 64, ?_⟩
  intro x2 hx2
  have hx2M : M + 2 ≤ x2 := (Nat.le_max_left _ _).trans hx2
  have hx2_64 : 64 ≤ x2 := (Nat.le_max_right _ _).trans hx2
  set N : ℕ := (2 : ℕ) ^ x2
  have hN64 : (2 : ℕ) ^ 64 ≤ N := pow_le_pow_right' (by decide) hx2_64
  have hNbig : 3 ≤ N := by
    have : (3 : ℕ) ≤ 2 ^ 64 := by decide
    omega
  have hN3 : ¬ 3 ∣ N := by
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow h
    exact absurd this (by decide)
  have hM3 : M * 3 ≤ N := by
    calc M * 3 ≤ M * 4 := by omega
      _ ≤ 2 ^ M * 4 := Nat.mul_le_mul_right 4 (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2 ^ (M + 2) := by rw [pow_add]; ring
      _ ≤ N := pow_le_pow_right' (by decide) (by omega)
  have hMle : M ≤ N / 3 := (Nat.le_div_iff_mul_le (by norm_num)).mpr hM3
  set m : ℕ := N / 3
  change (∑ x4 ∈ (Finset.range (N + 1)).filter
      (fun x4 => N ≤ 3 * x4 ∧ 3 * x4 ≤ 2 * N ∧ x4 % 2 = 1),
      (2 * w x4 + 2 * w (N - x4) - 4)) ≤ (19 / 24 : ℝ) * (2 : ℝ) ^ x2
  set T : Finset ℕ := (Finset.range (N + 1)).filter
      (fun x4 => N ≤ 3 * x4 ∧ 3 * x4 ≤ 2 * N ∧ x4 % 2 = 1)
  -- membership in the central third
  have hmem : ∀ x ∈ T, x ∈ Finset.Ioc m (2 * m + 1) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hb := mem_interval hN3 hx'.1 hx'.2.1
    exact Finset.mem_Ioc.mpr hb
  have hmem' : ∀ x ∈ T, N - x ∈ Finset.Ioc m (2 * m + 1) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hb := sub_mem_interval hN3 hx'.1 hx'.2.1
    exact Finset.mem_Ioc.mpr hb
  have hle : ∀ x ∈ T, x ≤ N := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact le_of_mem hN3 hx'.1 hx'.2.1
  -- the two logarithmic sums
  have hsum1 : (∑ x ∈ T, w x) ≤ ∑ y ∈ Finset.Ioc m (2 * m + 1), w y :=
    Finset.sum_le_sum_of_subset_of_nonneg hmem (fun i _ _ => w_nonneg i)
  have hsum2 : (∑ x ∈ T, w (N - x)) ≤ ∑ y ∈ Finset.Ioc m (2 * m + 1), w y := by
    have hinj : Set.InjOn (fun x : ℕ => N - x) (↑T) := by
      intro x hx y hy hxy
      have hxN := hle x hx
      have hyN := hle y hy
      dsimp only at hxy
      omega
    have himg : (∑ x ∈ T, w (N - x)) = ∑ y ∈ T.image (fun x : ℕ => N - x), w y := by
      rw [Finset.sum_image hinj]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => w_nonneg i)
    rw [Finset.image_subset_iff]
    exact hmem'
  -- split off the top element
  have hIoc : (∑ y ∈ Finset.Ioc m (2 * m + 1), w y) =
      (∑ p ∈ Finset.Ioc m (2 * m), w p) + w (2 * m + 1) := by
    have hset : Finset.Ioc m (2 * m + 1) = insert (2 * m + 1) (Finset.Ioc m (2 * m)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    ring
  -- the short-interval prime weight
  have hm1 : 1 ≤ m := by
    have : 3 * 1 ≤ N := by omega
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr this
  have hpow : ((m : ℝ))^(3/4 : ℝ) ≤ (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hpsi := hwin m m hMle hpow le_rfl
  have hpsi' : (∑ n ∈ Finset.Ioc m (2 * m), (ArithmeticFunction.vonMangoldt n : ℝ)) =
      Chebyshev.psi ((m : ℝ) + (m : ℝ)) - Chebyshev.psi (m : ℝ) := by
    have h := GoldbachPrimeBridge.psi_nat_add_sub m m
    rw [show m + m = 2 * m by omega] at h
    exact h.symm
  have hprime : (∑ p ∈ Finset.Ioc m (2 * m), w p) ≤ (m : ℝ) + (m : ℝ) / 100 := by
    calc (∑ p ∈ Finset.Ioc m (2 * m), w p)
        ≤ ∑ n ∈ Finset.Ioc m (2 * m), (ArithmeticFunction.vonMangoldt n : ℝ) :=
          Finset.sum_le_sum (fun p _ => w_le_mangoldt p)
      _ = Chebyshev.psi ((m : ℝ) + (m : ℝ)) - Chebyshev.psi (m : ℝ) := hpsi'
      _ ≤ (m : ℝ) + (m : ℝ) / 100 := by
          have := (abs_le.mp hpsi).2
          linarith
  have hwtop : w (2 * m + 1) ≤ Real.log (2 * (N : ℝ)) := by
    dsimp [w]
    split_ifs with h
    · exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * N))
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  -- the count of admissible odd integers
  have hcard : m / 2 ≤ T.card := by
    refine le_trans (card_odd_Ioc m) (Finset.card_le_card ?_)
    intro x hx
    exact odd_Ioc_subset hN3 hx
  -- assemble
  have hsplit : (∑ x ∈ T, (2 * w x + 2 * w (N - x) - (4 : ℝ))) =
      2 * (∑ x ∈ T, w x) + 2 * (∑ x ∈ T, w (N - x)) - 4 * (T.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hNcast : (N : ℝ) = (2 : ℝ) ^ x2 := by
    show (((2 : ℕ) ^ x2 : ℕ) : ℝ) = (2 : ℝ) ^ x2
    rw [Nat.cast_pow]
    norm_num
  have hml : (m : ℝ) ≤ (N : ℝ) / 3 := by
    have h : m * 3 ≤ N := Nat.div_mul_le_self N 3
    have h' : (m : ℝ) * 3 ≤ (N : ℝ) := by exact_mod_cast h
    linarith
  have hlog : Real.log (2 * (N : ℝ)) ≤ 6 + (N : ℝ) / 64 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ) / 128)
    have h2 : Real.log (2 * (N : ℝ)) = Real.log (2 * (N : ℝ) / 128) + Real.log 128 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1
      field_simp
    have h3 : Real.log 128 = 7 * Real.log 2 := by
      have : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hNreal : (1000 : ℝ) ≤ (N : ℝ) := by
    have : (1000 : ℕ) ≤ N := by
      have : (1000 : ℕ) ≤ 2 ^ 64 := by decide
      omega
    exact_mod_cast this
  have hcard' : (m : ℝ) / 2 - 1 / 2 ≤ (T.card : ℝ) := by
    have h1 : ((m / 2 : ℕ) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    have hdm := Nat.div_add_mod m 2
    have hmod := Nat.mod_lt m (by norm_num : (0 : ℕ) < 2)
    have h2 : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
    linarith
  rw [hsplit]
  rw [hNcast] at hwtop hml hlog hNreal
  linarith [hsum1, hsum2, hIoc, hprime, hwtop, hcard', hml, hlog, hNreal]
