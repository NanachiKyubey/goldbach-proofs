import Mathlib
import Conjectures.Goldbach.DyadicCellShortPrimeFloor

/-!
# Long-window first moment: `X ^ 3 ≤ H ^ 4`

Cut `L-goldbach-cut-4b8e16fbfec01f662d32d918` (route `exceptions`).

For `n : ℕ` let `r n = #{k ∈ Icc 1 (log₂ n) | n - 2 ^ k prime}`.  We prove that for
`X ≥ X₀` and `H` with `X ^ 3 ≤ H ^ 4` and `H ≤ X`,

  `13 * H ≤ 10 * ∑ n ∈ Ico X (X + H) with Odd n, r n`.

Since `r n` counts the pairs `(p, k)` with `p` an odd prime, `k ≥ 1` and `p + 2 ^ k = n`,
the sum is the number of pairs `(p, k)` with `p + 2 ^ k ∈ [X, X + H)`, i.e.

  `∑ k ∈ Icc 1 K, #{p ∈ Ico (X - 2 ^ k) (X + H - 2 ^ k) | p prime}`

for every `K` with `2 ^ K ≤ X`.  Each inner count is a prime count in a window of
length `H ≥ X ^ (3/4)`, so it is at least `(1 - 1/100) H / log (X + H)`, and there are
`K ≥ (10/7) log X - 2` admissible shifts `k`.  As `(10/7)·(99/100)/log 2 = 1.4142 > 1.3`
the first-moment bound follows for `log X ≥ 100`.

The only analytic input is the short-interval prime number theorem at exponent `3/4`
with an arbitrarily small relative error.  It is obtained here from the accepted
community module `Conjectures.Goldbach.DyadicCellShortPrimeFloor`: the public assembly
`GoldbachOC103.actual_principal_window_of_zero_weights` is re-run below with the budget
constants `1/16` replaced by an arbitrary `ε`, which is possible because the module
exposes the polynomial budgets (`GoldbachOC103.eventually_power_log_bound`) and the
structural budget fields separately.  Everything else (global PNT, `ψ - θ`) is Mathlib.

Adapted from `Conjectures.Goldbach.DynBlockFirstMass` (theta window count, relative PNT)
and from the public assembly of `Conjectures.Goldbach.DyadicCellShortPrimeFloor`.
-/

section
noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace Conjectures.Cuts.Task4b8e16fbfec01f662d32d918_aux

open GoldbachOC103 Vx V7e V86 V1e V6i

/-! ## Short-interval `ψ` with an arbitrary relative error -/

theorem principal_window_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ h : ℕ,
      X^(3/4 : ℝ) ≤ (h : ℝ) → (h : ℝ) ≤ X → ‖V42 h X‖ ≤ ε * (h : ℝ) := by
  obtain ⟨C, hC, Xz, hz⟩ := actual_zero_weight_bounds
  obtain ⟨D, hD, hpoint⟩ := V10s
  obtain ⟨Xb, hb⟩ := eventual_pointwise_budgets D C C hD.le
  have hlowE : ∀ᶠ X : ℝ in atTop, 2*C/(Real.log X)^4 ≤ ε/8 := by
    have hlog : ∀ᶠ X : ℝ in atTop, max 1 (16*C/ε) ≤ Real.log X :=
      Real.tendsto_log_atTop.eventually_ge_atTop _
    filter_upwards [hlog] with X hX
    have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hX
    have hL2 : 16*C/ε ≤ Real.log X := (le_max_right _ _).trans hX
    have hL4 : 0 < (Real.log X)^4 := by positivity
    rw [div_le_iff₀ hL4]
    have hp4 : Real.log X ≤ (Real.log X)^4 := by
      simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 4)
    have h8 : 16*C ≤ ε * Real.log X := by
      have := mul_le_mul_of_nonneg_left hL2 hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    nlinarith
  have hhighE := eventually_power_log_bound (17/24) (3/4) (576*C) (ε/8) 14
    (by norm_num) (by positivity)
  have hresE := eventually_power_log_bound (2/3) (3/4) (3*D) (ε/4) 1
    (by norm_num) (by positivity)
  have hE : ∀ᶠ X : ℝ in atTop,
      (2*C/(Real.log X)^4 ≤ ε/8) ∧
      (576*C*X^(17/24:ℝ)*(Real.log X)^14 ≤ (ε/8)*X^(3/4:ℝ)) ∧
      (3*D*X^(2/3:ℝ)*Real.log X ≤ (ε/4)*X^(3/4:ℝ)) := by
    filter_upwards [hlowE, hhighE, hresE] with X h1 h2 h3
    exact ⟨h1, h2.2, by simpa using h3.2⟩
  obtain ⟨Xe, hXe⟩ := eventually_atTop.mp hE
  refine ⟨max (max Xz Xb) Xe, ?_⟩
  intro X hX h hlower hupper
  have hXz : Xz ≤ X := (le_max_left Xz Xb).trans ((le_max_left _ _).trans hX)
  have hXb : Xb ≤ X := (le_max_right Xz Xb).trans ((le_max_left _ _).trans hX)
  have hXe' := hXe X ((le_max_right _ _).trans hX)
  obtain ⟨hE1, hE2, hE3⟩ := hXe'
  have hbud := hb X hXb
  have hX4 := hbud.scale_ge_four
  have hXpos : 0 < X := by linarith
  have hδ : 0 < X^(2/3 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hV : 0 < X^(5/16 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨hlo, hcount⟩ := hz X hXz hX4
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
  have hLowBudget : 2*(h : ℝ)*(C/(Real.log X)^4) ≤ ε*(h : ℝ)/8 := by
    calc
      _ = (h : ℝ)*(2*C/(Real.log X)^4) := by ring
      _ ≤ (h : ℝ)*(ε/8) := mul_le_mul_of_nonneg_left hE1 hh
      _ = ε*(h : ℝ)/8 := by ring
  have hHighBudget : 576*X^2*K/(X^(2/3 : ℝ)*Real.sqrt (X^(5/16 : ℝ))) ≤
      ε*(h : ℝ)/8 := by
    dsimp only [K]
    rw [high_coefficient_normalization C X (X^(5/16 : ℝ)) (X^(2/3 : ℝ)) hV hδ]
    have hid := high_packet_power_identity X hXpos
    have heq : 576*C*X^2*(Real.log X)^14/(X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2) =
        576*C*X^(17/24 : ℝ)*(Real.log X)^14 := by
      calc
        _ = (576*C*(Real.log X)^14)*
            (X^2/(X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2)) := by ring
        _ = (576*C*(Real.log X)^14)*X^(17/24 : ℝ) := by rw [hid]
        _ = _ := by ring
    rw [heq]
    have hstep : (ε/8)*X^(3/4 : ℝ) ≤ (ε/8)*(h : ℝ) :=
      mul_le_mul_of_nonneg_left hlower (by positivity)
    linarith
  have hPacketBudget :
      ‖V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
        (X^(2/3 : ℝ)) X‖ ≤ ε*(h : ℝ)/4 := by
    linarith
  have hres := hpoint X X (X^(2/3 : ℝ)) X h hX4
    ⟨le_rfl, by linarith⟩ hupper hbud.smoothing_ge_one hbud.smoothing_le_half
    (by linarith)
  have hResidualBudget :
      ‖V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ ≤ ε*(h : ℝ)/4 := by
    refine hres.trans ?_
    calc
      _ ≤ D*(3*X^(2/3 : ℝ)*Real.log X) :=
        mul_le_mul_of_nonneg_left (smoothing_residual_le X (by linarith)) hD.le
      _ ≤ (ε/4)*X^(3/4 : ℝ) := by linarith [hE3]
      _ ≤ (ε/4)*(h : ℝ) := mul_le_mul_of_nonneg_left hlower (by positivity)
      _ = ε*(h : ℝ)/4 := by ring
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
  have hεh : 0 ≤ ε * (h : ℝ) := mul_nonneg hε.le hh
  linarith

theorem psi_window_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ x h : ℕ, M ≤ x → (x:ℝ)^(3/4:ℝ) ≤ (h:ℝ) → h ≤ x →
      |Chebyshev.psi ((x:ℝ) + (h:ℝ)) - Chebyshev.psi (x:ℝ) - (h:ℝ)| ≤ ε * (h:ℝ) := by
  obtain ⟨X₀, hX₀⟩ := principal_window_eps ε hε
  obtain ⟨M, hM⟩ := exists_nat_ge X₀
  refine ⟨M, ?_⟩
  intro x h hx hlow hup
  rw [← GoldbachR11WindowBridge.norm_actual_principal_window_eq_abs_psi]
  exact hX₀ (x:ℝ) (hM.trans (by exact_mod_cast hx)) h hlow (by exact_mod_cast hup)

/-! ## From `ψ` to `θ` -/

/-- The prime number theorem in relative form. -/
theorem theta_rel (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      (1 - δ) * (n:ℝ) ≤ Chebyshev.theta (n:ℝ) ∧
        Chebyshev.theta (n:ℝ) ≤ (1 + δ) * (n:ℝ) := by
  have limN : Tendsto (fun n : ℕ ↦ Chebyshev.theta n / (n : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  apply Filter.eventually_atTop.mp
  filter_upwards [limN.eventually_const_lt (show 1 - δ < 1 by linarith),
    limN.eventually_lt_const (show (1:ℝ) < 1 + δ by linarith),
    eventually_ge_atTop (1 : ℕ)] with n hlo hhi hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨(le_div_iff₀ hn').mp hlo.le, (div_le_iff₀ hn').mp hhi.le⟩

lemma rpow_three_quarters_le {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hxh : x^3 ≤ h^4) :
    x^(3/4:ℝ) ≤ h := by
  calc
    x^(3/4:ℝ) = (x^3)^(1/4:ℝ) := by
      rw [← Real.rpow_natCast_mul hx]
      norm_num
    _ ≤ (h^4)^(1/4:ℝ) := Real.rpow_le_rpow (by positivity) hxh (by norm_num)
    _ = h := by
      rw [← Real.rpow_natCast_mul hh]
      norm_num

/-- Short-interval lower bound for `θ` at exponent `3/4`, with an arbitrary relative
error `ε`.  For `h ≥ x` the statement is the (global) prime number theorem. -/
theorem theta_window_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ x h : ℕ, M ≤ x → (x:ℝ)^3 ≤ (h:ℝ)^4 →
      (1 - ε) * (h:ℝ) ≤ Chebyshev.theta ((x + h : ℕ) : ℝ) - Chebyshev.theta (x : ℝ) := by
  obtain ⟨M₁, hM₁⟩ := psi_window_eps (ε/4) (by positivity)
  obtain ⟨M₂, hM₂⟩ := theta_rel (ε/4) (by positivity)
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC' : ∀ t : ℝ, Chebyshev.psi t - Chebyshev.theta t ≤ C' * Real.sqrt t := fun t =>
    (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg t))
  obtain ⟨M₃, hM₃⟩ := exists_nat_ge (max 4 ((8*C'^6)^2/((ε/4)^12)))
  refine ⟨max (max M₁ M₂) M₃, ?_, ?_⟩
  · have : (4:ℝ) ≤ M₃ := (le_max_left _ _).trans hM₃
    have : (4:ℕ) ≤ M₃ := by exact_mod_cast this
    omega
  · intro x h hx hx3h4
    have hM1 : M₁ ≤ x := (le_max_left M₁ M₂).trans ((le_max_left _ _).trans hx)
    have hM2 : M₂ ≤ x := (le_max_right M₁ M₂).trans ((le_max_left _ _).trans hx)
    have hM3 : M₃ ≤ x := (le_max_right _ _).trans hx
    have hM3ge : max 4 ((8*C'^6)^2/((ε/4)^12)) ≤ (M₃:ℝ) := hM₃
    have h4 : (4:ℝ) ≤ M₃ := (le_max_left _ _).trans hM3ge
    have hM4 : (4:ℕ) ≤ M₃ := by exact_mod_cast h4
    have hx4 : (4:ℕ) ≤ x := hM4.trans hM3
    have hxp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hhp : (0:ℝ) ≤ h := Nat.cast_nonneg h
    have hcast : ((x + h : ℕ) : ℝ) = (x:ℝ) + (h:ℝ) := by push_cast; ring
    rw [hcast]
    by_cases hle : h ≤ x
    · -- short window: short-interval PNT plus the prime-power error
      have hrpow : (x:ℝ)^(3/4:ℝ) ≤ (h:ℝ) :=
        rpow_three_quarters_le hxp.le hhp hx3h4
      have hpsi := hM₁ x h hM1 hrpow hle
      have hlow : (1 - ε/4) * (h:ℝ) ≤
          Chebyshev.psi ((x:ℝ) + (h:ℝ)) - Chebyshev.psi (x:ℝ) := by
        have := (abs_le.mp hpsi).1; linarith
      have hpp := hC' ((x:ℝ) + (h:ℝ))
      have hth : Chebyshev.theta (x:ℝ) ≤ Chebyshev.psi (x:ℝ) := Chebyshev.theta_le_psi _
      have hmain : (1 - ε/4) * (h:ℝ) - C' * Real.sqrt ((x:ℝ) + (h:ℝ)) ≤
          Chebyshev.theta ((x:ℝ) + (h:ℝ)) - Chebyshev.theta (x:ℝ) := by linarith
      -- the prime-power error is `o(h)` because `h ≥ x^(3/4)`
      have hM3c : (M₃:ℝ)^3 ≤ (h:ℝ)^4 := by
        have h1 : (M₃:ℝ)^3 ≤ (x:ℝ)^3 := by exact_mod_cast (Nat.pow_le_pow_left hM3 3)
        linarith
      have hA : (8*C'^6)^2 ≤ (ε/4)^12 * (M₃:ℝ)^3 := by
        have h1 : (8*C'^6)^2/((ε/4)^12) ≤ (M₃:ℝ) := (le_max_right _ _).trans hM3ge
        have hpos : (0:ℝ) < (ε/4)^12 := by positivity
        have h2 : (8*C'^6)^2 ≤ ((ε/4)^12) * (M₃:ℝ) := by
          have := mul_le_mul_of_nonneg_left h1 hpos.le
          rwa [mul_div_cancel₀ _ hpos.ne'] at this
        have h3 : (M₃:ℝ) ≤ (M₃:ℝ)^3 := by
          have : (1:ℝ) ≤ (M₃:ℝ) := by
            have : (4:ℝ) ≤ M₃ := h4
            linarith
          simpa using pow_le_pow_right₀ this (by norm_num : (1:ℕ) ≤ 3)
        calc
          (8*C'^6)^2 ≤ (ε/4)^12 * (M₃:ℝ) := h2
          _ ≤ (ε/4)^12 * (M₃:ℝ)^3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      have hB : 8*C'^6 ≤ (ε/4)^6 * (h:ℝ)^2 := by
        have h1 : (8*C'^6)^2 ≤ (ε/4)^12 * (h:ℝ)^4 := by
          have := mul_le_mul_of_nonneg_left hM3c (by positivity : (0:ℝ) ≤ (ε/4)^12)
          linarith
        have h2 : (8*C'^6)^2 ≤ ((ε/4)^6 * (h:ℝ)^2)^2 := by linarith [h1]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp h2
      have hC2 : 2*C'^2*(x:ℝ) ≤ (ε/4)^2 * (h:ℝ)^2 := by
        have hcube : (2*C'^2*(x:ℝ))^3 ≤ ((ε/4)^2*(h:ℝ)^2)^3 := by
          have e1 : (2*C'^2*(x:ℝ))^3 = 8*C'^6*(x:ℝ)^3 := by ring
          have e2 : ((ε/4)^2*(h:ℝ)^2)^3 = (ε/4)^6*(h:ℝ)^2*(h:ℝ)^4 := by ring
          rw [e1, e2]
          have := mul_le_mul_of_nonneg_left hx3h4 (by positivity : (0:ℝ) ≤ 8*C'^6)
          have := mul_le_mul_of_nonneg_right hB (by positivity : (0:ℝ) ≤ (h:ℝ)^4)
          linarith
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity)
          (by norm_num : (3:ℕ) ≠ 0)).mp hcube
      have hsum : C'^2 * ((x:ℝ) + (h:ℝ)) ≤ (ε/4)^2 * (h:ℝ)^2 := by
        have hxh : (x:ℝ) + (h:ℝ) ≤ 2*(x:ℝ) := by exact_mod_cast (show x + h ≤ 2*x by omega)
        have : C'^2 * ((x:ℝ) + (h:ℝ)) ≤ C'^2 * (2*(x:ℝ)) :=
          mul_le_mul_of_nonneg_left hxh (by positivity)
        linarith
      have hkey : C' * Real.sqrt ((x:ℝ) + (h:ℝ)) ≤ (ε/4) * (h:ℝ) := by
        have h1 : C' * Real.sqrt ((x:ℝ) + (h:ℝ)) =
            Real.sqrt (C'^2 * ((x:ℝ) + (h:ℝ))) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC'0]
        have h2 : (ε/4) * (h:ℝ) = Real.sqrt ((ε/4)^2 * (h:ℝ)^2) := by
          have he0 : 0 ≤ ε/4 := by positivity
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he0, Real.sqrt_sq hhp]
        rw [h1, h2]
        exact Real.sqrt_le_sqrt hsum
      have hεh : 0 ≤ ε * (h:ℝ) := mul_nonneg hε.le hhp
      linarith
    · -- long window: the global prime number theorem
      push_neg at hle
      have h1 := (hM₂ (x + h) (hM2.trans (Nat.le_add_right x h))).1
      push_cast at h1
      have h2 := (hM₂ x hM2).2
      have hxh : (x:ℝ) ≤ (h:ℝ) := by exact_mod_cast hle.le
      have hεh : 0 ≤ ε * (h:ℝ) := mul_nonneg hε.le hhp
      have hεx : (ε/4) * (2*(x:ℝ) + (h:ℝ)) ≤ (ε/4) * (3*(h:ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith

/-! ## Counting primes in a window -/

lemma theta_diff_Ico (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Chebyshev.theta ((b-1 : ℕ) : ℝ) - Chebyshev.theta ((a-1 : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, Real.log (p:ℝ) := by
  have expand (n : ℕ) : Chebyshev.theta (n : ℝ) =
      ∑ p ∈ Ioc 0 n, (if p.Prime then Real.log (p:ℝ) else 0) := by
    simp [Chebyshev.theta, sum_filter]
  have hunion : Ioc 0 (a-1) ∪ Ioc (a-1) (b-1) = Ioc 0 (b-1) :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by omega)
  have hdisj : Disjoint (Ioc 0 (a-1)) (Ioc (a-1) (b-1)) :=
    Finset.Ioc_disjoint_Ioc_of_le (a := 0) (b := a-1) (c := a-1) (d := b-1) le_rfl
  have hsplit := Finset.sum_union (f := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0)
    hdisj
  rw [hunion] at hsplit
  have hIco : Ioc (a-1) (b-1) = Finset.Ico a b := by
    ext p
    simp only [mem_Ioc, mem_Ico]
    omega
  have h1 : Chebyshev.theta ((b-1 : ℕ) : ℝ) - Chebyshev.theta ((a-1 : ℕ) : ℝ) =
      ∑ p ∈ Ioc (a-1) (b-1), (if p.Prime then Real.log (p:ℝ) else 0) := by
    rw [expand, expand, hsplit]
    ring
  rw [h1, hIco, sum_filter]

lemma card_Ico_prime (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Chebyshev.theta ((b-1 : ℕ) : ℝ) - Chebyshev.theta ((a-1 : ℕ) : ℝ) ≤
      (((Finset.Ico a b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := by
  rw [theta_diff_Ico a b ha hab]
  calc
    ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, Real.log (p:ℝ)
      ≤ ∑ _p ∈ (Finset.Ico a b).filter Nat.Prime, Real.log (b : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hprange, hpprime⟩ := mem_filter.mp hp
        exact Real.log_le_log (by exact_mod_cast hpprime.pos)
          (by exact_mod_cast (mem_Ico.mp hprange).2.le)
    _ = _ := by simp

/-! ## The first-moment count -/

/-- The Goldbach-type representation count of the frozen statement. -/
def rep (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (Nat.log 2 n)).filter (fun k => Nat.Prime (n - 2^k))).card

theorem aux_main :
    ∃ x2 : ℕ, ∀ x3 x4 : ℕ, x2 ≤ x3 → x3 ≤ x4^(2:ℕ) → x4 ≤ x3 → x3^(3:ℕ) ≤ x4^(4:ℕ) →
      13 * x4 ≤ 10 * ∑ n ∈ (Finset.Ico x3 (x3 + x4)).filter Odd, rep n := by
  obtain ⟨M, hM4, hM⟩ := theta_window_lower (1/100) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (Real.exp 100) ((M:ℝ)^2 + 1))
  refine ⟨N₀, ?_⟩
  intro X H hX _ hHX hcube
  have hN₀X : (N₀:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hXexp : Real.exp 100 ≤ (X:ℝ) := (le_max_left _ _).trans (hN₀.trans hN₀X)
  have hXM : (M:ℝ)^2 + 1 ≤ (X:ℝ) := (le_max_right _ _).trans (hN₀.trans hN₀X)
  have hℓ : 100 ≤ Real.log (X:ℝ) := by
    rw [← Real.log_exp 100]
    exact Real.log_le_log (Real.exp_pos 100) hXexp
  have hX2 : (2:ℕ) ≤ X := by
    have h1 : (2:ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    have h2 : Real.exp 1 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    have h3 : (2:ℝ) ≤ (X:ℝ) := (h1.trans h2).trans hXexp
    exact_mod_cast h3
  have hX5 : 5 ≤ X := by
    have h1 : (4:ℝ) < Real.exp 2 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_two]
    have h2 : Real.exp 2 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    have h3 : (4:ℝ) < (X:ℝ) := lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hXexp
    exact_mod_cast h3
  have hXc : (X:ℝ)^3 ≤ (H:ℝ)^4 := by exact_mod_cast hcube
  have hHp : (0:ℝ) ≤ (H:ℝ) := Nat.cast_nonneg H
  have hXp : (0:ℝ) ≤ (X:ℝ) := Nat.cast_nonneg X
  -- the admissible shifts
  set K := Nat.log 2 X - 1
  have hlog1 : 1 ≤ Nat.log 2 X := Nat.log_pos (by norm_num) hX2
  have hK1 : Nat.log 2 X = K + 1 := by omega
  have hpowK : 2^K * 2 ≤ X := by
    have h1 : 2^(K+1) ≤ X := by
      rw [← hK1]
      exact Nat.pow_log_le_self 2 (by omega)
    have h2 : 2^(K+1) = 2^K * 2 := by ring
    omega
  have hpow : ∀ k ≤ K, 2^k ≤ X / 2 := by
    intro k hk
    have h1 : 2^k ≤ 2^K := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hKreal : (10/7 : ℝ) * Real.log (X:ℝ) - 2 ≤ (K:ℝ) := by
    have hfl : (Nat.log 2 X : ℝ) = ((⌊Real.logb 2 (X:ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast (Real.natFloor_logb_natCast 2 X).symm
    have hfloor : Real.logb 2 (X:ℝ) - 1 ≤ ((⌊Real.logb 2 (X:ℝ)⌋₊ : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (Real.logb 2 (X:ℝ))
      push_cast at this
      linarith
    have hlogb : Real.logb 2 (X:ℝ) = Real.log (X:ℝ) / Real.log 2 := rfl
    have hℓ0 : 0 ≤ Real.log (X:ℝ) := by linarith
    have hlog2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : Real.log (X:ℝ) / 0.7 ≤ Real.log (X:ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_left hℓ0 hlog2pos hlog2
    have hKcast : (K:ℝ) + 1 = (Nat.log 2 X : ℝ) := by
      rw [hK1]; push_cast; ring
    have h7 : (0:ℝ) < 0.7 := by norm_num
    have : Real.log (X:ℝ) / 0.7 = (10/7) * Real.log (X:ℝ) := by
      rw [div_eq_iff h7.ne']; ring
    linarith
  -- the pair counting
  let P := (Finset.Ico X (X + H)).filter Odd
  let T := (Finset.Icc 1 K).sigma
    (fun k => (Finset.Ico (X - 2^k) (X + H - 2^k)).filter Nat.Prime)
  let U := P.sigma
    (fun n => (Finset.Icc 1 (Nat.log 2 n)).filter (fun k => Nat.Prime (n - 2^k)))
  have hS : ∑ n ∈ P, rep n = U.card := by
    rw [Finset.card_sigma]
    rfl
  have hT : T.card = ∑ k ∈ Finset.Icc 1 K,
      ((Finset.Ico (X - 2^k) (X + H - 2^k)).filter Nat.Prime).card := by
    rw [Finset.card_sigma]
  have hinj : T.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn
      (fun z : Σ _ : ℕ, ℕ => (⟨z.2 + 2^z.1, z.1⟩ : Σ _ : ℕ, ℕ))
    · intro z hz
      obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hpr, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      obtain ⟨hp1, hp2⟩ := Finset.mem_Ico.mp hpr
      have h2khalf : 2^z.1 ≤ X / 2 := hpow z.1 hkK
      have h2k : 2^z.1 ≤ X := by omega
      have h2kH : 2^z.1 ≤ X + H := by omega
      have hk2 : 2 ≤ 2^z.1 := by
        have : 2^1 ≤ 2^z.1 := Nat.pow_le_pow_right (by norm_num) hk1
        norm_num at this
        exact this
      have hsub : X - 2^z.1 + 2^z.1 = X := Nat.sub_add_cancel h2k
      have hsubH : X + H - 2^z.1 + 2^z.1 = X + H := Nat.sub_add_cancel h2kH
      have hpbig : 2 < z.2 := by omega
      apply Finset.mem_sigma.mpr
      refine ⟨?_, ?_⟩
      · apply Finset.mem_filter.mpr
        dsimp only
        refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        have hpodd : Odd z.2 := hpp.odd_of_ne_two (by omega)
        have hev : Even (2^z.1) :=
          Even.pow_of_ne_zero (by decide : Even 2) (by omega)
        exact hpodd.add_even hev
      · apply Finset.mem_filter.mpr
        dsimp only
        refine ⟨Finset.mem_Icc.mpr ⟨hk1, ?_⟩, ?_⟩
        · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
        · have : z.2 + 2^z.1 - 2^z.1 = z.2 := by omega
          rw [this]
          exact hpp
    · intro z _ v _ he
      cases z with
      | mk z1 z2 =>
      cases v with
      | mk v1 v2 =>
        have h1 : z2 + 2^z1 = v2 + 2^v1 := congrArg Sigma.fst he
        have h2 : z1 = v1 := congrArg Sigma.snd he
        subst h2
        have hz2 : z2 = v2 := by omega
        subst hz2
        rfl
  -- each admissible shift contributes a full window of primes
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (99/100 : ℝ) * (H:ℝ) / Real.log ((X:ℝ) + (H:ℝ)) ≤
        (((Finset.Ico (X - 2^k) (X + H - 2^k)).filter Nat.Prime).card : ℝ) := by
    intro k hk
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    have h2k : 2^k ≤ X / 2 := hpow k hkK
    have h2kX : 2^k ≤ X := by omega
    set a := X - 2^k
    have ha_def : a = X - 2^k := rfl
    have ha1 : 1 ≤ a := by
      have h2 : 2 ≤ 2^k := by
        have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk1
        norm_num at this
        exact this
      omega
    have haX : a ≤ X := Nat.sub_le X (2^k)
    have haeq : X + H - 2^k = a + H := by omega
    have haH : a + H ≤ X + H := by omega
    have hsub : a - 1 + H = a + H - 1 := by omega
    have hMle : M ≤ a - 1 := by
      have h1 : M^2 + 1 ≤ X := by exact_mod_cast hXM
      have h2 : 2 * M + 2 ≤ M^2 + 1 := by nlinarith [hM4]
      omega
    have hcube : ((a - 1 : ℕ) : ℝ)^3 ≤ (H:ℝ)^4 := by
      have h1 : ((a - 1 : ℕ) : ℝ)^3 ≤ (X:ℝ)^3 := by
        exact_mod_cast (show (a-1)^3 ≤ X^3 by
          have : a - 1 ≤ X := by omega
          exact Nat.pow_le_pow_left this 3)
      linarith
    have hlow := hM (a - 1) H hMle hcube
    have hcard := card_Ico_prime a (a + H) ha1 (by omega)
    have hlog : Real.log ((a + H : ℕ) : ℝ) ≤ Real.log ((X + H : ℕ) : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast (show 0 < a + H by omega)
      · exact_mod_cast haH
    have hlogpos : 0 < Real.log ((X + H : ℕ) : ℝ) := by
      apply Real.log_pos
      exact_mod_cast (show 1 < X + H by omega)
    have hcast' : ((a + H - 1 : ℕ) : ℝ) = ((a - 1 + H : ℕ) : ℝ) := by
      rw [hsub]
    have hlow' : (99/100 : ℝ) * (H:ℝ) ≤
        Chebyshev.theta ((a + H - 1 : ℕ) : ℝ) - Chebyshev.theta ((a - 1 : ℕ) : ℝ) := by
      have := hlow
      rw [← hcast'] at this
      linarith
    have hcard' : Chebyshev.theta ((a + H - 1 : ℕ) : ℝ) - Chebyshev.theta ((a - 1 : ℕ) : ℝ) ≤
        (((Finset.Ico a (a + H)).filter Nat.Prime).card : ℝ) * Real.log ((a + H : ℕ) : ℝ) :=
      hcard
    have hlogle : Real.log ((a + H : ℕ) : ℝ) ≤ Real.log ((X + H : ℕ) : ℝ) := hlog
    have h1 : (99/100 : ℝ) * (H:ℝ) ≤
        (((Finset.Ico a (a + H)).filter Nat.Prime).card : ℝ) *
          Real.log ((X + H : ℕ) : ℝ) := by
      linarith [hcard', mul_le_mul_of_nonneg_left hlogle
        (Nat.cast_nonneg ((Finset.Ico a (a + H)).filter Nat.Prime).card : (0:ℝ) ≤ _)]
    have h2 : (99/100 : ℝ) * (H:ℝ) / Real.log ((X + H : ℕ) : ℝ) ≤
        (((Finset.Ico a (a + H)).filter Nat.Prime).card : ℝ) := by
      rw [div_le_iff₀ hlogpos]
      linarith
    have hIco : Finset.Ico a (a + H) = Finset.Ico (X - 2^k) (X + H - 2^k) := by
      rw [haeq]
    rw [hIco] at h2
    have hXXH : ((X + H : ℕ) : ℝ) = (X:ℝ) + (H:ℝ) := by push_cast; ring
    rw [hXXH] at h2
    exact h2
  have hsum : (K:ℝ) * ((99/100 : ℝ) * (H:ℝ) / Real.log ((X:ℝ) + (H:ℝ))) ≤
      ∑ k ∈ Finset.Icc 1 K,
        (((Finset.Ico (X - 2^k) (X + H - 2^k)).filter Nat.Prime).card : ℝ) := by
    have hK1' : 1 ≤ K := by
      have : (10/7 : ℝ) * Real.log (X:ℝ) - 2 ≤ (K:ℝ) := hKreal
      have : (100:ℝ) ≤ Real.log (X:ℝ) := hℓ
      have hK3 : (140:ℝ) ≤ (K:ℝ) := by linarith
      exact_mod_cast (show (1:ℝ) ≤ (K:ℝ) by linarith)
    calc
      _ = ∑ _k ∈ Finset.Icc 1 K,
          ((99/100 : ℝ) * (H:ℝ) / Real.log ((X:ℝ) + (H:ℝ))) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : (K + 1 - 1 : ℕ) = K := by omega
        rw [this]
      _ ≤ _ := Finset.sum_le_sum hterm
  -- final arithmetic
  have hlogle : Real.log ((X:ℝ) + (H:ℝ)) ≤ Real.log (X:ℝ) + 1 := by
    have h1 : (X:ℝ) + (H:ℝ) ≤ 2 * (X:ℝ) := by exact_mod_cast (show X + H ≤ 2*X by omega)
    have hXpos : (0:ℝ) < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
    have h2 : Real.log ((X:ℝ) + (H:ℝ)) ≤ Real.log (2*(X:ℝ)) :=
      Real.log_le_log (by linarith) h1
    have h3 : Real.log (2*(X:ℝ)) = Real.log (X:ℝ) + Real.log 2 := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      ring
    have h4 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogpos : 0 < Real.log ((X:ℝ) + (H:ℝ)) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < X + H by omega)
  have hdiv : (99/100 : ℝ) * (H:ℝ) / (Real.log (X:ℝ) + 1) ≤
      (99/100 : ℝ) * (H:ℝ) / Real.log ((X:ℝ) + (H:ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hlogle
  have hB : (13:ℝ) * (Real.log (X:ℝ) + 1) ≤ 10 * (K:ℝ) * (99/100) := by
    have h1 : (10/7 : ℝ) * Real.log (X:ℝ) - 2 ≤ (K:ℝ) := hKreal
    have h2 : (100:ℝ) ≤ Real.log (X:ℝ) := hℓ
    nlinarith
  have hC : (13:ℝ) * (H:ℝ) ≤ 10 * (K:ℝ) * ((99/100) * (H:ℝ) / (Real.log (X:ℝ) + 1)) := by
    have hpos : (0:ℝ) < Real.log (X:ℝ) + 1 := by linarith
    have h1 : (13:ℝ) * (Real.log (X:ℝ) + 1) * (H:ℝ) ≤ 10 * (K:ℝ) * (99/100) * (H:ℝ) :=
      mul_le_mul_of_nonneg_right hB hHp
    have hrew : 10 * (K:ℝ) * ((99/100) * (H:ℝ) / (Real.log (X:ℝ) + 1)) =
        (10 * (K:ℝ) * ((99/100) * (H:ℝ))) / (Real.log (X:ℝ) + 1) := by ring
    rw [hrew, le_div_iff₀ hpos]
    linarith
  have hD : (13:ℝ) * (H:ℝ) ≤
      10 * (K:ℝ) * ((99/100 : ℝ) * (H:ℝ) / Real.log ((X:ℝ) + (H:ℝ))) := by
    have hK0 : (0:ℝ) ≤ 10 * (K:ℝ) := by
      have : (10/7 : ℝ) * Real.log (X:ℝ) - 2 ≤ (K:ℝ) := hKreal
      have : (100:ℝ) ≤ Real.log (X:ℝ) := hℓ
      linarith
    have := mul_le_mul_of_nonneg_left hdiv hK0
    linarith
  have hE : (13:ℝ) * (H:ℝ) ≤ 10 * ((∑ n ∈ P, rep n : ℕ) : ℝ) := by
    have h1 : (K:ℝ) * ((99/100 : ℝ) * (H:ℝ) / Real.log ((X:ℝ) + (H:ℝ))) ≤
        (T.card : ℝ) := by
      rw [hT]; exact_mod_cast hsum
    have h2 : (T.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hinj
    have h3 : (U.card : ℝ) = ((∑ n ∈ P, rep n : ℕ) : ℝ) := by
      rw [hS]
    linarith
  exact_mod_cast hE

end Conjectures.Cuts.Task4b8e16fbfec01f662d32d918_aux

end
end

theorem Conjectures.Cuts.Task4b8e16fbfec01f662d32d918 :
    have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x1) | Nat.Prime (x1 - (2 : ℕ) ^ x2)}.card; ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → x3 ^ (3 : ℕ) ≤ x4 ^ (4 : ℕ) → (13 : ℕ) * x4 ≤ (10 : ℕ) * ∑ x9 ∈ Finset.Ico x3 (x3 + x4) with Odd x9, x1 x9 := by
  exact Conjectures.Cuts.Task4b8e16fbfec01f662d32d918_aux.aux_main
