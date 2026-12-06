import Goldbach.DoubleSieveBoxInterface
import Goldbach.DoubleSieveBoxStatement
import Goldbach.DoubleSieveTwist

/-!
# Double sieve, module B: window variance of prime boxes (PLAN §2.6, Steps 1–5)

**The frozen statement `ds_box_window` is false for `3 ≤ X ≤ 181`** (it is not proved here, and
`Goldbach/DoubleSieveDefs.lean` is unchanged). For these `X`, `sr2Z X dsTheta = 2`, so the box
hypothesis `sr2Z ≤ lo i + 1` allows `lo i = 1 + ε`; for the principal character the continuous side
`dsBoxCont` then contains `∫_{1+ε} dt / log t ≥ log (0.01 / ε)`, which is unbounded, while the
count is bounded. Example: `X = 100`, `d = 1`, `h = 1`, `χ = 1`, `lo ≡ 1 + ε`, `hi ≡ 100`; the
term `s = 12` is `(dsBoxCont 13 - dsBoxCont 12)² ≥ (0.37 · log (0.01 / ε) ^ 4)²`.

This file proves the adjusted box-window statement:

* `ds_box_window_fixed` (stated in `Goldbach/DoubleSieveBoxStatement.lean`): the frozen statement
  with the one extra hypothesis `(χ = 1 → ∀ i, 2 ≤ lo i)`;
  `ds_box_window_fixed_of : ds_box_window_fixed`, and
  `ds_box_window_fixed_of_twisted : ds_twisted_prefix → ds_box_window_fixed`;
* `ds_box_window_large_of`: the frozen statement itself for `182 ≤ X` (then `sr2Z ≥ 3` and the
  extra hypothesis is automatic).

In `ds_box_window_fixed_of` the input `ds_twisted_prefix` (module T) is imported and discharged.

Proof: the box is cut at the powers of two (`cut`), `K₀ = Nat.log 2 X + 1` pieces in each
coordinate (`Var_split_le`, five times, cost `K₀^10 ≤ (2L)^10`); a sub-box with an empty piece or
with product of lower endpoints `> 4X` contributes nothing; every other sub-box consists of five
dyadic intervals and is bounded on the six dyadic ranges of `s` by `dyadic_range` and
`range_arith` (`box_range_bound`). Constant: `6144 · CK K`, exponent of `L`: 30.
-/

open Finset

namespace Goldbach.DSBox

noncomputable section

/-! ### Cut points -/

/-- The cut points of the interval `(lo i, hi i]` at the powers of two. -/
def cut (lo hi : Fin 5 → ℝ) (i : Fin 5) (k : ℕ) : ℝ := min (max (lo i) (2 ^ k)) (hi i)

theorem cut_mono (lo hi : Fin 5 → ℝ) (i : Fin 5) : Monotone (cut lo hi i) := by
  intro k k' hkk'
  unfold cut
  exact min_le_min (max_le_max le_rfl (pow_le_pow_right₀ one_le_two hkk')) le_rfl

theorem cut_zero {lo hi : Fin 5 → ℝ} {i : Fin 5} (h1 : 1 ≤ lo i) (h2 : lo i ≤ hi i) :
    cut lo hi i 0 = lo i := by
  unfold cut
  rw [pow_zero, max_eq_left h1, min_eq_left h2]

theorem cut_top {lo hi : Fin 5 → ℝ} {i : Fin 5} {K₀ : ℕ} (h : hi i ≤ 2 ^ K₀) :
    cut lo hi i K₀ = hi i := by
  unfold cut
  exact min_eq_right (h.trans (le_max_right _ _))

theorem lo_le_cut {lo hi : Fin 5 → ℝ} {i : Fin 5} (h2 : lo i ≤ hi i) (k : ℕ) :
    lo i ≤ cut lo hi i k := le_min (le_max_left _ _) h2

theorem cut_le_hi (lo hi : Fin 5 → ℝ) (i : Fin 5) (k : ℕ) : cut lo hi i k ≤ hi i :=
  min_le_right _ _

/-- A nonempty piece lies in a dyadic interval. -/
theorem cut_dyadic {lo hi : Fin 5 → ℝ} {i : Fin 5} {k : ℕ}
    (hlt : cut lo hi i k < cut lo hi i (k + 1)) :
    (2 : ℝ) ^ k ≤ cut lo hi i k ∧ cut lo hi i (k + 1) ≤ 2 * cut lo hi i k := by
  unfold cut at hlt ⊢
  have h2k : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hA : max (lo i) ((2 : ℝ) ^ k) ≤ hi i := by
    by_contra hcon
    rw [not_le] at hcon
    rw [min_eq_right hcon.le] at hlt
    exact absurd (min_le_right _ _) (not_le.mpr hlt)
  rw [min_eq_left hA] at hlt ⊢
  have h1 : (2 : ℝ) ^ k ≤ max (lo i) ((2 : ℝ) ^ k) := le_max_right _ _
  refine ⟨h1, ?_⟩
  have hB : lo i ≤ (2 : ℝ) ^ (k + 1) := by
    by_contra hcon
    rw [not_le] at hcon
    have e1 : max (lo i) ((2 : ℝ) ^ (k + 1)) = lo i := max_eq_left hcon.le
    have e2 : max (lo i) ((2 : ℝ) ^ k) = lo i := max_eq_left (by linarith)
    rw [e1, e2] at hlt
    exact absurd (min_le_left _ _) (not_le.mpr hlt)
  calc min (max (lo i) ((2 : ℝ) ^ (k + 1))) (hi i) ≤ max (lo i) ((2 : ℝ) ^ (k + 1)) :=
        min_le_left _ _
    _ = (2 : ℝ) ^ (k + 1) := max_eq_right hB
    _ = 2 * 2 ^ k := h2k
    _ ≤ 2 * max (lo i) ((2 : ℝ) ^ k) := by linarith

/-! ### Sizes -/

theorem two_le_sr2Z {X : ℕ} (hX : 3 ≤ X) : 2 ≤ sr2Z X dsTheta := by
  unfold sr2Z
  have hx : (1 : ℝ) < x X := by
    unfold x
    exact_mod_cast (by omega : 1 < X)
  have h1 : (1 : ℝ) < x X ^ dsTheta := Real.one_lt_rpow hx (by norm_num [dsTheta])
  have h2 : 1 < ⌈x X ^ dsTheta⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

theorem three_le_sr2Z {X : ℕ} (hX : 182 ≤ X) : 3 ≤ sr2Z X dsTheta := by
  unfold sr2Z
  have h182 : (182 : ℝ) ≤ x X := by
    unfold x
    exact_mod_cast hX
  have h0 : (2 : ℝ) < (182 : ℝ) ^ (2 / 15 : ℝ) := by
    have h1 : ((182 : ℝ) ^ (2 / 15 : ℝ)) ^ (15 : ℕ) = 182 ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    by_contra hcon
    rw [not_lt] at hcon
    have h2 : ((182 : ℝ) ^ (2 / 15 : ℝ)) ^ (15 : ℕ) ≤ 2 ^ (15 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hcon 15
    rw [h1] at h2
    norm_num at h2
  have h1 : (2 : ℝ) < x X ^ dsTheta := by
    unfold dsTheta
    exact h0.trans_le (Real.rpow_le_rpow (by norm_num) h182 (by norm_num))
  have h2 : 2 < ⌈x X ^ dsTheta⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

theorem one_le_L (X : ℕ) (hX : 1 ≤ X) : 1 ≤ L X := by
  unfold L x
  have : (1 : ℝ) ≤ 2 * (X : ℝ) := by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  linarith [Real.log_nonneg this]

theorem natLog_le_L {X : ℕ} (hX : 3 ≤ X) : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 2 * L X := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h1 : (2 : ℝ) ^ Nat.log 2 X ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
    have h := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h
  have hlog2 := log_two_ge
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hn0 : (0 : ℝ) ≤ Nat.log 2 X := Nat.cast_nonneg _
  have h3 : (Nat.log 2 X : ℝ) ≤ 3 / 2 * Real.log X := by nlinarith
  have h4 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log X :=
    Real.log_mul (by norm_num) hX0.ne'
  unfold L x
  rw [h4]
  push_cast
  linarith

theorem bigLog_le_L {X d : ℕ} (hX : 3 ≤ X) (hd : d ≤ X) :
    Real.log (4 * d * x X * (x X ^ 3 + 2)) ≤ 5 * L X := by
  have hx : (3 : ℝ) ≤ x X := by
    unfold x
    exact_mod_cast hX
  have hdx : (d : ℝ) ≤ x X := by
    unfold x
    exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hx3 : (2 : ℝ) ≤ x X ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hx 3]
  have hx0 : (0 : ℝ) < x X := by linarith
  have h1 : 4 * (d : ℝ) * x X * (x X ^ 3 + 2) ≤ (2 * x X) ^ 5 := by
    calc 4 * (d : ℝ) * x X * (x X ^ 3 + 2) ≤ 4 * x X * x X * (2 * x X ^ 3) :=
          mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
      _ = 8 * x X ^ 5 := by ring
      _ ≤ (2 * x X) ^ 5 := by
          have : (0 : ℝ) ≤ x X ^ 5 := by positivity
          nlinarith
  by_cases hd1 : d = 0
  · subst hd1
    have hL := one_le_L X (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.log_zero]
    linarith
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : 0 ≤ Real.log (2 * x X) := Real.log_nonneg (by linarith)
    unfold L
    push_cast at h2
    linarith

/-- The constant of one dyadic box on one dyadic range. -/
def CK (K : ℝ) : ℝ := 21233664 * (1100 * (9 * K + 5)) ^ 10 + 10948608 * 21 ^ 10 + 1276

theorem CK_pos (K : ℝ) : 0 < CK K := by
  unfold CK
  positivity

variable {d : ℕ} [NeZero d]

/-! ### One dyadic box -/

theorem final_arith {g Lp U V : ℝ} (hg : 0 ≤ g) (hLp : 1 ≤ Lp) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (82944 * (g * Lp) + 10948608 * 21 ^ 10 + 1276) * U + 21233664 * (g * Lp) * V ≤
      (21233664 * g + 10948608 * 21 ^ 10 + 1276) * Lp * (U + V) := by
  have hLp0 : 0 ≤ Lp := by linarith
  have p1 : 0 ≤ g * Lp * U := mul_nonneg (mul_nonneg hg hLp0) hU
  have p2 : 0 ≤ (Lp - 1) * U := mul_nonneg (by linarith) hU
  have p3 : 0 ≤ Lp * V := mul_nonneg hLp0 hV
  have hc3 : (0 : ℝ) ≤ 10948608 * 21 ^ 10 + 1276 := by norm_num
  have key : (21233664 * g + 10948608 * 21 ^ 10 + 1276) * Lp * (U + V) -
      ((82944 * (g * Lp) + 10948608 * 21 ^ 10 + 1276) * U + 21233664 * (g * Lp) * V) =
      21150720 * (g * Lp * U) + (10948608 * 21 ^ 10 + 1276) * ((Lp - 1) * U) +
        (10948608 * 21 ^ 10 + 1276) * (Lp * V) := by ring
  rw [← sub_nonneg, key]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) p1) (mul_nonneg hc3 p2))
    (mul_nonneg hc3 p3)

theorem lam_le : ((1 / Real.log 2) ^ 5) ^ 2 ≤ 58 := by
  have hlog2 := log_two_ge
  have h1 : 1 / Real.log 2 ≤ 3 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc ((1 / Real.log 2) ^ 5) ^ 2 = (1 / Real.log 2) ^ 10 := by ring
    _ ≤ (3 / 2) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
    _ ≤ 58 := by norm_num

/-- One box of five dyadic intervals, windows starting in `[Y, 2Y)`, `X/16 ≤ Y ≤ 11X`. -/
theorem box_range_bound {K : ℝ} (hK : 0 < K) (hT : TwistBound K) {X h : ℕ}
    (χ : DirichletCharacter ℂ d) (hX : 3 ≤ X) (hd : d ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X)
    {l : List (ℝ × ℝ)} (hlen : l.length = 5)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧
      (sr2Z X dsTheta : ℝ) / 2 ≤ e.1 ∧ e.1 ≤ x X)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) (hPi : aprod l ≤ 4 * x X) {Y : ℕ} (hY1 : 1 ≤ Y)
    (hYlo : x X ≤ 16 * (Y : ℝ)) (hYhi : (Y : ℝ) ≤ 11 * x X) :
    Var χ l (Finset.Ico Y (2 * Y)) h ≤ CK K * L X ^ 20 *
      (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0)) := by
  have hZ2 : (2 : ℝ) ≤ sr2Z X dsTheta := by exact_mod_cast two_le_sr2Z hX
  have hx3 : (3 : ℝ) ≤ x X := by
    unfold x
    exact_mod_cast hX
  have hL1 := one_le_L X (by omega)
  have hh1r : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hhXr : (h : ℝ) ≤ x X := by
    unfold x
    exact_mod_cast hhX
  have hhY : h ≤ 16 * Y := by
    have : (h : ℝ) ≤ 16 * (Y : ℝ) := hhXr.trans hYlo
    exact_mod_cast this
  have hT₀ : (1 : ℝ) ≤ x X ^ 3 := one_le_pow₀ (by linarith)
  have hPi0 : 0 ≤ aprod l := aprod_nonneg fun e he => by linarith [(hl e he).1]
  have hdy := dyadic_range hK hT χ hlen (A := (sr2Z X dsTheta : ℝ) / 2) (amax := x X)
    (T₀ := x X ^ 3) (Lg := 5 * L X) (by linarith) hT₀ hl hχ (bigLog_le_L hX hd) hY1 hh1 hhY
  have hGeq : (44 * ((9 * K + 5) * (5 * L X) ^ 2)) ^ 10 =
      (1100 * (9 * K + 5)) ^ 10 * L X ^ 20 := by ring
  have hg0 : (0 : ℝ) ≤ (1100 * (9 * K + 5)) ^ 10 := by positivity
  have hLp1 : (1 : ℝ) ≤ L X ^ 20 := one_le_pow₀ hL1
  have hG0 : (0 : ℝ) ≤ (1100 * (9 * K + 5)) ^ 10 * L X ^ 20 := by positivity
  have hU0 : (0 : ℝ) ≤ x X * (h : ℝ) := by positivity
  rw [hGeq] at hdy
  by_cases h1 : χ = 1
  · rw [if_pos h1] at hdy
    rw [if_pos h1]
    have har := range_arith (X := x X) (h := (h : ℝ)) (Y := (Y : ℝ)) (Pi := aprod l)
      (Z := (sr2Z X dsTheta : ℝ)) (G := (1100 * (9 * K + 5)) ^ 10 * L X ^ 20) (T₀ := x X ^ 3)
      (lam := ((1 / Real.log 2) ^ 5) ^ 2) (io := 1) (by linarith) hh1r hhXr (by linarith) hYhi
      hPi0 hPi hZ2 hG0 rfl (by positivity) lam_le (by norm_num)
    rw [one_mul, one_mul] at har
    refine hdy.trans (har.trans ?_)
    have hV0 : (0 : ℝ) ≤ x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) := by positivity
    exact final_arith hg0 hLp1 hU0 hV0
  · rw [if_neg h1] at hdy
    rw [if_neg h1]
    have har := range_arith (X := x X) (h := (h : ℝ)) (Y := (Y : ℝ)) (Pi := aprod l)
      (Z := (sr2Z X dsTheta : ℝ)) (G := (1100 * (9 * K + 5)) ^ 10 * L X ^ 20) (T₀ := x X ^ 3)
      (lam := ((1 / Real.log 2) ^ 5) ^ 2) (io := 0) (by linarith) hh1r hhXr (by linarith) hYhi
      hPi0 hPi hZ2 hG0 rfl (by positivity) lam_le le_rfl
    rw [zero_mul, zero_mul] at har
    refine hdy.trans (har.trans ?_)
    exact final_arith hg0 hLp1 hU0 le_rfl

/-- One box of five dyadic intervals, all windows. -/
theorem dyadic_box_bound {K : ℝ} (hK : 0 < K) (hT : TwistBound K) {X h : ℕ}
    (χ : DirichletCharacter ℂ d) (hX : 3 ≤ X) (hd : d ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X)
    {l : List (ℝ × ℝ)} (hlen : l.length = 5)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧
      (sr2Z X dsTheta : ℝ) / 2 ≤ e.1 ∧ e.1 ≤ x X)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) :
    Var χ l (Finset.Icc (X / 8) (3 * X)) h ≤ 6 * (CK K * L X ^ 20 *
      (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0))) := by
  set R : ℝ := CK K * L X ^ 20 *
    (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0)) with hR
  have hCK := CK_pos K
  have hL1 := one_le_L X (by omega)
  have hx0 : (0 : ℝ) ≤ x X := by
    unfold x
    positivity
  have hR0 : 0 ≤ R := by
    rw [hR]
    have : (0 : ℝ) ≤ (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0) := by
      split_ifs <;> positivity
    positivity
  have hle : ∀ e ∈ l, e.1 ≤ e.2 := fun e he => (hl e he).2.1
  by_cases hPi : aprod l ≤ 4 * x X
  · set Y₀ : ℕ := max 1 (X / 8) with hY₀
    have hY₀1 : 1 ≤ Y₀ := le_max_left _ _
    have hY₀2 : X / 8 ≤ Y₀ := le_max_right _ _
    have hY₀3 : 32 * Y₀ ≤ 11 * X := by
      rw [hY₀]
      rcases le_total 1 (X / 8) with h8 | h8
      · rw [max_eq_right h8]
        omega
      · rw [max_eq_left h8]
        omega
    have hXY : X < 16 * Y₀ := by omega
    have hrange : ∀ Y : ℕ, Y₀ ≤ Y → Y ≤ 32 * Y₀ → Var χ l (Finset.Ico Y (2 * Y)) h ≤ R := by
      intro Y hY1 hY2
      refine box_range_bound hK hT χ hX hd hh1 hhX hlen hl hχ hPi (by omega) ?_ ?_
      · unfold x
        exact_mod_cast (by omega : X ≤ 16 * Y)
      · unfold x
        exact_mod_cast (by omega : Y ≤ 11 * X)
    have hcons : ∀ a b c : ℕ, a ≤ b → b ≤ c →
        Var χ l (Finset.Ico a c) h = Var χ l (Finset.Ico a b) h + Var χ l (Finset.Ico b c) h :=
      fun a b c hab hbc => (Finset.sum_Ico_consecutive _ hab hbc).symm
    have h6 : Var χ l (Finset.Ico Y₀ (64 * Y₀)) h ≤ 6 * R := by
      have e64 : 64 * Y₀ = 2 * (2 * (2 * (2 * (2 * (2 * Y₀))))) := by ring
      rw [e64, hcons Y₀ (2 * Y₀) _ (by omega) (by omega),
        hcons (2 * Y₀) (2 * (2 * Y₀)) _ (by omega) (by omega),
        hcons (2 * (2 * Y₀)) (2 * (2 * (2 * Y₀))) _ (by omega) (by omega),
        hcons (2 * (2 * (2 * Y₀))) (2 * (2 * (2 * (2 * Y₀)))) _ (by omega) (by omega),
        hcons (2 * (2 * (2 * (2 * Y₀)))) (2 * (2 * (2 * (2 * (2 * Y₀))))) _ (by omega) (by omega)]
      have r0 := hrange Y₀ le_rfl (by omega)
      have r1 := hrange (2 * Y₀) (by omega) (by omega)
      have r2 := hrange (2 * (2 * Y₀)) (by omega) (by omega)
      have r3 := hrange (2 * (2 * (2 * Y₀))) (by omega) (by omega)
      have r4 := hrange (2 * (2 * (2 * (2 * Y₀)))) (by omega) (by omega)
      have r5 := hrange (2 * (2 * (2 * (2 * (2 * Y₀))))) (by omega) (by omega)
      linarith
    by_cases hX8 : 1 ≤ X / 8
    · have hY₀e : Y₀ = X / 8 := max_eq_right hX8
      have hsub : Finset.Icc (X / 8) (3 * X) ⊆ Finset.Ico Y₀ (64 * Y₀) := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        rw [Finset.mem_Ico]
        omega
      calc Var χ l (Finset.Icc (X / 8) (3 * X)) h ≤ Var χ l (Finset.Ico Y₀ (64 * Y₀)) h :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 6 * R := h6
    · have hX7 : X < 8 := by omega
      have hY₀e : Y₀ = 1 := max_eq_left (by omega)
      have hsub : Finset.Icc (X / 8) (3 * X) ⊆ insert 0 (Finset.Ico Y₀ (64 * Y₀)) := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        rw [Finset.mem_insert, Finset.mem_Ico]
        omega
      have hh8 : (h : ℝ) < 8 := by exact_mod_cast (by omega : h < 8)
      have h0 : ‖Wbox χ l (((0 : ℕ) : ℝ) + h) - Wbox χ l ((0 : ℕ) : ℝ)‖ ^ 2 = 0 := by
        rw [Wbox_eq_zero_of_lt_pow χ hle hχ (x := ((0 : ℕ) : ℝ) + h) (by
            rw [hlen]
            push_cast
            norm_num
            linarith),
          Wbox_eq_zero_of_lt_pow χ hle hχ (x := ((0 : ℕ) : ℝ)) (by
            rw [hlen]
            norm_num)]
        simp
      have hnot : (0 : ℕ) ∉ Finset.Ico Y₀ (64 * Y₀) := by
        rw [Finset.mem_Ico]
        omega
      calc Var χ l (Finset.Icc (X / 8) (3 * X)) h
          ≤ Var χ l (insert 0 (Finset.Ico Y₀ (64 * Y₀))) h :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ‖Wbox χ l (((0 : ℕ) : ℝ) + h) - Wbox χ l ((0 : ℕ) : ℝ)‖ ^ 2 +
              Var χ l (Finset.Ico Y₀ (64 * Y₀)) h := by
            unfold Var
            rw [Finset.sum_insert hnot]
        _ ≤ 6 * R := by
            rw [h0]
            linarith
  · have hpos : ∀ e ∈ l, 0 < e.1 ∧ e.1 ≤ e.2 :=
      fun e he => ⟨by linarith [(hl e he).1], (hl e he).2.1⟩
    have hzero : Var χ l (Finset.Icc (X / 8) (3 * X)) h = 0 := by
      unfold Var
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs2 : s ≤ 3 * X := (Finset.mem_Icc.mp hs).2
      have b1 : (s : ℝ) + h ≤ 4 * x X := by
        unfold x
        exact_mod_cast (by omega : s + h ≤ 4 * X)
      have b2 : (s : ℝ) ≤ 4 * x X := by
        have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        linarith
      rw [Wbox_eq_zero_of_lt χ hpos (by linarith [not_le.mp hPi]),
        Wbox_eq_zero_of_lt χ hpos (by linarith [not_le.mp hPi])]
      simp
    rw [hzero]
    linarith

/-! ### An arbitrary box -/

theorem mem4 {P : ℝ × ℝ → Prop} {a b c e₄ : ℝ × ℝ} (ha : P a) (hb : P b) (hc : P c)
    (h4 : P e₄) : ∀ e ∈ [a, b, c, e₄], P e := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> assumption

theorem mem3 {P : ℝ × ℝ → Prop} {a b c : ℝ × ℝ} (ha : P a) (hb : P b) (hc : P c) :
    ∀ e ∈ [a, b, c], P e := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> assumption

theorem mem2 {P : ℝ × ℝ → Prop} {a b : ℝ × ℝ} (ha : P a) (hb : P b) : ∀ e ∈ [a, b], P e := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> assumption

theorem mem1 {P : ℝ × ℝ → Prop} {a : ℝ × ℝ} (ha : P a) : ∀ e ∈ [a], P e := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl
  assumption

theorem mem0 {P : ℝ × ℝ → Prop} : ∀ e ∈ ([] : List (ℝ × ℝ)), P e := by
  intro e he
  simp at he

theorem mem5 {P : ℝ × ℝ → Prop} {a b c e₄ e₅ : ℝ × ℝ} (ha : P a) (hb : P b) (hc : P c)
    (h4 : P e₄) (h5 : P e₅) : ∀ e ∈ [a, b, c, e₄, e₅], P e := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **Step 5.** The window variance of an arbitrary box. -/
theorem box_window_core {K : ℝ} (hK : 0 < K) (hT : TwistBound K) {X h : ℕ}
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ) (hX : 3 ≤ X) (hd : d ≤ X) (hh1 : 1 ≤ h)
    (hhX : h ≤ X)
    (hbox : ∀ i, (sr2Z X dsTheta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X)
    (hχ : χ = 1 → ∀ i, 2 ≤ lo i) :
    Var χ (boxList lo hi) (Finset.Icc (X / 8) (3 * X)) h ≤ 6144 * CK K * L X ^ 30 *
      (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0)) := by
  have hZ2 : (2 : ℝ) ≤ sr2Z X dsTheta := by exact_mod_cast two_le_sr2Z hX
  have hlo1 : ∀ i, 1 ≤ lo i := fun i => by linarith [(hbox i).1]
  set K₀ : ℕ := Nat.log 2 X + 1 with hK₀
  have hK₀hi : ∀ i, hi i ≤ (2 : ℝ) ^ K₀ := by
    intro i
    refine (hbox i).2.2.trans ?_
    unfold x
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X).le
  have hc0 : ∀ i, cut lo hi i 0 = lo i := fun i => cut_zero (hlo1 i) (hbox i).2.1
  have hcK : ∀ i, cut lo hi i K₀ = hi i := fun i => cut_top (hK₀hi i)
  set S : Finset ℕ := Finset.Icc (X / 8) (3 * X) with hS
  set Bd : ℝ := 6 * (CK K * L X ^ 20 *
    (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0))) with hBd
  have hCK := CK_pos K
  have hL1 := one_le_L X (by omega)
  have hx0 : (0 : ℝ) ≤ x X := by
    unfold x
    positivity
  have hrhs0 : (0 : ℝ) ≤
      x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0) := by
    have : (0 : ℝ) ≤ (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0) := by
      split_ifs <;> positivity
    positivity
  have hBd0 : 0 ≤ Bd := by
    rw [hBd]
    positivity
  have hpiece : ∀ i k, cut lo hi i k ≤ cut lo hi i (k + 1) :=
    fun i k => cut_mono lo hi i (Nat.le_succ k)
  have hloc : ∀ i k, lo i ≤ cut lo hi i k := fun i k => lo_le_cut (hbox i).2.1 k
  have hD : χ = 1 → ∀ i k, 1 < (cut lo hi i k, cut lo hi i (k + 1)).1 ∧
      (cut lo hi i k, cut lo hi i (k + 1)).1 ≤ (cut lo hi i k, cut lo hi i (k + 1)).2 :=
    fun h1 i k => ⟨by linarith [hχ h1 i, hloc i k], hpiece i k⟩
  have hG : χ = 1 → ∀ i, 1 < (cut lo hi i 0, cut lo hi i K₀).1 ∧
      (cut lo hi i 0, cut lo hi i K₀).1 ≤ (cut lo hi i 0, cut lo hi i K₀).2 :=
    fun h1 i => ⟨by linarith [hχ h1 i, hloc i 0], cut_mono lo hi i (Nat.zero_le _)⟩
  have hG1 : χ = 1 → ∀ i, 1 < cut lo hi i 0 := fun h1 i => (hG h1 i).1
  -- the dyadic sub-boxes
  have key : ∀ i k, cut lo hi i k < cut lo hi i (k + 1) →
      1 ≤ (cut lo hi i k, cut lo hi i (k + 1)).1 ∧
      (cut lo hi i k, cut lo hi i (k + 1)).1 ≤ (cut lo hi i k, cut lo hi i (k + 1)).2 ∧
      (cut lo hi i k, cut lo hi i (k + 1)).2 ≤ 2 * (cut lo hi i k, cut lo hi i (k + 1)).1 ∧
      (sr2Z X dsTheta : ℝ) / 2 ≤ (cut lo hi i k, cut lo hi i (k + 1)).1 ∧
      (cut lo hi i k, cut lo hi i (k + 1)).1 ≤ x X := by
    intro i k hlt
    obtain ⟨h1, h2⟩ := cut_dyadic hlt
    have h3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    refine ⟨h3.trans h1, hlt.le, h2, ?_, (cut_le_hi lo hi i k).trans (hbox i).2.2⟩
    have := hloc i k
    have := (hbox i).1
    show (sr2Z X dsTheta : ℝ) / 2 ≤ cut lo hi i k
    linarith
  have step5 : ∀ k₀ k₁ k₂ k₃ k₄ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)), (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)),
        (cut lo hi 4 k₄, cut lo hi 4 (k₄ + 1))] S h ≤ Bd := by
    intro k₀ k₁ k₂ k₃ k₄
    by_cases hdeg : cut lo hi 0 k₀ < cut lo hi 0 (k₀ + 1) ∧
        cut lo hi 1 k₁ < cut lo hi 1 (k₁ + 1) ∧ cut lo hi 2 k₂ < cut lo hi 2 (k₂ + 1) ∧
        cut lo hi 3 k₃ < cut lo hi 3 (k₃ + 1) ∧ cut lo hi 4 k₄ < cut lo hi 4 (k₄ + 1)
    · obtain ⟨d0, d1, d2, d3, d4⟩ := hdeg
      exact dyadic_box_bound hK hT χ hX hd hh1 hhX rfl
        (mem5 (key 0 k₀ d0) (key 1 k₁ d1) (key 2 k₂ d2) (key 3 k₃ d3) (key 4 k₄ d4))
        (fun h1 => mem5
          (show (2 : ℝ) ≤ cut lo hi 0 k₀ from (hχ h1 0).trans (hloc 0 k₀))
          (show (2 : ℝ) ≤ cut lo hi 1 k₁ from (hχ h1 1).trans (hloc 1 k₁))
          (show (2 : ℝ) ≤ cut lo hi 2 k₂ from (hχ h1 2).trans (hloc 2 k₂))
          (show (2 : ℝ) ≤ cut lo hi 3 k₃ from (hχ h1 3).trans (hloc 3 k₃))
          (show (2 : ℝ) ≤ cut lo hi 4 k₄ from (hχ h1 4).trans (hloc 4 k₄)))
    · have hempty : ∃ e ∈ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)),
          (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)), (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)),
          (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)), (cut lo hi 4 k₄, cut lo hi 4 (k₄ + 1))],
          e.2 ≤ e.1 := by
        by_contra hcon
        apply hdeg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and, not_le] at hcon
        exact ⟨hcon _ (Or.inl rfl), hcon _ (Or.inr (Or.inl rfl)),
          hcon _ (Or.inr (Or.inr (Or.inl rfl))), hcon _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          hcon _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      have hle : ∀ e ∈ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)),
          (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)), (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)),
          (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)), (cut lo hi 4 k₄, cut lo hi 4 (k₄ + 1))],
          e.1 ≤ e.2 :=
        mem5 (hpiece 0 k₀) (hpiece 1 k₁) (hpiece 2 k₂) (hpiece 3 k₃) (hpiece 4 k₄)
      have hzero : Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)),
          (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)), (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)),
          (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)), (cut lo hi 4 k₄, cut lo hi 4 (k₄ + 1))] S h
          = 0 := by
        unfold Var
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [Wbox_eq_zero_of_empty χ hle hempty, Wbox_eq_zero_of_empty χ hle hempty]
        simp
      rw [hzero]
      exact hBd0
  -- undo the five cuts
  have step4 : ∀ k₀ k₁ k₂ k₃ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)), (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1)),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤ (K₀ : ℝ) ^ 2 * Bd :=
    fun k₀ k₁ k₂ k₃ => Var_split_le χ
      [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)), (cut lo hi 3 k₃, cut lo hi 3 (k₃ + 1))]
      (cut_mono lo hi 4) K₀ []
      (fun h1 => ⟨mem4 (hD h1 0 k₀) (hD h1 1 k₁) (hD h1 2 k₂) (hD h1 3 k₃), hG1 h1 4, mem0⟩)
      S h (fun k _ => step5 k₀ k₁ k₂ k₃ k)
  have step3 : ∀ k₀ k₁ k₂ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1)), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤ (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd) :=
    fun k₀ k₁ k₂ => Var_split_le χ
      [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 k₂, cut lo hi 2 (k₂ + 1))]
      (cut_mono lo hi 3) K₀ [(cut lo hi 4 0, cut lo hi 4 K₀)]
      (fun h1 => ⟨mem3 (hD h1 0 k₀) (hD h1 1 k₁) (hD h1 2 k₂), hG1 h1 3, mem1 (hG h1 4)⟩)
      S h (fun k _ => step4 k₀ k₁ k₂ k)
  have step2 : ∀ k₀ k₁ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1)),
        (cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤
        (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd)) :=
    fun k₀ k₁ => Var_split_le χ
      [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 k₁, cut lo hi 1 (k₁ + 1))]
      (cut_mono lo hi 2) K₀ [(cut lo hi 3 0, cut lo hi 3 K₀), (cut lo hi 4 0, cut lo hi 4 K₀)]
      (fun h1 => ⟨mem2 (hD h1 0 k₀) (hD h1 1 k₁), hG1 h1 2, mem2 (hG h1 3) (hG h1 4)⟩)
      S h (fun k _ => step3 k₀ k₁ k)
  have step1 : ∀ k₀ : ℕ,
      Var χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1)), (cut lo hi 1 0, cut lo hi 1 K₀),
        (cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤
        (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd))) :=
    fun k₀ => Var_split_le χ [(cut lo hi 0 k₀, cut lo hi 0 (k₀ + 1))]
      (cut_mono lo hi 1) K₀ [(cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)]
      (fun h1 => ⟨mem1 (hD h1 0 k₀), hG1 h1 1, mem3 (hG h1 2) (hG h1 3) (hG h1 4)⟩)
      S h (fun k _ => step2 k₀ k)
  have step0 : Var χ [(cut lo hi 0 0, cut lo hi 0 K₀), (cut lo hi 1 0, cut lo hi 1 K₀),
        (cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
        (cut lo hi 4 0, cut lo hi 4 K₀)] S h ≤
        (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd)))) :=
    Var_split_le χ [] (cut_mono lo hi 0) K₀
      [(cut lo hi 1 0, cut lo hi 1 K₀), (cut lo hi 2 0, cut lo hi 2 K₀),
        (cut lo hi 3 0, cut lo hi 3 K₀), (cut lo hi 4 0, cut lo hi 4 K₀)]
      (fun h1 => ⟨mem0, hG1 h1 0, mem4 (hG h1 1) (hG h1 2) (hG h1 3) (hG h1 4)⟩)
      S h (fun k _ => step1 k)
  have hlist : boxList lo hi = [(cut lo hi 0 0, cut lo hi 0 K₀), (cut lo hi 1 0, cut lo hi 1 K₀),
      (cut lo hi 2 0, cut lo hi 2 K₀), (cut lo hi 3 0, cut lo hi 3 K₀),
      (cut lo hi 4 0, cut lo hi 4 K₀)] := by
    simp only [boxList, hc0, hcK]
  rw [hlist]
  refine step0.trans ?_
  have hKL : (K₀ : ℝ) ≤ 2 * L X := natLog_le_L hX
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hpow : (K₀ : ℝ) ^ 10 ≤ (2 * L X) ^ 10 := pow_le_pow_left₀ hK0 hKL 10
  calc (K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * ((K₀ : ℝ) ^ 2 * Bd))))
      = (K₀ : ℝ) ^ 10 * Bd := by ring
    _ ≤ (2 * L X) ^ 10 * Bd := mul_le_mul_of_nonneg_right hpow hBd0
    _ = 6144 * CK K * L X ^ 30 *
          (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0)) := by
        rw [hBd]
        ring

end

end Goldbach.DSBox

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

/-- Module B from the interface of module T. -/
theorem ds_box_window_fixed_of_twisted (hTwist : ds_twisted_prefix) : ds_box_window_fixed := by
  intro hGRH
  obtain ⟨K, hK, hTw⟩ := hTwist hGRH
  have hT : DSBox.TwistBound K := hTw
  refine ⟨6144 * DSBox.CK K, 30, mul_pos (by norm_num) (DSBox.CK_pos K), ?_⟩
  intro X d h _ χ lo hi hX hd hh1 hhX hbox hχ
  have hcore := DSBox.box_window_core hK hT χ lo hi hX hd hh1 hhX hbox hχ
  unfold DSBox.Var at hcore
  by_cases h1 : χ = 1
  · rw [if_pos h1] at hcore
    rw [if_pos h1]
    have hlo : ∀ i, 0 < lo i ∧ lo i ≤ hi i :=
      fun i => ⟨by linarith [hχ h1 i], (hbox i).2.1⟩
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_pos h1, DSBox.sum_dsBoxCount_eq, DSBox.Wbox_of_one h1, DSBox.Wbox_of_one h1,
      DSBox.dsBoxCont_eq hlo, DSBox.dsBoxCont_eq hlo]
    congr 2
    push_cast
    ring
  · rw [if_neg h1] at hcore
    rw [if_neg h1]
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_neg h1, sub_zero, DSBox.sum_dsBoxCount_eq, DSBox.Wbox_of_ne h1, DSBox.Wbox_of_ne h1]

/-- **Module B** (PLAN §2.6, Steps 1–5): the window variance of prime boxes, in the repaired form
`ds_box_window_fixed` (`Goldbach/DoubleSieveBoxStatement.lean`). The input `ds_twisted_prefix` is
discharged by `ds_twisted_prefix_of`. -/
theorem ds_box_window_fixed_of : ds_box_window_fixed :=
  ds_box_window_fixed_of_twisted ds_twisted_prefix_of

/-- The frozen statement of `ds_box_window`, with `3 ≤ X` replaced by `182 ≤ X`. -/
theorem ds_box_window_large_of :
    DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
      (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 182 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
      (∀ i, (sr2Z X dsTheta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
      (∑ s ∈ Icc (X / 8) (3 * X),
        ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
          (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
        C * L X ^ K *
          (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0)) := by
  intro hGRH
  obtain ⟨C, K, hC, hmain⟩ := ds_box_window_fixed_of hGRH
  refine ⟨C, K, hC, ?_⟩
  intro X d h _ χ lo hi hX hd hh1 hhX hbox
  refine hmain X d h χ lo hi (by omega) hd hh1 hhX hbox (fun _ i => ?_)
  have h3 : (3 : ℝ) ≤ sr2Z X dsTheta := by exact_mod_cast DSBox.three_le_sr2Z hX
  linarith [(hbox i).1]

end Goldbach
