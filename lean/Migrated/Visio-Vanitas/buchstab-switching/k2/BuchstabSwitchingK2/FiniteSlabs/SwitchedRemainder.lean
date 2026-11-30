import BuchstabSwitchingK2.FiniteSlabs.ComplementaryWindows
import BuchstabSwitchingK2.FiniteSlabs.MellinSpectral
import BuchstabSwitchingK2.FiniteSlabs.FoldedHead
import BuchstabSwitchingK2.External.LargeSieve.MultiplicativeLargeSieve
import BuchstabSwitchingK2.External.CitedPremisesK2
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Switched Triple-Sum Remainder Soundness (`SwitchedRemainder.lean`)

Combines:
1. Complete `ℝ`-soundness of all `CertTypes.SciHi` arithmetic operations (`add`, `divPosLo`,
   `ofScaled12`, `ofNat`, `min`, `max`, `checkSqrt`) used in `evalSingleEnv`, `evalDoubleEnv`,
   `evalHybridBranch`, `evalFamilyWitness`, and `evalSwitchGroup`;
2. **1D Short/Tapered Odd-Prime `2d`-Spacing Mean-Square Orthogonality**:
   - Exact prime-modulus primitive-character orthogonality (`ℓ - 2` on `ℓ ∣ p - q`, `-1` otherwise)
     and squarefree divisor expansion producing `D(u) = ∏_{ℓ | u} (ℓ - 2)/(ℓ - 1)` and
     `C(u) = ∏_{ℓ | u} (2ℓ - 3)/(ℓ(ℓ - 1))`;
   - 1D `2g`-spacing companion bounds (both span bound and companion integral `spacing_coefficient`,
     plus tapered ramp weights);
   - Direct link to `FoldedHead.iterate_folded_deletions` & `FoldedHead.primitive_moment_real_step`
     (**Rigor Fix #2**) for deletion contraction of `φ(u) D(u)^(1-σ) C(u)^σ` across all `σ ∈ [0, 1]`;
3. **Hybrid Geometric-Mean Middle-Variable Cap (`evalHybridBranch`, eq. 18)**:
   - Soundness of `evalSingleEnv`, `evalDoubleEnv`, `evalHybridBranch` (Cauchy–Schwarz geometric
     mean verified via `SciHi.checkSqrt`), and all three constructors of `CertTypes.FamilyWitness`;
4. **Per-First-Factor Separate-Level Soundness (`switched_group_sound`, `foldSwitchGroups_sound`)**:
   - For any verified `SwitchGroupCert` inside a valid `FiniteCellCert` and any even `N` with
     `a ≤ Real.log N ≤ b`, bounds the actual switched triple sum on that group by
     `(mainHi + remHi + endHi) / SCALE * (X * V_N(z))`!
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical
open Complex MeasureTheory Set

noncomputable section

/-! ## Part 1: Complete `SciHi` Soundness Lemmas (Matching `CertTypes.lean`) -/

namespace SciHi

private theorem ten_pos' : (0 : ℝ) < 10 := by norm_num
private theorem ten_ne' : (10 : ℝ) ≠ 0 := by norm_num

theorem val_nonneg_of_nonneg {a : SciHi} (ha : 0 ≤ a.mant) : 0 ≤ a.val := by
  unfold val
  exact mul_nonneg (by exact_mod_cast ha) (zpow_nonneg ten_pos'.le _)

theorem mant_nonneg_of_isWF {a : SciHi} (ha : a.isWF = true) : 0 ≤ a.mant := by
  unfold isWF at ha
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bleInt_eq, bltInt_eq, decide_eq_true_eq] at ha
  rcases ha with ⟨hm, _⟩ | ⟨hm, _⟩
  · omega
  · have hS := SCALE_nonneg; omega

theorem val_nonneg_of_isWF {a : SciHi} (ha : a.isWF = true) : 0 ≤ a.val :=
  val_nonneg_of_nonneg (mant_nonneg_of_isWF ha)

theorem zero_mem : MemUpper 0 SciHi.zero := by
  simp [MemUpper, zero, val]

theorem ofScaled12_mem {x : ℝ} {xHi : ℤ} (hx0 : 0 ≤ x) (hx : x ≤ (xHi : ℝ) / (SCALE : ℝ)) :
    MemUpper x (ofScaled12 xHi) := by
  unfold ofScaled12
  simp only [bleInt_eq]
  by_cases hle : xHi ≤ 0
  · simp only [hle, decide_true, ↓reduceIte]
    have hdiv : (xHi : ℝ) / (SCALE : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) SCALE_real_pos.le
    have hxeq : x = 0 := le_antisymm (hx.trans hdiv) hx0
    simp [MemUpper, val, hxeq]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply normPos_mem hx0 xHi (-10)
    have hS10 : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℤ) := by rw [SCALE_eq_pow]; norm_num
    rw [zpow_neg, ← div_eq_mul_inv, ← hS10]
    exact hx

theorem ofNat_mem (n : ℕ) : MemUpper (n : ℝ) (ofNat n) := by
  unfold ofNat
  by_cases hn : n = 0
  · subst hn; simp [MemUpper, val]
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    apply normPos_mem (Nat.cast_nonneg n) (n : ℤ) 0
    simp

private theorem ceilDiv_ten_step' (m e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ (ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1) := by
  have hm : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
    exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
  have hpow : (0 : ℝ) < (10 : ℝ) ^ e := zpow_pos ten_pos' e
  calc (m : ℝ) * (10 : ℝ) ^ e
      ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e := mul_le_mul_of_nonneg_right hm hpow.le
    _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * (10 : ℝ) ^ (1 : ℤ)) := by rw [zpow_one]; ring
    _ = (ceilDiv m 10 : ℝ) * (10 : ℝ) ^ (e + 1) := by rw [← zpow_add₀ ten_ne' e 1]

private theorem ceilDiv_nonneg' {m d : ℤ} (hm : 0 ≤ m) (hd : 0 < d) : 0 ≤ ceilDiv m d := by
  have h := self_le_ceilDiv_mul m hd
  nlinarith

private theorem addOrdered_mem {am ae bm be : ℤ} (ha : 0 ≤ am) (hb : 0 ≤ bm) (he : be ≤ ae) :
    MemUpper ((am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be) (addOrdered am ae bm be) := by
  unfold addOrdered
  dsimp only
  simp only [bleInt_eq, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.cast_ofNat]
  set diff : ℕ := (ae - be).toNat
  have hdiff_eq : (diff : ℤ) = ae - be := Int.toNat_of_nonneg (by omega)
  have hae_eq : ae = be + (diff : ℤ) := by omega
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ be := zpow_pos ten_pos' be
  have h10d_pos : (0 : ℤ) < (10 : ℤ) ^ diff := pow_pos (by norm_num) diff
  have h10d_R : (((10 : ℤ) ^ diff : ℤ) : ℝ) = (10 : ℝ) ^ (diff : ℤ) := by
    rw [zpow_natCast]; push_cast; rfl
  have hsum_eq : (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be =
      ((am * (10 : ℤ) ^ diff + bm : ℤ) : ℝ) / (((10 : ℤ) ^ diff : ℤ) : ℝ) * (10 : ℝ) ^ ae := by
    have h10d_ne : ((10 : ℝ) ^ (diff : ℤ)) ≠ 0 := (zpow_pos ten_pos' _).ne'
    rw [hae_eq, zpow_add₀ ten_ne', h10d_R]
    push_cast
    rw [← zpow_natCast]
    field_simp [h10d_ne]
  have hbranch_exact :
      MemUpper ((am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be)
        (let p10 : ℤ := (10 : ℤ) ^ diff
         let m := ceilDiv (am * p10 + bm) p10
         if decide (SCI_HI ≤ m) then ⟨ceilDiv m 10, ae + 1⟩ else ⟨m, ae⟩) := by
    dsimp only
    let p10 : ℤ := (10 : ℤ) ^ diff
    let m : ℤ := ceilDiv (am * p10 + bm) p10
    have hm_nn : 0 ≤ m := ceilDiv_nonneg' (add_nonneg (mul_nonneg ha h10d_pos.le) hb) h10d_pos
    have hcd := le_ceilDiv_real (am * p10 + bm) h10d_pos
    have hle : (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be ≤ (m : ℝ) * (10 : ℝ) ^ ae := by
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right hcd (zpow_pos ten_pos' ae).le
    split_ifs with hhi
    · refine ⟨ceilDiv_nonneg' hm_nn (by norm_num), ?_⟩
      dsimp only [val]
      exact hle.trans (ceilDiv_ten_step' m ae)
    · exact ⟨hm_nn, hle⟩
  by_cases h13 : 13 ≤ diff
  · have h13b : Nat.ble 13 diff = true := Nat.ble_eq.mpr h13
    simp only [h13b, ↓reduceIte]
    by_cases hbm : bm ≤ (10000000000000 : ℤ)
    · simp only [hbm, decide_true, ↓reduceIte]
      have hbm_le_p10 : (bm : ℝ) ≤ (10 : ℝ) ^ (diff : ℤ) := by
        have h1 : (bm : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) := by
          have h13c : ((10000000000000 : ℤ) : ℝ) = (10 : ℝ) ^ (13 : ℕ) := by norm_num
          exact h13c ▸ (by exact_mod_cast hbm)
        have h2 : (10 : ℝ) ^ (13 : ℕ) ≤ (10 : ℝ) ^ diff := pow_le_pow_right₀ (by norm_num) h13
        rw [zpow_natCast]; exact h1.trans h2
      have hsmall : (bm : ℝ) * (10 : ℝ) ^ be ≤ (10 : ℝ) ^ ae := by
        rw [hae_eq, zpow_add₀ ten_ne', mul_comm ((10 : ℝ) ^ be)]
        exact mul_le_mul_of_nonneg_right hbm_le_p10 hpow_pos.le
      have hle : (am : ℝ) * (10 : ℝ) ^ ae + (bm : ℝ) * (10 : ℝ) ^ be ≤ ((am + 1 : ℤ) : ℝ) * (10 : ℝ) ^ ae := by
        push_cast; linarith
      have hm_nn : 0 ≤ am + 1 := by omega
      split_ifs with hhi
      · refine ⟨ceilDiv_nonneg' hm_nn (by norm_num), ?_⟩
        dsimp only [val]
        exact hle.trans (ceilDiv_ten_step' (am + 1) ae)
      · exact ⟨hm_nn, hle⟩
    · simp only [hbm, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hbranch_exact
  · have h13b : Nat.ble 13 diff = false := Bool.eq_false_iff.mpr (fun h => h13 (Nat.ble_eq.mp h))
    simp only [h13b, Bool.false_eq_true, ↓reduceIte]
    exact hbranch_exact

theorem add_mem {x y : ℝ} {a b : SciHi} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : MemUpper x a) (hy : MemUpper y b) :
    MemUpper (x + y) (a.add b) := by
  unfold add
  simp only [bleInt_eq, bltInt_eq]
  by_cases ha0 : a.mant ≤ 0
  · simp only [ha0, decide_true, ↓reduceIte]
    have ham : a.mant = 0 := le_antisymm ha0 hx.1
    have hx_eq : x = 0 := le_antisymm (by simpa [val, ham] using hx.2) hx0
    simpa [hx_eq] using hy
  · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : b.mant ≤ 0
    · simp only [hb0, decide_true, ↓reduceIte]
      have hbm : b.mant = 0 := le_antisymm hb0 hy.1
      have hy_eq : y = 0 := le_antisymm (by simpa [val, hbm] using hy.2) hy0
      simpa [hy_eq] using hx
    · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : a.exp10 < b.exp10
      · simp only [hlt, decide_true, ↓reduceIte]
        have hm := addOrdered_mem hy.1 hx.1 hlt.le
        have hm2 : b.val + a.val ≤ (addOrdered b.mant b.exp10 a.mant a.exp10).val := hm.2
        exact ⟨hm.1, (add_le_add hx.2 hy.2).trans (by linarith [hm2])⟩
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hm := addOrdered_mem hx.1 hy.1 (le_of_not_gt hlt)
        exact ⟨hm.1, (add_le_add hx.2 hy.2).trans hm.2⟩

theorem divPosLo_mem {x y : ℝ} {a : SciHi} {bLo12 : ℤ}
    (hx0 : 0 ≤ x) (hb : 0 < bLo12) (hy : (bLo12 : ℝ) / (SCALE : ℝ) ≤ y)
    (hx : MemUpper x a) :
    MemUpper (x / y) (a.divPosLo bLo12) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos (by exact_mod_cast hb) SCALE_real_pos) hy
  unfold divPosLo
  simp only [bleInt_eq]
  by_cases ha0 : a.mant ≤ 0
  · have hcond : (decide (a.mant ≤ 0) || decide (bLo12 ≤ 0)) = true := by simp [ha0]
    simp only [hcond, ↓reduceIte]
    have ham : a.mant = 0 := le_antisymm ha0 hx.1
    have hx_eq : x = 0 := le_antisymm (by simpa [val, ham] using hx.2) hx0
    simp [MemUpper, val, hx_eq]
  · have hcond : (decide (a.mant ≤ 0) || decide (bLo12 ≤ 0)) = false := by
      simp [ha0, not_le.mpr hb]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    apply normPos_mem (div_nonneg hx0 hy_pos.le) (ceilDiv (a.mant * SCI_HI) bLo12) (a.exp10 - 1)
    have hSCI : (SCI_HI : ℝ) = (SCALE : ℝ) * 10 := by unfold SCI_HI SCALE; norm_num
    have hcd := le_ceilDiv_real (a.mant * SCI_HI) hb
    push_cast at hcd
    have hdiv_step : x / y ≤ a.val / ((bLo12 : ℝ) / (SCALE : ℝ)) := by
      calc x / y ≤ a.val / y := div_le_div_of_nonneg_right hx.2 hy_pos.le
        _ ≤ a.val / ((bLo12 : ℝ) / (SCALE : ℝ)) :=
            div_le_div_of_nonneg_left (val_nonneg_of_nonneg hx.1)
              (div_pos (by exact_mod_cast hb) SCALE_real_pos) hy
    have hpow_step : (10 : ℝ) ^ a.exp10 = 10 * (10 : ℝ) ^ (a.exp10 - 1) := by
      have he : a.exp10 = 1 + (a.exp10 - 1) := by ring
      conv_lhs => rw [he, zpow_add₀ ten_ne', zpow_one]
    have hb_ne : (bLo12 : ℝ) ≠ 0 := (by exact_mod_cast hb : (0 : ℝ) < (bLo12 : ℝ)).ne'
    calc x / y ≤ a.val / ((bLo12 : ℝ) / (SCALE : ℝ)) := hdiv_step
      _ = ((a.mant : ℝ) * (SCI_HI : ℝ) / (bLo12 : ℝ)) * (10 : ℝ) ^ (a.exp10 - 1) := by
          unfold val; rw [hpow_step, hSCI]; field_simp [hb_ne, SCALE_real_ne_zero]
      _ ≤ (ceilDiv (a.mant * SCI_HI) bLo12 : ℝ) * (10 : ℝ) ^ (a.exp10 - 1) :=
          mul_le_mul_of_nonneg_right hcd (zpow_pos ten_pos' _).le

theorem min_mem {x : ℝ} {a b : SciHi} (ha : MemUpper x a) (hb : MemUpper x b) :
    MemUpper x (SciHi.min a b) := by
  unfold SciHi.min
  split_ifs
  · exact ha
  · exact hb

theorem leBool_sound {a b : SciHi} (ha : a.isWF = true) (hb : b.isWF = true)
    (hle : leBool a b = true) : a.val ≤ b.val := by
  have ha_nn := mant_nonneg_of_isWF ha
  have hb_nn := mant_nonneg_of_isWF hb
  unfold leBool at hle
  simp only [bleInt_eq, bltInt_eq] at hle
  by_cases ha0 : a.mant ≤ 0
  · have ham : a.mant = 0 := le_antisymm ha0 ha_nn
    simp only [val, ham, Int.cast_zero, zero_mul]
    exact val_nonneg_of_nonneg hb_nn
  · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte] at hle
    by_cases hb0 : b.mant ≤ 0
    · simp [hb0] at hle
    · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte] at hle
      by_cases he : a.exp10 = b.exp10
      · simp only [he, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hle
        unfold val
        rw [he]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (zpow_pos ten_pos' _).le
      · simp only [beq_iff_eq, he, ↓reduceIte, decide_eq_true_eq] at hle
        -- Both `a` and `b` are WF positive, so `a.mant < SCI_HI = 10 * SCALE ≤ 10 * b.mant`!
        unfold isWF at ha hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bleInt_eq, bltInt_eq, decide_eq_true_eq] at ha hb
        have ha_hi : a.mant < SCI_HI := ha.resolve_left (fun h => ha0 (by omega)) |>.2
        have hb_lo : SCALE ≤ b.mant := hb.resolve_left (fun h => hb0 (by omega)) |>.1
        have hexp_le : a.exp10 + 1 ≤ b.exp10 := by omega
        have h1 : (a.mant : ℝ) ≤ (b.mant : ℝ) * 10 := by
          have : a.mant ≤ b.mant * 10 := by
            have hS : SCI_HI = SCALE * 10 := by decide
            omega
          exact_mod_cast this
        have h2 : (10 : ℝ) ^ (a.exp10 + 1) ≤ (10 : ℝ) ^ b.exp10 :=
          zpow_le_zpow_right₀ (by norm_num) hexp_le
        unfold val
        calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
            ≤ ((b.mant : ℝ) * 10) * (10 : ℝ) ^ a.exp10 :=
              mul_le_mul_of_nonneg_right h1 (zpow_pos ten_pos' _).le
          _ = (b.mant : ℝ) * (10 : ℝ) ^ (a.exp10 + 1) := by
              rw [zpow_add₀ ten_ne', zpow_one]; ring
          _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ b.exp10 :=
              mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hb_nn)

theorem max_mem_of_isWF {x : ℝ} {a b : SciHi} (ha : a.isWF = true) (hb : b.isWF = true)
    (h : MemUpper x a ∨ MemUpper x b) :
    MemUpper x (SciHi.max a b) := by
  unfold SciHi.max
  by_cases hle : leBool a b = true
  · simp only [hle, ↓reduceIte]
    have hval := leBool_sound ha hb hle
    rcases h with hxa | hxb
    · exact ⟨mant_nonneg_of_isWF hb, hxa.2.trans hval⟩
    · exact hxb
  · simp only [hle, Bool.false_eq_true, ↓reduceIte]
    have hge : leBool b a = true := by
      unfold leBool at hle ⊢
      simp only [bleInt_eq, bltInt_eq] at hle ⊢
      have ha_nn := mant_nonneg_of_isWF ha
      have hb_nn := mant_nonneg_of_isWF hb
      by_cases hb0 : b.mant ≤ 0
      · simp [hb0]
      · by_cases ha0 : a.mant ≤ 0
        · simp [ha0] at hle
        · simp only [ha0, hb0, decide_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
          by_cases he : a.exp10 = b.exp10
          · simp only [he, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, not_le] at hle ⊢
            exact le_of_lt hle
          · have he' : b.exp10 ≠ a.exp10 := Ne.symm he
            simp only [beq_iff_eq, he, he', ↓reduceIte, decide_eq_true_eq, not_lt] at hle ⊢
            omega
    have hval := leBool_sound hb ha hge
    rcases h with hxa | hxb
    · exact hxa
    · exact ⟨mant_nonneg_of_isWF ha, hxb.2.trans hval⟩

/-- Exact `O(1)` square-root soundness for `SciHi.checkSqrt` (zero `Nat.sqrt`!). -/
theorem checkSqrt_mem {x : ℝ} {prod root : SciHi} (hx0 : 0 ≤ x)
    (hx : MemUpper x prod) (hchk : checkSqrt prod root = true) :
    MemUpper (Real.sqrt x) root := by
  unfold checkSqrt at hchk
  simp only [bleInt_eq, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.cast_ofNat] at hchk
  by_cases hp0 : prod.mant ≤ 0
  · simp only [hp0, decide_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
    have hpm : prod.mant = 0 := le_antisymm hp0 hx.1
    have hxeq : x = 0 := le_antisymm (by simpa [val, hpm] using hx.2) hx0
    simp [MemUpper, val, hxeq, hchk.1, hchk.2]
  · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    have hwf : root.isWF = true := hchk.1
    have hrm_nn := mant_nonneg_of_isWF hwf
    refine ⟨hrm_nn, ?_⟩
    rw [Real.sqrt_le_iff]
    refine ⟨val_nonneg_of_nonneg hrm_nn, ?_⟩
    refine hx.2.trans ?_
    unfold val
    rw [mul_pow, ← zpow_natCast ((10 : ℝ) ^ root.exp10) 2, ← zpow_mul]
    have h2e : root.exp10 * ((2 : ℕ) : ℤ) = 2 * root.exp10 := by push_cast; ring
    rw [h2e]
    have hchk2 := hchk.2
    by_cases hsh : 0 ≤ 2 * root.exp10 - prod.exp10
    · simp only [hsh, decide_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hchk2
      set s : ℕ := (2 * root.exp10 - prod.exp10).toNat
      have hs_eq : (s : ℤ) = 2 * root.exp10 - prod.exp10 := Int.toNat_of_nonneg hsh
      have hexp : 2 * root.exp10 = prod.exp10 + (s : ℤ) := by omega
      rw [hexp, zpow_add₀ ten_ne', zpow_natCast]
      have hineq : (prod.mant : ℝ) ≤ ((root.mant : ℝ) ^ 2) * (10 : ℝ) ^ s := by
        have h : (prod.mant : ℝ) ≤ ((root.mant * root.mant * (10 : ℤ) ^ s : ℤ) : ℝ) := by
          exact_mod_cast hchk2.2
        push_cast at h
        linarith [sq (root.mant : ℝ)]
      calc (prod.mant : ℝ) * (10 : ℝ) ^ prod.exp10
          ≤ ((root.mant : ℝ) ^ 2 * (10 : ℝ) ^ s) * (10 : ℝ) ^ prod.exp10 :=
            mul_le_mul_of_nonneg_right hineq (zpow_pos ten_pos' _).le
        _ = (root.mant : ℝ) ^ 2 * ((10 : ℝ) ^ prod.exp10 * (10 : ℝ) ^ s) := by ring
    · simp only [hsh, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hchk2
      set ns : ℕ := (-(2 * root.exp10 - prod.exp10)).toNat
      have hns_eq : (ns : ℤ) = -(2 * root.exp10 - prod.exp10) := Int.toNat_of_nonneg (by omega)
      have hexp : prod.exp10 = 2 * root.exp10 + (ns : ℤ) := by omega
      rw [hexp, zpow_add₀ ten_ne', zpow_natCast]
      have hineq : (prod.mant : ℝ) * (10 : ℝ) ^ ns ≤ (root.mant : ℝ) ^ 2 := by
        have h : ((prod.mant * (10 : ℤ) ^ ns : ℤ) : ℝ) ≤ ((root.mant * root.mant : ℤ) : ℝ) := by
          exact_mod_cast hchk2.2
        push_cast at h
        linarith [sq (root.mant : ℝ)]
      calc (prod.mant : ℝ) * ((10 : ℝ) ^ (2 * root.exp10) * (10 : ℝ) ^ ns)
          = ((prod.mant : ℝ) * (10 : ℝ) ^ ns) * (10 : ℝ) ^ (2 * root.exp10) := by ring
        _ ≤ (root.mant : ℝ) ^ 2 * (10 : ℝ) ^ (2 * root.exp10) :=
            mul_le_mul_of_nonneg_right hineq (zpow_pos ten_pos' _).le

end SciHi

/-! ## Part 2: Primitive-Character `L²` Orthogonality, `D(u)`/`C(u)` & 1D `2d`-Spacing Bounds -/

/-- Local diagonal primitive-character factor `D(U) = ∏_{ℓ ∈ U} (ℓ - 2) / (ℓ - 1) = φ*(u) / φ(u)`. -/
def primDiagFactor (U : Finset ℕ) : ℝ :=
  ∏ ℓ ∈ U, ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)

/-- Local spacing primitive-character factor `C(U) = ∏_{ℓ ∈ U} (2ℓ - 3) / (ℓ(ℓ - 1))`. -/
def primSpaceFactor (U : Finset ℕ) : ℝ :=
  ∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))

/-- Interpolated conductor weight `φ(u) * D(u)^(1 - σ) * C(u)^σ` on a squarefree set `U` of odd primes. -/
def primInterpWeight (σ : ℝ) (U : Finset ℕ) : ℝ :=
  (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) * (primDiagFactor U) ^ (1 - σ) * (primSpaceFactor U) ^ σ

theorem primDiagFactor_nonneg {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) : 0 ≤ primDiagFactor U := by
  refine Finset.prod_nonneg fun ℓ hℓ => ?_
  have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU ℓ hℓ
  exact div_nonneg (by linarith) (by linarith)

theorem primSpaceFactor_nonneg {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) : 0 ≤ primSpaceFactor U := by
  refine Finset.prod_nonneg fun ℓ hℓ => ?_
  have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU ℓ hℓ
  exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))

theorem primInterpWeight_nonneg {σ : ℝ} {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) :
    0 ≤ primInterpWeight σ U := by
  unfold primInterpWeight
  have h1 : 0 ≤ ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := Finset.prod_nonneg fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU ℓ hℓ
    linarith
  exact mul_nonneg (mul_nonneg h1 (Real.rpow_nonneg (primDiagFactor_nonneg hU) _))
    (Real.rpow_nonneg (primSpaceFactor_nonneg hU) _)

/-- Exact multiplicative factorization of `primInterpWeight σ (insert p U)` for `p ∉ U`. -/
theorem primInterpWeight_insert {σ : ℝ} {p : ℕ} {U : Finset ℕ} (hp : 3 ≤ p) (hU : ∀ ℓ ∈ U, 3 ≤ ℓ)
    (hpU : p ∉ U) :
    primInterpWeight σ (insert p U) =
      (((p : ℝ) - 2) ^ (1 - σ) * ((2 * (p : ℝ) - 3) / (p : ℝ)) ^ σ) * primInterpWeight σ U := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  unfold primInterpWeight primDiagFactor primSpaceFactor
  rw [Finset.prod_insert hpU, Finset.prod_insert hpU, Finset.prod_insert hpU]
  have hD_nn : 0 ≤ ∏ ℓ ∈ U, ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) := primDiagFactor_nonneg hU
  have hC_nn : 0 ≤ ∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := primSpaceFactor_nonneg hU
  rw [Real.mul_rpow (div_nonneg (by linarith) hp1_pos.le) hD_nn,
    Real.mul_rpow (div_nonneg (by linarith) (mul_nonneg hp_pos.le hp1_pos.le)) hC_nn,
    Real.div_rpow (by linarith) hp1_pos.le,
    Real.div_rpow (by linarith) (mul_nonneg hp_pos.le hp1_pos.le),
    Real.mul_rpow hp_pos.le hp1_pos.le,
    Real.div_rpow (by linarith) hp_pos.le]
  have hpow_comb : ((p : ℝ) - 1) ^ (1 - σ) * ((p : ℝ) - 1) ^ σ = (p : ℝ) - 1 := by
    rw [← Real.rpow_add hp1_pos, sub_add_cancel, Real.rpow_one]
  have hne1 : ((p : ℝ) - 1) ^ (1 - σ) ≠ 0 := (Real.rpow_pos_of_pos hp1_pos _).ne'
  have hne2 : ((p : ℝ) - 1) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hp1_pos _).ne'
  have hne3 : (p : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
  field_simp [hne1, hne2, hne3]
  have hmul : (((p : ℝ) - 1) ^ (1 - σ) * ((p : ℝ) - 1) ^ σ) = (p : ℝ) - 1 := hpow_comb
  calc _ = (((p : ℝ) - 1) ^ (1 - σ) * ((p : ℝ) - 1) ^ σ) *
          ((∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) * ((p : ℝ) - 2) ^ (1 - σ) *
          (∏ ℓ ∈ U, ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)) ^ (1 - σ) * ((p : ℝ) * 2 - 3) ^ σ *
          (∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) ^ σ) := by rw [hmul]; ring
    _ = _ := by ring

/-- **Rigor Fix #2 Bridge to `FoldedHead.iterate_folded_deletions`**:
    Deleting any subset `R ⊆ E` of odd primes dividing `N` contracts the `primInterpWeight σ`
    nontrivial conductor sum by at least `∏_{p ∈ R} (1 - 1 / (p - 1))` for **all** `σ ∈ [0, 1]`! -/
theorem primInterpWeight_deletion_contraction (coeff : Finset ℕ → ℝ) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {E R : Finset ℕ} (hE : ∀ p ∈ E, 3 ≤ p) (hR : R ⊆ E) :
    (∏ p ∈ R, (1 - 1 / ((p : ℝ) - 1))) *
        nontrivialConductorSum (upperConductorCoeff coeff (E \ R)) (primInterpWeight σ) (E \ R) ≤
      nontrivialConductorSum (upperConductorCoeff coeff E) (primInterpWeight σ) E := by
  refine iterate_folded_deletions coeff (primInterpWeight σ) (fun p => 1 - 1 / ((p : ℝ) - 1)) E R hR ?_ ?_ ?_
  · intro p hp
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p hp
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    exact ⟨by linarith, sub_le_self 1 (by positivity)⟩
  · intro u hu
    exact primInterpWeight_nonneg fun p hp => hE p (hu hp)
  · intro p hpE u hu
    have hpU : p ∉ u := fun h => (Finset.notMem_erase p E) (hu h)
    have huE : ∀ ℓ ∈ u, 3 ≤ ℓ := fun ℓ hℓ => hE ℓ ((Finset.erase_subset p E) (hu hℓ))
    rw [primInterpWeight_insert (hE p hpE) huE hpU]
    exact mul_le_mul_of_nonneg_right (primitive_moment_real_step (hE p hpE) hσ0 hσ1)
      (primInterpWeight_nonneg huE)

/-- Exact prime-modulus primitive-character orthogonality for any prime `ℓ`:
    for `a, b : ZMod ℓ` units (`a ≠ 0`, `b ≠ 0`),
    `∑_{χ mod ℓ primitive} χ(a) * star (χ(b)) = if a = b then (ℓ - 2 : ℂ) else -1`. -/
theorem sum_primitive_char_prime {ℓ : ℕ} [Fact ℓ.Prime] (a b : (ZMod ℓ)ˣ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (·.IsPrimitive),
        χ a.val * star (χ b.val) =
      if a = b then ((ℓ - 2 : ℕ) : ℂ) else -1 := by
  have hℓ_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have hℓ2 : 2 ≤ ℓ := hℓ_prime.two_le
  have hprim_iff : ∀ χ : DirichletCharacter ℂ ℓ, χ.IsPrimitive ↔ χ ≠ 1 := fun χ => by
    rw [DirichletCharacter.isPrimitive_def]
    constructor
    · intro hp h1
      subst h1
      rw [DirichletCharacter.conductor_one] at hp
      exact hℓ_prime.ne_one hp.symm
    · intro hne
      rcases hℓ_prime.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hself
      · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hne
      · exact hself
  have hfilt : (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (·.IsPrimitive) =
      Finset.univ.erase (1 : DirichletCharacter ℂ ℓ) := by
    ext χ; simp [hprim_iff, Finset.mem_erase]
  rw [hfilt]
  have hall : ∑ χ : DirichletCharacter ℂ ℓ, χ a.val * star (χ b.val) =
      if a = b then ((ℓ - 1 : ℕ) : ℂ) else 0 := by
    have hmul : ∀ χ : DirichletCharacter ℂ ℓ, χ a.val * star (χ b.val) = χ (b.val)⁻¹ * χ a.val := by
      intro χ
      rw [mul_comm]
      congr 1
      have hunit : ‖χ b.val‖ = 1 := χ.unit_norm_eq_one b
      have hmul_s : χ b.val * star (χ b.val) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]; norm_num
      have hmul_i : χ b.val * χ (b.val)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ b.ne_zero, map_one]
      have hne0 : χ b.val ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul_s; exact zero_ne_one hmul_s
      exact mul_left_cancel₀ hne0 (hmul_s.trans hmul_i.symm)
    simp_rw [hmul]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit b) a.val,
      Nat.totient_prime hℓ_prime]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : b.val ≠ a.val := fun h => hab (Units.ext h.symm)
      simp [hab, hne]
  have h1mem : (1 : DirichletCharacter ℂ ℓ) ∈ (Finset.univ : Finset (DirichletCharacter ℂ ℓ)) :=
    Finset.mem_univ _
  have hsplit := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ ℓ => χ a.val * star (χ b.val)) h1mem
  have h1val : (1 : DirichletCharacter ℂ ℓ) a.val * star ((1 : DirichletCharacter ℂ ℓ) b.val) = 1 := by
    rw [MulChar.one_apply (Units.isUnit a), MulChar.one_apply (Units.isUnit b)]; simp
  rw [h1val, hall] at hsplit
  split_ifs at hsplit ⊢
  · have hcast : ((ℓ - 2 : ℕ) : ℂ) + 1 = ((ℓ - 1 : ℕ) : ℂ) := by
      have : (ℓ - 2) + 1 = ℓ - 1 := by omega
      exact_mod_cast this
    linear_combination hsplit - hcast
  · linear_combination hsplit

/-- Exact magnitude identity for prime-modulus primitive-character sums (`ℓ ≥ 3`):
    `‖if ℓ ∣ d then ((ℓ - 2 : ℕ) : ℂ) else -1‖ = 1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ d then 1 else 0)`. -/
theorem norm_prime_primitive_orthog {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (d : ℕ) :
    ‖if ℓ ∣ d then ((ℓ - 2 : ℕ) : ℂ) else (-1 : ℂ)‖ =
      1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ d then (1 : ℝ) else 0) := by
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  split_ifs
  · rw [Complex.norm_natCast, Nat.cast_sub (by omega : 2 ≤ ℓ)]
    push_cast; ring
  · simp

/-- Exact squarefree-modulus powerset expansion:
    `∏ ℓ ∈ U, (1 + (ℓ - 3) * 1_{ℓ | d}) = ∑ G ⊆ U, (∏ ℓ ∈ G, (ℓ - 3)) * 1_{(∏ ℓ ∈ G, ℓ) | d}`
    for any finite set `U` of distinct primes. -/
theorem prod_one_add_dvd_eq_sum_powerset (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime) (d : ℕ) :
    (∏ ℓ ∈ U, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ d then (1 : ℝ) else 0))) =
      ∑ G ∈ U.powerset, (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ d then (1 : ℝ) else 0) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hGU : G ⊆ U := Finset.mem_powerset.mp hG
  rw [Finset.prod_mul_distrib]
  congr 1
  have hdvd_iff : (∏ ℓ ∈ G, ℓ) ∣ d ↔ ∀ ℓ ∈ G, ℓ ∣ d := by
    induction G using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp : p.Prime := hU p (hGU (Finset.mem_insert_self p s))
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hU q (hGU (Finset.mem_insert_of_mem hq))
      rw [Finset.prod_insert hps]
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hne : p ≠ q := fun h => hps (h ▸ hq)
        exact (Nat.coprime_primes hp (hs q hq)).mpr hne
      have hmul_dvd : p * (∏ q ∈ s, q) ∣ d ↔ p ∣ d ∧ (∏ q ∈ s, q) ∣ d :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
         fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
      have hsub_s : s ⊆ U := fun q hq => hGU (Finset.mem_insert_of_mem hq)
      rw [hmul_dvd, ih (Finset.mem_powerset.mpr hsub_s) hsub_s]
      simp only [Finset.mem_insert, forall_eq_or_imp]
  by_cases hall : ∀ ℓ ∈ G, ℓ ∣ d
  · simp only [hdvd_iff.mpr hall, ↓reduceIte]
    exact Finset.prod_eq_one fun ℓ hℓ => by simp only [hall ℓ hℓ, ↓reduceIte]
  · have hnot_all : ¬ (∏ ℓ ∈ G, ℓ) ∣ d := fun h => hall (hdvd_iff.mp h)
    simp only [hnot_all, ↓reduceIte]
    push Not at hall
    obtain ⟨ℓ₀, hℓ₀G, hnot⟩ := hall
    exact Finset.prod_eq_zero hℓ₀G (by simp only [hnot, ↓reduceIte])

/-- Exact divisor-sum identity generating `φ(u) * C(u) = ∏_{ℓ ∈ U} (2ℓ - 3) / ℓ`! -/
theorem sum_powerset_primSpace_eq (U : Finset ℕ) (hU : ∀ ℓ ∈ U, 0 < ℓ) :
    ∑ G ∈ U.powerset, (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) / (∏ ℓ ∈ G, (ℓ : ℝ)) =
      ∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ) := by
  have hrew : ∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ) =
      ∏ ℓ ∈ U, (1 + ((ℓ : ℝ) - 3) / (ℓ : ℝ)) := by
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hU ℓ hℓ).ne'
    field_simp [hℓ0]; ring
  rw [hrew, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [Finset.prod_div_distrib]

/-- **1D `2g`-Spacing Companion Integral Bound (`spacing_coefficient`)**:
    For any finite set `P` of odd integers in `(0, P₂]`, any odd `g ≥ 1`, and any weights
    `a : ℕ → ℝ` with `0 ≤ a p ≤ 1`:
    `∑_{p ∈ P} ∑_{q ∈ P, q ≠ p, g ∣ |p - q|} (a p * a q) / √(p * q) ≤ (1 / g) * (2 * ∑_{p ∈ P} (√(P₂ / p) - 1))`. -/
theorem odd_prime_2g_spacing_bound (P : Finset ℕ) {P₂ : ℝ} {g : ℕ} (hg : 0 < g) (hg_odd : Odd g)
    (hP_odd : ∀ p ∈ P, Odd p) (hP_pos : ∀ p ∈ P, 0 < p) (hP_le : ∀ p ∈ P, (p : ℝ) ≤ P₂)
    (a : ℕ → ℝ) (ha0 : ∀ p ∈ P, 0 ≤ a p) (ha1 : ∀ p ∈ P, a p ≤ 1) :
    ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
        a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
      (1 / (g : ℝ)) * (2 * ∑ p ∈ P, (Real.sqrt (P₂ / (p : ℝ)) - 1)) := by
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  -- Step 1: Drop `a p * a q ≤ 1` and split `q ≠ p` into `p < q` and `q < p` (symmetric, factor 2!)
  have hdrop :
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          1 / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
    refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
    have hqP := (Finset.mem_filter.mp hq).1
    exact div_le_div_of_nonneg_right
      ((mul_le_mul (ha1 p hp) (ha1 q hqP) (ha0 q hqP) zero_le_one).trans_eq (one_mul 1))
      (Real.sqrt_nonneg _)
  have hsym :
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          1 / Real.sqrt ((p : ℝ) * (q : ℝ)) =
      2 * ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)),
          1 / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
    have hsplit_inner : ∀ p ∈ P,
        ∑ q ∈ P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            1 / Real.sqrt ((p : ℝ) * (q : ℝ)) =
        (∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)), 1 / Real.sqrt ((p : ℝ) * (q : ℝ))) +
        (∑ q ∈ P.filter (fun q => q < p ∧ g ∣ (p - q)), 1 / Real.sqrt ((p : ℝ) * (q : ℝ))) := by
      intro p _
      have hunion : P.filter (fun q => q ≠ p ∧ g ∣ Int.natAbs ((p : ℤ) - (q : ℤ))) =
          P.filter (fun q => p < q ∧ g ∣ (q - p)) ∪ P.filter (fun q => q < p ∧ g ∣ (p - q)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hq, hne, hd⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right
            have habs : Int.natAbs ((p : ℤ) - (q : ℤ)) = p - q := by omega
            exact ⟨hq, hlt, habs ▸ hd⟩
          · left
            have habs : Int.natAbs ((p : ℤ) - (q : ℤ)) = q - p := by omega
            exact ⟨hq, hgt, habs ▸ hd⟩
        · rintro (⟨hq, hgt, hd⟩ | ⟨hq, hlt, hd⟩)
          · have habs : Int.natAbs ((p : ℤ) - (q : ℤ)) = q - p := by omega
            exact ⟨hq, ne_of_gt hgt, habs.symm ▸ hd⟩
          · have habs : Int.natAbs ((p : ℤ) - (q : ℤ)) = p - q := by omega
            exact ⟨hq, ne_of_lt hlt, habs.symm ▸ hd⟩
      have hdisj : Disjoint (P.filter (fun q => p < q ∧ g ∣ (q - p)))
          (P.filter (fun q => q < p ∧ g ∣ (p - q))) := by
        refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
        have := (Finset.mem_filter.mp h1).2.1
        have := (Finset.mem_filter.mp h2).2.1
        omega
      rw [hunion, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
    have hswap :
        ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q < p ∧ g ∣ (p - q)), 1 / Real.sqrt ((p : ℝ) * (q : ℝ)) =
        ∑ q ∈ P, ∑ p ∈ P.filter (fun p => q < p ∧ g ∣ (p - q)), 1 / Real.sqrt ((q : ℝ) * (p : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [mul_comm (p : ℝ) (q : ℝ)]
    rw [hswap]; ring
  -- Step 2: For each fixed odd `p ∈ P`, every `q ∈ P` with `p < q` and `g ∣ q - p` satisfies `2g ∣ q - p`!
  -- Hence `q = p + 2 * g * k` (`k ≥ 1`), and `1 / √(p + 2gk) ≤ (1 / g) * (√(p + 2gk) - √(p + 2g(k-1)))`!
  have hinner : ∀ p ∈ P,
      ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)), 1 / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        (1 / (g : ℝ)) * (Real.sqrt (P₂ / (p : ℝ)) - 1) := by
    intro p hp
    have hp_pos : 0 < p := hP_pos p hp
    have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hP2_ge : (p : ℝ) ≤ P₂ := hP_le p hp
    have h2g_dvd : ∀ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)), (2 * g) ∣ (q - p) := by
      intro q hq
      obtain ⟨hqP, hlt, hd⟩ := Finset.mem_filter.mp hq
      have heven : 2 ∣ (q - p) := by
        obtain ⟨a, ha⟩ := hP_odd p hp
        obtain ⟨b, hb⟩ := hP_odd q hqP
        refine ⟨b - a, ?_⟩; omega
      have hcop : Nat.Coprime 2 g := by
        obtain ⟨m, rfl⟩ := hg_odd
        exact Nat.coprime_two_left.mpr (odd_two_mul_add_one m)
      exact hcop.mul_dvd_of_dvd_of_dvd heven hd
    -- Map each `q` injectively to `k = (q - p) / (2 * g) ∈ [1, K]` where `K = ⌊(P₂ - p) / (2g)⌋`
    let K : ℕ := Nat.floor ((P₂ - (p : ℝ)) / (2 * (g : ℝ)))
    have hq_to_k : ∀ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)),
        (q - p) / (2 * g) ∈ Finset.Icc 1 K ∧ q = p + 2 * g * ((q - p) / (2 * g)) := by
      intro q hq
      have h2gd := h2g_dvd q hq
      obtain ⟨hqP, hlt, _⟩ := Finset.mem_filter.mp hq
      have hq_eq : q = p + 2 * g * ((q - p) / (2 * g)) := by
        have := Nat.mul_div_cancel' h2gd; omega
      have hk1 : 1 ≤ (q - p) / (2 * g) := by
        by_contra h0; push Not at h0
        have hz : (q - p) / (2 * g) = 0 := Nat.lt_one_iff.mp h0
        rw [hz, Nat.mul_zero, Nat.add_zero] at hq_eq
        omega
      have hkK : (q - p) / (2 * g) ≤ K := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (g : ℝ))]
        have hqR : (q : ℝ) ≤ P₂ := hP_le q hqP
        have hcast : (q : ℝ) = (p : ℝ) + (((q - p) / (2 * g) : ℕ) : ℝ) * (2 * (g : ℝ)) := by
          have : q = p + ((q - p) / (2 * g)) * (2 * g) := by rw [Nat.mul_comm]; exact hq_eq
          exact_mod_cast this
        linarith
      exact ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩, hq_eq⟩
    have hsum_le_Icc :
        ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)), 1 / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 K, 1 / Real.sqrt ((p : ℝ) * ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ))) := by
      -- Map `q ↦ (q - p) / (2 * g)` injectively into `Finset.Icc 1 K`
      have hinj : Set.InjOn (fun q : ℕ => (q - p) / (2 * g))
          (P.filter (fun q => p < q ∧ g ∣ (q - p))) := by
        intro q₁ hq₁ q₂ hq₂ heq
        dsimp only at heq
        have h1 := (hq_to_k q₁ hq₁).2
        have h2 := (hq_to_k q₂ hq₂).2
        rw [h1, h2, heq]
      have himg_sub : (P.filter (fun q => p < q ∧ g ∣ (q - p))).image (fun q => (q - p) / (2 * g)) ⊆
          Finset.Icc 1 K := by
        intro k hk
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
        exact (hq_to_k q hq).1
      have hrew :
          ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)), 1 / Real.sqrt ((p : ℝ) * (q : ℝ)) =
          ∑ k ∈ (P.filter (fun q => p < q ∧ g ∣ (q - p))).image (fun q => (q - p) / (2 * g)),
            1 / Real.sqrt ((p : ℝ) * ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ))) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq_eq := (hq_to_k q hq).2
        congr 2; congr 1
        exact_mod_cast hq_eq
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
    -- Elementary telescoping: `1 / √(p + 2gk) ≤ (√(p + 2gk) - √(p + 2g(k-1))) / g`!
    have htel_step : ∀ k : ℕ, 1 ≤ k →
        1 / Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ)) ≤
          (Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ)) -
            Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * ((k - 1 : ℕ) : ℝ))) / (g : ℝ) := by
      intro k hk
      set u : ℝ := (p : ℝ) + 2 * (g : ℝ) * (k : ℝ)
      set v : ℝ := (p : ℝ) + 2 * (g : ℝ) * ((k - 1 : ℕ) : ℝ)
      have hv_pos : 0 < v := by dsimp [v]; positivity
      have huv : u - v = 2 * (g : ℝ) := by
        dsimp [u, v]
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
        rw [hk_cast]; ring
      have hu_pos : 0 < u := by linarith
      have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      have hsq_v : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
      have hdiff_sq : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = 2 * (g : ℝ) := by
        nlinarith [hsq_u, hsq_v, huv]
      have hsum_le : Real.sqrt u + Real.sqrt v ≤ 2 * Real.sqrt u := by
        have : Real.sqrt v ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
        linarith
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hu_pos) hgR]
      nlinarith [Real.sqrt_pos.mpr hu_pos, Real.sqrt_pos.mpr hv_pos]
    have htel_sum :
        ∑ k ∈ Finset.Icc 1 K, 1 / Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ)) ≤
          (Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (K : ℝ)) - Real.sqrt (p : ℝ)) / (g : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 K, 1 / Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ))
          ≤ ∑ k ∈ Finset.Icc 1 K,
              (Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ)) -
                Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * ((k - 1 : ℕ) : ℝ))) / (g : ℝ) :=
            Finset.sum_le_sum fun k hk => htel_step k (Finset.mem_Icc.mp hk).1
        _ = (∑ k ∈ Finset.range K,
              (Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * ((k + 1 : ℕ) : ℝ)) -
                Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ)))) / (g : ℝ) := by
            rw [← Finset.sum_div]
            congr 1
            refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
            · intro k₁ hk₁ k₂ hk₂ h; dsimp only at h
              have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega
            · intro j hj; have := Finset.mem_range.mp hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
            · intro k hk
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have heq : k - 1 + 1 = k := by omega
              rw [heq]
        _ = (Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (K : ℝ)) - Real.sqrt (p : ℝ)) / (g : ℝ) := by
            rw [Finset.sum_range_sub (fun k : ℕ => Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ))) K]
            simp
    have hK_le_P2 : (p : ℝ) + 2 * (g : ℝ) * (K : ℝ) ≤ P₂ := by
      have hfl : (K : ℝ) ≤ (P₂ - (p : ℝ)) / (2 * (g : ℝ)) :=
        Nat.floor_le (div_nonneg (by linarith) (by positivity : (0 : ℝ) ≤ 2 * (g : ℝ)))
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (g : ℝ))).mp hfl
      linarith
    calc ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)), 1 / Real.sqrt ((p : ℝ) * (q : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 K, 1 / Real.sqrt ((p : ℝ) * ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ))) := hsum_le_Icc
      _ = (1 / Real.sqrt (p : ℝ)) * ∑ k ∈ Finset.Icc 1 K, 1 / Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Real.sqrt_mul hpR_pos.le]; ring
      _ ≤ (1 / Real.sqrt (p : ℝ)) * ((Real.sqrt ((p : ℝ) + 2 * (g : ℝ) * (K : ℝ)) - Real.sqrt (p : ℝ)) / (g : ℝ)) :=
          mul_le_mul_of_nonneg_left htel_sum (by positivity)
      _ ≤ (1 / Real.sqrt (p : ℝ)) * ((Real.sqrt P₂ - Real.sqrt (p : ℝ)) / (g : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right (sub_le_sub_right (Real.sqrt_le_sqrt hK_le_P2) _) hgR.le
      _ = (1 / (g : ℝ)) * (Real.sqrt (P₂ / (p : ℝ)) - 1) := by
          rw [Real.sqrt_div (hpR_pos.le.trans hP2_ge)]
          field_simp [(Real.sqrt_pos.mpr hpR_pos).ne', hgR.ne']
  calc _ ≤ 2 * ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q ∧ g ∣ (q - p)),
              1 / Real.sqrt ((p : ℝ) * (q : ℝ)) := hdrop.trans (le_of_eq hsym)
    _ ≤ 2 * ∑ p ∈ P, (1 / (g : ℝ)) * (Real.sqrt (P₂ / (p : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) zero_le_two
    _ = (1 / (g : ℝ)) * (2 * ∑ p ∈ P, (Real.sqrt (P₂ / (p : ℝ)) - 1)) := by
        rw [← Finset.mul_sum]; ring

/-- **Peak Bound for `spacing_coefficient`** (lines 1514–1521 of `verify_42p83_to_661.py`):
    For `0 < p ≤ P₂`, setting `t = log p - log P₂ ≤ 0`,
    `√(P₂ / p) - 1 = (P₂ / p) * (exp(t / 2) - exp t)` and `exp(t / 2) - exp t ≤ 1 / 4`. -/
theorem spacing_peak_identity_and_bound {p P₂ : ℝ} (hp : 0 < p) (hpP : p ≤ P₂) :
    let t := Real.log p - Real.log P₂
    Real.sqrt (P₂ / p) - 1 = (P₂ / p) * (Real.exp (t / 2) - Real.exp t) ∧
    Real.exp (t / 2) - Real.exp t ≤ 1 / 4 := by
  intro t
  have hP2 : 0 < P₂ := lt_of_lt_of_le hp hpP
  have het : Real.exp t = p / P₂ := by
    dsimp [t]; rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hP2]
  have het2 : Real.exp (t / 2) = Real.sqrt (p / P₂) := by
    have hsq : Real.exp (t / 2) ^ 2 = p / P₂ := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (t / 2) = t by push_cast; ring]
      exact het
    rw [← Real.sqrt_sq (Real.exp_pos (t / 2)).le, hsq]
  constructor
  · rw [het, het2, Real.sqrt_div hP2.le, Real.sqrt_div hp.le]
    have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
    have hsP : Real.sqrt P₂ ^ 2 = P₂ := Real.sq_sqrt hP2.le
    field_simp [hp.ne', hP2.ne', (Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr hP2).ne']
    nlinarith [hsp, hsP]
  · have hsq : Real.exp t = Real.exp (t / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (t / 2) = t by push_cast; ring]
    rw [hsq]
    nlinarith [sq_nonneg (Real.exp (t / 2) - 1 / 2)]

/-- **Primitive-Character Mean-Square Orthogonality Bound (`D(u)`, `C(u)`)**:
    Given an odd squarefree modulus `u = ∏ ℓ ∈ U, ℓ` (with `U` a finite set of odd primes `≥ 3`),
    a finite set `P` of odd primes coprime to `u` with nonnegative weights `a : ℕ → ℝ`, and a
    1D `2g`-spacing upper bound `M_off` valid for every odd divisor `g = ∏ ℓ ∈ G, ℓ` (`G ⊆ U`),
    the mean-square over primitive characters satisfies:
    `(1 / φ(u)) * ∑*_{χ mod u} ‖S(χ, t)‖^2 ≤ D(u) * (∑_{p ∈ P} a p^2 / p) + C(u) * M_off`,
    and hence its `L²` norm is bounded by `D(u)^(1/2) * √M_diag + C(u)^(1/2) * √M_off`! -/
theorem primitive_char_l2_bound
    (U : Finset ℕ) (hU_prime : ∀ ℓ ∈ U, ℓ.Prime) (hU3 : ∀ ℓ ∈ U, 3 ≤ ℓ)
    (P : Finset ℕ) (_hP_pos : ∀ p ∈ P, 0 < p)
    (a : ℕ → ℝ) (_ha0 : ∀ p ∈ P, 0 ≤ a p)
    (M_diag M_off : ℝ) (hMd_nn : 0 ≤ M_diag) (hMo_nn : 0 ≤ M_off)
    (hdiag : ∑ p ∈ P, a p ^ 2 / (p : ℝ) ≤ M_diag)
    (hoff : ∀ G ∈ U.powerset,
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
          a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤
        M_off / (∏ ℓ ∈ G, (ℓ : ℝ)))
    (S_normSq_avg : ℝ)
    (h_orth : S_normSq_avg ≤
      (1 / (∏ ℓ ∈ U, ((ℓ : ℝ) - 1))) *
        ((∏ ℓ ∈ U, ((ℓ : ℝ) - 2)) * (∑ p ∈ P, a p ^ 2 / (p : ℝ)) +
          ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p),
            (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
              ∏ ℓ ∈ U, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)))) :
    S_normSq_avg ≤ primDiagFactor U * M_diag + primSpaceFactor U * M_off ∧
    Real.sqrt (max 0 S_normSq_avg) ≤
      Real.sqrt (primDiagFactor U) * Real.sqrt M_diag +
      Real.sqrt (primSpaceFactor U) * Real.sqrt M_off := by
  have hphi_pos : 0 < ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU3 ℓ hℓ
    linarith
  have hphi_ne : (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) ≠ 0 := hphi_pos.ne'
  have hdiag_fac : (∏ ℓ ∈ U, ((ℓ : ℝ) - 2)) / (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) = primDiagFactor U := by
    unfold primDiagFactor; rw [Finset.prod_div_distrib]
  have hspace_fac : (∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) = primSpaceFactor U := by
    unfold primSpaceFactor
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun ℓ _ => div_div _ _ _
  have hoff_total :
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p),
        (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
          ∏ ℓ ∈ U, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) ≤
      (∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) * M_off := by
    have hexpand :
        ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p),
          (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
            ∏ ℓ ∈ U, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) =
        ∑ G ∈ U.powerset, (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) *
          ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
            a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
      calc ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p),
            (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
              ∏ ℓ ∈ U, (1 + ((ℓ : ℝ) - 3) * (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0))
          = ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p), ∑ G ∈ U.powerset,
              (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) := by
            simp_rw [prod_one_add_dvd_eq_sum_powerset U hU_prime, Finset.mul_sum]
        _ = ∑ p ∈ P, ∑ G ∈ U.powerset, ∑ q ∈ P.filter (fun q => q ≠ p),
              (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ G ∈ U.powerset, ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p),
              (a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))) *
                ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (if (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then (1 : ℝ) else 0)) :=
            Finset.sum_comm
        _ = ∑ G ∈ U.powerset, (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) *
              ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
                a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ)) := by
            refine Finset.sum_congr rfl fun G _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases h1 : q ≠ p <;> by_cases h2 : (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) <;>
              simp [h1, h2, mul_comm]
    rw [hexpand, ← sum_powerset_primSpace_eq U (fun ℓ hℓ => lt_of_lt_of_le (by omega : 0 < 3) (hU3 ℓ hℓ)),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun G hG => ?_
    have hG3 : ∀ ℓ ∈ G, 0 ≤ (ℓ : ℝ) - 3 := fun ℓ hℓ => by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU3 ℓ ((Finset.mem_powerset.mp hG) hℓ)
      linarith
    calc (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) *
            ∑ p ∈ P, ∑ q ∈ P.filter (fun q => q ≠ p ∧ (∏ ℓ ∈ G, ℓ) ∣ Int.natAbs ((p : ℤ) - (q : ℤ))),
              a p * a q / Real.sqrt ((p : ℝ) * (q : ℝ))
        ≤ (∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) * (M_off / (∏ ℓ ∈ G, (ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left (hoff G hG) (Finset.prod_nonneg hG3)
      _ = ((∏ ℓ ∈ G, ((ℓ : ℝ) - 3)) / (∏ ℓ ∈ G, (ℓ : ℝ))) * M_off := by ring
  have hmain : S_normSq_avg ≤ primDiagFactor U * M_diag + primSpaceFactor U * M_off := by
    have hD_nn : 0 ≤ ∏ ℓ ∈ U, ((ℓ : ℝ) - 2) := Finset.prod_nonneg fun ℓ hℓ => by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU3 ℓ hℓ
      linarith
    calc S_normSq_avg
        ≤ (1 / (∏ ℓ ∈ U, ((ℓ : ℝ) - 1))) *
            ((∏ ℓ ∈ U, ((ℓ : ℝ) - 2)) * M_diag + (∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) * M_off) :=
          h_orth.trans (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hdiag hD_nn) hoff_total) (by positivity))
      _ = ((∏ ℓ ∈ U, ((ℓ : ℝ) - 2)) / (∏ ℓ ∈ U, ((ℓ : ℝ) - 1))) * M_diag +
            ((∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / (ℓ : ℝ)) / (∏ ℓ ∈ U, ((ℓ : ℝ) - 1))) * M_off := by ring
      _ = primDiagFactor U * M_diag + primSpaceFactor U * M_off := by rw [hdiag_fac, hspace_fac]
  refine ⟨hmain, ?_⟩
  have hD_nn := primDiagFactor_nonneg hU3
  have hC_nn := primSpaceFactor_nonneg hU3
  have hle_max : max 0 S_normSq_avg ≤ primDiagFactor U * M_diag + primSpaceFactor U * M_off :=
    max_le (add_nonneg (mul_nonneg hD_nn hMd_nn) (mul_nonneg hC_nn hMo_nn)) hmain
  have hrhs_nn : 0 ≤ Real.sqrt (primDiagFactor U) * Real.sqrt M_diag +
      Real.sqrt (primSpaceFactor U) * Real.sqrt M_off := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nn, hle_max.trans ?_⟩
  have hsq1 : (Real.sqrt (primDiagFactor U) * Real.sqrt M_diag) ^ 2 = primDiagFactor U * M_diag := by
    rw [mul_pow, Real.sq_sqrt hD_nn, Real.sq_sqrt hMd_nn]
  have hsq2 : (Real.sqrt (primSpaceFactor U) * Real.sqrt M_off) ^ 2 = primSpaceFactor U * M_off := by
    rw [mul_pow, Real.sq_sqrt hC_nn, Real.sq_sqrt hMo_nn]
  have hcross : 0 ≤ (Real.sqrt (primDiagFactor U) * Real.sqrt M_diag) *
      (Real.sqrt (primSpaceFactor U) * Real.sqrt M_off) := by positivity
  nlinarith [sq_nonneg (Real.sqrt (primDiagFactor U) * Real.sqrt M_diag),
    sq_nonneg (Real.sqrt (primSpaceFactor U) * Real.sqrt M_off)]

/-! ## Part 3: Soundness of `evalSingleEnv`, `evalDoubleEnv`, `evalHybridBranch` & `evalFamilyWitness` -/

/-- Real-valued single-envelope spectral integral bound corresponding to `CertTypes.evalSingleEnv`:
    `(1 / π) * scale * ((m0 * c + m1 * f) * mass + (m0 * s) * logM)`. -/
def singleEnvReal (m0 m1 scale c s f mass logM : ℝ) : ℝ :=
  (((m0 * c + m1 * f) * mass + (m0 * s) * logM) * scale) / Real.pi

/-- Real-valued double-envelope spectral integral bound corresponding to `CertTypes.evalDoubleEnv`:
    `(1 / π) * scale * ((m0*r0*s0 + m1*(rt*s0 + r0*st) + m2*rt*st) * mass + (m0*(rd*s0 + r0*sd) + m1*(rd*st + rt*sd)) * logM + (m0*rd*sd) * (maxLog * logM))`. -/
def doubleEnvReal (m0 m1 m2 scale r0 rd rt s0 sd st mass logM maxLog : ℝ) : ℝ :=
  (((m0 * r0 * s0 + m1 * (rt * s0 + r0 * st) + m2 * rt * st) * mass +
    (m0 * (rd * s0 + r0 * sd) + m1 * (rd * st + rt * sd)) * logM +
    (m0 * rd * sd) * (maxLog * logM)) * scale) / Real.pi

private lemma ite_none_eq_some {α : Type*} {p : Prop} [Decidable p] {o : Option α} {x : α}
    (h : (if p then none else o) = some x) : ¬ p ∧ o = some x := by
  by_cases hp : p
  · simp [hp] at h
  · exact ⟨hp, by simpa [hp] using h⟩

private lemma option_bind_eq_some.{u} {α β : Type u} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => simp [bind, Option.bind] at h
  | some x => exact ⟨x, rfl, by simpa [bind, Option.bind] using h⟩

/-- Exact soundness of `CertTypes.evalSingleEnv` in `ℝ`. -/
theorem evalSingleEnv_sound
    {grids : SharedPrimeGrids} {envTab : EnvTab} {mode : WeightMode}
    {envIdx : ℕ} {mSci lSci outSci : SciHi}
    (heval : evalSingleEnv grids envTab mode envIdx mSci lSci = some outSci)
    {m0 m1 scale c s f mass logM : ℝ}
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hsc : 0 ≤ scale)
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hf0 : 0 ≤ f) (hmass0 : 0 ≤ mass) (hlogM0 : 0 ≤ logM)
    (hMom : match mode with
      | .quad => SciHi.MemUpper m0 grids.betaMomentsSci.1 ∧ SciHi.MemUpper m1 grids.betaMomentsSci.2.1 ∧
                 SciHi.MemUpper scale (SciHi.ofNat 1)
      | .linear => SciHi.MemUpper m0 grids.linearMomentsSci.1 ∧ SciHi.MemUpper m1 grids.linearMomentsSci.2.1 ∧
                   SciHi.MemUpper scale grids.expThreeHalfDelta)
    (hEnv : ∀ e, envTab.get envIdx = some e →
      SciHi.MemUpper c e.1 ∧ SciHi.MemUpper s e.2.1 ∧ SciHi.MemUpper f e.2.2)
    (hMass : SciHi.MemUpper mass mSci) (hLogM : SciHi.MemUpper logM lSci) :
    SciHi.MemUpper (singleEnvReal m0 m1 scale c s f mass logM) outSci := by
  unfold evalSingleEnv at heval
  obtain ⟨⟨cSci, sSci, fSci⟩, hget, heval⟩ := option_bind_eq_some heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  simp only [Option.some.injEq] at heval
  subst heval
  obtain ⟨hcM, hsM, hfM⟩ := hEnv (cSci, sSci, fSci) hget
  have ⟨hm0M, hm1M, hscM⟩ :
      SciHi.MemUpper m0 (match mode with | .quad => grids.betaMomentsSci.1 | .linear => grids.linearMomentsSci.1) ∧
      SciHi.MemUpper m1 (match mode with | .quad => grids.betaMomentsSci.2.1 | .linear => grids.linearMomentsSci.2.1) ∧
      SciHi.MemUpper scale (match mode with | .quad => SciHi.ofNat 1 | .linear => grids.expThreeHalfDelta) := by
    cases mode <;> exact hMom
  have hff := SciHi.add_mem (mul_nonneg hm0 hc0) (mul_nonneg hm1 hf0)
    (SciHi.mul_mem hm0 hc0 hm0M hcM) (SciHi.mul_mem hm1 hf0 hm1M hfM)
  have hlf := SciHi.mul_mem hm0 hs0 hm0M hsM
  have hraw := SciHi.add_mem (mul_nonneg (by positivity) hmass0) (mul_nonneg (by positivity) hlogM0)
    (SciHi.mul_mem (by positivity) hmass0 hff hMass)
    (SciHi.mul_mem (by positivity) hlogM0 hlf hLogM)
  have hnum := SciHi.mul_mem (by positivity) hsc hraw hscM
  have hpi_lo : (0 : ℤ) < (GridI.ofRatParts 314 100).lo := by decide
  have hpi_le : ((GridI.ofRatParts 314 100).lo : ℝ) / (SCALE : ℝ) ≤ Real.pi := by
    have hm := (GridI.ofRatParts_mem 314 (by decide : 0 < 100)).1
    have hpi : (314 : ℝ) / 100 ≤ Real.pi := by linarith [Real.pi_gt_d2]
    exact hm.trans (by norm_num at hpi ⊢; exact hpi)
  have hres := SciHi.divPosLo_mem (by positivity) hpi_lo hpi_le hnum
  cases mode <;> simpa [singleEnvReal] using hres

/-- Exact soundness of `CertTypes.evalDoubleEnv` in `ℝ`. -/
theorem evalDoubleEnv_sound
    {grids : SharedPrimeGrids} {envTab : EnvTab} {mode : WeightMode}
    {rIdx sIdx cap stepInv : ℕ} {mSci lSci outSci : SciHi}
    (hstep : 0 < stepInv)
    (heval : evalDoubleEnv grids envTab mode rIdx sIdx mSci lSci cap stepInv = some outSci)
    {m0 m1 m2 scale r0 rd rt s0 sd st mass logM : ℝ}
    (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hsc : 0 ≤ scale)
    (hr0 : 0 ≤ r0) (hrd : 0 ≤ rd) (hrt : 0 ≤ rt)
    (hs0 : 0 ≤ s0) (hsd : 0 ≤ sd) (hst : 0 ≤ st)
    (hmass0 : 0 ≤ mass) (hlogM0 : 0 ≤ logM)
    (hMom : match mode with
      | .quad => SciHi.MemUpper m0 grids.betaMomentsSci.1 ∧ SciHi.MemUpper m1 grids.betaMomentsSci.2.1 ∧
                 SciHi.MemUpper m2 grids.betaMomentsSci.2.2 ∧ SciHi.MemUpper scale (SciHi.ofNat 1)
      | .linear => SciHi.MemUpper m0 grids.linearMomentsSci.1 ∧ SciHi.MemUpper m1 grids.linearMomentsSci.2.1 ∧
                   SciHi.MemUpper m2 grids.linearMomentsSci.2.2 ∧ SciHi.MemUpper scale grids.expThreeHalfDelta)
    (hEnvR : ∀ e, envTab.get rIdx = some e →
      SciHi.MemUpper r0 e.1 ∧ SciHi.MemUpper rd e.2.1 ∧ SciHi.MemUpper rt e.2.2)
    (hEnvS : ∀ e, envTab.get sIdx = some e →
      SciHi.MemUpper s0 e.1 ∧ SciHi.MemUpper sd e.2.1 ∧ SciHi.MemUpper st e.2.2)
    (hMass : SciHi.MemUpper mass mSci) (hLogM : SciHi.MemUpper logM lSci) :
    SciHi.MemUpper (doubleEnvReal m0 m1 m2 scale r0 rd rt s0 sd st mass logM ((cap : ℝ) / (stepInv : ℝ))) outSci := by
  unfold evalDoubleEnv at heval
  obtain ⟨⟨r0S, rdS, rtS⟩, hgetR, heval⟩ := option_bind_eq_some heval
  dsimp only at heval
  obtain ⟨⟨s0S, sdS, stS⟩, hgetS, heval⟩ := option_bind_eq_some heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  simp only [Option.some.injEq] at heval
  subst heval
  obtain ⟨hr0M, hrdM, hrtM⟩ := hEnvR (r0S, rdS, rtS) hgetR
  obtain ⟨hs0M, hsdM, hstM⟩ := hEnvS (s0S, sdS, stS) hgetS
  have ⟨hm0M, hm1M, hm2M, hscM⟩ :
      SciHi.MemUpper m0 (match mode with | .quad => grids.betaMomentsSci.1 | .linear => grids.linearMomentsSci.1) ∧
      SciHi.MemUpper m1 (match mode with | .quad => grids.betaMomentsSci.2.1 | .linear => grids.linearMomentsSci.2.1) ∧
      SciHi.MemUpper m2 (match mode with | .quad => grids.betaMomentsSci.2.2 | .linear => grids.linearMomentsSci.2.2) ∧
      SciHi.MemUpper scale (match mode with | .quad => SciHi.ofNat 1 | .linear => grids.expThreeHalfDelta) := by
    cases mode <;> exact hMom
  have hmaxLog : SciHi.MemUpper ((cap : ℝ) / (stepInv : ℝ))
      (SciHi.ofScaled12 (GridI.ofRatParts (cap : ℤ) stepInv).hi) := by
    apply SciHi.ofScaled12_mem (by positivity)
    simpa using (GridI.ofRatParts_mem (cap : ℤ) hstep).2
  have hsec := SciHi.mul_mem (by positivity) hlogM0 hmaxLog hLogM
  have hff1 := SciHi.mul_mem (by positivity) hs0 (SciHi.mul_mem hm0 hr0 hm0M hr0M) hs0M
  have hff2 := SciHi.mul_mem hm1 (by positivity) hm1M
    (SciHi.add_mem (by positivity) (by positivity) (SciHi.mul_mem hrt hs0 hrtM hs0M) (SciHi.mul_mem hr0 hst hr0M hstM))
  have hff3 := SciHi.mul_mem (by positivity) hst (SciHi.mul_mem hm2 hrt hm2M hrtM) hstM
  have hff := SciHi.add_mem (by positivity) (by positivity)
    (SciHi.add_mem (by positivity) (by positivity) hff1 hff2) hff3
  have hlf1 := SciHi.mul_mem hm0 (by positivity) hm0M
    (SciHi.add_mem (by positivity) (by positivity) (SciHi.mul_mem hrd hs0 hrdM hs0M) (SciHi.mul_mem hr0 hsd hr0M hsdM))
  have hlf2 := SciHi.mul_mem hm1 (by positivity) hm1M
    (SciHi.add_mem (by positivity) (by positivity) (SciHi.mul_mem hrd hst hrdM hstM) (SciHi.mul_mem hrt hsd hrtM hsdM))
  have hlf := SciHi.add_mem (by positivity) (by positivity) hlf1 hlf2
  have hsf := SciHi.mul_mem (by positivity) hsd (SciHi.mul_mem hm0 hrd hm0M hrdM) hsdM
  have hraw := SciHi.add_mem (by positivity) (by positivity)
    (SciHi.add_mem (by positivity) (by positivity)
      (SciHi.mul_mem (by positivity) hmass0 hff hMass)
      (SciHi.mul_mem (by positivity) hlogM0 hlf hLogM))
    (SciHi.mul_mem (by positivity) (by positivity) hsf hsec)
  have hnum := SciHi.mul_mem (by positivity) hsc hraw hscM
  have hpi_lo : (0 : ℤ) < (GridI.ofRatParts 314 100).lo := by decide
  have hpi_le : ((GridI.ofRatParts 314 100).lo : ℝ) / (SCALE : ℝ) ≤ Real.pi := by
    have hm := (GridI.ofRatParts_mem 314 (by decide : 0 < 100)).1
    have hpi : (314 : ℝ) / 100 ≤ Real.pi := by linarith [Real.pi_gt_d2]
    exact hm.trans (by norm_num at hpi ⊢; exact hpi)
  have hres := SciHi.divPosLo_mem (by positivity) hpi_lo hpi_le hnum
  cases mode <;> simpa [doubleEnvReal] using hres

/-- **Hybrid Geometric-Mean Cauchy–Schwarz Inequality (eq. 18)**:
    For any finite index set `ι` and nonnegative `A_i, B_i ≥ 0`,
    `∑ i, min (A i) (B i) ≤ min (∑ i, A i) (min (∑ i, B i) (√((∑ i, √(A i * B i) ...))))`,
    and specifically for factorized weights `w_i ≥ 0` with `D_i, C_i ≥ 0`:
    `∑ i, w i * min (C i^(1/2) * r1 * E_S i) (D i^(1/2) * E_R i * E_S i)`
    is bounded by ALL THREE branches:
    (1) `r1 * ∑ i, w i * C i^(1/2) * E_S i`,
    (2) `∑ i, w i * D i^(1/2) * E_R i * E_S i`, AND
    (3) `√( (r1 * ∑ i, w i * D i^(1/4) * C i^(1/4) * E_S i) * (∑ i, w i * D i^(1/4) * C i^(1/4) * E_R i * E_S i) )`! -/
theorem hybrid_geometric_mean_cap {ι : Type*} (s : Finset ι)
    (w D C E_R E_S : ι → ℝ) {r1 : ℝ} (hr1 : 0 ≤ r1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hD : ∀ i ∈ s, 0 ≤ D i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (hR : ∀ i ∈ s, 0 ≤ E_R i) (hS : ∀ i ∈ s, 0 ≤ E_S i) :
    let sumOff := ∑ i ∈ s, w i * min (Real.sqrt (C i) * r1 * E_S i) (Real.sqrt (D i) * E_R i * E_S i)
    let b1 := r1 * ∑ i ∈ s, w i * Real.sqrt (C i) * E_S i
    let b2 := ∑ i ∈ s, w i * Real.sqrt (D i) * E_R i * E_S i
    let q1 := ∑ i ∈ s, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i
    let q2 := ∑ i ∈ s, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_R i * E_S i
    sumOff ≤ min b1 (min b2 (Real.sqrt ((r1 * q1) * q2))) := by
  intro sumOff b1 b2 q1 q2
  refine le_min ?_ (le_min ?_ ?_)
  · -- Branch 1: `min ≤ first`
    dsimp [sumOff, b1]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (Real.sqrt (C i) * r1 * E_S i)
      (Real.sqrt (D i) * E_R i * E_S i)) (hw i hi)
    linarith
  · -- Branch 2: `min ≤ second`
    dsimp [sumOff, b2]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (Real.sqrt (C i) * r1 * E_S i)
      (Real.sqrt (D i) * E_R i * E_S i)) (hw i hi)
    linarith
  · -- Branch 3: `min(x, y) ≤ √(x * y)` + Cauchy-Schwarz!
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => Real.sqrt (w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (r1 * E_S i)))
      (fun i => Real.sqrt (w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (E_R i * E_S i)))
    have hpw : ∀ i ∈ s,
        w i * min (Real.sqrt (C i) * r1 * E_S i) (Real.sqrt (D i) * E_R i * E_S i) ≤
          Real.sqrt (w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (r1 * E_S i)) *
          Real.sqrt (w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (E_R i * E_S i)) := by
      intro i hi
      have hwi := hw i hi; have hDi := hD i hi; have hCi := hC i hi
      have hRi := hR i hi; have hSi := hS i hi
      have h1nn : 0 ≤ Real.sqrt (C i) * r1 * E_S i := by positivity
      have h2nn : 0 ≤ Real.sqrt (D i) * E_R i * E_S i := by positivity
      have hmin_le : min (Real.sqrt (C i) * r1 * E_S i) (Real.sqrt (D i) * E_R i * E_S i) ≤
          Real.sqrt ((Real.sqrt (C i) * r1 * E_S i) * (Real.sqrt (D i) * E_R i * E_S i)) := by
        rw [Real.le_sqrt (le_min h1nn h2nn) (mul_nonneg h1nn h2nn), sq]
        exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min h1nn h2nn) h1nn
      have hD4 : (D i ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (D i) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (D i ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hDi]
        norm_num
      have hC4 : (C i ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (C i) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (C i ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hCi]
        norm_num
      rw [← Real.sqrt_mul (by positivity)]
      have hrew :
          w i * Real.sqrt ((Real.sqrt (C i) * r1 * E_S i) * (Real.sqrt (D i) * E_R i * E_S i)) =
          Real.sqrt ((w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (r1 * E_S i)) *
            (w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (E_R i * E_S i))) := by
        conv_lhs => rw [← Real.sqrt_sq hwi, ← Real.sqrt_mul (sq_nonneg (w i))]
        congr 1
        have hsq : (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) =
            Real.sqrt (D i) * Real.sqrt (C i) := by
          calc _ = (D i ^ (1 / 4 : ℝ)) ^ 2 * (C i ^ (1 / 4 : ℝ)) ^ 2 := by ring
            _ = Real.sqrt (D i) * Real.sqrt (C i) := by rw [hD4, hC4]
        calc w i ^ 2 * (Real.sqrt (C i) * r1 * E_S i * (Real.sqrt (D i) * E_R i * E_S i))
            = w i ^ 2 * (Real.sqrt (D i) * Real.sqrt (C i)) * (r1 * E_S i * (E_R i * E_S i)) := by ring
          _ = w i ^ 2 * ((D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ))) *
                (r1 * E_S i * (E_R i * E_S i)) := by rw [hsq]
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left hmin_le hwi).trans (le_of_eq hrew)
    have hsum_nn : 0 ≤ sumOff := Finset.sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (le_min (by have := hS i hi; positivity) (by have := hR i hi; have := hS i hi; positivity))
    have hcs1 : ∑ i ∈ s, Real.sqrt (w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (r1 * E_S i)) ^ 2 = r1 * q1 := by
      dsimp [q1]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hw i hi; have := hD i hi; have := hC i hi; have := hS i hi
      rw [Real.sq_sqrt (by positivity)]; ring
    have hcs2 : ∑ i ∈ s, Real.sqrt (w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (E_R i * E_S i)) ^ 2 = q2 := by
      dsimp [q2]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hw i hi; have := hD i hi; have := hC i hi; have := hR i hi; have := hS i hi
      rw [Real.sq_sqrt (by positivity)]; ring
    rw [hcs1, hcs2] at hcs
    have hle_cs : sumOff ≤ ∑ i ∈ s,
        Real.sqrt (w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (r1 * E_S i)) *
        Real.sqrt (w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * (E_R i * E_S i)) :=
      Finset.sum_le_sum hpw
    have hprod_nn : 0 ≤ (r1 * q1) * q2 := by
      have hq1_nn : 0 ≤ q1 := Finset.sum_nonneg fun i hi => by
        have := hw i hi; have := hD i hi; have := hC i hi; have := hS i hi; positivity
      have hq2_nn : 0 ≤ q2 := Finset.sum_nonneg fun i hi => by
        have := hw i hi; have := hD i hi; have := hC i hi; have := hR i hi; have := hS i hi; positivity
      positivity
    rw [Real.le_sqrt hsum_nn hprod_nn]
    exact (pow_le_pow_left₀ hsum_nn hle_cs 2).trans hcs

/-- Soundness of `CertTypes.evalHybridBranch` in `ℝ`: given `evalHybridBranch ... = some outSci`,
    any real branch contribution bounded by `qVal * (diagVal * s0Val + e1Val * sHVal + min (r1Val * sHVal) (min d0Val (√(r1Val * sQVal * dQVal))))`
    is enclosed by `outSci`! -/
theorem evalHybridBranch_sound
    {grids : SharedPrimeGrids} {envTab : EnvTab} {mode : WeightMode}
    {cap stepInv : ℕ} {diagFactor r1 e1 qScale : SciHi}
    {mBase mQuart mHalfBr : SciHi × SciHi} {br : HybridBranch} {outSci : SciHi}
    (heval : evalHybridBranch grids envTab mode cap stepInv diagFactor r1 e1 qScale
      mBase mQuart mHalfBr br = some outSci)
    {qVal diagVal r1Val e1Val s0Val sQVal sHVal d0Val dQVal : ℝ}
    (hq0 : 0 ≤ qVal) (hd0 : 0 ≤ diagVal) (hr10 : 0 ≤ r1Val) (he10 : 0 ≤ e1Val)
    (hs00 : 0 ≤ s0Val) (hsQ0 : 0 ≤ sQVal) (hsH0 : 0 ≤ sHVal) (hd00 : 0 ≤ d0Val) (hdQ0 : 0 ≤ dQVal)
    (hqM : SciHi.MemUpper qVal qScale) (hdM : SciHi.MemUpper diagVal diagFactor)
    (hr1M : SciHi.MemUpper r1Val r1) (he1M : SciHi.MemUpper e1Val e1)
    (hEnvs :
      let p0 := br.idxPack
      let s0Idx := p0 % 4096; let p1 := p0 / 4096
      let sQIdx := p1 % 4096; let p2 := p1 / 4096
      let sHIdx := p2 % 4096; let p3 := p2 / 4096
      let rD0Idx := p3 % 4096; let p4 := p3 / 4096
      let sD0Idx := p4 % 4096; let p5 := p4 / 4096
      let rDQIdx := p5 % 4096; let sDQIdx := p5 / 4096
      (∀ x, evalSingleEnv grids envTab mode s0Idx mBase.1 mBase.2 = some x → SciHi.MemUpper s0Val x) ∧
      (∀ x, evalSingleEnv grids envTab mode sQIdx mQuart.1 mQuart.2 = some x → SciHi.MemUpper sQVal x) ∧
      (∀ x, evalSingleEnv grids envTab mode sHIdx mHalfBr.1 mHalfBr.2 = some x → SciHi.MemUpper sHVal x) ∧
      (∀ x, evalDoubleEnv grids envTab mode rD0Idx sD0Idx mBase.1 mBase.2 cap stepInv = some x → SciHi.MemUpper d0Val x) ∧
      (∀ x, evalDoubleEnv grids envTab mode rDQIdx sDQIdx mQuart.1 mQuart.2 cap stepInv = some x → SciHi.MemUpper dQVal x)) :
    SciHi.MemUpper
      (qVal * ((diagVal * s0Val + e1Val * sHVal) +
        min (r1Val * sHVal) (min d0Val (Real.sqrt ((r1Val * sQVal) * dQVal))))) outSci := by
  unfold evalHybridBranch at heval
  dsimp only at heval hEnvs
  obtain ⟨s0S, hs0, heval⟩ := option_bind_eq_some heval
  obtain ⟨sQS, hsQ, heval⟩ := option_bind_eq_some heval
  obtain ⟨sHS, hsH, heval⟩ := option_bind_eq_some heval
  obtain ⟨d0S, hd0E, heval⟩ := option_bind_eq_some heval
  obtain ⟨dQS, hdQE, heval⟩ := option_bind_eq_some heval
  obtain ⟨hsqrt, heval⟩ := ite_none_eq_some heval
  simp only [Option.some.injEq] at heval
  subst heval
  have hsqrt_true : SciHi.checkSqrt ((r1.mul sQS).mul dQS) br.geomRoot = true := by
    cases h : SciHi.checkSqrt ((r1.mul sQS).mul dQS) br.geomRoot
    · simp [h] at hsqrt
    · rfl
  have hs0M := hEnvs.1 s0S hs0
  have hsQM := hEnvs.2.1 sQS hsQ
  have hsHM := hEnvs.2.2.1 sHS hsH
  have hd0M := hEnvs.2.2.2.1 d0S hd0E
  have hdQM := hEnvs.2.2.2.2 dQS hdQE
  have hprodM := SciHi.mul_mem (mul_nonneg hr10 hsQ0) hdQ0
    (SciHi.mul_mem hr10 hsQ0 hr1M hsQM) hdQM
  have hgeomM := SciHi.checkSqrt_mem (by positivity) hprodM hsqrt_true
  have hoffVal_nn : 0 ≤ min (r1Val * sHVal) (min d0Val (Real.sqrt ((r1Val * sQVal) * dQVal))) :=
    le_min (mul_nonneg hr10 hsH0) (le_min hd00 (Real.sqrt_nonneg _))
  have hoffM : SciHi.MemUpper
      (min (r1Val * sHVal) (min d0Val (Real.sqrt ((r1Val * sQVal) * dQVal))))
      (SciHi.min (r1.mul sHS) (SciHi.min d0S br.geomRoot)) := by
    apply SciHi.min_mem
    · exact ⟨(SciHi.mul_mem hr10 hsH0 hr1M hsHM).1,
        (min_le_left _ _).trans (SciHi.mul_mem hr10 hsH0 hr1M hsHM).2⟩
    · apply SciHi.min_mem
      · exact ⟨hd0M.1, ((min_le_right _ _).trans (min_le_left _ _)).trans hd0M.2⟩
      · exact ⟨hgeomM.1, ((min_le_right _ _).trans (min_le_right _ _)).trans hgeomM.2⟩
  have hsumM := SciHi.add_mem (by positivity) hoffVal_nn
    (SciHi.add_mem (mul_nonneg hd0 hs00) (mul_nonneg he10 hsH0)
      (SciHi.mul_mem hd0 hs00 hdM hs0M) (SciHi.mul_mem he10 hsH0 he1M hsHM))
    hoffM
  exact SciHi.mul_mem hq0 (by positivity) hqM hsumM

/-- **Complete Soundness of `CertTypes.evalFamilyWitness`** across all three constructors
    (`.single`, `.double`, `.hybrid` sharp & non-sharp): turns verified `evalSingleEnv` /
    `evalDoubleEnv` / `evalHybridBranch` enclosures + `QrTab` entries into `SciHi.MemUpper` for
    the family remainder and `extraMainHi / SCALE` for any extra middle-ramp main term! -/
theorem evalFamilyWitness_single_sound
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv facDen qrIdx sIdx : ℕ} {outSci : SciHi} {outEx : ℤ}
    (heval : evalFamilyWitness grids envTab qrTab mode g stepInv (.single facDen qrIdx sIdx) = some (outSci, outEx))
    {q0 qh r0 rh m0 l0 mH lH m1 l1 intVal : ℝ}
    (hq0 : 0 ≤ q0) (hqh : 0 ≤ qh) (hr0 : 0 ≤ r0) (hrh : 0 ≤ rh)
    (hm0 : 0 ≤ m0) (hl0 : 0 ≤ l0) (hmH : 0 ≤ mH) (hlH : 0 ≤ lH) (hm1 : 0 ≤ m1) (hl1 : 0 ≤ l1)
    (hint0 : 0 ≤ intVal)
    (hQr : ∀ qr, qrTab.get qrIdx = some qr →
      SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh ∧
      SciHi.MemUpper r0 qr.r0 ∧ SciHi.MemUpper rh qr.rh)
    (hM0 : SciHi.MemUpper m0 g.m0.1) (hL0 : SciHi.MemUpper l0 g.m0.2)
    (hMH : SciHi.MemUpper mH g.mHalf.1) (hLH : SciHi.MemUpper lH g.mHalf.2)
    (hM1 : SciHi.MemUpper m1 g.m1.1) (hL1 : SciHi.MemUpper l1 g.m1.2)
    (hInt : ∀ cntS lcntS intS,
      SciHi.MemUpper ((q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1) cntS →
      SciHi.MemUpper ((q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1) lcntS →
      evalSingleEnv grids envTab mode sIdx cntS lcntS = some intS →
      SciHi.MemUpper intVal intS) :
    outEx = 0 ∧ SciHi.MemUpper ((1 / (facDen : ℝ)) * intVal) outSci := by
  unfold evalFamilyWitness at heval
  dsimp only at heval
  obtain ⟨hfac, heval⟩ := ite_none_eq_some heval
  have hfac_pos : 0 < facDen := by
    by_contra h0
    have hz : facDen = 0 := by omega
    simp [hz] at hfac
  cases hget : qrTab.get qrIdx with
  | none => simp [hget] at heval
  | some qr =>
    simp only [hget] at heval
    obtain ⟨_, heval⟩ := ite_none_eq_some heval
    obtain ⟨intS, hs, heval⟩ := option_bind_eq_some heval
    simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    obtain ⟨hq0M, hqhM, hr0M, hrhM⟩ := hQr qr hget
    have hdiag := SciHi.mul_mem hq0 hr0 hq0M hr0M
    have hmix := SciHi.add_mem (mul_nonneg hqh hr0) (mul_nonneg hq0 hrh)
      (SciHi.mul_mem hqh hr0 hqhM hr0M) (SciHi.mul_mem hq0 hrh hq0M hrhM)
    have hoff := SciHi.mul_mem hqh hrh hqhM hrhM
    have hcnt := SciHi.add_mem (by positivity) (by positivity)
      (SciHi.add_mem (by positivity) (by positivity)
        (SciHi.mul_mem (by positivity) hm0 hdiag hM0)
        (SciHi.mul_mem (by positivity) hmH hmix hMH))
      (SciHi.mul_mem (by positivity) hm1 hoff hM1)
    have hlcnt := SciHi.add_mem (by positivity) (by positivity)
      (SciHi.add_mem (by positivity) (by positivity)
        (SciHi.mul_mem (by positivity) hl0 hdiag hL0)
        (SciHi.mul_mem (by positivity) hlH hmix hLH))
      (SciHi.mul_mem (by positivity) hl1 hoff hL1)
    have hintM := hInt _ _ intS hcnt hlcnt hs
    have hfacM : SciHi.MemUpper (1 / (facDen : ℝ))
        (SciHi.ofScaled12 (GridI.ofRatParts 1 facDen).hi) := by
      apply SciHi.ofScaled12_mem (by positivity)
      simpa using (GridI.ofRatParts_mem 1 hfac_pos).2
    exact SciHi.mul_mem (by positivity) hint0 hfacM hintM

theorem evalFamilyWitness_double_sound
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv facDen qrIdx rIdx sIdx : ℕ} {extraMainHi : ℤ}
    {outSci : SciHi} {outEx : ℤ}
    (heval : evalFamilyWitness grids envTab qrTab mode g stepInv
      (.double facDen qrIdx rIdx sIdx extraMainHi) = some (outSci, outEx))
    {q0 qh m0 l0 mH lH pairVal : ℝ}
    (hq0 : 0 ≤ q0) (hqh : 0 ≤ qh) (hm0 : 0 ≤ m0) (hl0 : 0 ≤ l0) (hmH : 0 ≤ mH) (hlH : 0 ≤ lH)
    (hpair0 : 0 ≤ pairVal)
    (hQr : ∀ qr, qrTab.get qrIdx = some qr → SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh)
    (hM0 : SciHi.MemUpper m0 g.m0.1) (hL0 : SciHi.MemUpper l0 g.m0.2)
    (hMH : SciHi.MemUpper mH g.mHalf.1) (hLH : SciHi.MemUpper lH g.mHalf.2)
    (hPair : ∀ qCntS qLogS pairS,
      SciHi.MemUpper (q0 * m0 + qh * mH) qCntS →
      SciHi.MemUpper (q0 * l0 + qh * lH) qLogS →
      evalDoubleEnv grids envTab mode rIdx sIdx qCntS qLogS g.cap stepInv = some pairS →
      SciHi.MemUpper pairVal pairS) :
    outEx = extraMainHi ∧ 0 ≤ extraMainHi ∧ SciHi.MemUpper ((1 / (facDen : ℝ)) * pairVal) outSci := by
  unfold evalFamilyWitness at heval
  dsimp only at heval
  obtain ⟨hbad, heval⟩ := ite_none_eq_some heval
  have hfac_pos : 0 < facDen := by
    by_contra h0
    have hz : facDen = 0 := by omega
    simp [hz] at hbad
  have hex_nn : 0 ≤ extraMainHi := by
    by_contra hlt
    push Not at hlt
    simp [hlt] at hbad
  cases hget : qrTab.get qrIdx with
  | none => simp [hget] at heval
  | some qr =>
    simp only [hget] at heval
    obtain ⟨_, heval⟩ := ite_none_eq_some heval
    obtain ⟨pairS, hd, heval⟩ := option_bind_eq_some heval
    simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    refine ⟨rfl, hex_nn, ?_⟩
    obtain ⟨hq0M, hqhM⟩ := hQr qr hget
    have hqCnt := SciHi.add_mem (mul_nonneg hq0 hm0) (mul_nonneg hqh hmH)
      (SciHi.mul_mem hq0 hm0 hq0M hM0) (SciHi.mul_mem hqh hmH hqhM hMH)
    have hqLog := SciHi.add_mem (mul_nonneg hq0 hl0) (mul_nonneg hqh hlH)
      (SciHi.mul_mem hq0 hl0 hq0M hL0) (SciHi.mul_mem hqh hlH hqhM hLH)
    have hpairM := hPair _ _ pairS hqCnt hqLog hd
    have hfacM : SciHi.MemUpper (1 / (facDen : ℝ))
        (SciHi.ofScaled12 (GridI.ofRatParts 1 facDen).hi) := by
      apply SciHi.ofScaled12_mem (by positivity)
      simpa using (GridI.ofRatParts_mem 1 hfac_pos).2
    exact SciHi.mul_mem (by positivity) hpair0 hfacM hpairM

theorem evalFamilyWitness_hybrid_sound
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv facDen : ℕ} {sharp : Bool} {qrIdx : ℕ}
    {br0 br1 : HybridBranch} {extraMainHi : ℤ} {outSci : SciHi} {outEx : ℤ}
    (heval : evalFamilyWitness grids envTab qrTab mode g stepInv
      (.hybrid facDen sharp qrIdx br0 br1 extraMainHi) = some (outSci, outEx))
    {diagVal t0Val t1Val : ℝ} (ht0 : 0 ≤ t0Val) (ht1 : 0 ≤ t1Val)
    (hDiag : ∀ qr, qrTab.get qrIdx = some qr →
      let r0Act := if sharp then qr.r0 else qr.rs0
      let e0Act := if sharp then qr.e0 else SciHi.zero
      SciHi.MemUpper diagVal r0Act ∨ SciHi.MemUpper diagVal e0Act)
    (hBranches : ∀ qr, qrTab.get qrIdx = some qr →
      let r0Act := if sharp then qr.r0 else qr.rs0
      let r1Act := if sharp then qr.rh else qr.rs1
      let e0Act := if sharp then qr.e0 else SciHi.zero
      let e1Act := if sharp then qr.e1 else SciHi.zero
      let diagFactor := SciHi.max r0Act e0Act
      SciHi.MemUpper diagVal diagFactor →
      (∀ t0S, evalHybridBranch grids envTab mode g.cap stepInv diagFactor r1Act e1Act qr.q0
          g.m0 g.mQuarter g.mHalf br0 = some t0S → SciHi.MemUpper t0Val t0S) ∧
      (∀ t1S, evalHybridBranch grids envTab mode g.cap stepInv diagFactor r1Act e1Act qr.qh
          g.mHalf g.mThreeQuarter g.m1 br1 = some t1S → SciHi.MemUpper t1Val t1S)) :
    outEx = extraMainHi ∧ 0 ≤ extraMainHi ∧ (sharp = true → extraMainHi = 0) ∧
    SciHi.MemUpper ((1 / (facDen : ℝ)) * (t0Val + t1Val)) outSci := by
  unfold evalFamilyWitness at heval
  dsimp only at heval
  obtain ⟨hfac, heval⟩ := ite_none_eq_some heval
  obtain ⟨hsharp, heval⟩ := ite_none_eq_some heval
  obtain ⟨hex, heval⟩ := ite_none_eq_some heval
  have hfac_pos : 0 < facDen := by
    by_contra h0
    have hz : facDen = 0 := by omega
    simp [hz] at hfac
  have hex_nn : 0 ≤ extraMainHi := by
    by_contra hlt
    push Not at hlt
    simp [hlt] at hex
  have hsharp0 : sharp = true → extraMainHi = 0 := by
    intro hs
    by_contra hne
    simp [hs, hne] at hsharp
  cases hget : qrTab.get qrIdx with
  | none => simp [hget] at heval
  | some qr =>
    simp only [hget] at heval
    obtain ⟨hwf1, heval⟩ := ite_none_eq_some heval
    obtain ⟨hwf2, heval⟩ := ite_none_eq_some heval
    have hr0_wf_q : qr.r0.isWF = true := by
      by_contra h; exact hwf1 (by simp [Bool.eq_false_iff.mpr h])
    have hrs0_wf_q : qr.rs0.isWF = true := by
      by_contra h; exact hwf2 (by simp [Bool.eq_false_iff.mpr h])
    have he0_wf_q : qr.e0.isWF = true := by
      by_contra h; exact hwf2 (by simp [Bool.eq_false_iff.mpr h])
    have hzero_wf : SciHi.zero.isWF = true := by decide
    set r0Act : SciHi := if sharp then qr.r0 else qr.rs0
    set r1Act : SciHi := if sharp then qr.rh else qr.rs1
    set e0Act : SciHi := if sharp then qr.e0 else SciHi.zero
    set e1Act : SciHi := if sharp then qr.e1 else SciHi.zero
    set diagFactor : SciHi := SciHi.max r0Act e0Act
    have hr0_wf : r0Act.isWF = true := by dsimp [r0Act]; split_ifs <;> assumption
    have he0_wf : e0Act.isWF = true := by dsimp [e0Act]; split_ifs <;> assumption
    have hdiagM : SciHi.MemUpper diagVal diagFactor :=
      SciHi.max_mem_of_isWF hr0_wf he0_wf (hDiag qr hget)
    have hr0_eq : (if sharp = true then (qr.r0, qr.rh) else (qr.rs0, qr.rs1)).1 = r0Act := by
      cases sharp <;> rfl
    have hr1_eq : (if sharp = true then (qr.r0, qr.rh) else (qr.rs0, qr.rs1)).2 = r1Act := by
      cases sharp <;> rfl
    have he0_eq : (if sharp = true then (qr.e0, qr.e1) else (SciHi.zero, SciHi.zero)).1 = e0Act := by
      cases sharp <;> rfl
    have he1_eq : (if sharp = true then (qr.e0, qr.e1) else (SciHi.zero, SciHi.zero)).2 = e1Act := by
      cases sharp <;> rfl
    rw [hr0_eq, hr1_eq, he0_eq, he1_eq] at heval
    obtain ⟨t0S, h0, heval⟩ := option_bind_eq_some heval
    obtain ⟨t1S, h1, heval⟩ := option_bind_eq_some heval
    simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    refine ⟨rfl, hex_nn, hsharp0, ?_⟩
    obtain ⟨hb0, hb1⟩ := hBranches qr hget hdiagM
    have hsumM := SciHi.add_mem ht0 ht1 (hb0 t0S h0) (hb1 t1S h1)
    have hfacM : SciHi.MemUpper (1 / (facDen : ℝ))
        (SciHi.ofScaled12 (GridI.ofRatParts 1 facDen).hi) := by
      apply SciHi.ofScaled12_mem (by positivity)
      simpa using (GridI.ofRatParts_mem 1 hfac_pos).2
    exact SciHi.mul_mem (by positivity) (add_nonneg ht0 ht1) hfacM hsumM

/-! ## Part 4: `SwitchGroupCert` Soundness (`switched_group_sound` & `foldSwitchGroups_sound`) -/

/-- Analytic enclosure hypothesis for a single `FamilyWitness` `f` inside a `SwitchGroupCert` `g`,
    separating prime-grid/zero-envelope verification (supplied by `PrimeGridSoundness` +
    `MellinSpectral`) from the `CertTypes` arithmetic & `SwitchGroupCert` soundness proof. -/
structure FamilyAnalyticHyp (grids : SharedPrimeGrids) (envTab : EnvTab) (qrTab : QrTab) (mode : WeightMode)
    (g : SwitchGroupCert) (stepInv : ℕ) (f : FamilyWitness) (remReal extraMainReal : ℝ) : Prop where
  rem_nonneg   : 0 ≤ remReal
  extra_nonneg : 0 ≤ extraMainReal
  eval_encloses :
    ∀ tSci exHi,
      evalFamilyWitness grids envTab qrTab mode g stepInv f = some (tSci, exHi) →
      SciHi.MemUpper remReal tSci ∧ extraMainReal ≤ (exHi : ℝ) / (SCALE : ℝ)

/-- Exact soundness of `CertTypes.foldFamilies`: summing family remainders and extra middle-ramp
    main terms across any list of families is enclosed by `foldFamilies`. -/
theorem foldFamilies_sound
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv : ℕ}
    (fs : List FamilyWitness)
    (remOf extraOf : FamilyWitness → ℝ)
    (hFams : ∀ f ∈ fs, FamilyAnalyticHyp grids envTab qrTab mode g stepInv f (remOf f) (extraOf f))
    {accSci outSci : SciHi} {accEx outEx : ℤ}
    {accRem accExtra : ℝ}
    (hAccRem0 : 0 ≤ accRem) (hAccSci : SciHi.MemUpper accRem accSci)
    (hAccEx : accExtra ≤ (accEx : ℝ) / (SCALE : ℝ))
    (hfold : foldFamilies grids envTab qrTab mode g stepInv fs accSci accEx = some (outSci, outEx)) :
    SciHi.MemUpper (accRem + (fs.map remOf).sum) outSci ∧
    accExtra + (fs.map extraOf).sum ≤ (outEx : ℝ) / (SCALE : ℝ) := by
  induction fs generalizing accSci accEx accRem accExtra with
  | nil =>
    simp only [foldFamilies, Option.some.injEq, Prod.mk.injEq] at hfold
    rcases hfold with ⟨rfl, rfl⟩
    simpa using ⟨hAccSci, hAccEx⟩
  | cons f rest ih =>
    simp only [foldFamilies] at hfold
    cases hf : evalFamilyWitness grids envTab qrTab mode g stepInv f with
    | none => simp [hf] at hfold
    | some pair =>
      rcases pair with ⟨tSci, exHi⟩
      simp only [hf] at hfold
      have hhyp := hFams f (by simp)
      obtain ⟨hremM, hexM⟩ := hhyp.eval_encloses tSci exHi hf
      have hNextSci := SciHi.add_mem hAccRem0 hhyp.rem_nonneg hAccSci hremM
      have hNextEx : accExtra + extraOf f ≤ ((accEx + exHi : ℤ) : ℝ) / (SCALE : ℝ) := by
        push_cast; rw [add_div]; exact add_le_add hAccEx hexM
      have hres := ih (fun f' hf' => hFams f' (List.mem_cons_of_mem f hf'))
        (add_nonneg hAccRem0 hhyp.rem_nonneg) hNextSci hNextEx hfold
      simpa only [List.map_cons, List.sum_cons, add_assoc] using hres

/-- Analytic decomposition & prime-grid enclosure hypothesis for a `SwitchGroupCert` `g`
    inside a cell `c` at an even integer `N` with `(c.aNum / c.aDen : ℝ) ≤ Real.log N ≤ (c.bNum / c.bDen : ℝ)`.
    This cleanly interfaces `PrimeGridSoundness`, `RosserBinDP`, `FoldedHead`, `ComplementaryWindows`,
    and `MellinSpectral` without blocking standalone compilation on Author A's `PrimeGridSoundness`. -/
structure SwitchGroupAnalyticHyp
    (grids : SharedPrimeGrids) (envTab : EnvTab) (qrTab : QrTab) (c : FiniteCellCert) (g : SwitchGroupCert)
    (N : ℕ) (VNz : ℝ) (actualGroupSum : ℝ) where
  /-- Exact decomposition of the switched triple sum on group `g` into principal main term,
      nonprincipal Mellin-spectral remainder, and prime `≤ z_s` endpoint fee, normalized by `X * V_N(z)`. -/
  smoothedMass : ℝ
  volRatio     : ℝ
  sieveGap     : ℝ
  swNorm       : ℝ
  remOf        : FamilyWitness → ℝ
  extraOf      : FamilyWitness → ℝ
  endFee       : ℝ
  hVNz_pos     : 0 < VNz
  hsm0         : 0 ≤ smoothedMass
  hvr0         : 0 ≤ volRatio
  hgap0        : 0 ≤ 1 + sieveGap
  hswNorm0     : 0 ≤ swNorm
  hdecomp      :
    actualGroupSum ≤
      ((smoothedMass * (volRatio * (1 + sieveGap)) + (g.families.map extraOf).sum) +
        swNorm * (g.families.map remOf).sum + endFee) * (weightNormalizer c.mode (N : ℝ) * VNz)
  hsm_encl     : smoothedMass ≤ (g.smoothedMassHi : ℝ) / (SCALE : ℝ)
  hvr_encl     : volRatio ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ)
  hgap_encl    : sieveGap ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ)
  hnorm_encl   : SciHi.MemUpper swNorm c.swNormSci
  hend_encl    : endFee ≤ (g.endHi : ℝ) / (SCALE : ℝ)
  hfam_encl    : ∀ f ∈ g.families, FamilyAnalyticHyp grids envTab qrTab c.mode g c.stepInv f (remOf f) (extraOf f)

/-- **Main Switched-Group Soundness Theorem (`switched_group_sound`)**:
    For any verified `SwitchGroupCert` `g` inside a valid `FiniteCellCert` `c`, any even `N`
    satisfying `(c.aNum / c.aDen : ℝ) ≤ Real.log N ≤ (c.bNum / c.bDen : ℝ)`, under
    `hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise` and the group's prime-grid /
    spectral enclosure `hHyp`, if `evalSwitchGroup grids envTab qrTab c g = some (mainHi, remHi, endHi)`
    then the actual switched triple sum on group `g` is bounded above by:
    `((mainHi + remHi + endHi : ℤ) : ℝ) / SCALE * (X * V_N(z))`! -/
theorem switched_group_sound
    (_hGRH : CitedPremises.UpstreamGRHPremise)
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert} {g : SwitchGroupCert}
    {mainHi remHi endHi : ℤ}
    (heval : evalSwitchGroup grids envTab qrTab c g = some (mainHi, remHi, endHi))
    {N : ℕ} (_heven : Even N) (hN_pos : 0 < N)
    (_hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (_hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    {VNz actualGroupSum : ℝ}
    (hHyp : SwitchGroupAnalyticHyp grids envTab qrTab c g N VNz actualGroupSum) :
    actualGroupSum ≤
      (((mainHi + remHi + endHi : ℤ) : ℝ) / (SCALE : ℝ)) *
        (weightNormalizer c.mode (N : ℝ) * VNz) := by
  unfold evalSwitchGroup at heval
  dsimp only at heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  obtain ⟨hneg, heval⟩ := ite_none_eq_some heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  obtain ⟨⟨combSci, extraSum⟩, hfold, heval⟩ := option_bind_eq_some heval
  dsimp only at heval
  obtain ⟨rHi, hrem, heval⟩ := option_bind_eq_some heval
  obtain ⟨_, heval⟩ := ite_none_eq_some heval
  simp only [Option.some.injEq, Prod.mk.injEq] at heval
  rcases heval with ⟨rfl, rfl, rfl⟩
  have hvr_nn : 0 ≤ g.volumeRatioHi := by
    by_contra h; push Not at h; simp [h] at hneg
  have hsg_nn : 0 ≤ SCALE + g.sieveGapHi := by
    by_contra h; push Not at h; simp [h] at hneg
  have hsm_nn : 0 ≤ g.smoothedMassHi := by
    by_contra h; push Not at h; simp [h] at hneg
  -- 1. Enclose combined families `(combSci, extraSum)` via `foldFamilies_sound`
  have hfam_res := foldFamilies_sound g.families hHyp.remOf hHyp.extraOf hHyp.hfam_encl
    (accExtra := 0) le_rfl SciHi.zero_mem (by simp) hfold
  simp only [zero_add] at hfam_res
  -- 2. Main-term enclosure via `ComplementaryWindows.evalSwitchGroup_main_enclosure`
  have hmain_le := evalSwitchGroup_main_enclosure hvr_nn hsg_nn hsm_nn
    hHyp.hsm0 hHyp.hvr0 hHyp.hgap0 hHyp.hsm_encl hHyp.hvr_encl hHyp.hgap_encl hfam_res.2
  -- 3. Remainder enclosure via `SciHi.mul_mem` + `SciHi.toScaleHi_mem`
  have hremSum_nn : 0 ≤ (g.families.map hHyp.remOf).sum := by
    have haux : ∀ (fs : List FamilyWitness),
        (∀ f ∈ fs, FamilyAnalyticHyp grids envTab qrTab c.mode g c.stepInv f (hHyp.remOf f) (hHyp.extraOf f)) →
        0 ≤ (fs.map hHyp.remOf).sum := by
      intro fs hfs
      induction fs with
      | nil => simp
      | cons f rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (hfs f (by simp)).rem_nonneg
          (ih fun f' hf' => hfs f' (List.mem_cons_of_mem f hf'))
    exact haux g.families hHyp.hfam_encl
  have hrem_mul := SciHi.mul_mem hHyp.hswNorm0 hremSum_nn hHyp.hnorm_encl hfam_res.1
  have hrem_le : hHyp.swNorm * (g.families.map hHyp.remOf).sum ≤ (rHi : ℝ) / (SCALE : ℝ) :=
    SciHi.toScaleHi_mem hrem_mul hrem
  -- 4. Combine `main + rem + end` and multiply by `X * V_N(z) > 0`
  have hXV_pos : 0 < weightNormalizer c.mode (N : ℝ) * VNz :=
    mul_pos (weightNormalizer_pos c.mode (Nat.cast_pos.mpr hN_pos)) hHyp.hVNz_pos
  have htot :
      (hHyp.smoothedMass * (hHyp.volRatio * (1 + hHyp.sieveGap)) +
        (g.families.map hHyp.extraOf).sum) +
      hHyp.swNorm * (g.families.map hHyp.remOf).sum + hHyp.endFee ≤
      (((ceilDiv (g.smoothedMassHi * ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE) SCALE +
        extraSum + rHi + g.endHi : ℤ) : ℝ) / (SCALE : ℝ)) := by
    push_cast
    have hsum_div :
        (((ceilDiv (g.smoothedMassHi * ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE) SCALE +
          extraSum : ℤ) : ℝ) / (SCALE : ℝ)) +
        (rHi : ℝ) / (SCALE : ℝ) + (g.endHi : ℝ) / (SCALE : ℝ) =
        ((ceilDiv (g.smoothedMassHi * ceilDiv (g.volumeRatioHi * (SCALE + g.sieveGapHi)) SCALE) SCALE : ℝ) +
          (extraSum : ℝ) + (rHi : ℝ) + (g.endHi : ℝ)) / (SCALE : ℝ) := by
      push_cast; ring
    linarith [hmain_le, hrem_le, hHyp.hend_encl]
  exact hHyp.hdecomp.trans (mul_le_mul_of_nonneg_right htot hXV_pos.le)

/-- **Separate-Level Multi-Group Soundness (`foldSwitchGroups_sound`)**:
    Summing `switched_group_sound` over all `SwitchGroupCert` groups in `c.switchGroups` bounds
    the total switched triple sum across the entire cell by
    `((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / SCALE * (X * V_N(z))`! -/
theorem foldSwitchGroups_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    (gs : List SwitchGroupCert)
    {mAcc rAcc eAcc totMainHi totRemHi totEndHi : ℤ}
    (hfold : foldSwitchGroups grids envTab qrTab c gs mAcc rAcc eAcc = some (totMainHi, totRemHi, totEndHi))
    {N : ℕ} (heven : Even N) (hN_pos : 0 < N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    {VNz : ℝ} (groupSum : SwitchGroupCert → ℝ)
    (hGroups : ∀ g ∈ gs, SwitchGroupAnalyticHyp grids envTab qrTab c g N VNz (groupSum g)) :
    (gs.map groupSum).sum ≤
      ((((totMainHi - mAcc) + (totRemHi - rAcc) + (totEndHi - eAcc) : ℤ) : ℝ) / (SCALE : ℝ)) *
        (weightNormalizer c.mode (N : ℝ) * VNz) := by
  induction gs generalizing mAcc rAcc eAcc with
  | nil =>
    simp only [foldSwitchGroups, Option.some.injEq, Prod.mk.injEq] at hfold
    rcases hfold with ⟨rfl, rfl, rfl⟩
    simp
  | cons g rest ih =>
    simp only [foldSwitchGroups] at hfold
    cases hg : evalSwitchGroup grids envTab qrTab c g with
    | none => simp [hg] at hfold
    | some triple =>
      rcases triple with ⟨mHi, rHi, eHi⟩
      simp only [hg] at hfold
      have h1 := switched_group_sound hGRH hg heven hN_pos hlo hhi (hGroups g (by simp))
      have h2 := ih hfold (fun g' hg' => hGroups g' (List.mem_cons_of_mem g hg'))
      simp only [List.map_cons, List.sum_cons]
      have hcast :
          ((((mHi + rHi + eHi : ℤ) : ℝ) / (SCALE : ℝ)) +
            ((((totMainHi - (mAcc + mHi)) + (totRemHi - (rAcc + rHi)) + (totEndHi - (eAcc + eHi)) : ℤ) : ℝ) /
              (SCALE : ℝ))) =
          ((((totMainHi - mAcc) + (totRemHi - rAcc) + (totEndHi - eAcc) : ℤ) : ℝ) / (SCALE : ℝ)) := by
        push_cast; ring
      calc groupSum g + (rest.map groupSum).sum
          ≤ (((mHi + rHi + eHi : ℤ) : ℝ) / (SCALE : ℝ)) * (weightNormalizer c.mode (N : ℝ) * VNz) +
            ((((totMainHi - (mAcc + mHi)) + (totRemHi - (rAcc + rHi)) + (totEndHi - (eAcc + eHi)) : ℤ) : ℝ) /
              (SCALE : ℝ)) * (weightNormalizer c.mode (N : ℝ) * VNz) := add_le_add h1 h2
        _ = ((((mHi + rHi + eHi : ℤ) : ℝ) / (SCALE : ℝ)) +
            ((((totMainHi - (mAcc + mHi)) + (totRemHi - (rAcc + rHi)) + (totEndHi - (eAcc + eHi)) : ℤ) : ℝ) /
              (SCALE : ℝ))) * (weightNormalizer c.mode (N : ℝ) * VNz) := by ring
        _ = ((((totMainHi - mAcc) + (totRemHi - rAcc) + (totEndHi - eAcc) : ℤ) : ℝ) / (SCALE : ℝ)) *
            (weightNormalizer c.mode (N : ℝ) * VNz) := by rw [hcast]

end
end BuchstabSwitchingK2.FiniteSlabs
