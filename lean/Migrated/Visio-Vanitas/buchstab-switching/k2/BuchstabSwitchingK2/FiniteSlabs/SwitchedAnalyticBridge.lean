import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore
import BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Switched Triple-Sum Analytic-to-Certificate Bridge (`SwitchedAnalyticBridge.lean`)

Ties together `SwitchedAnalyticCore` (exact triple bijection, Rosser upper sieve, Dirichlet-character
regrouping, GRH trapezoid Mellin–Weil explicit formula, mixed head/tail `L²`/`L¹` orthogonality) and
`SwitchedCertCheck` (pure-`Init` 18/22/28-digit outward checkers) to close the switched side of the
Finite Slab proof:

1. **Section 1**: Real soundness of pure-`Init` arithmetic (`swPow10Int`, `RatQ`, `SwSci18`,
   `swExpPosLo20`, `expPosHi20`, `atanh2Lo22`, `atanh2Hi22`, `logPosLo18`, `logPosHi18`, `logPosHi22`).
2. **Section 2**: Soundness of `checkKernelMomentsCert`, `checkSwNormCert28`, `checkEndFeeCert`,
   `SwBin18Valid`, `computeVolLo28`, `checkVolumeRatioCert28`, `runSwGapDp28`, and `checkEnvEntryCert`.
3. **Section 3**: Critical-line Mellin-spectral family remainder bounds (`.single`, `.double`,
   `.hybrid` sharp & smooth) and `FamilyAnalyticHyp` constructors.
4. **Section 4**: `SwitchGroupAnalyticHyp` constructor, `switchedTripleSum_le_of_certs` (matching
   `OrdinaryBudget.cell_chen_1p2_of_ordinary_and_switched`), and `cell_chen_1p2_of_certs`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero `Float`, zero `set_option backward.*`,
and `#print axioms` restricted strictly to `[propext, Classical.choice, Quot.sound]`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology
open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

/-! ## Section 1: Pure-Init Arithmetic, `RatQ`, `SwSci18`, `exp`, and `log` Soundness -/

theorem SW18_eq_pow : SW18 = (10 : ℤ) ^ 18 := by decide
theorem SW18_pos : (0 : ℤ) < SW18 := by decide
theorem SW18_real_pos : (0 : ℝ) < (SW18 : ℝ) := by exact_mod_cast SW18_pos
theorem SW18_real_eq_pow : (SW18 : ℝ) = (10 : ℝ) ^ (18 : ℕ) := by norm_num [SW18]
theorem SW18_NAT_eq : (SW18_NAT : ℤ) = SW18 := by decide
theorem SW22_eq_pow : SW22 = (10 : ℤ) ^ 22 := by decide
theorem SW22_pos : (0 : ℤ) < SW22 := by decide
theorem SW22_real_pos : (0 : ℝ) < (SW22 : ℝ) := by exact_mod_cast SW22_pos
theorem SW22_real_eq_pow : (SW22 : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by norm_num [SW22]
theorem SW28_eq_pow : SW28 = (10 : ℤ) ^ 28 := by decide
theorem SW28_pos : (0 : ℤ) < SW28 := by decide
theorem SW28_real_pos : (0 : ℝ) < (SW28 : ℝ) := by exact_mod_cast SW28_pos
theorem SW28_real_eq_pow : (SW28 : ℝ) = (10 : ℝ) ^ (28 : ℕ) := by norm_num [SW28]
theorem SW28_NAT_eq : (SW28_NAT : ℤ) = SW28 := by decide
theorem SW28_eq_SCALE_mul_SW18 : SW28 = SCALE * SW18 := by decide
theorem SW18_TO_10_eq : SW18_TO_10 = (10 : ℤ) ^ 8 := by decide
theorem SW18_TO_10_pos : (0 : ℤ) < SW18_TO_10 := by decide
theorem SW18_eq_SCALE_mul : SW18 = SCALE * SW18_TO_10 := by decide
theorem SW_PREC_eq_pow : (SW_PREC : ℤ) = (10 : ℤ) ^ 22 := by decide
theorem SW_PREC_pos : 0 < SW_PREC := by decide
theorem SW_PREC_eq_SW22 : (SW_PREC : ℤ) = SW22 := by decide

private theorem swPow10Int_go_eq : ∀ (fuel : ℕ) (base acc : ℤ) (e : ℕ),
    e < 2 ^ fuel → swPow10Int.go fuel base acc e = acc * base ^ e
  | 0, base, acc, e, he => by
    have : e = 0 := by simp at he; lia
    subst this; simp [swPow10Int.go]
  | f + 1, base, acc, e, he => by
    unfold swPow10Int.go
    by_cases h0 : e = 0
    · subst h0; simp
    · have h0b : (e == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ f := by
        have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        lia
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [swPow10Int_go_eq f (base * base) (acc * base) (e / 2) hhalf]
        have heq : e = 2 * (e / 2) + 1 := by lia
        conv_rhs => rw [heq]
        rw [pow_add, pow_one, pow_mul, mul_pow]
        ring
      · have hne : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [swPow10Int_go_eq f (base * base) acc (e / 2) hhalf]
        have heq : e = 2 * (e / 2) := by lia
        conv_rhs => rw [heq]
        rw [pow_mul, sq]

theorem swPow10Int_eq {n : ℕ} (hn : n < 2 ^ 64) : swPow10Int n = (10 : ℤ) ^ n := by
  unfold swPow10Int
  rw [swPow10Int_go_eq 64 10 1 n hn, one_mul]

theorem swPow10Int_real {n : ℕ} (hn : n < 2 ^ 64) : (swPow10Int n : ℝ) = (10 : ℝ) ^ n := by
  rw [swPow10Int_eq hn]; push_cast; rfl

theorem swPow10Int_pos {n : ℕ} (hn : n < 2 ^ 64) : (0 : ℤ) < swPow10Int n := by
  rw [swPow10Int_eq hn]; positivity

theorem swCeilDivN_le {n d : ℕ} (hd : 0 < d) : (n : ℝ) / (d : ℝ) ≤ (swCeilDivN n d : ℝ) := by
  unfold swCeilDivN
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  have hnat : n ≤ ((n + d - 1) / d) * d := by
    have hdiv := Nat.div_add_mod (n + d - 1) d
    have hmod := Nat.mod_lt (n + d - 1) hd
    lia
  exact_mod_cast hnat

/-! ### `RatQ` Soundness -/

namespace RatQ

/-- Exact real value of a `RatQ`. -/
def val (a : RatQ) : ℝ := (a.num : ℝ) / (a.den : ℝ)

/-- Well-formedness predicate `0 < a.den`. -/
def WF (a : RatQ) : Prop := 0 < a.den

theorem ofNat_wf (n : ℕ) : (ofNat n).WF := by simp [ofNat, WF]
theorem ofNat_val (n : ℕ) : (ofNat n).val = (n : ℝ) := by simp [ofNat, val]
theorem ofInt_wf (n : ℤ) : (ofInt n).WF := by simp [ofInt, WF]
theorem ofInt_val (n : ℤ) : (ofInt n).val = (n : ℝ) := by simp [ofInt, val]

theorem mkRed_wf (n : ℤ) (d : ℕ) : (mkRed n d).WF := by
  unfold mkRed WF
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte]
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    set g := Nat.gcd n.natAbs d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd_pos
    have hg_le : g ≤ d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right n.natAbs d)
    split_ifs with hle
    · exact hd_pos
    · exact Nat.div_pos hg_le hg_pos

theorem mkRed_val (n : ℤ) {d : ℕ} (hd : 0 < d) : (mkRed n d).val = (n : ℝ) / (d : ℝ) := by
  unfold mkRed val
  simp only [beq_false_of_ne hd.ne', Bool.false_eq_true, ↓reduceIte]
  set g := Nat.gcd n.natAbs d
  split_ifs with hle
  · rfl
  · have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
    have hg_dvd_n : (g : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left n.natAbs d)
    have hn_eq : (n / (g : ℤ) : ℤ) * (g : ℤ) = n := Int.ediv_mul_cancel hg_dvd_n
    have hd_eq : (d / g) * g = d := Nat.div_mul_cancel hg_dvd_d
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hdgR : ((d / g : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos).ne'
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hnR : ((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
    have hdR' : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
    rw [div_eq_div_iff hdgR hdR]
    calc ((n / (g : ℤ) : ℤ) : ℝ) * (d : ℝ)
        = ((n / (g : ℤ) : ℤ) : ℝ) * (((d / g : ℕ) : ℝ) * (g : ℝ)) := by rw [hdR']
      _ = (((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ)) * ((d / g : ℕ) : ℝ) := by ring
      _ = (n : ℝ) * ((d / g : ℕ) : ℝ) := by rw [hnR]

theorem add_wf (a b : RatQ) : (a.add b).WF := mkRed_wf _ _
theorem sub_wf (a b : RatQ) : (a.sub b).WF := mkRed_wf _ _
theorem mul_wf (a b : RatQ) : (a.mul b).WF := mkRed_wf _ _
theorem div_wf (a b : RatQ) : (a.div b).WF := by
  unfold div; split_ifs <;> first | exact mkRed_wf _ _ | exact one_pos

theorem add_val {a b : RatQ} (ha : a.WF) (hb : b.WF) : (a.add b).val = a.val + b.val := by
  unfold add; rw [mkRed_val _ (mul_pos ha hb)]; unfold val
  have haR : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbR : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp [haR, hbR]

theorem sub_val {a b : RatQ} (ha : a.WF) (hb : b.WF) : (a.sub b).val = a.val - b.val := by
  unfold sub; rw [mkRed_val _ (mul_pos ha hb)]; unfold val
  have haR : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbR : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp [haR, hbR]

theorem mul_val {a b : RatQ} (ha : a.WF) (hb : b.WF) : (a.mul b).val = a.val * b.val := by
  unfold mul; rw [mkRed_val _ (mul_pos ha hb)]; unfold val
  push_cast; rw [mul_div_mul_comm]

theorem div_val {a b : RatQ} (ha : a.WF) (hb : b.WF) (hb0 : b.num ≠ 0) :
    (a.div b).val = a.val / b.val := by
  unfold div
  have haR : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbR : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hbnR : (b.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  split_ifs with hp hn
  · have hpos : 0 < b.num.toNat := by lia
    rw [mkRed_val _ (mul_pos ha hpos)]
    unfold val
    have hto : (b.num.toNat : ℤ) = b.num := Int.toNat_of_nonneg hp.le
    have htoR : (b.num.toNat : ℝ) = (b.num : ℝ) := by exact_mod_cast hto
    push_cast; rw [htoR]; field_simp [haR, hbR, hbnR]
  · have hpos : 0 < b.num.natAbs := Int.natAbs_pos.mpr hb0
    rw [mkRed_val _ (mul_pos ha hpos)]
    unfold val
    have habs : ((b.num.natAbs : ℕ) : ℤ) = -b.num := by lia
    have habsR : (b.num.natAbs : ℝ) = -(b.num : ℝ) := by
      have h' : (((b.num.natAbs : ℕ) : ℤ) : ℝ) = ((-b.num : ℤ) : ℝ) := by exact_mod_cast habs
      simpa using h'
    push_cast; rw [habsR]; field_simp [haR, hbR, hbnR]
  · exact absurd (by lia : b.num = 0) hb0

theorem isPos_iff {a : RatQ} : a.isPos = true ↔ 0 < a.num ∧ a.WF := by
  unfold isPos WF
  simp only [Bool.and_eq_true, bltInt_eq, decide_eq_true_eq, Nat.ble_eq]
  lia

theorem isPos_val {a : RatQ} (h : a.isPos = true) : 0 < a.val := by
  obtain ⟨hnum, hden⟩ := isPos_iff.mp h
  unfold val; exact div_pos (by exact_mod_cast hnum) (Nat.cast_pos.mpr hden)

theorem isNonneg_iff {a : RatQ} : a.isNonneg = true ↔ 0 ≤ a.num ∧ a.WF := by
  unfold isNonneg WF
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq, Nat.ble_eq]
  lia

theorem isNonneg_val {a : RatQ} (h : a.isNonneg = true) : 0 ≤ a.val := by
  obtain ⟨hnum, hden⟩ := isNonneg_iff.mp h
  unfold val; exact div_nonneg (by exact_mod_cast hnum) (Nat.cast_nonneg _)

theorem le_iff {a b : RatQ} (ha : a.WF) (hb : b.WF) : a.le b = true ↔ a.val ≤ b.val := by
  unfold le val
  rw [bleInt_eq, decide_eq_true_eq, div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact_mod_cast Iff.rfl

theorem lt_iff {a b : RatQ} (ha : a.WF) (hb : b.WF) : a.lt b = true ↔ a.val < b.val := by
  unfold lt val
  rw [bltInt_eq, decide_eq_true_eq, div_lt_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  exact_mod_cast Iff.rfl

theorem to18Lo_le {a : RatQ} (ha : a.WF) : (a.to18Lo : ℝ) / (SW18 : ℝ) ≤ a.val := by
  unfold to18Lo val
  simp only [beq_false_of_ne ha.ne', Bool.false_eq_true, ↓reduceIte]
  have haZ : (0 : ℤ) < (a.den : ℤ) := Int.natCast_pos.mpr ha
  have h1 := ediv_real_le (a.num * SW18) haZ
  push_cast at h1
  rw [div_le_iff₀ SW18_real_pos]
  calc ((a.num * SW18 / (a.den : ℤ) : ℤ) : ℝ)
      ≤ (a.num : ℝ) * (SW18 : ℝ) / (a.den : ℝ) := h1
    _ = (a.num : ℝ) / (a.den : ℝ) * (SW18 : ℝ) := by ring

theorem le_to18Hi {a : RatQ} (ha : a.WF) : a.val ≤ (a.to18Hi : ℝ) / (SW18 : ℝ) := by
  unfold to18Hi val
  simp only [beq_false_of_ne ha.ne', Bool.false_eq_true, ↓reduceIte]
  have haZ : (0 : ℤ) < (a.den : ℤ) := Int.natCast_pos.mpr ha
  have h1 := le_ceilDiv_real (a.num * SW18) haZ
  push_cast at h1
  rw [le_div_iff₀ SW18_real_pos]
  calc (a.num : ℝ) / (a.den : ℝ) * (SW18 : ℝ)
      = (a.num : ℝ) * (SW18 : ℝ) / (a.den : ℝ) := by ring
    _ ≤ (ceilDiv (a.num * SW18) (a.den : ℤ) : ℝ) := h1

end RatQ

/-! ### Fixed-Point `SW18` / `SW22` / `SW28` Outward Operation Soundness -/

theorem mulHi18_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (SW18 : ℝ)) (hy : y ≤ (b : ℝ) / (SW18 : ℝ)) :
    x * y ≤ (mulHi18 a b : ℝ) / (SW18 : ℝ) := by
  unfold mulHi18
  have hcd := le_ceilDiv_real (a * b) SW18_pos
  push_cast at hcd
  calc x * y ≤ ((a : ℝ) / (SW18 : ℝ)) * ((b : ℝ) / (SW18 : ℝ)) :=
        mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = ((a : ℝ) * (b : ℝ) / (SW18 : ℝ)) / (SW18 : ℝ) := by ring
    _ ≤ (ceilDiv (a * b) SW18 : ℝ) / (SW18 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW18_real_pos.le

theorem mulLo18_sound {x y : ℝ} {a b : ℤ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hx : (a : ℝ) / (SW18 : ℝ) ≤ x) (hy : (b : ℝ) / (SW18 : ℝ) ≤ y) :
    (mulLo18 a b : ℝ) / (SW18 : ℝ) ≤ x * y := by
  unfold mulLo18
  have hed := ediv_real_le (a * b) SW18_pos
  push_cast at hed
  have haR : 0 ≤ (a : ℝ) / (SW18 : ℝ) := div_nonneg (by exact_mod_cast ha0) SW18_real_pos.le
  have hbR : 0 ≤ (b : ℝ) / (SW18 : ℝ) := div_nonneg (by exact_mod_cast hb0) SW18_real_pos.le
  calc ((a * b / SW18 : ℤ) : ℝ) / (SW18 : ℝ)
      ≤ ((a : ℝ) * (b : ℝ) / (SW18 : ℝ)) / (SW18 : ℝ) :=
        div_le_div_of_nonneg_right hed SW18_real_pos.le
    _ = ((a : ℝ) / (SW18 : ℝ)) * ((b : ℝ) / (SW18 : ℝ)) := by ring
    _ ≤ x * y := mul_le_mul hx hy hbR (haR.trans hx)

theorem divHi18_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hb : 0 < b)
    (hx : x ≤ (a : ℝ) / (SW18 : ℝ)) (hy : (b : ℝ) / (SW18 : ℝ) ≤ y) :
    x / y ≤ (divHi18 a b : ℝ) / (SW18 : ℝ) := by
  unfold divHi18
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hbR SW18_real_pos) hy
  have hcd := le_ceilDiv_real (a * SW18) hb
  push_cast at hcd
  calc x / y ≤ ((a : ℝ) / (SW18 : ℝ)) / ((b : ℝ) / (SW18 : ℝ)) := by
        calc x / y ≤ ((a : ℝ) / (SW18 : ℝ)) / y := div_le_div_of_nonneg_right hx hy_pos.le
          _ ≤ ((a : ℝ) / (SW18 : ℝ)) / ((b : ℝ) / (SW18 : ℝ)) :=
              div_le_div_of_nonneg_left (hx0.trans hx) (div_pos hbR SW18_real_pos) hy
    _ = ((a : ℝ) * (SW18 : ℝ) / (b : ℝ)) / (SW18 : ℝ) := by
        field_simp [SW18_real_pos.ne', hbR.ne']
    _ ≤ (ceilDiv (a * SW18) b : ℝ) / (SW18 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW18_real_pos.le

theorem mulHi28_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (SW28 : ℝ)) (hy : y ≤ (b : ℝ) / (SW28 : ℝ)) :
    x * y ≤ (mulHi28 a b : ℝ) / (SW28 : ℝ) := by
  unfold mulHi28
  have hcd := le_ceilDiv_real (a * b) SW28_pos
  push_cast at hcd
  calc x * y ≤ ((a : ℝ) / (SW28 : ℝ)) * ((b : ℝ) / (SW28 : ℝ)) :=
        mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = ((a : ℝ) * (b : ℝ) / (SW28 : ℝ)) / (SW28 : ℝ) := by ring
    _ ≤ (ceilDiv (a * b) SW28 : ℝ) / (SW28 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW28_real_pos.le

theorem divHi28_sound {x y : ℝ} {a b : ℤ} (hx0 : 0 ≤ x) (hb : 0 < b)
    (hx : x ≤ (a : ℝ) / (SW28 : ℝ)) (hy : (b : ℝ) / (SW28 : ℝ) ≤ y) :
    x / y ≤ (divHi28 a b : ℝ) / (SW28 : ℝ) := by
  unfold divHi28
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hbR SW28_real_pos) hy
  have hcd := le_ceilDiv_real (a * SW28) hb
  push_cast at hcd
  calc x / y ≤ ((a : ℝ) / (SW28 : ℝ)) / ((b : ℝ) / (SW28 : ℝ)) := by
        calc x / y ≤ ((a : ℝ) / (SW28 : ℝ)) / y := div_le_div_of_nonneg_right hx hy_pos.le
          _ ≤ ((a : ℝ) / (SW28 : ℝ)) / ((b : ℝ) / (SW28 : ℝ)) :=
              div_le_div_of_nonneg_left (hx0.trans hx) (div_pos hbR SW28_real_pos) hy
    _ = ((a : ℝ) * (SW28 : ℝ) / (b : ℝ)) / (SW28 : ℝ) := by
        field_simp [SW28_real_pos.ne', hbR.ne']
    _ ≤ (ceilDiv (a * SW28) b : ℝ) / (SW28 : ℝ) :=
        div_le_div_of_nonneg_right hcd SW28_real_pos.le

theorem sqrtHi18_sound {x : ℝ} {a : ℤ} (hx : x ≤ (a : ℝ) / (SW18 : ℝ)) :
    Real.sqrt x ≤ (sqrtHi18 a : ℝ) / (SW18 : ℝ) := by
  unfold sqrtHi18
  by_cases ha0 : a ≤ 0
  · simp only [bleInt_eq, decide_eq_true ha0, ↓reduceIte, Int.cast_zero, zero_div]
    have hx0 : x ≤ 0 := hx.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha0) SW18_real_pos.le)
    rw [Real.sqrt_eq_zero_of_nonpos hx0]
  · simp only [bleInt_eq, decide_eq_false ha0, Bool.false_eq_true, ↓reduceIte]
    set prod := a.toNat * SW18_NAT
    set r := Nat.sqrt prod
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by lia)
    have hprod_eq : (prod : ℝ) = (a : ℝ) * (SW18 : ℝ) := by
      dsimp [prod]; push_cast; rw [show (a.toNat : ℝ) = (a : ℝ) by exact_mod_cast ha_eq,
        show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
    split_ifs with hlt
    · have hsucc := Nat.lt_succ_sqrt prod
      have hle : prod ≤ (r + 1) ^ 2 := by rw [sq]; nlinarith [hsucc]
      have hprod_le : (prod : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hle
      rw [Int.cast_natCast, Real.sqrt_le_iff]
      refine ⟨div_nonneg (Nat.cast_nonneg _) SW18_real_pos.le, hx.trans ?_⟩
      rw [div_pow, div_le_div_iff₀ SW18_real_pos (sq_pos_of_pos SW18_real_pos)]
      calc (a : ℝ) * (SW18 : ℝ) ^ 2 = (prod : ℝ) * (SW18 : ℝ) := by rw [hprod_eq]; ring
        _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * (SW18 : ℝ) := mul_le_mul_of_nonneg_right hprod_le SW18_real_pos.le
    · have hle : prod ≤ r ^ 2 := by rw [sq]; exact Nat.le_of_not_lt hlt
      have hprod_le : (prod : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hle
      rw [Int.cast_natCast, Real.sqrt_le_iff]
      refine ⟨div_nonneg (Nat.cast_nonneg _) SW18_real_pos.le, hx.trans ?_⟩
      rw [div_pow, div_le_div_iff₀ SW18_real_pos (sq_pos_of_pos SW18_real_pos)]
      calc (a : ℝ) * (SW18 : ℝ) ^ 2 = (prod : ℝ) * (SW18 : ℝ) := by rw [hprod_eq]; ring
        _ ≤ (r : ℝ) ^ 2 * (SW18 : ℝ) := mul_le_mul_of_nonneg_right hprod_le SW18_real_pos.le

/-! ### `SwSci18` Soundness -/

namespace SwSci18

/-- Exact real value `mant * 10 ^ exp10` of a `SwSci18`. -/
def val (a : SwSci18) : ℝ := (a.mant : ℝ) * (10 : ℝ) ^ a.exp10

/-- `MemUpper x a` means `0 ≤ a.mant` and `x ≤ a.val`. -/
def MemUpper (x : ℝ) (a : SwSci18) : Prop := 0 ≤ a.mant ∧ x ≤ a.val

theorem val_nonneg {a : SwSci18} (hm : 0 ≤ a.mant) : 0 ≤ a.val :=
  mul_nonneg (by exact_mod_cast hm) (zpow_nonneg (by norm_num) _)

theorem zero_val : SwSci18.zero.val = 0 := by simp [SwSci18.zero, SwSci18.val]

theorem one_val : SwSci18.one.val = 1 := by
  simp only [SwSci18.one, SwSci18.val, SW18_real_eq_pow]
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  exact mul_inv_cancel₀ (pow_ne_zero 18 h10)

theorem zero_mem {x : ℝ} (hx : x ≤ 0) : MemUpper x SwSci18.zero := ⟨le_rfl, by rw [zero_val]; exact hx⟩
theorem one_mem : MemUpper 1 SwSci18.one := ⟨SW18_pos.le, by rw [one_val]⟩

private theorem upLoop_val (fuel : ℕ) (m e : ℤ) (hm : 0 ≤ m) :
    0 ≤ (upLoop fuel m e).mant ∧ (upLoop fuel m e).val = (m : ℝ) * (10 : ℝ) ^ e := by
  induction fuel generalizing m e with
  | zero => exact ⟨hm, rfl⟩
  | succ f ih =>
    unfold upLoop
    by_cases hlt : m < SW18
    · simp only [bltInt_eq, decide_eq_true hlt, ↓reduceIte]
      obtain ⟨hm', hv'⟩ := ih (m * 10) (e - 1) (by lia)
      refine ⟨hm', ?_⟩
      rw [hv']
      have h10 : (10 : ℝ) ≠ 0 := by norm_num
      push_cast; rw [zpow_sub_one₀ h10]; field_simp [h10]
    · simp only [bltInt_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, rfl⟩

private theorem downLoop_mem (fuel : ℕ) (m e : ℤ) (hm : 0 ≤ m) :
    0 ≤ (downLoop fuel m e).mant ∧ (m : ℝ) * (10 : ℝ) ^ e ≤ (downLoop fuel m e).val := by
  induction fuel generalizing m e with
  | zero => exact ⟨hm, le_rfl⟩
  | succ f ih =>
    unfold downLoop
    by_cases hle : SWSCI18_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true hle, ↓reduceIte]
      have hcm_nn : 0 ≤ ceilDiv m 10 := by
        have h1 := self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10); lia
      obtain ⟨hm', hv'⟩ := ih (ceilDiv m 10) (e + 1) hcm_nn
      refine ⟨hm', le_trans ?_ hv'⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hc : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
        exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc (m : ℝ) * (10 : ℝ) ^ e
          ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right hc (zpow_nonneg h10.le e)
        _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * 10) := by ring
    · simp only [bleInt_eq, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

theorem normPos_mem {x : ℝ} (m e : ℤ) (hx : x ≤ (m : ℝ) * (10 : ℝ) ^ e) :
    MemUpper x (normPos m e) := by
  unfold normPos
  by_cases hm0 : m ≤ 0
  · simp only [bleInt_eq, decide_eq_true hm0, ↓reduceIte]
    exact zero_mem (hx.trans (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0)
      (zpow_nonneg (by norm_num) e)))
  · simp only [bleInt_eq, decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    have hm_nn : 0 ≤ m := by lia
    by_cases hlt : m < SW18
    · simp only [bltInt_eq, decide_eq_true hlt, ↓reduceIte]
      obtain ⟨hm', hv'⟩ := upLoop_val 128 m e hm_nn
      exact ⟨hm', by rw [hv']; exact hx⟩
    · simp only [bltInt_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : SWSCI18_HI ≤ m
      · simp only [decide_eq_true hge, ↓reduceIte]
        obtain ⟨hm', hv'⟩ := downLoop_mem 128 m e hm_nn
        exact ⟨hm', hx.trans hv'⟩
      · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hm_nn, hx⟩

theorem ofNat_mem (n : ℕ) : MemUpper (n : ℝ) (ofNat n) := by
  unfold ofNat; exact normPos_mem n 0 (by simp)

theorem of18_mem {x : ℝ} {v : ℤ} (hx : x ≤ (v : ℝ) / (SW18 : ℝ)) : MemUpper x (of18 v) := by
  unfold of18
  refine normPos_mem v (-18) ?_
  rw [show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    ← SW18_real_eq_pow]
  exact hx

theorem leSciHi_sound {a : SwSci18} {b : SciHi} (ha0 : 0 ≤ a.mant) (h : a.leSciHi b = true) :
    b.isWF = true ∧ a.val ≤ b.val := by
  unfold leSciHi at h
  by_cases hwf : b.isWF = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨hwf, ?_⟩
    have hb0 : 0 ≤ b.mant := SciHi.mant_nonneg_of_isWF hwf
    by_cases ha_le : a.mant ≤ 0
    · simp only [bleInt_eq, decide_eq_true ha_le, ↓reduceIte] at h
      have haeq : a.mant = 0 := le_antisymm ha_le ha0
      simp only [val, haeq, Int.cast_zero, zero_mul]
      exact SciHi.val_nonneg_of_nonneg hb0
    · simp only [bleInt_eq, decide_eq_false ha_le, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hb_le : b.mant ≤ 0
      · simp only [decide_eq_true hb_le, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true
      · simp only [decide_eq_false hb_le, Bool.false_eq_true, ↓reduceIte] at h
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        set diff := a.exp10 - b.exp10
        by_cases hdiff : 0 ≤ diff
        · simp only [decide_eq_true hdiff, ↓reduceIte] at h
          by_cases h25 : 25 < diff
          · simp only [bltInt_eq, decide_eq_true h25, ↓reduceIte] at h
            exact absurd h Bool.false_ne_true
          · simp only [bltInt_eq, decide_eq_false h25, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at h
            set dN := diff.toNat
            have hdN_eq : (dN : ℤ) = diff := Int.toNat_of_nonneg hdiff
            have hdN_lt : dN < 2 ^ 64 := by lia
            have hR : (a.mant : ℝ) * (10 : ℝ) ^ dN ≤ (b.mant : ℝ) := by
              have h' := (Int.cast_le (R := ℝ)).mpr h
              simpa [swPow10Int_real hdN_lt] using h'
            unfold val SciHi.val
            have hexp : a.exp10 = (dN : ℤ) + b.exp10 := by lia
            rw [hexp, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hR (zpow_pos h10 b.exp10).le
        · simp only [decide_eq_false hdiff, Bool.false_eq_true, ↓reduceIte] at h
          set negD := -diff
          by_cases h25 : 25 < negD
          · simp only [bltInt_eq, decide_eq_true h25, ↓reduceIte, decide_eq_true_eq] at h
            have hb_scale : SCALE ≤ b.mant := by
              unfold SciHi.isWF at hwf
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bleInt_eq, bltInt_eq,
                decide_eq_true_eq] at hwf
              rcases hwf with ⟨hm0, _⟩ | ⟨hge, _⟩
              · lia
              · exact hge
            have h19 : (a.mant : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := by
              have hhi : SWSCI18_HI = (10 : ℤ) ^ 19 := by norm_num [SWSCI18_HI]
              rw [hhi] at h; exact_mod_cast h
            have hb10 : (10 : ℝ) ^ (10 : ℕ) ≤ (b.mant : ℝ) := by
              rw [SCALE_eq_pow] at hb_scale; exact_mod_cast hb_scale
            set dN := negD.toNat
            have hdN_eq : (dN : ℤ) = negD := Int.toNat_of_nonneg (by lia)
            have hdN_ge : 26 ≤ dN := by lia
            have hpow_ge : (10 : ℝ) ^ (9 : ℕ) ≤ (10 : ℝ) ^ dN :=
              pow_le_pow_right₀ (by norm_num) (by lia)
            have hR : (a.mant : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ dN := by
              calc (a.mant : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := h19
                _ = (10 : ℝ) ^ (10 : ℕ) * (10 : ℝ) ^ (9 : ℕ) := by norm_num
                _ ≤ (b.mant : ℝ) * (10 : ℝ) ^ dN := mul_le_mul hb10 hpow_ge (by positivity) (by positivity)
            unfold val SciHi.val
            have hexp : b.exp10 = (dN : ℤ) + a.exp10 := by lia
            rw [hexp, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hR (zpow_pos h10 a.exp10).le
          · simp only [bltInt_eq, decide_eq_false h25, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at h
            set dN := negD.toNat
            have hdN_eq : (dN : ℤ) = negD := Int.toNat_of_nonneg (by lia)
            have hdN_lt : dN < 2 ^ 64 := by lia
            have hR : (a.mant : ℝ) ≤ (b.mant : ℝ) * (10 : ℝ) ^ dN := by
              have h' := (Int.cast_le (R := ℝ)).mpr h
              simpa [swPow10Int_real hdN_lt] using h'
            unfold val SciHi.val
            have hexp : b.exp10 = (dN : ℤ) + a.exp10 := by lia
            rw [hexp, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hR (zpow_pos h10 a.exp10).le
  · simp only [Bool.eq_false_iff.mpr hwf, Bool.not_false, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true

theorem memUpper_to_sciHi {x : ℝ} {a : SwSci18} {b : SciHi}
    (hx : MemUpper x a) (hle : a.leSciHi b = true) : SciHi.MemUpper x b := by
  obtain ⟨hwf, hval⟩ := leSciHi_sound hx.1 hle
  exact ⟨SciHi.mant_nonneg_of_isWF hwf, hx.2.trans hval⟩

theorem le18SciHi_sound {x : ℝ} {v : ℤ} {b : SciHi}
    (hx : x ≤ (v : ℝ) / (SW18 : ℝ)) (h : le18SciHi v b = true) : SciHi.MemUpper x b := by
  unfold le18SciHi at h
  by_cases hv : v ≤ 0
  · simp only [bleInt_eq, decide_eq_true hv, ↓reduceIte] at h
    have hx0 : x ≤ 0 := hx.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hv) SW18_real_pos.le)
    exact ⟨SciHi.mant_nonneg_of_isWF h, hx0.trans (SciHi.val_nonneg_of_isWF h)⟩
  · simp only [bleInt_eq, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte] at h
    exact memUpper_to_sciHi (of18_mem hx) h

theorem le18ScaleHi_sound {x : ℝ} {v targetHi : ℤ}
    (hx : x ≤ (v : ℝ) / (SW18 : ℝ)) (h : le18ScaleHi v targetHi = true) :
    x ≤ (targetHi : ℝ) / (SCALE : ℝ) := by
  unfold le18ScaleHi at h
  rw [bleInt_eq, decide_eq_true_eq] at h
  have hcd := le_ceilDiv_real v SW18_TO_10_pos
  have hS : (SW18 : ℝ) = (SCALE : ℝ) * (SW18_TO_10 : ℝ) := by exact_mod_cast SW18_eq_SCALE_mul
  calc x ≤ (v : ℝ) / (SW18 : ℝ) := hx
    _ = ((v : ℝ) / (SW18_TO_10 : ℝ)) / (SCALE : ℝ) := by rw [hS, div_div, mul_comm]
    _ ≤ (ceilDiv v SW18_TO_10 : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right hcd SCALE_real_pos.le
    _ ≤ (targetHi : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast h) SCALE_real_pos.le

end SwSci18

/-! ### Certified Dyadic-Taylor Exponential Soundness (`swExpPosLo20_sound`, `expPosHi20_sound`) -/

private theorem swExpHalvings_spec : ∀ (f num den2k k : ℕ),
    0 < den2k → 16 * num ≤ den2k * 2 ^ f →
    let k' := swExpHalvings f num den2k k
    k ≤ k' ∧ 16 * num ≤ den2k * 2 ^ (k' - k)
  | 0, num, den2k, k, _, hle => by
    simp only [swExpHalvings, Nat.sub_self, pow_zero, mul_one]
    exact ⟨le_rfl, by simpa using hle⟩
  | f + 1, num, den2k, k, hd, hle => by
    dsimp only [swExpHalvings]
    split_ifs with h16
    · simp only [Nat.sub_self, pow_zero, mul_one]
      exact ⟨le_rfl, Nat.ble_eq.mp h16⟩
    · have hle' : 16 * num ≤ (2 * den2k) * 2 ^ f := by
        have hp : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        rw [hp] at hle; linarith
      obtain ⟨hk1, h16'⟩ := swExpHalvings_spec f num (2 * den2k) (k + 1) (by lia) hle'
      refine ⟨by lia, ?_⟩
      have hpow : 2 ^ (swExpHalvings f num (2 * den2k) (k + 1) - k) =
          2 * 2 ^ (swExpHalvings f num (2 * den2k) (k + 1) - (k + 1)) := by
        have hsub : swExpHalvings f num (2 * den2k) (k + 1) - k =
            (swExpHalvings f num (2 * den2k) (k + 1) - (k + 1)) + 1 := by lia
        rw [hsub, pow_succ]; ring
      rw [hpow]; linarith

private theorem swExpTaylorLo_le : ∀ (f j num den2k term acc : ℕ),
    0 < den2k → 0 < j →
    (term : ℝ) ≤ (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ) →
    (acc : ℝ) ≤ (SW_PREC : ℝ) * ∑ i ∈ Finset.range j, ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) →
    (swExpTaylorLo f j num den2k term acc : ℝ) ≤
      (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ)
  | 0, _, _, _, _, _, _, _, _, hacc => by simpa [swExpTaylorLo] using hacc
  | f + 1, j, num, den2k, term, acc, hd, hj, hterm, hacc => by
    unfold swExpTaylorLo
    have hdR : (0 : ℝ) < (den2k : ℝ) := Nat.cast_pos.mpr hd
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hdj_pos : 0 < den2k * j := mul_pos hd hj
    have hnext_le : ((term * num / (den2k * j) : ℕ) : ℝ) ≤
        (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ j / (j.factorial : ℝ) := by
      have hdiv : ((term * num / (den2k * j) : ℕ) : ℝ) ≤ ((term * num : ℕ) : ℝ) / ((den2k * j : ℕ) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hdj_pos)]
        exact_mod_cast Nat.div_mul_le_self (term * num) (den2k * j)
      have hj_eq : j = (j - 1) + 1 := by lia
      have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        have hnat : j.factorial = j * (j - 1).factorial := by
          calc j.factorial = ((j - 1) + 1).factorial := by rw [← hj_eq]
            _ = ((j - 1) + 1) * (j - 1).factorial := Nat.factorial_succ (j - 1)
            _ = j * (j - 1).factorial := by rw [← hj_eq]
        exact_mod_cast hnat
      have hpow : ((num : ℝ) / (den2k : ℝ)) ^ j = ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ)) := by
        calc ((num : ℝ) / (den2k : ℝ)) ^ j = ((num : ℝ) / (den2k : ℝ)) ^ ((j - 1) + 1) := by rw [← hj_eq]
          _ = ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ)) := pow_succ _ _
      refine hdiv.trans ?_
      rw [hpow, hfac]
      push_cast
      calc (term : ℝ) * (num : ℝ) / ((den2k : ℝ) * (j : ℝ))
          = (term : ℝ) * ((num : ℝ) / (den2k : ℝ)) / (j : ℝ) := by field_simp [hdR.ne', hjR.ne']
        _ ≤ ((SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
              ((num : ℝ) / (den2k : ℝ)) / (j : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hterm (by positivity)) hjR.le
        _ = (SW_PREC : ℝ) * (((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ))) /
              ((j : ℝ) * ((j - 1).factorial : ℝ)) := by ring
    have hacc' : ((acc + term * num / (den2k * j) : ℕ) : ℝ) ≤
        (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, ← mul_div_assoc]; push_cast; linarith
    have ih := swExpTaylorLo_le f (j + 1) num den2k (term * num / (den2k * j))
      (acc + term * num / (den2k * j)) hd (Nat.succ_pos j) (by simpa using hnext_le) hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

private theorem swExpTaylorLo_ge_acc :
    ∀ (f j num den2k term acc : ℕ), acc ≤ swExpTaylorLo f j num den2k term acc
  | 0, _, _, _, _, _ => le_rfl
  | f + 1, j, num, den2k, _term, acc =>
    le_trans (Nat.le_add_right acc _) (swExpTaylorLo_ge_acc f (j + 1) num den2k _ _)

private theorem swExpTaylorHi_ge : ∀ (f j num den2k term acc : ℕ),
    0 < den2k → 0 < j →
    (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ) ≤ (term : ℝ) →
    (SW_PREC : ℝ) * ∑ i ∈ Finset.range j, ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) ≤ (acc : ℝ) →
    let res := swExpTaylorHi f j num den2k term acc
    (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j + f - 1) / ((j + f - 1).factorial : ℝ) ≤ (res.1 : ℝ) ∧
    (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) ≤ (res.2 : ℝ)
  | 0, _, _, _, _, _, _, _, hterm, hacc => by simpa [swExpTaylorHi] using ⟨hterm, hacc⟩
  | f + 1, j, num, den2k, term, acc, hd, hj, hterm, hacc => by
    unfold swExpTaylorHi
    have hdR : (0 : ℝ) < (den2k : ℝ) := Nat.cast_pos.mpr hd
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hdj_pos : 0 < den2k * j := mul_pos hd hj
    have hnext_ge : (SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ j / (j.factorial : ℝ) ≤
        (swCeilDivN (term * num) (den2k * j) : ℝ) := by
      have hcd := swCeilDivN_le (n := term * num) hdj_pos
      have hj_eq : j = (j - 1) + 1 := by lia
      have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        have hnat : j.factorial = j * (j - 1).factorial := by
          calc j.factorial = ((j - 1) + 1).factorial := by rw [← hj_eq]
            _ = ((j - 1) + 1) * (j - 1).factorial := Nat.factorial_succ (j - 1)
            _ = j * (j - 1).factorial := by rw [← hj_eq]
        exact_mod_cast hnat
      have hpow : ((num : ℝ) / (den2k : ℝ)) ^ j = ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ)) := by
        calc ((num : ℝ) / (den2k : ℝ)) ^ j = ((num : ℝ) / (den2k : ℝ)) ^ ((j - 1) + 1) := by rw [← hj_eq]
          _ = ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ)) := pow_succ _ _
      refine le_trans ?_ hcd
      rw [hpow, hfac]
      push_cast
      calc (SW_PREC : ℝ) * (((num : ℝ) / (den2k : ℝ)) ^ (j - 1) * ((num : ℝ) / (den2k : ℝ))) /
              ((j : ℝ) * ((j - 1).factorial : ℝ))
          = ((SW_PREC : ℝ) * ((num : ℝ) / (den2k : ℝ)) ^ (j - 1) / ((j - 1).factorial : ℝ)) *
              ((num : ℝ) / (den2k : ℝ)) / (j : ℝ) := by ring
        _ ≤ (term : ℝ) * ((num : ℝ) / (den2k : ℝ)) / (j : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hterm (by positivity)) hjR.le
        _ = (term : ℝ) * (num : ℝ) / ((den2k : ℝ) * (j : ℝ)) := by field_simp [hdR.ne', hjR.ne']
    have hacc' : (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), ((num : ℝ) / (den2k : ℝ)) ^ i / (i.factorial : ℝ) ≤
        ((acc + swCeilDivN (term * num) (den2k * j) : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, ← mul_div_assoc]; push_cast; linarith
    have ih := swExpTaylorHi_ge f (j + 1) num den2k (swCeilDivN (term * num) (den2k * j))
      (acc + swCeilDivN (term * num) (den2k * j)) hd (Nat.succ_pos j) (by simpa using hnext_ge) hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

private theorem swDownFloor_sound : ∀ (f : ℕ) (m e : ℤ), 0 < m →
    0 < (swDownFloor f m e).1 ∧
    ((swDownFloor f m e).1 : ℝ) * (10 : ℝ) ^ (swDownFloor f m e).2 ≤ (m : ℝ) * (10 : ℝ) ^ e
  | 0, m, e, hm => ⟨hm, le_rfl⟩
  | f + 1, m, e, hm => by
    unfold swDownFloor
    by_cases hge : SW_NORM_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true hge, ↓reduceIte]
      have hm10_pos : 0 < m / 10 := by
        have h10 : (10 : ℤ) ≤ SW_NORM_HI := by decide
        lia
      obtain ⟨hpos', hle'⟩ := swDownFloor_sound f (m / 10) (e + 1) hm10_pos
      refine ⟨hpos', hle'.trans ?_⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hed : ((m / 10 : ℤ) : ℝ) * 10 ≤ (m : ℝ) := by
        exact_mod_cast ediv_mul_le_self m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc ((m / 10 : ℤ) : ℝ) * ((10 : ℝ) ^ e * 10)
          = (((m / 10 : ℤ) : ℝ) * 10) * (10 : ℝ) ^ e := by ring
        _ ≤ (m : ℝ) * (10 : ℝ) ^ e := mul_le_mul_of_nonneg_right hed (zpow_nonneg h10.le e)
    · simp only [bleInt_eq, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

private theorem swDownCeil_sound : ∀ (f : ℕ) (m e : ℤ), 0 < m →
    0 < (swDownCeil f m e).1 ∧
    (m : ℝ) * (10 : ℝ) ^ e ≤ ((swDownCeil f m e).1 : ℝ) * (10 : ℝ) ^ (swDownCeil f m e).2
  | 0, m, e, hm => ⟨hm, le_rfl⟩
  | f + 1, m, e, hm => by
    unfold swDownCeil
    by_cases hge : SW_NORM_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true hge, ↓reduceIte]
      have hcm_pos : 0 < ceilDiv m 10 := by
        have h1 := self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10); lia
      obtain ⟨hpos', hge'⟩ := swDownCeil_sound f (ceilDiv m 10) (e + 1) hcm_pos
      refine ⟨hpos', le_trans ?_ hge'⟩
      have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
      have hcd : (m : ℝ) ≤ (ceilDiv m 10 : ℝ) * 10 := by
        exact_mod_cast self_le_ceilDiv_mul m (by norm_num : (0 : ℤ) < 10)
      rw [zpow_add_one₀ h10.ne']
      calc (m : ℝ) * (10 : ℝ) ^ e
          ≤ ((ceilDiv m 10 : ℝ) * 10) * (10 : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right hcd (zpow_nonneg h10.le e)
        _ = (ceilDiv m 10 : ℝ) * ((10 : ℝ) ^ e * 10) := by ring
    · simp only [bleInt_eq, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hm, le_rfl⟩

private theorem swSquareLo_sound : ∀ (k : ℕ) (m e : ℤ) (y : ℝ),
    0 < m → 0 ≤ y → (m : ℝ) * (10 : ℝ) ^ e ≤ y →
    0 < (swSquareLo k m e).1 ∧
    ((swSquareLo k m e).1 : ℝ) * (10 : ℝ) ^ (swSquareLo k m e).2 ≤ y ^ (2 ^ k)
  | 0, m, e, y, hm, _, hle => by simpa [swSquareLo] using ⟨hm, hle⟩
  | k + 1, m, e, y, hm, hy, hle => by
    unfold swSquareLo
    have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hsq_pos : 0 < m * m := mul_pos hm hm
    obtain ⟨hm'_pos, hm'_le⟩ := swDownFloor_sound 64 (m * m) (2 * e) hsq_pos
    have hsq_le : ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) ≤ y ^ 2 := by
      have hpow : (10 : ℝ) ^ (2 * e) = ((10 : ℝ) ^ e) ^ 2 := by
        rw [two_mul, zpow_add₀ h10.ne', sq]
      have hnn : 0 ≤ (m : ℝ) * (10 : ℝ) ^ e :=
        mul_nonneg (by exact_mod_cast hm.le) (zpow_nonneg h10.le e)
      rw [hpow]; push_cast
      have h1 : ((m : ℝ) * (m : ℝ)) * ((10 : ℝ) ^ e) ^ 2 = ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by ring
      rw [h1]; nlinarith
    obtain ⟨hpos', hle'⟩ := swSquareLo_sound k _ _ (y ^ 2) hm'_pos (sq_nonneg y) (hm'_le.trans hsq_le)
    refine ⟨hpos', ?_⟩
    rw [← pow_mul, ← pow_succ'] at hle'
    exact hle'

private theorem swSquareHi_sound : ∀ (k : ℕ) (m e : ℤ) (y : ℝ),
    0 < m → 0 ≤ y → y ≤ (m : ℝ) * (10 : ℝ) ^ e →
    0 < (swSquareHi k m e).1 ∧
    y ^ (2 ^ k) ≤ ((swSquareHi k m e).1 : ℝ) * (10 : ℝ) ^ (swSquareHi k m e).2
  | 0, m, e, y, hm, _, hle => by simpa [swSquareHi] using ⟨hm, hle⟩
  | k + 1, m, e, y, hm, hy, hle => by
    unfold swSquareHi
    have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hsq_pos : 0 < m * m := mul_pos hm hm
    obtain ⟨hm'_pos, hm'_ge⟩ := swDownCeil_sound 64 (m * m) (2 * e) hsq_pos
    have hsq_ge : y ^ 2 ≤ ((m * m : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e) := by
      have hpow : (10 : ℝ) ^ (2 * e) = ((10 : ℝ) ^ e) ^ 2 := by
        rw [two_mul, zpow_add₀ h10.ne', sq]
      rw [hpow]; push_cast
      have h1 : ((m : ℝ) * (m : ℝ)) * ((10 : ℝ) ^ e) ^ 2 = ((m : ℝ) * (10 : ℝ) ^ e) ^ 2 := by ring
      rw [h1]; nlinarith
    obtain ⟨hpos', hge'⟩ := swSquareHi_sound k _ _ (y ^ 2) hm'_pos (sq_nonneg y) (hsq_ge.trans hm'_ge)
    refine ⟨hpos', ?_⟩
    rw [← pow_mul, ← pow_succ'] at hge'
    exact hge'

/-- **Certified Exponential Lower Bound (`swExpPosLo20_sound`)**:
    Unconditional for all `num : ℕ` and `0 < den`. -/
theorem swExpPosLo20_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    let r := swExpPosLo20 num den
    0 < r.1 ∧ (r.1 : ℝ) * (10 : ℝ) ^ r.2 ≤ Real.exp ((num : ℝ) / (den : ℝ)) := by
  unfold swExpPosLo20
  simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
  by_cases hnum : num = 0
  · subst hnum
    simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, Real.exp_zero]
    refine ⟨by exact_mod_cast SW_PREC_pos, ?_⟩
    have hsw : ((SW_PREC : ℤ) : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by rw [SW_PREC_eq_pow]; norm_num
    rw [hsw, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
    set k := swExpHalvings 64 num den 0
    set d := den * (2 ^ k)
    have hd_pos : 0 < d := mul_pos hden (pow_pos two_pos k)
    set base := swExpTaylorLo 16 1 num d SW_PREC SW_PREC
    have hbase_pos : (0 : ℤ) < (base : ℤ) := by
      have := swExpTaylorLo_ge_acc 16 1 num d SW_PREC SW_PREC
      have hp := SW_PREC_pos; lia
    have hbase_le : (base : ℝ) ≤ (SW_PREC : ℝ) * Real.exp ((num : ℝ) / (d : ℝ)) := by
      have h1 := swExpTaylorLo_le 16 1 num d SW_PREC SW_PREC hd_pos one_pos (by simp) (by simp)
      have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (num : ℝ) / (d : ℝ) by positivity) (1 + 16)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have hscaled : ((base : ℤ) : ℝ) * (10 : ℝ) ^ (-22 : ℤ) ≤ Real.exp ((num : ℝ) / (d : ℝ)) := by
      have hsw : (SW_PREC : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by exact_mod_cast SW_PREC_eq_pow
      rw [Int.cast_natCast, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        ← hsw, ← div_eq_mul_inv, div_le_iff₀ (Nat.cast_pos.mpr SW_PREC_pos)]
      linarith
    obtain ⟨hpos, hle⟩ := swSquareLo_sound k (base : ℤ) (-22) (Real.exp ((num : ℝ) / (d : ℝ)))
      hbase_pos (Real.exp_pos _).le hscaled
    refine ⟨hpos, hle.trans (le_of_eq ?_)⟩
    rw [← Real.exp_nat_mul]; congr 1
    have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    dsimp [d]; push_cast; field_simp [h2k, hdenR]

/-- **Certified Exponential Upper Bound (`expPosHi20_sound`)**:
    Valid for all `0 < den` and `16 * num ≤ den * 2 ^ 64` (covers every `x ≤ 2^60`). -/
theorem expPosHi20_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 64) :
    let r := expPosHi20 num den
    0 < r.1 ∧ Real.exp ((num : ℝ) / (den : ℝ)) ≤ (r.1 : ℝ) * (10 : ℝ) ^ r.2 := by
  unfold expPosHi20
  simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
  by_cases hnum : num = 0
  · subst hnum
    simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, Real.exp_zero]
    refine ⟨by exact_mod_cast SW_PREC_pos, ?_⟩
    have hsw : ((SW_PREC : ℤ) : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by rw [SW_PREC_eq_pow]; norm_num
    rw [hsw, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
    set k := swExpHalvings 64 num den 0
    have hk_spec := swExpHalvings_spec 64 num den 0 hden hsmall
    have h16 : 16 * num ≤ den * 2 ^ k := by simpa [k] using hk_spec.2
    set d := den * 2 ^ k
    have hd_pos : 0 < d := mul_pos hden (pow_pos two_pos k)
    set x : ℝ := (num : ℝ) / (d : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx_le1 : |x| ≤ 1 := by
      rw [abs_of_nonneg hx0, div_le_one (Nat.cast_pos.mpr hd_pos)]
      have : num ≤ d := by lia
      exact_mod_cast this
    have hres := swExpTaylorHi_ge 16 1 num d SW_PREC SW_PREC hd_pos one_pos (by simp) (by simp)
    generalize swExpTaylorHi 16 1 num d SW_PREC SW_PREC = pair at hres ⊢
    rcases pair with ⟨lastTerm, sumTerms⟩
    rcases hres with ⟨hlast, hsum⟩
    have hrem_ge : (SW_PREC : ℝ) * (x ^ 17 * ((17 + 1 : ℝ) / ((17 : ℕ).factorial * 17))) ≤
        (swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℝ) := by
      have hcd := swCeilDivN_le (n := lastTerm * num * 18) (d := d * 17 * 17) (by positivity)
      refine le_trans ?_ hcd
      have hfac17 : ((17 : ℕ).factorial : ℝ) = 17 * ((16 : ℕ).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hlast' : (SW_PREC : ℝ) * x ^ 16 / ((16 : ℕ).factorial : ℝ) ≤ (lastTerm : ℝ) := by
        simpa [x] using hlast
      rw [hfac17]
      push_cast
      calc (SW_PREC : ℝ) * (x ^ 17 * ((17 + 1 : ℝ) / (17 * ((16 : ℕ).factorial : ℝ) * 17)))
          = ((SW_PREC : ℝ) * x ^ 16 / ((16 : ℕ).factorial : ℝ)) * (num : ℝ) * 18 / ((d : ℝ) * 17 * 17) := by
            dsimp [x]; field_simp [hdR]; ring
        _ ≤ (lastTerm : ℝ) * (num : ℝ) * 18 / ((d : ℝ) * 17 * 17) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlast' (Nat.cast_nonneg _)) (by norm_num)
    have hexp_bd := Real.exp_bound hx_le1 (show 0 < 17 by norm_num)
    have hexp_le : Real.exp x ≤ (∑ i ∈ Finset.range 17, x ^ i / (i.factorial : ℝ)) +
        x ^ 17 * ((17 + 1 : ℝ) / ((17 : ℕ).factorial * 17)) := by
      have h1 := (abs_sub_le_iff.mp hexp_bd).1
      rw [abs_of_nonneg hx0] at h1
      norm_num at h1 ⊢; linarith
    have htot : (SW_PREC : ℝ) * Real.exp x ≤ ((sumTerms + swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℕ) : ℝ) := by
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg SW_PREC)
      rw [mul_add] at h1
      have hsum' : (SW_PREC : ℝ) * ∑ i ∈ Finset.range 17, x ^ i / (i.factorial : ℝ) ≤ (sumTerms : ℝ) := by
        simpa [x] using hsum
      linarith
    have hscaled : Real.exp x ≤ (((sumTerms + swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℕ) : ℤ) : ℝ) *
        (10 : ℝ) ^ (-22 : ℤ) := by
      have hsw : (SW_PREC : ℝ) = (10 : ℝ) ^ (22 : ℕ) := by exact_mod_cast SW_PREC_eq_pow
      rw [Int.cast_natCast, show (-22 : ℤ) = -((22 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        ← hsw, ← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr SW_PREC_pos)]
      linarith
    have hpos_m : (0 : ℤ) < ((sumTerms + swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℕ) : ℤ) := by
      have hlt : (0 : ℝ) < ((sumTerms + swCeilDivN (lastTerm * num * 18) (d * 17 * 17) : ℕ) : ℝ) :=
        lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr SW_PREC_pos) (Real.exp_pos x)) htot
      exact_mod_cast hlt
    obtain ⟨hpos, hge⟩ := swSquareHi_sound k _ (-22) (Real.exp x) hpos_m (Real.exp_pos x).le hscaled
    refine ⟨hpos, le_trans (le_of_eq ?_) hge⟩
    rw [← Real.exp_nat_mul]; congr 1
    have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
    dsimp [x, d]; push_cast; field_simp [h2k, hdenR]

theorem checkSwRatExpNegLeSci_sound {rNum rDen eNum eDen : ℕ} {target : SciHi}
    (h : checkSwRatExpNegLeSci rNum rDen eNum eDen target = true) :
    SciHi.MemUpper (((rNum : ℝ) / (rDen : ℝ)) * Real.exp (-((eNum : ℝ) / (eDen : ℝ)))) target := by
  unfold checkSwRatExpNegLeSci at h
  by_cases hbad : rDen = 0 ∨ eDen = 0 ∨ target.isWF = false
  · have hbb : (rDen == 0 || eDen == 0 || !target.isWF) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp only [hbb, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨hrDen_ne, heDen_ne, hwf_ne⟩
    have hwf : target.isWF = true := Bool.eq_true_of_not_eq_false hwf_ne
    have hbb : (rDen == 0 || eDen == 0 || !target.isWF) = false := by
      simp [beq_false_of_ne hrDen_ne, beq_false_of_ne heDen_ne, hwf]
    simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr0 : rNum = 0
    · subst hr0
      exact ⟨SciHi.mant_nonneg_of_isWF hwf, by simp; exact SciHi.val_nonneg_of_isWF hwf⟩
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht0 : target.mant ≤ 0
      · simp only [bleInt_eq, decide_eq_true ht0, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      · simp only [bleInt_eq, decide_eq_false ht0, Bool.false_eq_true, ↓reduceIte] at h
        have hrDen_pos : 0 < rDen := Nat.pos_of_ne_zero hrDen_ne
        have heDen_pos : 0 < eDen := Nat.pos_of_ne_zero heDen_ne
        have hexp := swExpPosLo20_sound eNum heDen_pos
        generalize swExpPosLo20 eNum eDen = me at hexp h
        rcases me with ⟨mLo, eLo⟩
        rcases hexp with ⟨hm_pos, hexp_le⟩
        have hm_nle : ¬ mLo ≤ 0 := by lia
        simp only [decide_eq_false hm_nle, Bool.false_eq_true, ↓reduceIte] at h
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        have hrhs_pos : (0 : ℤ) < (rDen : ℤ) * target.mant * mLo :=
          mul_pos (mul_pos (Int.natCast_pos.mpr hrDen_pos) (by lia)) hm_pos
        have hrhs_nnR : (0 : ℝ) ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) := by
          simpa using (Int.cast_le (R := ℝ)).mpr hrhs_pos.le
        have hcross : (rNum : ℝ) ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) * (10 : ℝ) ^ (target.exp10 + eLo) := by
          set eTot := target.exp10 + eLo
          by_cases he0 : 0 ≤ eTot
          · simp only [decide_eq_true he0, ↓reduceIte] at h
            by_cases h200 : 200 < eTot
            · simp only [bltInt_eq, decide_eq_true h200, ↓reduceIte, decide_eq_true_eq] at h
              have h1 : (rNum : ℝ) ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) * (10 : ℝ) ^ (200 : ℕ) := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real (show 200 < 2 ^ 64 by norm_num)] using this
              have h2 : (10 : ℝ) ^ (200 : ℕ) ≤ (10 : ℝ) ^ eTot := by
                rw [← Int.toNat_of_nonneg he0, zpow_natCast]
                exact pow_le_pow_right₀ (by norm_num) (by lia)
              exact h1.trans (mul_le_mul_of_nonneg_left h2 hrhs_nnR)
            · simp only [bltInt_eq, decide_eq_false h200, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at h
              have hlt : eTot.toNat < 2 ^ 64 := by lia
              have h1 : (rNum : ℝ) ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) * (10 : ℝ) ^ eTot.toNat := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real hlt] using this
              rwa [← zpow_natCast, Int.toNat_of_nonneg he0] at h1
          · simp only [decide_eq_false he0, Bool.false_eq_true, ↓reduceIte] at h
            set negE := (-eTot).toNat
            split_ifs at h with h200
            simp only [decide_eq_true_eq] at h
            have h200' : negE < 200 := by simp only [Nat.ble_eq] at h200; lia
            have hlt : negE < 2 ^ 64 := by lia
            have h1 : (rNum : ℝ) * (10 : ℝ) ^ negE ≤ (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) := by
              have := (Int.cast_le (R := ℝ)).mpr h
              simpa [swPow10Int_real hlt] using this
            have hpow : (10 : ℝ) ^ eTot = ((10 : ℝ) ^ negE)⁻¹ := by
              rw [show eTot = -(negE : ℤ) by lia, zpow_neg, zpow_natCast]
            rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h10 negE)]
            exact h1
        refine ⟨SciHi.mant_nonneg_of_isWF hwf, ?_⟩
        have hm_pow_pos : (0 : ℝ) < (mLo : ℝ) * (10 : ℝ) ^ eLo :=
          mul_pos (by exact_mod_cast hm_pos) (zpow_pos h10 eLo)
        have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen_pos
        have hinv_exp : Real.exp (-((eNum : ℝ) / (eDen : ℝ))) ≤ ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ hm_pow_pos hexp_le
        refine (mul_le_mul_of_nonneg_left hinv_exp (div_nonneg (Nat.cast_nonneg _) hrDenR.le)).trans ?_
        rw [show ((rNum : ℝ) / (rDen : ℝ)) * ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ =
            (rNum : ℝ) / ((rDen : ℝ) * ((mLo : ℝ) * (10 : ℝ) ^ eLo)) by rw [← div_eq_mul_inv, div_div],
          div_le_iff₀ (mul_pos hrDenR hm_pow_pos)]
        unfold SciHi.val
        have hrew : (target.mant : ℝ) * (10 : ℝ) ^ target.exp10 * ((rDen : ℝ) * ((mLo : ℝ) * (10 : ℝ) ^ eLo)) =
            (((rDen : ℤ) * target.mant * mLo : ℤ) : ℝ) * (10 : ℝ) ^ (target.exp10 + eLo) := by
          push_cast; rw [zpow_add₀ h10.ne']; ring
        rw [hrew]; exact hcross

theorem checkSwRatExpPosLeSci_sound {rNum rDen eNum eDen : ℕ} {target : SciHi}
    (hsmall : 16 * eNum ≤ eDen * 2 ^ 64)
    (h : checkSwRatExpPosLeSci rNum rDen eNum eDen target = true) :
    SciHi.MemUpper (((rNum : ℝ) / (rDen : ℝ)) * Real.exp ((eNum : ℝ) / (eDen : ℝ))) target := by
  unfold checkSwRatExpPosLeSci at h
  by_cases hbad : rDen = 0 ∨ eDen = 0 ∨ target.isWF = false
  · have hbb : (rDen == 0 || eDen == 0 || !target.isWF) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp only [hbb, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨hrDen_ne, heDen_ne, hwf_ne⟩
    have hwf : target.isWF = true := Bool.eq_true_of_not_eq_false hwf_ne
    have hbb : (rDen == 0 || eDen == 0 || !target.isWF) = false := by
      simp [beq_false_of_ne hrDen_ne, beq_false_of_ne heDen_ne, hwf]
    simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr0 : rNum = 0
    · subst hr0
      exact ⟨SciHi.mant_nonneg_of_isWF hwf, by simp; exact SciHi.val_nonneg_of_isWF hwf⟩
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht0 : target.mant ≤ 0
      · simp only [bleInt_eq, decide_eq_true ht0, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      · simp only [bleInt_eq, decide_eq_false ht0, Bool.false_eq_true, ↓reduceIte] at h
        have hrDen_pos : 0 < rDen := Nat.pos_of_ne_zero hrDen_ne
        have heDen_pos : 0 < eDen := Nat.pos_of_ne_zero heDen_ne
        have hexp := expPosHi20_sound heDen_pos hsmall
        generalize expPosHi20 eNum eDen = me at hexp h
        rcases me with ⟨mHi, eHi⟩
        rcases hexp with ⟨hm_pos, hexp_ge⟩
        have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
        have hrhs_pos : (0 : ℤ) < (rDen : ℤ) * target.mant :=
          mul_pos (Int.natCast_pos.mpr hrDen_pos) (by lia)
        have hcross : (((rNum : ℤ) * mHi : ℤ) : ℝ) * (10 : ℝ) ^ eHi ≤
            (((rDen : ℤ) * target.mant : ℤ) : ℝ) * (10 : ℝ) ^ target.exp10 := by
          set diff := eHi - target.exp10
          by_cases hd0 : 0 ≤ diff
          · simp only [decide_eq_true hd0, ↓reduceIte] at h
            by_cases h200 : 200 < diff
            · simp only [bltInt_eq, decide_eq_true h200, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
            · simp only [bltInt_eq, decide_eq_false h200, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at h
              have hlt : diff.toNat < 2 ^ 64 := by lia
              have h1 : (((rNum : ℤ) * mHi : ℤ) : ℝ) * (10 : ℝ) ^ diff.toNat ≤
                  (((rDen : ℤ) * target.mant : ℤ) : ℝ) := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real hlt] using this
              have heq : eHi = (diff.toNat : ℤ) + target.exp10 := by
                rw [Int.toNat_of_nonneg hd0]; ring
              rw [heq, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right h1 (zpow_pos h10 target.exp10).le
          · simp only [decide_eq_false hd0, Bool.false_eq_true, ↓reduceIte] at h
            set negD := (-diff).toNat
            have hneg_eq : (negD : ℤ) = -diff := Int.toNat_of_nonneg (by lia)
            have heq : target.exp10 = (negD : ℤ) + eHi := by lia
            split_ifs at h with h200
            · simp only [decide_eq_true_eq] at h
              have h200' : 200 ≤ negD := Nat.ble_eq.mp h200
              have hrhs_nnR : (0 : ℝ) ≤ (((rDen : ℤ) * target.mant : ℤ) : ℝ) := by
                simpa using (Int.cast_le (R := ℝ)).mpr hrhs_pos.le
              have h1 : (((rNum : ℤ) * mHi : ℤ) : ℝ) ≤
                  (((rDen : ℤ) * target.mant : ℤ) : ℝ) * (10 : ℝ) ^ (200 : ℕ) := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real (show 200 < 2 ^ 64 by norm_num)] using this
              have h2 : (10 : ℝ) ^ (200 : ℕ) ≤ (10 : ℝ) ^ negD := pow_le_pow_right₀ (by norm_num) h200'
              rw [heq, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (h1.trans (mul_le_mul_of_nonneg_left h2 hrhs_nnR))
                (zpow_pos h10 eHi).le
            · simp only [decide_eq_true_eq] at h
              have h200' : negD < 200 := by simp only [Nat.ble_eq] at h200; lia
              have hlt : negD < 2 ^ 64 := by lia
              have h1 : (((rNum : ℤ) * mHi : ℤ) : ℝ) ≤
                  (((rDen : ℤ) * target.mant : ℤ) : ℝ) * (10 : ℝ) ^ negD := by
                have := (Int.cast_le (R := ℝ)).mpr h
                simpa [swPow10Int_real hlt] using this
              rw [heq, zpow_add₀ h10.ne', zpow_natCast, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right h1 (zpow_pos h10 eHi).le
        refine ⟨SciHi.mant_nonneg_of_isWF hwf, ?_⟩
        have hrDenR : (0 : ℝ) < (rDen : ℝ) := Nat.cast_pos.mpr hrDen_pos
        calc ((rNum : ℝ) / (rDen : ℝ)) * Real.exp ((eNum : ℝ) / (eDen : ℝ))
            ≤ ((rNum : ℝ) / (rDen : ℝ)) * ((mHi : ℝ) * (10 : ℝ) ^ eHi) :=
              mul_le_mul_of_nonneg_left hexp_ge (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
          _ = ((((rNum : ℤ) * mHi : ℤ) : ℝ) * (10 : ℝ) ^ eHi) / (rDen : ℝ) := by push_cast; ring
          _ ≤ ((((rDen : ℤ) * target.mant : ℤ) : ℝ) * (10 : ℝ) ^ target.exp10) / (rDen : ℝ) :=
              div_le_div_of_nonneg_right hcross hrDenR.le
          _ = target.val := by unfold SciHi.val; push_cast; field_simp [hrDenR.ne']

/-! ### Certified `atanh` & `log` Soundness (`atanh2Lo22`, `atanh2Hi22`, `LOG2`, `logPos`) -/

private theorem log_ratio_eq_integral_atanh {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) = ∫ t in (0 : ℝ)..x, 2 / (1 - t ^ 2) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have hd1 := ((hasDerivAt_id t).const_add (1 : ℝ)).log h1p
    have hd2 := ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1m
    have h1m2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [id_eq]; field_simp [h1p, h1m, h1m2]; ring
  have hcont : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (Set.uIcc 0 x) := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hne).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [hftc]
  simp only [add_zero, sub_zero, Real.log_one, sub_self, sub_zero]
  rw [Real.log_div (by linarith : (0 : ℝ) < 1 + x).ne' (by linarith : (0 : ℝ) < 1 - x).ne']

private theorem atanh_series_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 1 / 3) :
    (∑ j ∈ Finset.range 22, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) ≤
      Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      (∑ j ∈ Finset.range 22, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
        (2 * x ^ 45) / 40 := by
  have hx1 : x < 1 := by linarith
  rw [log_ratio_eq_integral_atanh hx0 hx1]
  have hint_poly : ∀ (n : ℕ), ∫ t in (0 : ℝ)..x, (2 : ℝ) * t ^ n = 2 * x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    push_cast; ring
  have hcont_sum : ∀ (m : ℕ), Continuous (fun t : ℝ => ∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) := by
    intro m; induction m with
    | zero => simpa using continuous_const
    | succ m ih =>
      have : (fun t : ℝ => ∑ j ∈ Finset.range (m + 1), (2 : ℝ) * t ^ (2 * j)) =
          fun t => (∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) + (2 : ℝ) * t ^ (2 * m) := by
        ext t; exact Finset.sum_range_succ _ m
      rw [this]; exact ih.add (continuous_const.mul (continuous_pow (2 * m)))
  have hsum_int : ∀ (m : ℕ), ∫ t in (0 : ℝ)..x, (∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) =
      ∑ j ∈ Finset.range m, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hfn : (fun t : ℝ => ∑ j ∈ Finset.range (m + 1), (2 : ℝ) * t ^ (2 * j)) =
          fun t => (∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) + (2 : ℝ) * t ^ (2 * m) := by
        ext t; exact Finset.sum_range_succ _ m
      have hi1 : IntervalIntegrable (fun t : ℝ => ∑ j ∈ Finset.range m, (2 : ℝ) * t ^ (2 * j)) MeasureTheory.volume 0 x :=
        (hcont_sum m).intervalIntegrable 0 x
      have hi2 : IntervalIntegrable (fun t : ℝ => (2 : ℝ) * t ^ (2 * m)) MeasureTheory.volume 0 x :=
        (continuous_const.mul (continuous_pow (2 * m))).intervalIntegrable 0 x
      rw [hfn, intervalIntegral.integral_add hi1 hi2, ih, hint_poly (2 * m), Finset.sum_range_succ]
  have hsum_int22 := hsum_int 22
  have hcont_rhs : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (Set.uIcc 0 x) := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2)) hne).continuousWithinAt
  have hgeom : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 →
      (∑ j ∈ Finset.range 22, (2 : ℝ) * t ^ (2 * j)) ≤ 2 / (1 - t ^ 2) ∧
      2 / (1 - t ^ 2) ≤ (∑ j ∈ Finset.range 22, (2 : ℝ) * t ^ (2 * j)) + (9 / 4 : ℝ) * t ^ 44 := by
    intro t ht0 ht3
    have h1mt : 0 < 1 - t ^ 2 := by nlinarith
    have h1mt_ge : (8 / 9 : ℝ) ≤ 1 - t ^ 2 := by nlinarith
    have hsum_id : (1 - t ^ 2) * ∑ j ∈ Finset.range 22, t ^ (2 * j) = 1 - t ^ 44 := by
      have hg := geom_sum_mul (t ^ 2) 22
      have hpow : ∀ j ∈ Finset.range 22, (t ^ 2) ^ j = t ^ (2 * j) := fun j _ => by rw [← pow_mul]
      have h1 : (∑ j ∈ Finset.range 22, (t ^ 2) ^ j) * (t ^ 2 - 1) = t ^ 44 - 1 := by
        simpa [← pow_mul] using hg
      rw [Finset.sum_congr rfl hpow] at h1
      linarith
    have h2sum : ∑ j ∈ Finset.range 22, (2 : ℝ) * t ^ (2 * j) = 2 * (1 - t ^ 44) / (1 - t ^ 2) := by
      rw [← Finset.mul_sum, eq_div_iff h1mt.ne']
      linarith [hsum_id]
    rw [h2sum]
    constructor
    · apply div_le_div_of_nonneg_right _ h1mt.le
      have : 0 ≤ t ^ 44 := pow_nonneg ht0 44
      linarith
    · have hrem : 2 / (1 - t ^ 2) - 2 * (1 - t ^ 44) / (1 - t ^ 2) = 2 * t ^ 44 / (1 - t ^ 2) := by
        field_simp [h1mt.ne']; ring
      have hbd : 2 * t ^ 44 / (1 - t ^ 2) ≤ (9 / 4 : ℝ) * t ^ 44 := by
        rw [div_le_iff₀ h1mt]
        have : 0 ≤ t ^ 44 := pow_nonneg ht0 44
        nlinarith
      linarith
  constructor
  · rw [← hsum_int22]
    refine intervalIntegral.integral_mono_on hx0 ((hcont_sum 22).intervalIntegrable 0 x)
      hcont_rhs.intervalIntegrable fun t ht => (hgeom t ht.1 (ht.2.trans hx3)).1
  · have hrem_int : ∫ t in (0 : ℝ)..x, (9 / 4 : ℝ) * t ^ 44 = (2 * x ^ 45) / 40 := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]; ring
    rw [← hsum_int22, ← hrem_int, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_mono_on hx0 hcont_rhs.intervalIntegrable
        (((hcont_sum 22).add (continuous_const.mul (continuous_pow 44))).intervalIntegrable 0 x)
        fun t ht => (hgeom t ht.1 (ht.2.trans hx3)).2
    · exact (hcont_sum 22).intervalIntegrable 0 x
    · exact (continuous_const.mul (continuous_pow 44)).intervalIntegrable 0 x

private theorem swAtanh2LoLoop_le : ∀ (f j u w pwr acc : ℕ),
    0 < w →
    (pwr : ℝ) ≤ 2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) →
    (acc : ℝ) ≤ (SW_PREC : ℝ) * ∑ i ∈ Finset.range j, 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) →
    (swAtanh2LoLoop f j u w pwr acc : ℝ) ≤
      (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)
  | 0, _, _, _, _, _, _, _, hacc => by simpa [swAtanh2LoLoop] using hacc
  | f + 1, j, u, w, pwr, acc, hw, hpwr, hacc => by
    unfold swAtanh2LoLoop
    have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
    have h2j1 : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
    have hterm : ((pwr / (2 * j + 1) : ℕ) : ℝ) ≤
        (SW_PREC : ℝ) * (2 * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
      have hdiv : ((pwr / (2 * j + 1) : ℕ) : ℝ) ≤ (pwr : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ h2j1]; exact_mod_cast Nat.div_mul_le_self pwr (2 * j + 1)
      refine hdiv.trans ?_
      rw [show (SW_PREC : ℝ) * (2 * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) =
          (2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ) by ring]
      exact div_le_div_of_nonneg_right hpwr h2j1.le
    have hnext_pwr : ((pwr * u * u / (w * w) : ℕ) : ℝ) ≤
        2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * (j + 1) + 1) := by
      have hdiv : ((pwr * u * u / (w * w) : ℕ) : ℝ) ≤ ((pwr * u * u : ℕ) : ℝ) / ((w * w : ℕ) : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (mul_pos hw hw))]
        exact_mod_cast Nat.div_mul_le_self (pwr * u * u) (w * w)
      refine hdiv.trans ?_
      push_cast
      have hpow : ((u : ℝ) / (w : ℝ)) ^ (2 * (j + 1) + 1) =
          ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by lia, pow_add, sq]; ring
      rw [hpow]
      calc (pwr : ℝ) * (u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))
          = (pwr : ℝ) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) := by ring
        _ ≤ (2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1)) *
              ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) :=
            mul_le_mul_of_nonneg_right hpwr (by positivity)
        _ = _ := by ring
    have hacc' : ((acc + pwr / (2 * j + 1) : ℕ) : ℝ) ≤
        (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add, Nat.cast_add]; exact add_le_add hacc hterm
    have ih := swAtanh2LoLoop_le f (j + 1) u w (pwr * u * u / (w * w)) (acc + pwr / (2 * j + 1)) hw hnext_pwr hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

private theorem swAtanh2HiLoop_ge : ∀ (f j u w pwr acc : ℕ),
    0 < w →
    2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) ≤ (pwr : ℝ) →
    (SW_PREC : ℝ) * ∑ i ∈ Finset.range j, 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤ (acc : ℝ) →
    let res := swAtanh2HiLoop f j u w pwr acc
    2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * (j + f) + 1) ≤ (res.1 : ℝ) ∧
    (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + f), 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤ (res.2 : ℝ)
  | 0, _, _, _, _, _, _, hpwr, hacc => by
    simp only [swAtanh2HiLoop, Nat.add_zero]; exact ⟨hpwr, hacc⟩
  | f + 1, j, u, w, pwr, acc, hw, hpwr, hacc => by
    unfold swAtanh2HiLoop
    have h2j1 : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
    have hterm : (SW_PREC : ℝ) * (2 * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) ≤
        (swCeilDivN pwr (2 * j + 1) : ℝ) := by
      have hcd := swCeilDivN_le (n := pwr) (d := 2 * j + 1) (by lia)
      refine le_trans ?_ hcd
      rw [show (SW_PREC : ℝ) * (2 * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) =
          (2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1)) / ((2 * j + 1 : ℕ) : ℝ) by ring]
      exact div_le_div_of_nonneg_right hpwr h2j1.le
    have hnext_pwr : 2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * (j + 1) + 1) ≤
        (swCeilDivN (pwr * u * u) (w * w) : ℝ) := by
      have hcd := swCeilDivN_le (n := pwr * u * u) (d := w * w) (mul_pos hw hw)
      refine le_trans ?_ hcd
      push_cast
      have hpow : ((u : ℝ) / (w : ℝ)) ^ (2 * (j + 1) + 1) =
          ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by lia, pow_add, sq]; ring
      rw [hpow]
      calc 2 * (SW_PREC : ℝ) * (((u : ℝ) / (w : ℝ)) ^ (2 * j + 1) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))))
          = (2 * (SW_PREC : ℝ) * ((u : ℝ) / (w : ℝ)) ^ (2 * j + 1)) *
              ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) := by ring
        _ ≤ (pwr : ℝ) * ((u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ))) :=
            mul_le_mul_of_nonneg_right hpwr (by positivity)
        _ = (pwr : ℝ) * (u : ℝ) * (u : ℝ) / ((w : ℝ) * (w : ℝ)) := by ring
    have hacc' : (SW_PREC : ℝ) * ∑ i ∈ Finset.range (j + 1), 2 * ((u : ℝ) / (w : ℝ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤
        ((acc + swCeilDivN pwr (2 * j + 1) : ℕ) : ℝ) := by
      have hcast : ((acc + swCeilDivN pwr (2 * j + 1) : ℕ) : ℝ) = (acc : ℝ) + (swCeilDivN pwr (2 * j + 1) : ℝ) :=
        Nat.cast_add _ _
      rw [Finset.sum_range_succ, mul_add, hcast]
      exact add_le_add hacc hterm
    have ih := swAtanh2HiLoop_ge f (j + 1) u w (swCeilDivN (pwr * u * u) (w * w))
      (acc + swCeilDivN pwr (2 * j + 1)) hw hnext_pwr hacc'
    have hidx : j + 1 + f = j + (f + 1) := by lia
    rwa [hidx] at ih

theorem atanh2Lo22_sound {u w : ℕ} (hw : 0 < w) (h3 : 3 * u ≤ w) :
    (atanh2Lo22 u w : ℝ) / (SW_PREC : ℝ) ≤ Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) := by
  unfold atanh2Lo22
  by_cases hu : u = 0
  · subst hu; simp [hw.ne']
  · simp only [beq_false_of_ne hw.ne', beq_false_of_ne hu, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
    set x : ℝ := (u : ℝ) / (w : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx3 : x ≤ 1 / 3 := by
      dsimp [x]; rw [div_le_div_iff₀ hwR (by norm_num)]; exact_mod_cast (show u * 3 ≤ 1 * w by lia)
    have hrat : ((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ)) = (1 + x) / (1 - x) := by
      dsimp [x]; field_simp [hwR.ne']
    rw [hrat, div_le_iff₀ (Nat.cast_pos.mpr SW_PREC_pos)]
    have hp0 : ((2 * SW_PREC * u / w : ℕ) : ℝ) ≤ 2 * (SW_PREC : ℝ) * x ^ 1 := by
      rw [pow_one]
      have hdiv : ((2 * SW_PREC * u / w : ℕ) : ℝ) ≤ ((2 * SW_PREC * u : ℕ) : ℝ) / (w : ℝ) := by
        rw [le_div_iff₀ hwR]; exact_mod_cast Nat.div_mul_le_self (2 * SW_PREC * u) w
      refine hdiv.trans (le_of_eq ?_)
      dsimp [x]; push_cast; ring
    have hloop := swAtanh2LoLoop_le 22 0 u w (2 * SW_PREC * u / w) 0 hw hp0 (by simp)
    have hser := (atanh_series_bounds hx0 hx3).1
    have hle := hloop.trans (mul_le_mul_of_nonneg_left hser (Nat.cast_nonneg _))
    simpa [mul_comm] using hle

theorem atanh2Hi22_sound {u w : ℕ} (hw : 0 < w) (h3 : 3 * u ≤ w) :
    Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) ≤ (atanh2Hi22 u w : ℝ) / (SW_PREC : ℝ) := by
  unfold atanh2Hi22
  by_cases hu : u = 0
  · subst hu; simp [hw.ne']
  · simp only [beq_false_of_ne hw.ne', beq_false_of_ne hu, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
    set x : ℝ := (u : ℝ) / (w : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx3 : x ≤ 1 / 3 := by
      dsimp [x]; rw [div_le_div_iff₀ hwR (by norm_num)]; exact_mod_cast (show u * 3 ≤ 1 * w by lia)
    have hrat : ((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ)) = (1 + x) / (1 - x) := by
      dsimp [x]; field_simp [hwR.ne']
    rw [hrat, le_div_iff₀ (Nat.cast_pos.mpr SW_PREC_pos)]
    have hp0 : 2 * (SW_PREC : ℝ) * x ^ 1 ≤ (swCeilDivN (2 * SW_PREC * u) w : ℝ) := by
      rw [pow_one]
      have hcd := swCeilDivN_le (n := 2 * SW_PREC * u) hw
      refine le_trans (le_of_eq ?_) hcd
      dsimp [x]; push_cast; ring
    have hloop := swAtanh2HiLoop_ge 22 0 u w (swCeilDivN (2 * SW_PREC * u) w) 0 hw hp0 (by simp)
    generalize swAtanh2HiLoop 22 0 u w (swCeilDivN (2 * SW_PREC * u) w) 0 = pair at hloop ⊢
    rcases pair with ⟨pEnd, sumTerms⟩
    rcases hloop with ⟨hpEnd, hsum⟩
    have htail : (SW_PREC : ℝ) * ((2 * x ^ 45) / 40) ≤ (swCeilDivN pEnd 40 : ℝ) := by
      have hcd := swCeilDivN_le (n := pEnd) (d := 40) (by norm_num)
      refine le_trans ?_ hcd
      rw [show (SW_PREC : ℝ) * ((2 * x ^ 45) / 40) = (2 * (SW_PREC : ℝ) * x ^ 45) / 40 by ring]
      exact div_le_div_of_nonneg_right (by simpa [x] using hpEnd) (by norm_num)
    have hser := (atanh_series_bounds hx0 hx3).2
    have hmul := mul_le_mul_of_nonneg_left hser (Nat.cast_nonneg SW_PREC)
    rw [mul_add] at hmul
    push_cast
    have hsum' : (SW_PREC : ℝ) * ∑ j ∈ Finset.range 22, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) ≤ (sumTerms : ℝ) := by
      simpa [x] using hsum
    linarith

theorem LOG2_LO22_sound : (LOG2_LO22 : ℝ) / (SW_PREC : ℝ) ≤ Real.log 2 := by
  have h := atanh2Lo22_sound (u := 1) (w := 3) (by norm_num) (by norm_num)
  norm_num at h; exact h

theorem LOG2_HI22_sound : Real.log 2 ≤ (LOG2_HI22 : ℝ) / (SW_PREC : ℝ) := by
  have h := atanh2Hi22_sound (u := 1) (w := 3) (by norm_num) (by norm_num)
  norm_num at h; exact h

private theorem swLog2Floor_spec : ∀ (f num d2k k : ℕ),
    0 < d2k → d2k ≤ num → num < d2k * 2 ^ (f + 1) →
    let res := swLog2Floor f num d2k k
    res.1 = d2k * 2 ^ (res.2 - k) ∧ k ≤ res.2 ∧ res.1 ≤ num ∧ num < 2 * res.1
  | 0, num, d2k, k, _, hle, hlt => by
    dsimp only [swLog2Floor]
    simp only [Nat.sub_self, pow_zero, mul_one, le_refl, true_and]
    exact ⟨hle, by simpa [pow_one, mul_comm] using hlt⟩
  | f + 1, num, d2k, k, hd, hle, hlt => by
    dsimp only [swLog2Floor]
    split_ifs with h2
    · have h2' : 2 * d2k ≤ num := Nat.ble_eq.mp h2
      have hlt' : num < (2 * d2k) * 2 ^ (f + 1) := by
        have hp : 2 ^ (f + 1 + 1) = 2 * 2 ^ (f + 1) := by ring
        rw [hp] at hlt; linarith
      obtain ⟨heq, hk1, h1, h2''⟩ := swLog2Floor_spec f num (2 * d2k) (k + 1) (by lia) h2' hlt'
      refine ⟨?_, by lia, h1, h2''⟩
      rw [heq]
      have hpow : 2 ^ ((swLog2Floor f num (2 * d2k) (k + 1)).2 - k) =
          2 * 2 ^ ((swLog2Floor f num (2 * d2k) (k + 1)).2 - (k + 1)) := by
        have hsub : (swLog2Floor f num (2 * d2k) (k + 1)).2 - k =
            ((swLog2Floor f num (2 * d2k) (k + 1)).2 - (k + 1)) + 1 := by lia
        rw [hsub, pow_succ]; ring
      rw [hpow]; ring
    · dsimp only
      simp only [Nat.sub_self, pow_zero, mul_one, le_refl, true_and]
      have h2' : num < 2 * d2k := by simp only [Nat.ble_eq] at h2; lia
      exact ⟨hle, h2'⟩

private theorem lt_mul_two_pow_200 {n d : ℕ} (hd : 0 < d) (hn : n < 2 ^ 20) :
    n < d * 2 ^ 200 :=
  lt_of_lt_of_le hn (le_trans (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 20 ≤ 200))
    (Nat.le_mul_of_pos_left _ hd))

theorem logPosHi22_sound {num den : ℕ} (hden : 0 < den) (hge : den ≤ num) (hlt : num < den * 2 ^ 200) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (logPosHi22 num den : ℝ) / (SW22 : ℝ) := by
  unfold logPosHi22
  by_cases heq : num = den
  · subst heq
    have hc : (num == 0 || decide (num ≤ num)) = true := by simp
    simp only [hc, ↓reduceIte, Int.cast_zero, zero_div]
    rw [div_self (Nat.cast_ne_zero.mpr hden.ne'), Real.log_one]
  · have hlt_dn : ¬ num ≤ den := Nat.not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
    have hc : (den == 0 || decide (num ≤ den)) = false := by
      simp [beq_false_of_ne hden.ne', decide_eq_false hlt_dn]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hfuel : ∀ f : ℕ, 200 ≤ f + 1 → num < den * 2 ^ (f + 1) := fun f hf =>
      lt_of_lt_of_le hlt (Nat.mul_le_mul_left den (Nat.pow_le_pow_right (Nat.succ_pos 1) hf))
    have hsp := swLog2Floor_spec 1024 num den 0 hden hge (hfuel 1024 (by decide))
    clear hlt hfuel
    generalize swLog2Floor 1024 num den 0 = pair at hsp ⊢
    rcases pair with ⟨d2k, k⟩
    rcases hsp with ⟨hd2k_eq, _, hle_num, hlt_2d⟩
    simp only [Nat.sub_zero] at hd2k_eq
    have hd2k_pos : 0 < d2k := by rw [hd2k_eq]; exact mul_pos hden (pow_pos two_pos k)
    set u := num - d2k
    set w := num + d2k
    have hw_pos : 0 < w := by lia
    have h3u : 3 * u ≤ w := by lia
    have hat := atanh2Hi22_sound hw_pos h3u
    have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
        (k : ℝ) * Real.log 2 + Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) := by
      have hwu : ((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ)) = (num : ℝ) / (d2k : ℝ) := by
        have hwR : (w : ℝ) = (num : ℝ) + (d2k : ℝ) := by dsimp [w]; push_cast; rfl
        have huR : (u : ℝ) = (num : ℝ) - (d2k : ℝ) := by dsimp [u]; exact Nat.cast_sub hle_num
        rw [hwR, huR]
        have hd2kR : (d2k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd2k_pos.ne'
        field_simp [hd2kR]; ring
      rw [hwu, hd2k_eq]
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      have hnumR : (num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by intro h; subst h; lia)).ne'
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiv_eq : (num : ℝ) / ((den * 2 ^ k : ℕ) : ℝ) = ((num : ℝ) / (den : ℝ)) / (2 : ℝ) ^ k := by
        push_cast; rw [div_div]
      rw [hdiv_eq, Real.log_div (div_ne_zero hnumR hdenR) h2k_pos.ne', Real.log_pow]
      ring
    rw [hlog_eq, ← show ((SW_PREC : ℤ) : ℝ) = (SW22 : ℝ) by exact_mod_cast SW_PREC_eq_SW22]
    push_cast
    conv_rhs => rw [add_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left LOG2_HI22_sound (Nat.cast_nonneg k)) hat

theorem logPosHi18_sound {num den : ℕ} (hden : 0 < den) (hge : den ≤ num) (hlt : num < den * 2 ^ 200) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (logPosHi18 num den : ℝ) / (SW18 : ℝ) := by
  have h22 := logPosHi22_sound hden hge hlt
  clear hlt
  unfold logPosHi18
  unfold logPosHi22 at h22
  by_cases heq : num = den
  · subst heq
    have hc : (num == 0 || decide (num ≤ num)) = true := by simp
    simp only [hc, ↓reduceIte, Int.cast_zero, zero_div]
    rw [div_self (Nat.cast_ne_zero.mpr hden.ne'), Real.log_one]
  · have hlt_dn : ¬ num ≤ den := Nat.not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
    have hc : (den == 0 || decide (num ≤ den)) = false := by
      simp [beq_false_of_ne hden.ne', decide_eq_false hlt_dn]
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h22 ⊢
    generalize swLog2Floor 1024 num den 0 = pair at h22 ⊢
    rcases pair with ⟨d2k, k⟩
    set v22 := k * LOG2_HI22 + atanh2Hi22 (num - d2k) (num + d2k)
    have hcd := swCeilDivN_le (n := v22) (d := 10000) (by norm_num)
    simp only [Nat.cast_ofNat] at hcd
    have hS : (SW22 : ℝ) = 10000 * (SW18 : ℝ) := by unfold SW22 SW18; norm_num
    refine h22.trans ?_
    rw [hS, ← div_div, Int.cast_natCast, Int.cast_natCast]
    exact div_le_div_of_nonneg_right hcd SW18_real_pos.le

theorem logPosLo18_sound {num den : ℕ} (hden : 0 < den) (hge : den ≤ num) (hlt : num < den * 2 ^ 200) :
    (logPosLo18 num den : ℝ) / (SW18 : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  unfold logPosLo18
  by_cases heq : num = den
  · subst heq
    have hc : (num == 0 || decide (num ≤ num)) = true := by simp
    simp only [hc, ↓reduceIte, Int.cast_zero, zero_div]
    rw [div_self (Nat.cast_ne_zero.mpr hden.ne'), Real.log_one]
  · have hlt_dn : ¬ num ≤ den := Nat.not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
    have hc : (den == 0 || decide (num ≤ den)) = false := by
      simp [beq_false_of_ne hden.ne', decide_eq_false hlt_dn]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hfuel : ∀ f : ℕ, 200 ≤ f + 1 → num < den * 2 ^ (f + 1) := fun f hf =>
      lt_of_lt_of_le hlt (Nat.mul_le_mul_left den (Nat.pow_le_pow_right (Nat.succ_pos 1) hf))
    have hsp := swLog2Floor_spec 1024 num den 0 hden hge (hfuel 1024 (by decide))
    clear hlt hfuel
    generalize swLog2Floor 1024 num den 0 = pair at hsp ⊢
    rcases pair with ⟨d2k, k⟩
    rcases hsp with ⟨hd2k_eq, _, hle_num, hlt_2d⟩
    simp only [Nat.sub_zero] at hd2k_eq
    have hd2k_pos : 0 < d2k := by rw [hd2k_eq]; exact mul_pos hden (pow_pos two_pos k)
    set u := num - d2k
    set w := num + d2k
    have hat := atanh2Lo22_sound (by lia : 0 < w) (by lia : 3 * u ≤ w)
    have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
        (k : ℝ) * Real.log 2 + Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) := by
      have hwu : ((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ)) = (num : ℝ) / (d2k : ℝ) := by
        have hwR : (w : ℝ) = (num : ℝ) + (d2k : ℝ) := by dsimp [w]; push_cast; rfl
        have huR : (u : ℝ) = (num : ℝ) - (d2k : ℝ) := by dsimp [u]; exact Nat.cast_sub hle_num
        rw [hwR, huR]
        have hd2kR : (d2k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd2k_pos.ne'
        field_simp [hd2kR]; ring
      rw [hwu, hd2k_eq]
      have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
      have hnumR : (num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiv_eq : (num : ℝ) / ((den * 2 ^ k : ℕ) : ℝ) = ((num : ℝ) / (den : ℝ)) / (2 : ℝ) ^ k := by
        push_cast; rw [div_div]
      rw [hdiv_eq, Real.log_div (div_ne_zero hnumR hdenR) h2k_pos.ne', Real.log_pow]
      ring
    set v22 := k * LOG2_LO22 + atanh2Lo22 u w
    have hdiv : ((v22 / 10000 : ℕ) : ℝ) ≤ (v22 : ℝ) / 10000 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self v22 10000
    have hS : (SW_PREC : ℝ) = (SW18 : ℝ) * 10000 := by unfold SW_PREC SW18; norm_num
    rw [hlog_eq, Int.cast_natCast]
    calc ((v22 / 10000 : ℕ) : ℝ) / (SW18 : ℝ)
        ≤ ((v22 : ℝ) / 10000) / (SW18 : ℝ) := div_le_div_of_nonneg_right hdiv SW18_real_pos.le
      _ = (v22 : ℝ) / (SW_PREC : ℝ) := by rw [div_div, mul_comm, ← hS]
      _ = (k : ℝ) * ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ)) + (atanh2Lo22 u w : ℝ) / (SW_PREC : ℝ) := by
          dsimp [v22]; push_cast; rw [add_div, mul_div_assoc]
      _ ≤ (k : ℝ) * Real.log 2 + Real.log (((w : ℝ) + (u : ℝ)) / ((w : ℝ) - (u : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left LOG2_LO22_sound (Nat.cast_nonneg k)) hat

/-! ## Section 2: Soundness of Kernel Moments, Normalizer, Endpoint Fee, `SwBin18` & Envelope Checkers -/

/-- Soundness of `checkKernelMomentsCert`: certifies `grids.expThreeHalfDelta`,
    `grids.linearMomentsSci` (normalized by `exp(3/2000)`), and `grids.betaMomentsSci`
    directly against `MellinSpectral.linearKernelMoment_bounds` and `betaKernelMoment_riemann_plus_tail`! -/
theorem checkKernelMomentsCert_sound {grids : SharedPrimeGrids}
    (h : checkKernelMomentsCert grids = true) :
    SciHi.MemUpper (Real.exp (3 / 2000 : ℝ)) grids.expThreeHalfDelta ∧
    (let s := Real.exp (3 / 2000 : ℝ)
     SciHi.MemUpper ((∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / s)
       grids.linearMomentsSci.1 ∧
     SciHi.MemUpper ((∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / s)
       grids.linearMomentsSci.2.1 ∧
     SciHi.MemUpper ((∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / s)
       grids.linearMomentsSci.2.2) ∧
    (SciHi.MemUpper (∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
       grids.betaMomentsSci.1 ∧
     SciHi.MemUpper (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
       grids.betaMomentsSci.2.1 ∧
     SciHi.MemUpper (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
       grids.betaMomentsSci.2.2) := by
  unfold checkKernelMomentsCert at h
  rcases hbr : swBetaLoop 2048 0 0 0 0 with ⟨r0, r1, r2⟩
  rw [hbr] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hokExp, ⟨⟨hokL0, hokL1⟩, hokL2⟩⟩, ⟨⟨hokB0, hokB1⟩, hokB2⟩⟩
  -- 1. `exp(3/2000)`
  have hexp32 : SciHi.MemUpper (Real.exp (3 / 2000 : ℝ)) grids.expThreeHalfDelta := by
    have h1 := checkSwRatExpPosLeSci_sound (rNum := 1) (rDen := 1) (eNum := 3) (eDen := 2000)
      (by norm_num) hokExp
    simpa using h1
  -- 2. Linear moments at `Δ = 1 / 1000`, `far = 2000`
  have hlin := linearKernelMoment_bounds (Δ := 1 / 1000) (by norm_num) (by norm_num)
  have hlf : Real.log 2000 ≤ (logPosHi18 2000 1 : ℝ) / (SW18 : ℝ) := by
    simpa using logPosHi18_sound (num := 2000) (den := 1) one_pos (by norm_num)
      (lt_mul_two_pow_200 one_pos (by norm_num))
  have hl5 : Real.log 5 ≤ (logPosHi18 5 1 : ℝ) / (SW18 : ℝ) := by
    simpa using logPosHi18_sound (num := 5) (den := 1) one_pos (by norm_num)
      (lt_mul_two_pow_200 one_pos (by norm_num))
  have hlf_nn : 0 ≤ Real.log 2000 := Real.log_nonneg (by norm_num)
  have hl5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlf2 : Real.log 2000 ^ 2 ≤ (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1) : ℝ) / (SW18 : ℝ) := by
    rw [sq]; exact mulHi18_sound hlf_nn hlf_nn hlf hlf
  have hlf3 : Real.log 2000 ^ 3 ≤
      (mulHi18 (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (logPosHi18 2000 1) : ℝ) / (SW18 : ℝ) := by
    rw [show Real.log 2000 ^ 3 = Real.log 2000 ^ 2 * Real.log 2000 by ring]
    exact mulHi18_sound (sq_nonneg _) hlf_nn hlf2 hlf
  have hl52 : Real.log 5 ^ 2 ≤ (mulHi18 (logPosHi18 5 1) (logPosHi18 5 1) : ℝ) / (SW18 : ℝ) := by
    rw [sq]; exact mulHi18_sound hl5_nn hl5_nn hl5 hl5
  have hs_pos : 0 < Real.exp (3 / 2000 : ℝ) := Real.exp_pos _
  have hL0_le : (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
      Real.exp (3 / 2000 : ℝ) ≤ ((ceilDiv (5 * SW18) 3 + logPosHi18 2000 1 : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hdiv : (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
        Real.exp (3 / 2000 : ℝ) ≤ 5 / 3 + Real.log 2000 := by
      rw [div_le_iff₀ hs_pos]; linarith [show 3 * (1 / 1000 : ℝ) / 2 = 3 / 2000 by norm_num,
        show (2 : ℝ) / (1 / 1000 : ℝ) = 2000 by norm_num, hlin.1]
    have hc53 : (5 / 3 : ℝ) ≤ (ceilDiv (5 * SW18) 3 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (5 * SW18) (by norm_num : (0 : ℤ) < 3)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]; linarith
    push_cast; rw [add_div]; linarith
  have hL1_le : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
      Real.exp (3 / 2000 : ℝ) ≤
      ((ceilDiv (2 * logPosHi18 5 1) 3 +
        (ceilDiv (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) 2 + ceilDiv (4 * 1999 * SW18) 2000) +
        logPosHi18 2000 1 + SW18 + ceilDiv (2 * SW18) 2000 : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hdiv : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
        Real.exp (3 / 2000 : ℝ) ≤
        (2 / 3) * Real.log 5 + (Real.log 2000 ^ 2 / 2 + 4 * (1 - 1 / 2000)) + Real.log 2000 + 1 + 2 / 2000 := by
      rw [div_le_iff₀ hs_pos]; linarith [show 3 * (1 / 1000 : ℝ) / 2 = 3 / 2000 by norm_num,
        show (2 : ℝ) / (1 / 1000 : ℝ) = 2000 by norm_num, hlin.2.1]
    have hc1 : (2 / 3 : ℝ) * Real.log 5 ≤ (ceilDiv (2 * logPosHi18 5 1) 3 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (2 * logPosHi18 5 1) (by norm_num : (0 : ℤ) < 3)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have hl5' : Real.log 5 * (SW18 : ℝ) ≤ (logPosHi18 5 1 : ℝ) := (le_div_iff₀ SW18_real_pos).mp hl5
      linarith
    have hc2 : Real.log 2000 ^ 2 / 2 ≤ (ceilDiv (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) 2 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (by norm_num : (0 : ℤ) < 2)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have hlf2' : Real.log 2000 ^ 2 * (SW18 : ℝ) ≤ (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1) : ℝ) :=
        (le_div_iff₀ SW18_real_pos).mp hlf2
      linarith
    have hc3 : (4 : ℝ) * (1 - 1 / 2000) ≤ (ceilDiv (4 * 1999 * SW18) 2000 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (4 * 1999 * SW18) (by norm_num : (0 : ℤ) < 2000)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]; linarith
    have hc4 : (2 / 2000 : ℝ) ≤ (ceilDiv (2 * SW18) 2000 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (2 * SW18) (by norm_num : (0 : ℤ) < 2000)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]; linarith
    have hsw1 : (SW18 : ℝ) / (SW18 : ℝ) = 1 := div_self SW18_real_pos.ne'
    push_cast; simp only [add_div, hsw1]; linarith
  have hL2_le : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
      Real.exp (3 / 2000 : ℝ) ≤
      ((ceilDiv (2 * mulHi18 (logPosHi18 5 1) (logPosHi18 5 1)) 3 +
        (ceilDiv (mulHi18 (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (logPosHi18 2000 1)) 3 + 16 * SW18) +
        (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1) + 2 * logPosHi18 2000 1 + 2 * SW18 +
          ceilDiv (4 * logPosHi18 2000 1 + 2 * SW18) 2000 + ceilDiv (16 * SW18) (3 * 2000 * 2000)) : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hdiv : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) /
        Real.exp (3 / 2000 : ℝ) ≤
        (2 / 3) * Real.log 5 ^ 2 + (Real.log 2000 ^ 3 / 3 + 16) +
          (Real.log 2000 ^ 2 + 2 * Real.log 2000 + 2 + (4 * Real.log 2000 + 2) / 2000 + (16 / 3) / 2000 ^ 2) := by
      rw [div_le_iff₀ hs_pos]; linarith [show 3 * (1 / 1000 : ℝ) / 2 = 3 / 2000 by norm_num,
        show (2 : ℝ) / (1 / 1000 : ℝ) = 2000 by norm_num, hlin.2.2]
    have hc1 : (2 / 3 : ℝ) * Real.log 5 ^ 2 ≤ (ceilDiv (2 * mulHi18 (logPosHi18 5 1) (logPosHi18 5 1)) 3 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (2 * mulHi18 (logPosHi18 5 1) (logPosHi18 5 1)) (by norm_num : (0 : ℤ) < 3)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have h' := (le_div_iff₀ SW18_real_pos).mp hl52; linarith
    have hc2 : Real.log 2000 ^ 3 / 3 ≤
        (ceilDiv (mulHi18 (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (logPosHi18 2000 1)) 3 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (mulHi18 (mulHi18 (logPosHi18 2000 1) (logPosHi18 2000 1)) (logPosHi18 2000 1)) (by norm_num : (0 : ℤ) < 3)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have h' := (le_div_iff₀ SW18_real_pos).mp hlf3; linarith
    have hc3 : (4 * Real.log 2000 + 2) / 2000 ≤ (ceilDiv (4 * logPosHi18 2000 1 + 2 * SW18) 2000 : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (4 * logPosHi18 2000 1 + 2 * SW18) (by norm_num : (0 : ℤ) < 2000)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]
      have h' := (le_div_iff₀ SW18_real_pos).mp hlf; linarith
    have hc4 : (16 / 3 : ℝ) / 2000 ^ 2 ≤ (ceilDiv (16 * SW18) (3 * 2000 * 2000) : ℝ) / (SW18 : ℝ) := by
      have hc := le_ceilDiv_real (16 * SW18) (by norm_num : (0 : ℤ) < 3 * 2000 * 2000)
      push_cast at hc; rw [le_div_iff₀ SW18_real_pos]; linarith
    have hsw16 : (16 * (SW18 : ℝ)) / (SW18 : ℝ) = 16 := by field_simp [SW18_real_pos.ne']
    have hsw2 : (2 * (SW18 : ℝ)) / (SW18 : ℝ) = 2 := by field_simp [SW18_real_pos.ne']
    push_cast; simp only [add_div, hsw16, hsw2, mul_div_assoc]; linarith
  -- 3. Quadratic Beta moments via `betaKernelMoment_riemann_plus_tail` at `step = 1/64, n = 2048, E = 32`
  have hbeta := betaKernelMoment_riemann_plus_tail (step := 1 / 64) (by norm_num) (n := 2048) (by norm_num)
  have hbetaLoop_ge : ∀ (f j : ℕ) (m0 m1 m2 : ℤ) (s0 s1 s2 : ℝ),
      j + f ≤ 2048 →
      s0 ≤ (m0 : ℝ) / (SW18 : ℝ) → s1 ≤ (m1 : ℝ) / (SW18 : ℝ) → s2 ≤ (m2 : ℝ) / (SW18 : ℝ) →
      let res := swBetaLoop f j m0 m1 m2
      s0 + (∑ i ∈ Finset.Ico j (j + f),
        (1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) ≤
        (res.1 : ℝ) / (SW18 : ℝ) ∧
      s1 + (∑ i ∈ Finset.Ico j (j + f),
        ((1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
          Real.log (4 + ((i : ℝ) + 1) * (1 / 64))) ≤
        (res.2.1 : ℝ) / (SW18 : ℝ) ∧
      s2 + (∑ i ∈ Finset.Ico j (j + f),
        ((1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
          Real.log (4 + ((i : ℝ) + 1) * (1 / 64)) ^ 2) ≤
        (res.2.2 : ℝ) / (SW18 : ℝ) := by
    intro f
    induction f with
    | zero =>
      intro j m0 m1 m2 s0 s1 s2 _ h0 h1 h2
      simpa [swBetaLoop] using ⟨h0, h1, h2⟩
    | succ f ih =>
      intro j m0 m1 m2 s0 s1 s2 hle h0 h1 h2
      unfold swBetaLoop
      set j2 := j * j
      set pInt := (j2 + 9216) * (j2 + 25600)
      set rLo := Nat.sqrt (pInt * 1000000000000000000000000)
      have hpInt_pos : 0 < pInt := by dsimp [pInt]; positivity
      have hrLo_pos : 0 < rLo := by
        dsimp [rLo]; exact Nat.sqrt_pos.mpr (by positivity)
      have hrLo_le : (rLo : ℝ) ≤ Real.sqrt (pInt : ℝ) * (1000000000000 : ℝ) := by
        have hsq : rLo * rLo ≤ pInt * 1000000000000000000000000 := Nat.sqrt_le _
        have hsqR : (rLo : ℝ) ^ 2 ≤ (Real.sqrt (pInt : ℝ) * 1000000000000) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg pInt)]
          have : ((rLo * rLo : ℕ) : ℝ) ≤ ((pInt * 1000000000000000000000000 : ℕ) : ℝ) := by exact_mod_cast hsq
          push_cast at this; linarith
        exact le_of_sq_le_sq hsqR (by positivity)
      have hterm_eq :
          (1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4)) =
          64 / Real.sqrt (pInt : ℝ) := by
        have hp_eq : (((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4) =
            (pInt : ℝ) / (64 : ℝ) ^ 4 := by
          dsimp [pInt, j2]; push_cast; ring
        rw [hp_eq, Real.sqrt_div (Nat.cast_nonneg pInt),
          show Real.sqrt ((64 : ℝ) ^ 4) = 64 ^ 2 by
            rw [show (64 : ℝ) ^ 4 = ((64 : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]]
        have hsq_ne : Real.sqrt (pInt : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpInt_pos)).ne'
        field_simp [hsq_ne]
      set mass := ceilDiv ((64 * 1000000000000 : ℤ) * SW18) (rLo : ℤ)
      have hmass_ge :
          (1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4)) ≤
          (mass : ℝ) / (SW18 : ℝ) := by
        rw [hterm_eq]
        have hcd := le_ceilDiv_real ((64 * 1000000000000 : ℤ) * SW18) (Int.natCast_pos.mpr hrLo_pos)
        push_cast at hcd
        calc (64 : ℝ) / Real.sqrt (pInt : ℝ)
            = 64 * 1000000000000 / (Real.sqrt (pInt : ℝ) * 1000000000000) := by
              have hsq_ne : Real.sqrt (pInt : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpInt_pos)).ne'
              field_simp [hsq_ne]
          _ ≤ 64 * 1000000000000 / (rLo : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hrLo_pos) hrLo_le
          _ = (64 * 1000000000000 * (SW18 : ℝ) / (rLo : ℝ)) / (SW18 : ℝ) := by
              field_simp [SW18_real_pos.ne']
          _ ≤ (mass : ℝ) / (SW18 : ℝ) := div_le_div_of_nonneg_right
              (by dsimp only [mass]; rw [show (64 : ℝ) * 1000000000000 = 64000000000000 by norm_num]; exact hcd)
              SW18_real_pos.le
      set freq := logPosHi18 (256 + j + 1) 64
      have hfreq_ge : Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ≤ (freq : ℝ) / (SW18 : ℝ) := by
        have harg : (4 + ((j : ℝ) + 1) * (1 / 64)) = ((256 + j + 1 : ℕ) : ℝ) / (64 : ℝ) := by
          push_cast; ring
        rw [harg]
        exact logPosHi18_sound (by norm_num) (by lia) (lt_mul_two_pow_200 (by norm_num) (by lia))
      have hterm0_nn : 0 ≤ (1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4)) := by
        positivity
      have hlog_nn : 0 ≤ Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ ((j : ℝ) + 1) * (1 / 64) by positivity])
      set mf := mulHi18 mass freq
      set mf2 := mulHi18 mf freq
      have hmf_ge :
          ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ≤ (mf : ℝ) / (SW18 : ℝ) :=
        mulHi18_sound hterm0_nn hlog_nn hmass_ge hfreq_ge
      have hmf_nn :
          0 ≤ ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) := mul_nonneg hterm0_nn hlog_nn
      have hmf2_ge :
          ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ^ 2 ≤ (mf2 : ℝ) / (SW18 : ℝ) := by
        rw [show ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ^ 2 =
          (((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
            Real.log (4 + ((j : ℝ) + 1) * (1 / 64))) * Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) by ring]
        exact mulHi18_sound hmf_nn hlog_nn hmf_ge hfreq_ge
      have hstep := ih (j + 1) (m0 + mass) (m1 + mf) (m2 + mf2)
        (s0 + (1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4)))
        (s1 + ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * (1 / 64)))
        (s2 + ((1 / 64 : ℝ) / Real.sqrt ((((j : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((j : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) *
          Real.log (4 + ((j : ℝ) + 1) * (1 / 64)) ^ 2)
        (by lia)
        (by push_cast; rw [add_div]; linarith)
        (by push_cast; rw [add_div]; linarith)
        (by push_cast; rw [add_div]; linarith)
      have hIco : ∀ (g : ℕ → ℝ),
          g j + ∑ i ∈ Finset.Ico (j + 1) (j + 1 + f), g i = ∑ i ∈ Finset.Ico j (j + (f + 1)), g i := fun g => by
        rw [show j + 1 + f = j + (f + 1) by lia]
        exact (Finset.sum_eq_sum_Ico_succ_bot (by lia : j < j + (f + 1)) g).symm
      refine ⟨?_, ?_, ?_⟩
      · have h0' := hstep.1
        rw [add_assoc, hIco (fun i => (1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4)))] at h0'
        exact h0'
      · have h1' := hstep.2.1
        rw [add_assoc, hIco (fun i => ((1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) * Real.log (4 + ((i : ℝ) + 1) * (1 / 64)))] at h1'
        exact h1'
      · have h2' := hstep.2.2
        rw [add_assoc, hIco (fun i => ((1 / 64 : ℝ) / Real.sqrt ((((i : ℝ) * (1 / 64)) ^ 2 + 9 / 4) * (((i : ℝ) * (1 / 64)) ^ 2 + 25 / 4))) * Real.log (4 + ((i : ℝ) + 1) * (1 / 64)) ^ 2)] at h2'
        exact h2'
  have hbl := hbetaLoop_ge 2048 0 0 0 0 0 0 0 (by norm_num) (by simp) (by simp) (by simp)
  simp only [zero_add, Nat.Ico_zero_eq_range] at hbl
  rw [hbr] at hbl
  have hl32 : Real.log 32 ≤ (logPosHi18 32 1 : ℝ) / (SW18 : ℝ) := by
    simpa using logPosHi18_sound (num := 32) (den := 1) one_pos (by norm_num)
      (lt_mul_two_pow_200 one_pos (by norm_num))
  have hl32_nn : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hl32_2 : Real.log 32 ^ 2 ≤ (mulHi18 (logPosHi18 32 1) (logPosHi18 32 1) : ℝ) / (SW18 : ℝ) := by
    rw [sq]; exact mulHi18_sound hl32_nn hl32_nn hl32 hl32
  have hB0_le : (∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      ((r0 + ceilDiv SW18 32 : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hE : ((2048 : ℕ) : ℝ) * (1 / 64 : ℝ) = 32 := by norm_num
    have hc := le_ceilDiv_real SW18 (by norm_num : (0 : ℤ) < 32)
    push_cast at hc
    have ht : (1 / 32 : ℝ) ≤ (ceilDiv SW18 32 : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]; linarith
    push_cast; rw [add_div]; linarith [hbeta.1, hbl.1, hE]
  have hB1_le : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      ((r1 + ceilDiv (logPosHi18 32 1 + SW18) 32 + ceilDiv (2 * SW18) (32 * 32) : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hE : ((2048 : ℕ) : ℝ) * (1 / 64 : ℝ) = 32 := by norm_num
    have hc1 := le_ceilDiv_real (logPosHi18 32 1 + SW18) (by norm_num : (0 : ℤ) < 32)
    have hc2 := le_ceilDiv_real (2 * SW18) (by norm_num : (0 : ℤ) < 32 * 32)
    push_cast at hc1 hc2
    have ht1 : (Real.log 32 + 1) / 32 ≤ (ceilDiv (logPosHi18 32 1 + SW18) 32 : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]
      have h' := (le_div_iff₀ SW18_real_pos).mp hl32; linarith
    have ht2 : 2 / (32 : ℝ) ^ 2 ≤ (ceilDiv (2 * SW18) (32 * 32) : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]; linarith
    push_cast; simp only [add_div]; linarith [hbeta.2.1, hbl.2.1, hE]
  have hB2_le : (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ≤
      ((r2 + ceilDiv (mulHi18 (logPosHi18 32 1) (logPosHi18 32 1) + 2 * logPosHi18 32 1 + 2 * SW18) 32 +
        ceilDiv (4 * logPosHi18 32 1 + 2 * SW18) (32 * 32) +
        ceilDiv (16 * SW18) (3 * 32 * 32 * 32) : ℤ) : ℝ) / (SW18 : ℝ) := by
    have hE : ((2048 : ℕ) : ℝ) * (1 / 64 : ℝ) = 32 := by norm_num
    have hc1 := le_ceilDiv_real (mulHi18 (logPosHi18 32 1) (logPosHi18 32 1) + 2 * logPosHi18 32 1 + 2 * SW18)
      (by norm_num : (0 : ℤ) < 32)
    have hc2 := le_ceilDiv_real (4 * logPosHi18 32 1 + 2 * SW18) (by norm_num : (0 : ℤ) < 32 * 32)
    have hc3 := le_ceilDiv_real (16 * SW18) (by norm_num : (0 : ℤ) < 3 * 32 * 32 * 32)
    push_cast at hc1 hc2 hc3
    have ht1 : (Real.log 32 ^ 2 + 2 * Real.log 32 + 2) / 32 ≤
        (ceilDiv (mulHi18 (logPosHi18 32 1) (logPosHi18 32 1) + 2 * logPosHi18 32 1 + 2 * SW18) 32 : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]
      have h1 := (le_div_iff₀ SW18_real_pos).mp hl32
      have h2 := (le_div_iff₀ SW18_real_pos).mp hl32_2; linarith
    have ht2 : (4 * Real.log 32 + 2) / (32 : ℝ) ^ 2 ≤
        (ceilDiv (4 * logPosHi18 32 1 + 2 * SW18) (32 * 32) : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]
      have h1 := (le_div_iff₀ SW18_real_pos).mp hl32; linarith
    have ht3 : (16 / 3 : ℝ) / (32 : ℝ) ^ 3 ≤
        (ceilDiv (16 * SW18) (3 * 32 * 32 * 32) : ℝ) / (SW18 : ℝ) := by
      rw [le_div_iff₀ SW18_real_pos]; linarith
    push_cast; simp only [add_div]; linarith [hbeta.2.2, hbl.2.2, hE]
  exact ⟨hexp32,
    ⟨SwSci18.le18SciHi_sound hL0_le hokL0,
     SwSci18.le18SciHi_sound hL1_le hokL1,
     SwSci18.le18SciHi_sound hL2_le hokL2⟩,
    ⟨SwSci18.le18SciHi_sound hB0_le hokB0,
     SwSci18.le18SciHi_sound hB1_le hokB1,
     SwSci18.le18SciHi_sound hB2_le hokB2⟩⟩

/-- Exact real value of `betaLogMellinBoundQ` agrees with `MellinSpectral.betaLogMellinBound`. -/
theorem betaLogMellinBoundQ_val {bQ : RatQ} (hb : bQ.WF) (hb_pos : 0 < bQ.num) (J : ℕ) :
    (betaLogMellinBoundQ bQ J).WF ∧
    (betaLogMellinBoundQ bQ J).val = betaLogMellinBound bQ.val J := by
  have hb_ne : bQ.num ≠ 0 := hb_pos.ne'
  have hhSum : ∀ (f j : ℕ) (acc : RatQ), 1 ≤ j → acc.WF →
      (betaLogMellinBoundQ.hSum f j acc).WF ∧
      (betaLogMellinBoundQ.hSum f j acc).val =
        acc.val + ∑ i ∈ Finset.Ico j (j + f), (1 : ℝ) / (i : ℝ) := by
    intro f
    induction f with
    | zero => intro j acc _ hwf; simpa [betaLogMellinBoundQ.hSum] using hwf
    | succ f ih =>
      intro j acc hj1 hwf
      unfold betaLogMellinBoundQ.hSum
      have hj_pos : 0 < j := by lia
      have hstep := ih (j + 1) (acc.add ⟨1, j⟩) (by lia) (RatQ.add_wf _ _)
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2, RatQ.add_val hwf (show (⟨1, j⟩ : RatQ).WF from hj_pos)]
      have hico : (⟨1, j⟩ : RatQ).val + ∑ i ∈ Finset.Ico (j + 1) (j + 1 + f), (1 : ℝ) / (i : ℝ) =
          ∑ i ∈ Finset.Ico j (j + (f + 1)), (1 : ℝ) / (i : ℝ) := by
        rw [show j + 1 + f = j + (f + 1) by lia]
        simpa [RatQ.val] using
          (Finset.sum_eq_sum_Ico_succ_bot (by lia : j < j + (f + 1)) (fun i : ℕ => (1 : ℝ) / (i : ℝ))).symm
      linarith
  have hdSum : ∀ (f j : ℕ) (acc : RatQ), 1 ≤ j → acc.WF →
      (betaLogMellinBoundQ.dSum f j acc).WF ∧
      (betaLogMellinBoundQ.dSum f j acc).val =
        acc.val + ∑ i ∈ Finset.Ico j (j + f),
          (15 : ℝ) / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 5) * (i : ℝ)) := by
    intro f
    induction f with
    | zero => intro j acc _ hwf; simpa [betaLogMellinBoundQ.dSum] using hwf
    | succ f ih =>
      intro j acc hj1 hwf
      unfold betaLogMellinBoundQ.dSum
      have hden_pos : 0 < (2 * j + 3) * (2 * j + 5) * j := by positivity
      have hstep := ih (j + 1) (acc.add ⟨15, (2 * j + 3) * (2 * j + 5) * j⟩) (by lia) (RatQ.add_wf _ _)
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2, RatQ.add_val hwf (show (⟨15, (2 * j + 3) * (2 * j + 5) * j⟩ : RatQ).WF from hden_pos)]
      have hval_j : (⟨15, (2 * j + 3) * (2 * j + 5) * j⟩ : RatQ).val =
          (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) := by
        unfold RatQ.val; push_cast; rfl
      have hico :
          (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) +
            ∑ i ∈ Finset.Ico (j + 1) (j + 1 + f),
              (15 : ℝ) / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 5) * (i : ℝ)) =
          ∑ i ∈ Finset.Ico j (j + (f + 1)),
            (15 : ℝ) / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 5) * (i : ℝ)) := by
        rw [show j + 1 + f = j + (f + 1) by lia]
        exact (Finset.sum_eq_sum_Ico_succ_bot (by lia : j < j + (f + 1))
          (fun i : ℕ => (15 : ℝ) / ((2 * (i : ℝ) + 3) * (2 * (i : ℝ) + 5) * (i : ℝ)))).symm
      rw [hval_j]; linarith
  have hIco_eq : Finset.Ico 1 (1 + J) = Finset.Icc 1 J := by ext i; simp; lia
  have hH := hhSum J 1 (RatQ.ofNat 0) le_rfl (RatQ.ofNat_wf 0)
  rw [RatQ.ofNat_val, Nat.cast_zero, zero_add, hIco_eq] at hH
  have hH_eq : (betaLogMellinBoundQ.hSum J 1 (RatQ.ofNat 0)).val = harmonicSum J := by
    simpa [harmonicSum] using hH.2
  have htot_wf : ((betaLogMellinBoundQ.hSum J 1 (RatQ.ofNat 0)).div bQ).WF := RatQ.div_wf _ _
  have htot_val : ((betaLogMellinBoundQ.hSum J 1 (RatQ.ofNat 0)).div bQ).val = harmonicSum J / bQ.val := by
    rw [RatQ.div_val hH.1 hb hb_ne, hH_eq]
  unfold betaLogMellinBoundQ betaLogMellinBound
  by_cases hJ4 : J ≤ 4
  · have hnot : ¬ J > 4 := by lia
    simp only [hnot, hJ4, ↓reduceIte]
    have hD := hdSum J 1 (RatQ.ofNat 0) le_rfl (RatQ.ofNat_wf 0)
    rw [RatQ.ofNat_val, Nat.cast_zero, zero_add, hIco_eq] at hD
    set total := (betaLogMellinBoundQ.hSum J 1 (RatQ.ofNat 0)).div bQ
    set disc := betaLogMellinBoundQ.dSum J 1 (RatQ.ofNat 0)
    refine ⟨RatQ.sub_wf _ _, ?_⟩
    rw [RatQ.sub_val (RatQ.ofNat_wf 1) (RatQ.div_wf _ _),
      RatQ.div_val (RatQ.mul_wf _ _) hb hb_ne,
      RatQ.mul_val (RatQ.sub_wf _ _) hD.1,
      RatQ.sub_val (RatQ.ofNat_wf 1) (RatQ.div_wf _ _),
      RatQ.div_val htot_wf (RatQ.ofNat_wf 2) (by decide),
      RatQ.ofNat_val, RatQ.ofNat_val, Nat.cast_one, Nat.cast_ofNat, htot_val, hD.2]
    ring
  · have hgt : J > 4 := by lia
    simp only [hgt, hJ4, ↓reduceIte]
    refine ⟨RatQ.add_wf _ _, ?_⟩
    rw [RatQ.add_val (RatQ.ofNat_wf 1) htot_wf, RatQ.ofNat_val, Nat.cast_one, htot_val]

private lemma sum_Icc_half_pow (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ i = (((2 ^ K - 1 : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by norm_num)
    have h2 : 1 ≤ 2 ^ (K + 1) := Nat.one_le_pow (K + 1) 2 (by norm_num)
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
    rw [pow_succ, one_div_pow]
    field_simp [h2K]; ring

/-- Exact Mellin-spectral remainder normalizer for cell `c` at `N` and `Z`, converting unnormalized
    critical-line Mellin integrals into multiples of `weightNormalizer c.mode N * sieveVolume N Z`. -/
def swMellinNorm (c : FiniteCellCert) (N : ℕ) (Z : ℝ) : ℝ :=
  match c.mode with
  | .quad =>
    (6 * Real.log (N : ℝ) * betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps) /
      (Real.sqrt (N : ℝ) * sieveVolume N Z)
  | .linear =>
    (2 * Real.log (N : ℝ) *
      (∑ i ∈ Finset.range (c.primeLogSteps + 1),
        linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i)) /
      (Real.sqrt (N : ℝ) * sieveVolume N Z)

/-- **Soundness of `checkSwNormCert28`**: verifies `SciHi.MemUpper (swMellinNorm c N Z) c.swNormSci`
    from any certified 28-digit lower bound `v28 / SW28 ≤ sieveVolume N Z`. -/
theorem checkSwNormCert28_sound {c : FiniteCellCert} {v28 : ℤ} {N : ℕ} {Z : ℝ}
    (hchk : checkSwNormCert28 c v28 = true)
    (heven : Even N) (hN_pos : 0 < N)
    (ha2 : 2 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hJ4 : c.mode = .quad → c.primeLogSteps ≤ 4 ∧ harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hv : (v28 : ℝ) / (SW28 : ℝ) ≤ sieveVolume N Z) :
    SciHi.MemUpper (swMellinNorm c N Z) c.swNormSci := by
  unfold checkSwNormCert28 at hchk
  by_cases hbad : c.aDen = 0 ∨ c.bDen = 0 ∨ v28 ≤ 0
  · have hb : (c.aDen == 0 || c.bDen == 0 || bleInt v28 0) = true := by
      rcases hbad with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp only [hb, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨haDen_ne, hbDen_ne, hv28_pos⟩
    have haDen_pos : 0 < c.aDen := Nat.pos_of_ne_zero haDen_ne
    have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hbDen_ne
    have hb_fl : (c.aDen == 0 || c.bDen == 0 || bleInt v28 0) = false := by
      simp [beq_false_of_ne haDen_ne, beq_false_of_ne hbDen_ne, decide_eq_false (by lia : ¬ v28 ≤ 0)]
    simp only [hb_fl, Bool.false_eq_true, ↓reduceIte] at hchk
    set aQ : RatQ := ⟨c.aNum, c.aDen⟩
    set bQ : RatQ := ⟨c.bNum, c.bDen⟩
    set vQ : RatQ := ⟨v28, SW28_NAT⟩
    have haQ_wf : aQ.WF := haDen_pos
    have hbQ_wf : bQ.WF := hbDen_pos
    have hvQ_wf : vQ.WF := show 0 < SW28_NAT by unfold SW28_NAT; positivity
    have hvQ_val : vQ.val = (v28 : ℝ) / (SW28 : ℝ) := by
      unfold vQ RatQ.val; rw [← SW28_NAT_eq, Int.cast_natCast]
    have hv_pos : 0 < (v28 : ℝ) / (SW28 : ℝ) := div_pos (by exact_mod_cast hv28_pos) SW28_real_pos
    have haQ_val : aQ.val = (c.aNum : ℝ) / (c.aDen : ℝ) := by simp [aQ, RatQ.val]
    have hbQ_val : bQ.val = (c.bNum : ℝ) / (c.bDen : ℝ) := by simp [bQ, RatQ.val]
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hbQ_num_pos : 0 < bQ.num := by
      have : (0 : ℝ) < bQ.val := by rw [hbQ_val]; linarith
      have : (0 : ℝ) < (bQ.num : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hbDen_pos)).mp this
      exact_mod_cast this
    have hlog_div_sqrt : Real.log (N : ℝ) / Real.sqrt (N : ℝ) ≤ aQ.val * Real.exp (-aQ.val / 2) := by
      have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hsq : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNR]; ring_nf
      rw [hsq, div_eq_mul_inv, ← Real.exp_neg, show -(Real.log (N : ℝ) / 2) = -Real.log (N : ℝ) / 2 by ring, haQ_val]
      exact log_mul_exp_neg_half_antitone ha2 hlo
    have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
    have hinvV : 1 / sieveVolume N Z ≤ 1 / ((v28 : ℝ) / (SW28 : ℝ)) :=
      one_div_le_one_div_of_le hv_pos hv
    -- Split by mode
    cases hmode : c.mode with
    | quad =>
      simp only [hmode] at hchk
      set normQ := (((RatQ.ofNat 6).mul aQ).mul (betaLogMellinBoundQ bQ c.primeLogSteps)).div vQ
      by_cases hnp : normQ.isPos = false
      · simp only [hnp, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
      · have hnp_t : normQ.isPos = true := Bool.eq_true_of_not_eq_false hnp
        simp only [hnp_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hsci := checkSwRatExpNegLeSci_sound hchk
        obtain ⟨hnum_pos, hden_pos⟩ := RatQ.isPos_iff.mp hnp_t
        have hnum_cast : ((normQ.num.toNat : ℕ) : ℝ) = (normQ.num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
        have hbm := betaLogMellinBoundQ_val hbQ_wf hbQ_num_pos c.primeLogSteps
        have hnormQ_val : normQ.val =
            (6 * aQ.val * betaLogMellinBound bQ.val c.primeLogSteps) / ((v28 : ℝ) / (SW28 : ℝ)) := by
          dsimp [normQ]
          rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
            RatQ.mul_val (RatQ.mul_wf _ _) hbm.1, RatQ.mul_val (RatQ.ofNat_wf 6) haQ_wf,
            RatQ.ofNat_val, Nat.cast_ofNat, hbm.2, hvQ_val]
        have hbm_pos : 0 < betaLogMellinBound bQ.val c.primeLogSteps := by
          have hpos := RatQ.isPos_val hnp_t
          rw [hnormQ_val] at hpos
          have ha_pos : 0 < 6 * aQ.val := by rw [haQ_val]; linarith
          nlinarith [div_pos_iff_of_pos_right hv_pos |>.mp hpos]
        obtain ⟨hK4, hHK⟩ := hJ4 hmode
        have hbm_mono : betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps ≤
            betaLogMellinBound bQ.val c.primeLogSteps :=
          betaLogMellinBound_mono_L hK4 hL_pos hHK (hbQ_val.symm ▸ hhi)
        have hle : swMellinNorm c N Z ≤
            ((normQ.num.toNat : ℝ) / (normQ.den : ℝ)) * Real.exp (-((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ))) := by
          rw [hnum_cast, show (normQ.num : ℝ) / (normQ.den : ℝ) = normQ.val from rfl, hnormQ_val]
          unfold swMellinNorm; rw [hmode]
          have hexp_eq : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -aQ.val / 2 := by
            rw [haQ_val]; push_cast; ring
          rw [hexp_eq]
          have h1 : 6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
              betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps ≤
              6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps := by
            have h0 : 0 ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) := div_nonneg hL_pos.le (Real.sqrt_nonneg _)
            calc 6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps
                ≤ 6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * betaLogMellinBound bQ.val c.primeLogSteps :=
                  mul_le_mul_of_nonneg_left hbm_mono (by positivity)
              _ ≤ 6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_div_sqrt (by norm_num)) hbm_pos.le
          have hrhs_nn : 0 ≤ 6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps := by
            have : 0 < aQ.val := by rw [haQ_val]; linarith
            positivity
          calc (6 * Real.log (N : ℝ) * betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps) /
                (Real.sqrt (N : ℝ) * sieveVolume N Z)
              = (6 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
                  betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps) * (1 / sieveVolume N Z) := by ring
            _ ≤ (6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps) *
                  (1 / sieveVolume N Z) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (6 * (aQ.val * Real.exp (-aQ.val / 2)) * betaLogMellinBound bQ.val c.primeLogSteps) *
                  (1 / ((v28 : ℝ) / (SW28 : ℝ))) := mul_le_mul_of_nonneg_left hinvV hrhs_nn
            _ = _ := by ring
        exact ⟨hsci.1, hle.trans hsci.2⟩
    | linear =>
      simp only [hmode] at hchk
      set log2LoQ : RatQ := ⟨(LOG2_LO22 : ℤ), SW_PREC⟩
      set tick := log2LoQ.div bQ
      set geom : RatQ := ⟨((2 ^ c.primeLogSteps - 1 : ℕ) : ℤ), 2 ^ c.primeLogSteps⟩
      set mScale := (RatQ.ofNat 1).sub (tick.mul geom)
      set normQ := (((RatQ.ofNat 2).mul aQ).mul mScale).div vQ
      by_cases hnp : normQ.isPos = false
      · simp only [hnp, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
      · have hnp_t : normQ.isPos = true := Bool.eq_true_of_not_eq_false hnp
        simp only [hnp_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hsci := checkSwRatExpNegLeSci_sound hchk
        obtain ⟨hnum_pos, hden_pos⟩ := RatQ.isPos_iff.mp hnp_t
        have hnum_cast : ((normQ.num.toNat : ℕ) : ℝ) = (normQ.num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
        have hlog2_wf : log2LoQ.WF := SW_PREC_pos
        have hgeom_wf : geom.WF := pow_pos two_pos _
        have hmScale_val : mScale.val =
            1 - (((LOG2_LO22 : ℝ) / (SW_PREC : ℝ)) / bQ.val) *
              ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
          dsimp [mScale, tick]
          rw [RatQ.sub_val (RatQ.ofNat_wf 1) (RatQ.mul_wf _ _),
            RatQ.mul_val (RatQ.div_wf _ _) hgeom_wf,
            RatQ.div_val hlog2_wf hbQ_wf hbQ_num_pos.ne',
            RatQ.ofNat_val, Nat.cast_one, sum_Icc_half_pow]
          simp [log2LoQ, geom, RatQ.val]
        have hnormQ_val : normQ.val = (2 * aQ.val * mScale.val) / ((v28 : ℝ) / (SW28 : ℝ)) := by
          dsimp [normQ]
          rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
            RatQ.mul_val (RatQ.mul_wf _ _) (RatQ.sub_wf _ _),
            RatQ.mul_val (RatQ.ofNat_wf 2) haQ_wf, RatQ.ofNat_val, Nat.cast_ofNat, hvQ_val]
        have hmScale_pos : 0 < mScale.val := by
          have hpos := RatQ.isPos_val hnp_t
          rw [hnormQ_val] at hpos
          have ha_pos : 0 < 2 * aQ.val := by rw [haQ_val]; linarith
          nlinarith [div_pos_iff_of_pos_right hv_pos |>.mp hpos]
        have hlin_le : ∑ i ∈ Finset.range (c.primeLogSteps + 1),
            linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i ≤ mScale.val := by
          have h := linearMellinScale_le_of_bounds c.primeLogSteps hL_pos (hbQ_val.symm ▸ hhi)
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) LOG2_LO22_sound
          rw [hmScale_val]
          have hrew : (1 - (c.primeLogSteps : ℝ) * ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val)) * 1 +
              ∑ i ∈ Finset.Icc 1 c.primeLogSteps,
                ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val) * (1 - (1 / 2 : ℝ) ^ i) =
              1 - ((LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val) *
                ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
            set α := (LOG2_LO22 : ℝ) / (SW_PREC : ℝ) / bQ.val
            have hsum : ∑ i ∈ Finset.Icc 1 c.primeLogSteps, α * (1 - (1 / 2 : ℝ) ^ i) =
                (c.primeLogSteps : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
              have hcard : ((Finset.Icc 1 c.primeLogSteps).card : ℝ) = (c.primeLogSteps : ℝ) := by simp
              calc ∑ i ∈ Finset.Icc 1 c.primeLogSteps, α * (1 - (1 / 2 : ℝ) ^ i)
                  = ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (α - α * (1 / 2 : ℝ) ^ i) :=
                    Finset.sum_congr rfl fun _ _ => by ring
                _ = (∑ _i ∈ Finset.Icc 1 c.primeLogSteps, α) -
                      ∑ i ∈ Finset.Icc 1 c.primeLogSteps, α * (1 / 2 : ℝ) ^ i := Finset.sum_sub_distrib _ _
                _ = (c.primeLogSteps : ℝ) * α - α * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
                    rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
            linarith
          linarith
        have hle : swMellinNorm c N Z ≤
            ((normQ.num.toNat : ℝ) / (normQ.den : ℝ)) * Real.exp (-((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ))) := by
          rw [hnum_cast, show (normQ.num : ℝ) / (normQ.den : ℝ) = normQ.val from rfl, hnormQ_val]
          unfold swMellinNorm; rw [hmode]
          have hexp_eq : -((c.aNum : ℝ) / ((2 * c.aDen : ℕ) : ℝ)) = -aQ.val / 2 := by
            rw [haQ_val]; push_cast; ring
          rw [hexp_eq]
          have h1 : 2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
              (∑ i ∈ Finset.range (c.primeLogSteps + 1),
                linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i) ≤
              2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val := by
            have h0 : 0 ≤ Real.log (N : ℝ) / Real.sqrt (N : ℝ) := div_nonneg hL_pos.le (Real.sqrt_nonneg _)
            calc _ ≤ 2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * mScale.val :=
                  mul_le_mul_of_nonneg_left hlin_le (by positivity)
              _ ≤ 2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_div_sqrt (by norm_num)) hmScale_pos.le
          have hrhs_nn : 0 ≤ 2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val := by
            have : 0 < aQ.val := by rw [haQ_val]; linarith
            positivity
          calc (2 * Real.log (N : ℝ) *
                (∑ i ∈ Finset.range (c.primeLogSteps + 1),
                  linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i)) /
                (Real.sqrt (N : ℝ) * sieveVolume N Z)
              = (2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) *
                  (∑ i ∈ Finset.range (c.primeLogSteps + 1),
                    linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i)) *
                  (1 / sieveVolume N Z) := by ring
            _ ≤ (2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val) * (1 / sieveVolume N Z) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ (2 * (aQ.val * Real.exp (-aQ.val / 2)) * mScale.val) * (1 / ((v28 : ℝ) / (SW28 : ℝ))) :=
                mul_le_mul_of_nonneg_left hinvV hrhs_nn
            _ = _ := by ring
        exact ⟨hsci.1, hle.trans hsci.2⟩

theorem checkSwNormCert_sound {c : FiniteCellCert} {v18 : ℤ} {N : ℕ} {Z : ℝ}
    (hchk : checkSwNormCert c v18 = true)
    (heven : Even N) (hN_pos : 0 < N)
    (ha2 : 2 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hJ4 : c.mode = .quad → c.primeLogSteps ≤ 4 ∧ harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hv : (v18 : ℝ) / (SW18 : ℝ) ≤ sieveVolume N Z) :
    SciHi.MemUpper (swMellinNorm c N Z) c.swNormSci := by
  apply checkSwNormCert28_sound hchk heven hN_pos ha2 hlo hhi hJ4
  have hS : (SW28 : ℝ) = (SCALE : ℝ) * (SW18 : ℝ) := by exact_mod_cast SW28_eq_SCALE_mul_SW18
  rw [Int.cast_mul, hS, mul_comm (SCALE : ℝ) (SW18 : ℝ), mul_div_mul_right _ _ SCALE_real_ne_zero]
  exact hv

private theorem sciHi_upLoop_val : ∀ (f : ℕ) (m e : ℤ),
    (SciHi.upLoop f m e).val = (m : ℝ) * (10 : ℝ) ^ e
  | 0, _, _ => rfl
  | f + 1, m, e => by
    unfold SciHi.upLoop
    split_ifs
    · rw [sciHi_upLoop_val f (m * 10) (e - 1)]
      have h10 : (10 : ℝ) ≠ 0 := by norm_num
      have he : e = (e - 1) + 1 := by ring
      conv_rhs => rw [he, zpow_add₀ h10, zpow_one]
      push_cast; ring
    · rfl

theorem sciHi_ofScaled12_val_eq_of_lt {xHi : ℤ} (h0 : 0 ≤ xHi) (hlt : xHi < SCI_HI) :
    (SciHi.ofScaled12 xHi).val = (xHi : ℝ) / (SCALE : ℝ) := by
  unfold SciHi.ofScaled12
  by_cases hx0 : xHi = 0
  · subst hx0; simp [SciHi.val]
  · have hpos : ¬ xHi ≤ 0 := by lia
    simp only [bleInt_eq, decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
    unfold SciHi.normPos
    simp only [bleInt_eq, decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
    have hnot_ge : ¬ SCI_HI ≤ xHi := by lia
    have hS : (SCALE : ℝ) = (10 : ℝ) ^ (10 : ℕ) := by rw [SCALE_eq_pow]; norm_num
    have hpow : (xHi : ℝ) * (10 : ℝ) ^ (-10 : ℤ) = (xHi : ℝ) / (SCALE : ℝ) := by
      rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← hS, div_eq_mul_inv]
    by_cases hltS : xHi < SCALE
    · simp only [bltInt_eq, decide_eq_true hltS, ↓reduceIte, sciHi_upLoop_val, hpow]
    · simp only [bltInt_eq, decide_eq_false hltS, Bool.false_eq_true, ↓reduceIte,
        decide_eq_false hnot_ge, SciHi.val, hpow]

/-- **Soundness of `checkEndFeeCert`**: certifies the endpoint sum `p = N - q*r*s ≤ z_s` directly
    from `SwitchedAnalyticCore.groupEndpointSum_le` and `checkSwRatExpNegLeSci_sound`. -/
theorem checkEndFeeCert_sound {c : FiniteCellCert} {g : SwitchGroupCert} {N : ℕ}
    {Z Y Qlo Qhi : ℝ} (incZero : Bool)
    (hchk : checkEndFeeCert c g = true)
    (heven : Even N) (hN_pos : 0 < N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hv : (c.volumeLo : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z) :
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    groupEndpointSum c.mode N Z Y Qlo Qhi zs incZero ≤
      ((g.endHi : ℝ) / (SCALE : ℝ)) * (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) := by
  intro zs
  unfold checkEndFeeCert at hchk
  by_cases hbad : c.aDen = 0 ∨ c.bDen = 0 ∨ c.stepInv = 0 ∨ c.volumeLo ≤ 0 ∨ g.endHi < 0 ∨ SCI_HI ≤ g.endHi
  · have hb : (c.aDen == 0 || c.bDen == 0 || c.stepInv == 0 || bleInt c.volumeLo 0 ||
        bltInt g.endHi 0 || !bltInt g.endHi SCI_HI) = true := by
      rcases hbad with h1 | h2 | h3 | h4 | h5 | h6
      · simp [h1]
      · simp [h2]
      · simp [h3]
      · simp [h4]
      · simp [h5]
      · simp [bltInt_eq, decide_eq_false (by lia : ¬ g.endHi < SCI_HI)]
    simp only [hb, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨haDen_ne, hbDen_ne, hsi_ne, hv_pos_z, hend_nn, hend_lt⟩
    have haDen_pos : 0 < c.aDen := Nat.pos_of_ne_zero haDen_ne
    have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hbDen_ne
    have hsi_pos : 0 < c.stepInv := Nat.pos_of_ne_zero hsi_ne
    have hb_fl : (c.aDen == 0 || c.bDen == 0 || c.stepInv == 0 || bleInt c.volumeLo 0 ||
        bltInt g.endHi 0 || !bltInt g.endHi SCI_HI) = false := by
      simp [beq_false_of_ne haDen_ne, beq_false_of_ne hbDen_ne, beq_false_of_ne hsi_ne,
        decide_eq_false (by lia : ¬ c.volumeLo ≤ 0), decide_eq_false (by lia : ¬ g.endHi < 0),
        decide_eq_true hend_lt]
    simp only [hb_fl, Bool.false_eq_true, ↓reduceIte] at hchk
    set cutoff := (g.cap - 1) / 3
    set aQ : RatQ := ⟨c.aNum, c.aDen⟩
    set bQ : RatQ := ⟨c.bNum, c.bDen⟩
    set vQ : RatQ := ⟨c.volumeLo, SCALE.toNat⟩
    set diffQ := aQ.sub ⟨cutoff, c.stepInv⟩
    by_cases hdn : diffQ.isNonneg = false
    · simp only [hdn, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
    · have hdn_t : diffQ.isNonneg = true := Bool.eq_true_of_not_eq_false hdn
      simp only [hdn_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      have hsci := checkSwRatExpNegLeSci_sound hchk
      have hv_pos : 0 < (c.volumeLo : ℝ) / (SCALE : ℝ) := div_pos (by exact_mod_cast hv_pos_z) SCALE_real_pos
      have hvQ_wf : vQ.WF := show 0 < SCALE.toNat by unfold SCALE; decide
      have hvQ_val : vQ.val = (c.volumeLo : ℝ) / (SCALE : ℝ) := by
        unfold vQ RatQ.val; rw [show (SCALE.toNat : ℝ) = (SCALE : ℝ) by unfold SCALE; norm_num]
      have hdiff_val : diffQ.val = (c.aNum : ℝ) / (c.aDen : ℝ) - (cutoff : ℝ) / (c.stepInv : ℝ) := by
        dsimp [diffQ]
        rw [RatQ.sub_val (show aQ.WF from haDen_pos) (show (⟨cutoff, c.stepInv⟩ : RatQ).WF from hsi_pos)]
        simp [aQ, RatQ.val]
      obtain ⟨hdiff_num_nn, hdiff_wf⟩ := RatQ.isNonneg_iff.mp hdn_t
      have hdiff_cast : ((diffQ.num.toNat : ℕ) : ℝ) = (diffQ.num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hdiff_num_nn
      have hge := groupEndpointSum_le c.mode heven hN_pos (Z := Z) (Y := Y) (Qlo := Qlo) (Qhi := Qhi)
        (logZs := (cutoff : ℝ) / (c.stepInv : ℝ)) (a := (c.aNum : ℝ) / (c.aDen : ℝ))
        (b := (c.bNum : ℝ) / (c.bDen : ℝ)) (v := (c.volumeLo : ℝ) / (SCALE : ℝ)) incZero hlo hhi hv_pos hv
      have hXV_nn : 0 ≤ weightNormalizer c.mode (N : ℝ) * sieveVolume N Z :=
        mul_nonneg (weightNormalizer_pos c.mode (Nat.cast_pos.mpr hN_pos)).le
          (sieveVolume_pos_of_even heven Z).le
      have htarget_val : (SciHi.ofScaled12 g.endHi).val = (g.endHi : ℝ) / (SCALE : ℝ) :=
        sciHi_ofScaled12_val_eq_of_lt hend_nn hend_lt
      have hb_nn : (0 : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) :=
        (Real.log_nonneg (by exact_mod_cast hN_pos)).trans hhi
      have hcoeff_le :
          (match c.mode with
            | .quad => (6 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ))) *
                Real.exp (2 * ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ)))
            | .linear => (2 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ))) *
                Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ))) ≤
          (g.endHi : ℝ) / (SCALE : ℝ) := by
        have hsci_val := hsci.2
        rw [htarget_val] at hsci_val
        cases hmode : c.mode with
        | quad =>
          simp only [hmode] at hsci_val ⊢
          set coeffQ := ((RatQ.ofNat 6).mul bQ).div vQ
          have hc_val : coeffQ.val = 6 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) := by
            dsimp [coeffQ]
            rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
              RatQ.mul_val (RatQ.ofNat_wf 6) (show bQ.WF from hbDen_pos), RatQ.ofNat_val, Nat.cast_ofNat, hvQ_val]
            simp [bQ, RatQ.val]
          have hc_nn : 0 ≤ coeffQ.num := by
            have hnn : 0 ≤ coeffQ.val := by rw [hc_val]; positivity
            have : (0 : ℝ) ≤ (coeffQ.num : ℝ) := (div_nonneg_iff.mp hnn).elim And.left
              (fun ⟨_, h⟩ => absurd (Nat.cast_pos.mpr (RatQ.div_wf _ _ : coeffQ.WF)) (not_lt.mpr h))
            exact_mod_cast this
          have hcc : ((coeffQ.num.toNat : ℕ) : ℝ) = (coeffQ.num : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hc_nn
          have hexp : -(((2 * diffQ.num.toNat : ℕ) : ℝ) / (diffQ.den : ℝ)) =
              2 * ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ)) := by
            push_cast
            rw [hdiff_cast, mul_div_assoc, show (diffQ.num : ℝ) / (diffQ.den : ℝ) = diffQ.val from rfl, hdiff_val]
            ring
          have hrew : ((coeffQ.num.toNat : ℝ) / (coeffQ.den : ℝ)) *
              Real.exp (-(((2 * diffQ.num.toNat : ℕ) : ℝ) / (diffQ.den : ℝ))) =
              6 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) *
                Real.exp (2 * ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ))) := by
            rw [hcc, show (coeffQ.num : ℝ) / (coeffQ.den : ℝ) = coeffQ.val from rfl, hc_val, hexp]
          linarith
        | linear =>
          simp only [hmode] at hsci_val ⊢
          set coeffQ := ((RatQ.ofNat 2).mul bQ).div vQ
          have hc_val : coeffQ.val = 2 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) := by
            dsimp [coeffQ]
            rw [RatQ.div_val (RatQ.mul_wf _ _) hvQ_wf (by dsimp [vQ]; lia),
              RatQ.mul_val (RatQ.ofNat_wf 2) (show bQ.WF from hbDen_pos), RatQ.ofNat_val, Nat.cast_ofNat, hvQ_val]
            simp [bQ, RatQ.val]
          have hc_nn : 0 ≤ coeffQ.num := by
            have hnn : 0 ≤ coeffQ.val := by rw [hc_val]; positivity
            have : (0 : ℝ) ≤ (coeffQ.num : ℝ) := (div_nonneg_iff.mp hnn).elim And.left
              (fun ⟨_, h⟩ => absurd (Nat.cast_pos.mpr (RatQ.div_wf _ _ : coeffQ.WF)) (not_lt.mpr h))
            exact_mod_cast this
          have hcc : ((coeffQ.num.toNat : ℕ) : ℝ) = (coeffQ.num : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hc_nn
          have hexp : -(((1 * diffQ.num.toNat : ℕ) : ℝ) / (diffQ.den : ℝ)) =
              (cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ) := by
            simp only [one_mul]; rw [hdiff_cast, show (diffQ.num : ℝ) / (diffQ.den : ℝ) = diffQ.val from rfl, hdiff_val]; ring
          have hrew : ((coeffQ.num.toNat : ℝ) / (coeffQ.den : ℝ)) *
              Real.exp (-(((1 * diffQ.num.toNat : ℕ) : ℝ) / (diffQ.den : ℝ))) =
              2 * ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.volumeLo : ℝ) / (SCALE : ℝ)) *
                Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ) - (c.aNum : ℝ) / (c.aDen : ℝ)) := by
            rw [hcc, show (coeffQ.num : ℝ) / (coeffQ.den : ℝ) = coeffQ.val from rfl, hc_val, hexp]
          linarith
      exact hge.trans (mul_le_mul_of_nonneg_right hcoeff_le hXV_nn)

/-! ### Certified `SwBin18` Prime-Bin Soundness (`computeVolLo28`, `checkVolumeRatioCert28`, `runSwGapDp28`) -/

/-- Exact finite set of odd primes in logarithmic bin `j ≥ 1` at step `1 / stepInv`.
    For `j = 1`, includes all odd primes `≤ exp (1 / stepInv)`; for `j ≥ 2`, `(exp((j-1)/stepInv), exp(j/stepInv)]`. -/
def swBinPrimes (stepInv j : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp ((j : ℝ) / (stepInv : ℝ))) + 1)).filter fun p =>
    p.Prime ∧ 3 ≤ p ∧
    (if j ≤ 1 then (2 : ℝ) else Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ))) < (p : ℝ)

/-- Validity predicate for a 28-digit prime-bin enclosure `b : SwBin18` at `(stepInv, j)`. -/
structure SwBin18Valid (stepInv j : ℕ) (b : SwBin18) : Prop where
  survLo_pos : 0 < b.survLo28
  survLo_le  : (b.survLo28 : ℝ) / (SW28 : ℝ) ≤
    ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1))
  survHi_nn  : 0 ≤ b.survHi28
  survHi_ge  : ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
    (b.survHi28 : ℝ) / (SW28 : ℝ)
  small_nodup : b.small.Nodup
  small_sub   : ∀ p ∈ b.small, p ∈ swBinPrimes stepInv j
  restMass_nn : 0 ≤ b.restMassHi28
  restMass_ge : ∑ p ∈ (swBinPrimes stepInv j) \ b.small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) ≤
    (b.restMassHi28 : ℝ) / (SW28 : ℝ)

/-- Exact partition of odd primes in `(exp(lo/stepInv), exp(hi/stepInv)]` into `swBinPrimes` (`lo < hi`). -/
theorem oddPrimes_Ioc_eq_biUnion_swBinPrimes {stepInv lo hi : ℕ} (hsi : 0 < stepInv) (hle : lo ≤ hi) :
    (Finset.range (Nat.floor (Real.exp ((hi : ℝ) / (stepInv : ℝ))) + 1)).filter
      (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧
        (if lo = 0 then (2 : ℝ) else Real.exp ((lo : ℝ) / (stepInv : ℝ))) < (p : ℝ)) =
    (Finset.Icc (lo + 1) hi).biUnion (swBinPrimes stepInv) := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc, swBinPrimes]
  constructor
  · rintro ⟨hlt, hpr, hp3, hgt⟩
    have hp_le : (p : ℝ) ≤ Real.exp ((hi : ℝ) / (stepInv : ℝ)) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)).trans (Nat.floor_le (Real.exp_pos _).le)
    -- Choose least `j ∈ [lo + 1, hi]` such that `(p : ℝ) ≤ Real.exp (j / stepInv)`
    have hex : ∃ j, lo + 1 ≤ j ∧ j ≤ hi ∧ (p : ℝ) ≤ Real.exp ((j : ℝ) / (stepInv : ℝ)) := by
      by_cases hlo_eq : lo = hi
      · subst hlo_eq
        exfalso
        by_cases h0 : lo = 0
        · subst h0; simp only [Nat.cast_zero, zero_div, Real.exp_zero] at hp_le
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          linarith
        · simp only [h0, ↓reduceIte] at hgt; linarith
      · exact ⟨hi, by lia, le_rfl, hp_le⟩
    classical
    let S := (Finset.Icc (lo + 1) hi).filter (fun j : ℕ => (p : ℝ) ≤ Real.exp ((j : ℝ) / (stepInv : ℝ)))
    have hS_ne : S.Nonempty := by
      rcases hex with ⟨j, h1, h2, h3⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩⟩
    let j := S.min' hS_ne
    have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
    obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj_mem.1
    refine ⟨j, ⟨hj_lo, hj_hi⟩, Nat.lt_succ_iff.mpr (Nat.le_floor hj_mem.2), hpr, hp3, ?_⟩
    by_cases hj1 : j ≤ 1
    · simp only [hj1, ↓reduceIte]; exact_mod_cast (by lia : 2 < p)
    · simp only [hj1, ↓reduceIte]
      by_cases hjm : j - 1 = lo
      · rw [hjm]
        have hlo_ne : lo ≠ 0 := by lia
        simpa [hlo_ne] using hgt
      · have hnot : j - 1 ∉ S := fun hm => by
          have := Finset.min'_le S (j - 1) hm; lia
        simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hnot
        exact hnot ⟨by lia, by lia⟩
  · rintro ⟨j, ⟨hj_lo, hj_hi⟩, hlt, hpr, hp3, hgt⟩
    have hj_le : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ Real.exp ((hi : ℝ) / (stepInv : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hj_hi) hsiR.le)
    have hp_le : (p : ℝ) ≤ Real.exp ((hi : ℝ) / (stepInv : ℝ)) :=
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)).trans (Nat.floor_le (Real.exp_pos _).le)).trans hj_le
    refine ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hp_le), hpr, hp3, ?_⟩
    by_cases hlo0 : lo = 0
    · simp only [hlo0, ↓reduceIte]; exact_mod_cast (by lia : 2 < p)
    · simp only [hlo0, ↓reduceIte]
      have hj1 : ¬ j ≤ 1 := by lia
      simp only [hj1, ↓reduceIte] at hgt
      have hlo_le : Real.exp ((lo : ℝ) / (stepInv : ℝ)) ≤ Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by lia : lo ≤ j - 1)) hsiR.le)
      linarith

private theorem binPrimes_disjoint_lt {stepInv a b : ℕ} (hsi : 0 < stepInv) (hlt : a < b) :
    Disjoint (swBinPrimes stepInv a) (swBinPrimes stepInv b) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range] at h1 h2
  by_cases ha0 : a = 0
  · subst ha0
    have hp_le : (p : ℝ) ≤ 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr (Nat.lt_succ_iff.mp h1.1)
      have hfl := Nat.floor_le (Real.exp_pos ((0 : ℕ) / (stepInv : ℝ))).le
      simp only [Nat.cast_zero, zero_div, Real.exp_zero] at hfl this
      exact this.trans hfl
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2.2.1
    linarith
  · have hb_gt1 : ¬ b ≤ 1 := by lia
    have hp_le : (p : ℝ) ≤ Real.exp ((a : ℝ) / (stepInv : ℝ)) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp h1.1)).trans (Nat.floor_le (Real.exp_pos _).le)
    have hp_gt : Real.exp (((b - 1 : ℕ) : ℝ) / (stepInv : ℝ)) < (p : ℝ) := by
      simpa [hb_gt1] using h2.2.2.2
    have hmono : Real.exp ((a : ℝ) / (stepInv : ℝ)) ≤ Real.exp (((b - 1 : ℕ) : ℝ) / (stepInv : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by lia : a ≤ b - 1)) hsiR.le)
    linarith

theorem swBinPrimes_pairwiseDisjoint (stepInv : ℕ) (hsi : 0 < stepInv) :
    ((Finset.Icc 1 1000000000 : Set ℕ)).PairwiseDisjoint (swBinPrimes stepInv) := by
  intro j₁ _ j₂ _ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact binPrimes_disjoint_lt hsi hlt
  · exact (binPrimes_disjoint_lt hsi hlt).symm

private theorem binPrimes_pairwiseDisjoint_any (stepInv : ℕ) (hsi : 0 < stepInv) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (swBinPrimes stepInv) := by
  intro j₁ _ j₂ _ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact binPrimes_disjoint_lt hsi hlt
  · exact (binPrimes_disjoint_lt hsi hlt).symm

/-- **Soundness of `computeVolLo28`**: certifies `(computeVolLo28 binOf zBin : ℝ) / SW28 ≤ sieveVolume N Z`
    for every even `N` whenever `binOf j` satisfies `SwBin18Valid stepInv j` for `1 ≤ j ≤ zBin`. -/
theorem computeVolLo28_sound {stepInv zBin N : ℕ} {binOf : ℕ → SwBin18}
    (hsi : 0 < stepInv) (heven : Even N)
    (hvalid : ∀ j ∈ Finset.Icc 1 zBin, SwBin18Valid stepInv j (binOf j)) :
    (computeVolLo28 binOf zBin : ℝ) / (SW28 : ℝ) ≤
      sieveVolume N (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) := by
  have hloop : ∀ (f j : ℕ) (acc : ℤ), 0 ≤ acc →
      (∀ k ∈ Finset.Ico j (j + f), SwBin18Valid stepInv k (binOf k)) →
      (computeVolLo28.loop binOf f j acc : ℝ) / (SW28 : ℝ) ≤
        ((acc : ℝ) / (SW28 : ℝ)) *
          ∏ k ∈ Finset.Ico j (j + f), ∏ p ∈ swBinPrimes stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    intro f
    induction f with
    | zero => intro j acc _ _; simp [computeVolLo28.loop]
    | succ f ih =>
      intro j acc hacc hv
      unfold computeVolLo28.loop
      have hjv := hv j (Finset.mem_Ico.mpr ⟨le_rfl, by lia⟩)
      have hnext_nn : 0 ≤ (acc * (binOf j).survLo28) / SW28 :=
        Int.ediv_nonneg (mul_nonneg hacc hjv.survLo_pos.le) SW28_pos.le
      have hrec := ih (j + 1) ((acc * (binOf j).survLo28) / SW28) hnext_nn
        (fun k hk => hv k (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; lia,
          by have := (Finset.mem_Ico.mp hk).2; lia⟩))
      have hstep : (((acc * (binOf j).survLo28) / SW28 : ℤ) : ℝ) / (SW28 : ℝ) ≤
          ((acc : ℝ) / (SW28 : ℝ)) * ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
        have hed := ediv_real_le (acc * (binOf j).survLo28) SW28_pos
        push_cast at hed
        calc (((acc * (binOf j).survLo28) / SW28 : ℤ) : ℝ) / (SW28 : ℝ)
            ≤ ((acc : ℝ) * ((binOf j).survLo28 : ℝ) / (SW28 : ℝ)) / (SW28 : ℝ) :=
              div_le_div_of_nonneg_right hed SW28_real_pos.le
          _ = ((acc : ℝ) / (SW28 : ℝ)) * (((binOf j).survLo28 : ℝ) / (SW28 : ℝ)) := by ring
          _ ≤ ((acc : ℝ) / (SW28 : ℝ)) * ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hjv.survLo_le (div_nonneg (by exact_mod_cast hacc) SW28_real_pos.le)
      have hprod_nn : 0 ≤ ∏ k ∈ Finset.Ico (j + 1) (j + 1 + f),
          ∏ p ∈ swBinPrimes stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun p hp => by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
          have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
      refine hrec.trans ((mul_le_mul_of_nonneg_right hstep hprod_nn).trans (le_of_eq ?_))
      rw [mul_assoc]
      congr 1
      rw [show j + 1 + f = j + (f + 1) by lia]
      exact (Finset.prod_eq_prod_Ico_succ_bot (by lia : j < j + (f + 1)) _).symm
  have h1 := hloop zBin 1 SW28 SW28_pos.le (fun k hk => hvalid k (by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; lia))
  rw [div_self SW28_real_pos.ne', one_mul, show Finset.Ico 1 (1 + zBin) = Finset.Icc 1 zBin by ext k; simp; lia] at h1
  rw [← Finset.prod_biUnion (binPrimes_pairwiseDisjoint_any stepInv hsi (Finset.Icc 1 zBin))] at h1
  rw [← oddPrimes_Ioc_eq_biUnion_swBinPrimes hsi (Nat.zero_le zBin)] at h1
  simp only [↓reduceIte] at h1
  refine h1.trans ?_
  -- Deleting primes `p ∣ N` only removes factors in `(0, 1)`, hence increases the product!
  unfold sieveVolume
  set S_all := (Finset.range (Nat.floor (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) + 1)).filter
    (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ (2 : ℝ) < (p : ℝ))
  set S_nd := (Finset.range (Nat.floor (Real.exp ((zBin : ℝ) / (stepInv : ℝ))) + 1)).filter
    (fun p : ℕ => p.Prime ∧ ¬ p ∣ N)
  have hsub : S_nd ⊆ S_all := by
    intro p hp
    simp only [S_nd, S_all, Finset.mem_filter] at hp ⊢
    rcases hp with ⟨hlt, hpr, hnd⟩
    have hp2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp heven)
    have hp3 : 3 ≤ p := by have := hpr.two_le; lia
    exact ⟨hlt, hpr, hp3, by exact_mod_cast (by lia : 2 < p)⟩
  rw [← Finset.prod_sdiff hsub]
  have hdiff_le1 : ∏ p ∈ S_all \ S_nd, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
    have hprod_le1 : ∀ (D : Finset ℕ),
        (∀ p ∈ D, 0 ≤ 1 - (1 : ℝ) / ((p : ℝ) - 1) ∧ 1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ 1) →
        ∏ p ∈ D, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
      intro D
      induction D using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hmem
        rw [Finset.prod_insert ha]
        have ha' := hmem a (Finset.mem_insert_self a s)
        have hs' := ih (fun p hp => hmem p (Finset.mem_insert_of_mem hp))
        have hs_nn : 0 ≤ ∏ p ∈ s, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
          Finset.prod_nonneg fun p hp => (hmem p (Finset.mem_insert_of_mem hp)).1
        nlinarith
    exact hprod_le1 (S_all \ S_nd) fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2.1
      have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h2 : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      exact ⟨by linarith, by linarith⟩
  have hnd_nn : 0 ≤ ∏ p ∈ S_nd, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hsub hp)).2.2.1
      have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
  nlinarith

/-- Soundness of the pure-Init deterministic primality test `isSmallPrime`. -/
theorem isSmallPrime_sound {n : ℕ} (h : isSmallPrime n = true) : n.Prime := by
  unfold isSmallPrime at h
  by_cases hlt2 : n < 2
  · simp [hlt2] at h
  · simp only [hlt2, ↓reduceIte] at h
    by_cases h2 : n = 2
    · subst h2; exact Nat.prime_two
    · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hev : n % 2 = 0
      · simp [hev] at h
      · simp only [beq_false_of_ne hev, Bool.false_eq_true, ↓reduceIte] at h
        have hgo : ∀ (f d : ℕ), Odd d → 3 ≤ d →
            isSmallPrime.go n f d = true →
            ∀ k, d ≤ k → k * k ≤ n → Odd k → ¬ k ∣ n := by
          intro f
          induction f with
          | zero => intro d _ _ hg; simp [isSmallPrime.go] at hg
          | succ f ih =>
            intro d hd_odd hd3 hg k hdk hk2 hk_odd hk_dvd
            unfold isSmallPrime.go at hg
            by_cases hd2 : d * d > n
            · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
              lia
            · simp only [hd2, ↓reduceIte] at hg
              by_cases hdiv : n % d = 0
              · simp [hdiv] at hg
              · simp only [beq_false_of_ne hdiv, Bool.false_eq_true, ↓reduceIte] at hg
                by_cases hkd : k = d
                · subst hkd; exact hdiv (Nat.mod_eq_zero_of_dvd hk_dvd)
                · have hge : d + 2 ≤ k := by
                    rcases hd_odd with ⟨a, rfl⟩; rcases hk_odd with ⟨b, rfl⟩; lia
                  exact ih (d + 2) (by rcases hd_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩) (by lia) hg k hge hk2 hk_odd hk_dvd
        have hno_div : ∀ k, 2 ≤ k → k * k ≤ n → ¬ k ∣ n := by
          intro k hk2 hk2n hkdvd
          by_cases hk_ev : k % 2 = 0
          · have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk_ev
            exact hev (Nat.mod_eq_zero_of_dvd (h2k.trans hkdvd))
          · have hk_odd : Odd k := Nat.odd_iff.mpr (by lia)
            exact hgo (Nat.sqrt n + 1) 3 ⟨1, by ring⟩ le_rfl h k (by lia) hk2n hk_odd hkdvd
        rw [Nat.prime_def_lt']
        refine ⟨by lia, fun m hm2 hmn hmd => ?_⟩
        by_cases hms : m * m ≤ n
        · exact hno_div m hm2 hms hmd
        · set q := n / m
          have hqm : q * m = n := Nat.div_mul_cancel hmd
          have hq2 : 2 ≤ q := by
            by_contra hq1
            have : q ≤ 1 := by lia
            have : q * m ≤ 1 * m := Nat.mul_le_mul_right m this
            lia
          have hqs : q * q ≤ n := by
            have hqm_lt : q < m := by nlinarith
            nlinarith
          exact hno_div q hq2 hqs ⟨m, by rw [← hqm, mul_comm]⟩

theorem SwSci18.leNat_sound {a : SwSci18} {n : ℕ} (ha0 : 0 ≤ a.mant) (h : a.leNat n = true) :
    a.val ≤ (n : ℝ) := by
  unfold SwSci18.leNat at h
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  by_cases hm0 : a.mant ≤ 0
  · have hm : a.mant = 0 := le_antisymm hm0 ha0
    simp [SwSci18.val, hm]
  · simp only [bleInt_eq, decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases he0 : 0 ≤ a.exp10
    · simp only [decide_eq_true he0, ↓reduceIte] at h
      by_cases h200 : 200 ≤ a.exp10.toNat
      · simp only [Nat.ble_eq.mpr h200, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      · have hfl : Nat.ble 200 a.exp10.toNat = false := by simp [h200]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
        have hlt : a.exp10.toNat < 2 ^ 64 := by lia
        have h1 : (a.mant : ℝ) * (10 : ℝ) ^ a.exp10.toNat ≤ (n : ℝ) := by
          have := (Int.cast_le (R := ℝ)).mpr h
          simpa [swPow10Int_real hlt] using this
        unfold SwSci18.val
        rwa [← zpow_natCast, Int.toNat_of_nonneg he0] at h1
    · simp only [decide_eq_false he0, Bool.false_eq_true, ↓reduceIte] at h
      set d := (-a.exp10).toNat
      have hd_eq : (d : ℤ) = -a.exp10 := Int.toNat_of_nonneg (by lia)
      by_cases h200 : 200 ≤ d
      · simp only [Nat.ble_eq.mpr h200, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
        rcases h with ⟨hm_le, hn1⟩
        have h18 : (SWSCI18_HI : ℝ) = (10 : ℝ) ^ (19 : ℕ) := by unfold SWSCI18_HI; norm_num
        have hpow : (10 : ℝ) ^ a.exp10 ≤ ((10 : ℝ) ^ (200 : ℕ))⁻¹ := by
          rw [show a.exp10 = -(d : ℤ) by lia, zpow_neg, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h200)
        unfold SwSci18.val
        calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
            ≤ (10 : ℝ) ^ (19 : ℕ) * ((10 : ℝ) ^ (200 : ℕ))⁻¹ := by
              refine mul_le_mul ?_ hpow (zpow_pos h10 _).le (by positivity)
              rw [← h18]; exact_mod_cast hm_le
          _ ≤ 1 := by norm_num
          _ ≤ (n : ℝ) := by exact_mod_cast hn1
      · have hfl : Nat.ble 200 d = false := by simp [h200]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
        have hlt : d < 2 ^ 64 := by lia
        have h1 : (a.mant : ℝ) ≤ (n : ℝ) * (10 : ℝ) ^ d := by
          have := (Int.cast_le (R := ℝ)).mpr h
          simpa [swPow10Int_real hlt] using this
        unfold SwSci18.val
        rw [show a.exp10 = -(d : ℤ) by lia, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
          div_le_iff₀ (pow_pos h10 d)]
        exact h1

theorem SwSci18.ltNat_sound {a : SwSci18} {n : ℕ} (ha0 : 0 ≤ a.mant) (h : a.ltNat n = true) :
    a.val < (n : ℝ) := by
  unfold SwSci18.ltNat at h
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  by_cases hm0 : a.mant ≤ 0
  · simp only [bleInt_eq, decide_eq_true hm0, ↓reduceIte, decide_eq_true_eq] at h
    have hm : a.mant = 0 := le_antisymm hm0 ha0
    simp only [SwSci18.val, hm, Int.cast_zero, zero_mul]
    exact_mod_cast h
  · simp only [bleInt_eq, decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases he0 : 0 ≤ a.exp10
    · simp only [decide_eq_true he0, ↓reduceIte] at h
      by_cases h200 : 200 ≤ a.exp10.toNat
      · simp only [Nat.ble_eq.mpr h200, ↓reduceIte] at h; exact absurd h Bool.false_ne_true
      · have hfl : Nat.ble 200 a.exp10.toNat = false := by simp [h200]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, bltInt_eq, decide_eq_true_eq] at h
        have hlt : a.exp10.toNat < 2 ^ 64 := by lia
        have h1 : (a.mant : ℝ) * (10 : ℝ) ^ a.exp10.toNat < (n : ℝ) := by
          have := (Int.cast_lt (R := ℝ)).mpr h
          simpa [swPow10Int_real hlt] using this
        unfold SwSci18.val
        rwa [← zpow_natCast, Int.toNat_of_nonneg he0] at h1
    · simp only [decide_eq_false he0, Bool.false_eq_true, ↓reduceIte] at h
      set d := (-a.exp10).toNat
      have hd_eq : (d : ℤ) = -a.exp10 := Int.toNat_of_nonneg (by lia)
      by_cases h200 : 200 ≤ d
      · simp only [Nat.ble_eq.mpr h200, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
        rcases h with ⟨hm_le, hn1⟩
        have h18 : (SWSCI18_HI : ℝ) = (10 : ℝ) ^ (19 : ℕ) := by unfold SWSCI18_HI; norm_num
        have hpow : (10 : ℝ) ^ a.exp10 ≤ ((10 : ℝ) ^ (200 : ℕ))⁻¹ := by
          rw [show a.exp10 = -(d : ℤ) by lia, zpow_neg, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h200)
        unfold SwSci18.val
        have hlt1 : (a.mant : ℝ) * (10 : ℝ) ^ a.exp10 < 1 := by
          calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
              ≤ (10 : ℝ) ^ (19 : ℕ) * ((10 : ℝ) ^ (200 : ℕ))⁻¹ := by
                refine mul_le_mul ?_ hpow (zpow_pos h10 _).le (by positivity)
                rw [← h18]; exact_mod_cast hm_le
            _ < 1 := by norm_num
        exact lt_of_lt_of_le hlt1 (by exact_mod_cast hn1)
      · have hfl : Nat.ble 200 d = false := by simp [h200]
        simp only [hfl, Bool.false_eq_true, ↓reduceIte, bltInt_eq, decide_eq_true_eq] at h
        have hlt : d < 2 ^ 64 := by lia
        have h1 : (a.mant : ℝ) < (n : ℝ) * (10 : ℝ) ^ d := by
          have := (Int.cast_lt (R := ℝ)).mpr h
          simpa [swPow10Int_real hlt] using this
        unfold SwSci18.val
        rw [show a.exp10 = -(d : ℤ) by lia, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
          div_lt_iff₀ (pow_pos h10 d)]
        exact h1

private theorem swDownCeil_exp_bound : ∀ (f : ℕ) (m e : ℤ),
    e ≤ (swDownCeil f m e).2 ∧ (swDownCeil f m e).2 ≤ e + (f : ℤ)
  | 0, _, _ => ⟨le_rfl, by simp [swDownCeil]⟩
  | f + 1, m, e => by
    unfold swDownCeil
    split_ifs
    · have ih := swDownCeil_exp_bound f (ceilDiv m 10) (e + 1)
      exact ⟨by lia, by push_cast; lia⟩
    · exact ⟨le_rfl, by lia⟩

private theorem swSquareHi_exp_bound : ∀ (k : ℕ) (m e : ℤ) (B : ℤ),
    0 ≤ B → -B ≤ e → e ≤ B →
    -(2 ^ k : ℤ) * (B + 64) ≤ (swSquareHi k m e).2 ∧ (swSquareHi k m e).2 ≤ (2 ^ k : ℤ) * (B + 64)
  | 0, _, e, B, hB, hlo, hhi => by simp only [swSquareHi, pow_zero, one_mul]; constructor <;> lia
  | k + 1, m, e, B, hB, hlo, hhi => by
    unfold swSquareHi
    have hd := swDownCeil_exp_bound 64 (m * m) (2 * e)
    generalize swDownCeil 64 (m * m) (2 * e) = p at hd ⊢
    rcases p with ⟨m', e'⟩
    have hrec := swSquareHi_exp_bound k m' e' (2 * B + 64) (by lia) (by lia) (by lia)
    have h2 : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by ring
    rw [h2]; constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) k]

theorem expNegHi18_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (expNegHi18 num den : ℝ) / (SW18 : ℝ) := by
  unfold expNegHi18
  have hexp := swExpPosLo20_sound num hden
  generalize swExpPosLo20 num den = pair at hexp ⊢
  rcases pair with ⟨mLo, eLo⟩
  rcases hexp with ⟨hm_pos, hexp_le⟩
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hmn : bleInt mLo 0 = false := by rw [bleInt_eq]; exact decide_eq_false (by lia)
  simp only [hmn, Bool.false_eq_true, ↓reduceIte]
  have hinv_le : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (mul_pos (by exact_mod_cast hm_pos) (zpow_pos h10 eLo)) hexp_le
  have hexp_le1 : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  by_cases he0 : eLo ≤ 0
  · simp only [bleInt_eq, decide_eq_true he0, ↓reduceIte]
    set p := (-eLo).toNat
    have hp_eq : eLo = -(p : ℤ) := by lia
    by_cases h80 : 80 ≤ p
    · simp only [Nat.ble_eq.mpr h80, ↓reduceIte, div_self SW18_real_pos.ne']; exact hexp_le1
    · have hfl : Nat.ble 80 p = false := by simp [h80]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hcd := le_ceilDiv_real (SW18 * swPow10Int p) hm_pos
      push_cast at hcd
      rw [swPow10Int_real (by lia : p < 2 ^ 64)] at hcd
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_neg, zpow_natCast, mul_inv, inv_inv, le_div_iff₀ SW18_real_pos]
      have : ((mLo : ℝ)⁻¹ * (10 : ℝ) ^ p) * (SW18 : ℝ) = (SW18 : ℝ) * (10 : ℝ) ^ p / (mLo : ℝ) := by ring
      linarith
  · simp only [bleInt_eq, decide_eq_false he0, Bool.false_eq_true, ↓reduceIte]
    set p := eLo.toNat
    have hp_eq : eLo = (p : ℤ) := by lia
    by_cases h40 : 40 ≤ p
    · simp only [Nat.ble_eq.mpr h40, ↓reduceIte, Int.cast_one]
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_natCast, one_div]
      apply inv_anti₀ SW18_real_pos
      have hm1 : (1 : ℝ) ≤ (mLo : ℝ) := by exact_mod_cast hm_pos
      have hp18 : (SW18 : ℝ) ≤ (10 : ℝ) ^ p := by
        rw [SW18_real_eq_pow]; exact pow_le_pow_right₀ (by norm_num) (by lia)
      nlinarith [pow_nonneg h10.le p]
    · have hfl : Nat.ble 40 p = false := by simp [h40]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hden_pos : (0 : ℤ) < mLo * swPow10Int p := mul_pos hm_pos (swPow10Int_pos (by lia))
      have hcd := le_ceilDiv_real SW18 hden_pos
      push_cast at hcd
      rw [swPow10Int_real (by lia : p < 2 ^ 64)] at hcd
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_natCast, le_div_iff₀ SW18_real_pos]
      have : ((mLo : ℝ) * (10 : ℝ) ^ p)⁻¹ * (SW18 : ℝ) = (SW18 : ℝ) / ((mLo : ℝ) * (10 : ℝ) ^ p) := by
        rw [div_eq_mul_inv, mul_comm]
      linarith

theorem expNegHi22_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (expNegHi22 num den : ℝ) / (SW22 : ℝ) := by
  unfold expNegHi22
  have hexp := swExpPosLo20_sound num hden
  generalize swExpPosLo20 num den = pair at hexp ⊢
  rcases pair with ⟨mLo, eLo⟩
  rcases hexp with ⟨hm_pos, hexp_le⟩
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hmn : bleInt mLo 0 = false := by rw [bleInt_eq]; exact decide_eq_false (by lia)
  simp only [hmn, Bool.false_eq_true, ↓reduceIte]
  have hinv_le : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (mul_pos (by exact_mod_cast hm_pos) (zpow_pos h10 eLo)) hexp_le
  have hexp_le1 : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  by_cases he0 : eLo ≤ 0
  · simp only [bleInt_eq, decide_eq_true he0, ↓reduceIte]
    set p := (-eLo).toNat
    have hp_eq : eLo = -(p : ℤ) := by lia
    by_cases h80 : 80 ≤ p
    · simp only [Nat.ble_eq.mpr h80, ↓reduceIte, div_self SW22_real_pos.ne']; exact hexp_le1
    · have hfl : Nat.ble 80 p = false := by simp [h80]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hcd := le_ceilDiv_real (SW22 * swPow10Int p) hm_pos
      push_cast at hcd
      rw [swPow10Int_real (by lia : p < 2 ^ 64)] at hcd
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_neg, zpow_natCast, mul_inv, inv_inv, le_div_iff₀ SW22_real_pos]
      have : ((mLo : ℝ)⁻¹ * (10 : ℝ) ^ p) * (SW22 : ℝ) = (SW22 : ℝ) * (10 : ℝ) ^ p / (mLo : ℝ) := by ring
      linarith
  · simp only [bleInt_eq, decide_eq_false he0, Bool.false_eq_true, ↓reduceIte]
    set p := eLo.toNat
    have hp_eq : eLo = (p : ℤ) := by lia
    by_cases h44 : 44 ≤ p
    · simp only [Nat.ble_eq.mpr h44, ↓reduceIte, Int.cast_one]
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_natCast, one_div]
      apply inv_anti₀ SW22_real_pos
      have hm1 : (1 : ℝ) ≤ (mLo : ℝ) := by exact_mod_cast hm_pos
      have hp22 : (SW22 : ℝ) ≤ (10 : ℝ) ^ p := by
        rw [SW22_real_eq_pow]; exact pow_le_pow_right₀ (by norm_num) (by lia)
      nlinarith [pow_nonneg h10.le p]
    · have hfl : Nat.ble 44 p = false := by simp [h44]
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      have hden_pos : (0 : ℤ) < mLo * swPow10Int p := mul_pos hm_pos (swPow10Int_pos (by lia))
      have hcd := le_ceilDiv_real SW22 hden_pos
      push_cast at hcd
      rw [swPow10Int_real (by lia : p < 2 ^ 64)] at hcd
      refine hinv_le.trans ?_
      rw [hp_eq, zpow_natCast, le_div_iff₀ SW22_real_pos]
      have : ((mLo : ℝ) * (10 : ℝ) ^ p)⁻¹ * (SW22 : ℝ) = (SW22 : ℝ) / ((mLo : ℝ) * (10 : ℝ) ^ p) := by
        rw [div_eq_mul_inv, mul_comm]
      linarith

theorem expPosHi28_sound {num den : ℕ} (hden : 0 < den) (hmod : 16 * num ≤ den * 2 ^ 16) :
    Real.exp ((num : ℝ) / (den : ℝ)) ≤ (expPosHi28 num den : ℝ) / (SW28 : ℝ) := by
  have hsmall : 16 * num ≤ den * 2 ^ 64 := hmod.trans (Nat.mul_le_mul_left den (by norm_num))
  have hexp := expPosHi20_sound hden hsmall
  have he_bd : -(2 ^ 16 : ℤ) * (22 + 64) ≤ (expPosHi20 num den).2 ∧
      (expPosHi20 num den).2 ≤ (2 ^ 16 : ℤ) * (22 + 64) := by
    unfold expPosHi20
    simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
    by_cases hnum : num = 0
    · simp [hnum]
    · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
      have hk_le : swExpHalvings 64 num den 0 ≤ 16 := by
        have hdir : ∀ (m f j : ℕ), m ≤ f → 16 * num ≤ den * 2 ^ (j + m) →
            swExpHalvings f num (den * 2 ^ j) j ≤ j + m := by
          intro m
          induction m with
          | zero =>
            intro f j _ hle
            cases f with
            | zero => simp [swExpHalvings]
            | succ f =>
              dsimp only [swExpHalvings]
              simp only [Nat.add_zero] at hle
              split_ifs with h16
              · exact Nat.le_add_right j 0
              · exfalso; exact h16 (Nat.ble_eq.mpr hle)
          | succ m ih =>
            intro f j hmf hle
            cases f with
            | zero => lia
            | succ f =>
              dsimp only [swExpHalvings]
              split_ifs with h16
              · lia
              · have h2d : 2 * (den * 2 ^ j) = den * 2 ^ (j + 1) := by ring
                rw [h2d]
                have hle' : 16 * num ≤ den * 2 ^ (j + 1 + m) := by
                  rwa [show j + 1 + m = j + (m + 1) by lia]
                have := ih f (j + 1) (by lia) hle'
                lia
        simpa using hdir 16 64 0 (by norm_num) (by simpa using hmod)
      have hb := swSquareHi_exp_bound (swExpHalvings 64 num den 0)
        (((swExpTaylorHi 16 1 num (den * 2 ^ swExpHalvings 64 num den 0) SW_PREC SW_PREC).2 +
          swCeilDivN ((swExpTaylorHi 16 1 num (den * 2 ^ swExpHalvings 64 num den 0) SW_PREC SW_PREC).1 * num * 18)
            (den * 2 ^ swExpHalvings 64 num den 0 * 17 * 17) : ℕ) : ℤ)
        (-22) 22 (by norm_num) (by norm_num) (by norm_num)
      have hpow_le : (2 ^ swExpHalvings 64 num den 0 : ℤ) ≤ (2 ^ 16 : ℤ) :=
        pow_le_pow_right₀ (by norm_num) hk_le
      constructor <;> nlinarith
  unfold expPosHi28
  generalize expPosHi20 num den = pair at hexp he_bd ⊢
  rcases pair with ⟨m, e⟩
  have h10 : (0 : ℝ) < (10 : ℝ) := by norm_num
  have h28 : (SW28 : ℝ) = (10 : ℝ) ^ (28 : ℤ) := by rw [SW28_real_eq_pow]; norm_num
  by_cases hs : 0 ≤ e + 28
  · simp only [bleInt_eq, decide_eq_true hs, ↓reduceIte]
    have hlt : (e + 28).toNat < 2 ^ 64 := by lia
    push_cast; rw [swPow10Int_real hlt, h28, ← zpow_natCast, Int.toNat_of_nonneg hs,
      mul_div_assoc, ← zpow_sub₀ h10.ne', show e + 28 - 28 = e by ring]
    exact hexp.2
  · simp only [bleInt_eq, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
    have hlt : (-(e + 28)).toNat < 2 ^ 64 := by lia
    have hcd := le_ceilDiv_real m (swPow10Int_pos hlt)
    rw [swPow10Int_real hlt] at hcd
    refine hexp.2.trans ?_
    rw [le_div_iff₀ SW28_real_pos, h28, mul_assoc, ← zpow_add₀ h10.ne']
    have hneg_eq : (((-(e + 28)).toNat : ℕ) : ℤ) = -(e + 28) := Int.toNat_of_nonneg (by lia)
    have heq : (10 : ℝ) ^ (e + 28) = ((10 : ℝ) ^ (-(e + 28)).toNat)⁻¹ := by
      conv_lhs => rw [show e + 28 = -(((-(e + 28)).toNat : ℕ) : ℤ) by linarith [hneg_eq], zpow_neg, zpow_natCast]
    rw [heq, ← div_eq_mul_inv]
    exact hcd

/-- Helper: product of `(q - 1)/(q - 2)` over any subset `Q` of odd primes `> Z` dividing an even `N ≤ exp b`
    is bounded by the product over the first `k` consecutive primes `p_1 < ... < p_k` above `Z`
    whenever either `∏_{i=1}^k p_i * p_{k+1} ≥ exp b` or `p_{k+1} > zs` (so every prime in `(Z, zs]` is in `p_1..p_k`). -/
private theorem missing_factor_list_bound {N : ℕ} (heven : Even N) (hN_pos : 0 < N)
    {Z zs b : ℝ} (_hZ2 : 2 ≤ Z) (hlogN : Real.log (N : ℝ) ≤ b)
    (ps : List ℕ) (pLast : ℕ)
    (hps_pr : ∀ p ∈ ps, 3 ≤ p ∧ Z < (p : ℝ))
    (_hpLast_pr : 3 ≤ pLast ∧ Z < (pLast : ℝ))
    (hsorted : (ps ++ [pLast]).Pairwise (· < ·))
    (hconsec : ∀ q : ℕ, q.Prime → 3 ≤ q → Z < (q : ℝ) → q < pLast → q ∈ ps)
    (hstop : Real.exp b ≤ (((ps.prod * pLast : ℕ) : ℝ)) ∨ zs < (pLast : ℝ)) :
    ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
    (ps.map (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))).prod := by
  set S := (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ))
  have hdec : ∀ x y : ℕ, 3 ≤ x → x ≤ y → ((y : ℝ) - 1) / ((y : ℝ) - 2) ≤ ((x : ℝ) - 1) / ((x : ℝ) - 2) := by
    intro x y hx hxy
    have hxR : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hxyR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hge1 : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [one_le_div (by linarith)]; linarith
  have hps_nodup : ps.Nodup := (hsorted.sublist (List.sublist_append_left ps [pLast])).imp (fun h => h.ne)
  -- Sort `S` into strictly increasing list `qs`
  let qs : List ℕ := S.sort (· ≤ ·)
  have hqs_mem : ∀ q, q ∈ qs ↔ q ∈ S := fun q => Finset.mem_sort (· ≤ ·)
  have hqs_nodup : qs.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hqs_sorted : qs.Pairwise (· < ·) := by
    have hp := Finset.pairwise_sort S (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp hp i j hi hj hij
      have hne : qs[i] ≠ qs[j] := fun heq =>
        Nat.ne_of_lt hij (Fin.mk.inj (List.nodup_iff_injective_getElem.mp hqs_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      exact lt_of_le_of_ne hle hne
  -- Even simpler: prove directly on `qs` by comparing `qs[i] ≥ (ps ++ [pLast])[i]`!
  have hqs_len : qs.length ≤ ps.length := by
    by_contra hgt
    push Not at hgt
    rcases hstop with hprod | hcut
    · -- Every element of `qs` is an odd prime `> Z`, and `ps ++ [pLast]` are the smallest `ps.length + 1` such primes!
      have hle_i : ∀ i (hi : i < (ps ++ [pLast]).length), (ps ++ [pLast])[i] ≤ qs[i]'(by simp at hi; lia) := by
        intro i hi
        induction i using Nat.strong_induction_on with
        | ind i ih =>
          by_contra hlt
          push Not at hlt
          have hq_mem : qs[i]'(by simp at hi; lia) ∈ S := (hqs_mem _).mp (List.getElem_mem _)
          have hq_filt := Finset.mem_filter.mp hq_mem
          have hpLast_ge : (ps ++ [pLast])[i] ≤ pLast := by
            by_cases hlast : i = ps.length
            · subst hlast; simp
            · have hi_lt : i < ps.length := by simp at hi; lia
              have hrel := List.pairwise_iff_getElem.mp hsorted i ps.length (by simp; lia) (by simp) hi_lt
              simpa [List.getElem_append_left hi_lt] using hrel.le
          have hq_in_ps : qs[i]'(by simp at hi; lia) ∈ ps :=
            hconsec _ hq_filt.2.1 hq_filt.2.2.1 hq_filt.2.2.2.2 (lt_of_lt_of_le hlt hpLast_ge)
          -- Find index `j < ps.length` of `qs[i]` in `ps ++ [pLast]`
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hq_in_ps
          have hj_lt_i : j < i := by
            by_contra hge
            have hle_ji : i ≤ j := by lia
            have : (ps ++ [pLast])[i] ≤ (ps ++ [pLast])[j]'(by simp; lia) := by
              by_cases he : i = j
              · subst he; exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hsorted i j hi (by simp; lia) (by lia)).le
            rw [List.getElem_append_left hj] at this
            lia
          have hqi_gt_qj : qs[j]'(by simp at hi; lia) < qs[i]'(by simp at hi; lia) :=
            List.pairwise_iff_getElem.mp hqs_sorted j i (by simp at hi; lia) (by simp at hi; lia) hj_lt_i
          have hj_bound := ih j hj_lt_i (by simp; lia)
          rw [List.getElem_append_left hj] at hj_bound
          lia
      -- Product of first `ps.length + 1` elements of `qs` divides `N`, and `2 ∣ N` is coprime to all of them!
      have hprod_le : (ps ++ [pLast]).prod ≤ (qs.take (ps.length + 1)).prod := by
        have hlen1 : (ps ++ [pLast]).length = ps.length + 1 := by simp
        have hlen2 : (qs.take (ps.length + 1)).length = ps.length + 1 := by rw [List.length_take]; lia
        have haux : ∀ (l₁ l₂ : List ℕ) (hl : l₁.length = l₂.length),
            (∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hl ▸ hi)) → l₁.prod ≤ l₂.prod := by
          intro l₁
          induction l₁ with
          | nil => intro l₂ hl _; cases l₂ with | nil => simp | cons _ _ => simp at hl
          | cons a t₁ ih =>
            intro l₂ hl hall
            cases l₂ with
            | nil => simp at hl
            | cons b t₂ =>
              simp only [List.prod_cons]
              exact Nat.mul_le_mul (hall 0 (by simp))
                (ih t₂ (by simp at hl; lia) fun i hi => hall (i + 1) (by simp; lia))
        exact haux _ _ (by lia) fun i hi => by
          rw [List.getElem_take]; exact hle_i i hi
      have hdvd_prod : 2 * (qs.take (ps.length + 1)).prod ∣ N := by
        have htake_sub : ∀ q ∈ qs.take (ps.length + 1), q ∈ S := fun q hq =>
          (hqs_mem q).mp (List.mem_of_mem_take hq)
        have htake_nd : (qs.take (ps.length + 1)).Nodup := hqs_nodup.sublist (List.take_sublist _ _)
        have hcop_list : ∀ (q : ℕ) (l : List ℕ), q.Prime → q ∉ l → (∀ r ∈ l, r.Prime) → Nat.Coprime q l.prod := by
          intro q l hqp
          induction l with
          | nil => intro _ _; simp
          | cons r tl ihr =>
            intro hnotin hprl
            rw [List.prod_cons]
            refine Nat.Coprime.mul_right
              ((Nat.coprime_primes hqp (hprl r (by simp))).mpr (fun heq => hnotin (heq ▸ by simp)))
              (ihr (fun h => hnotin (List.mem_cons_of_mem r h)) (fun x hx => hprl x (List.mem_cons_of_mem r hx)))
        have hdvd_q : ∀ l : List ℕ, l.Nodup → (∀ q ∈ l, q.Prime ∧ 3 ≤ q ∧ q ∣ N) → 2 * l.prod ∣ N := by
          intro l
          induction l with
          | nil => intro _ _; simpa using even_iff_two_dvd.mp heven
          | cons q rest ih =>
            intro hnd hall
            rw [List.nodup_cons] at hnd
            have hq := hall q (by simp)
            have hrest := ih hnd.2 (fun r hr => hall r (List.mem_cons_of_mem q hr))
            have hcop : Nat.Coprime q (2 * rest.prod) :=
              Nat.Coprime.mul_right ((Nat.coprime_primes hq.1 Nat.prime_two).mpr (by lia))
                (hcop_list q rest hq.1 hnd.1 (fun r hr => (hall r (List.mem_cons_of_mem q hr)).1))
            have hmul := hcop.mul_dvd_of_dvd_of_dvd hq.2.2 hrest
            rw [List.prod_cons]; convert hmul using 1; ring
        exact hdvd_q _ htake_nd fun q hq => by
          have hm := Finset.mem_filter.mp (htake_sub q hq)
          exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
      have h2prod_le_N : 2 * (ps.prod * pLast) ≤ N := by
        have h1 : (ps ++ [pLast]).prod = ps.prod * pLast := by simp
        exact le_trans (Nat.mul_le_mul_left 2 (h1 ▸ hprod_le)) (Nat.le_of_dvd hN_pos hdvd_prod)
      have hN_le_eb : (N : ℝ) ≤ Real.exp b := by
        have := Real.exp_le_exp.mpr hlogN
        rwa [Real.exp_log (Nat.cast_pos.mpr hN_pos)] at this
      have hpos : (0 : ℝ) < Real.exp b := Real.exp_pos b
      have h2R : 2 * ((ps.prod * pLast : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2prod_le_N
      linarith
    · -- Case `zs < pLast`: every `q ∈ qs` has `q ≤ zs < pLast`, hence `q ∈ ps`!
      have hsub : ∀ q ∈ qs, q ∈ ps := fun q hq => by
        have hf := Finset.mem_filter.mp ((hqs_mem q).mp hq)
        have hzs0 : 0 ≤ zs := by
          by_contra hneg
          have hfl0 : Nat.floor zs = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have hqlt := Finset.mem_range.mp hf.1
          rw [hfl0] at hqlt; have := hf.2.2.1; lia
        have hq_le_zs : (q : ℝ) ≤ zs :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hf.1))).trans (Nat.floor_le hzs0)
        exact hconsec q hf.2.1 hf.2.2.1 hf.2.2.2.2 (by exact_mod_cast lt_of_le_of_lt hq_le_zs hcut)
      have hcard : qs.toFinset.card ≤ ps.toFinset.card := Finset.card_le_card fun q hq =>
        List.mem_toFinset.mpr (hsub q (List.mem_toFinset.mp hq))
      rw [List.toFinset_card_of_nodup hqs_nodup, List.toFinset_card_of_nodup hps_nodup] at hcard
      lia
  -- Now `qs.length ≤ ps.length` and `ps[i] ≤ qs[i]` for every `i < qs.length`!
  have hle_i : ∀ i (hi : i < qs.length), ps[i]'(by lia) ≤ qs[i] := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_contra hlt
      push Not at hlt
      have hq_filt := Finset.mem_filter.mp ((hqs_mem _).mp (List.getElem_mem hi))
      have hps_lt_last : ps[i]'(by lia) < pLast := by
        have hrel := List.pairwise_iff_getElem.mp hsorted i ps.length (by simp; lia) (by simp) (by lia)
        simpa [List.getElem_append_left (by lia : i < ps.length)] using hrel
      have hq_in_ps : qs[i] ∈ ps :=
        hconsec _ hq_filt.2.1 hq_filt.2.2.1 hq_filt.2.2.2.2 (lt_trans hlt hps_lt_last)
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hq_in_ps
      have hj_lt_i : j < i := by
        by_contra hge
        have hle_ji : ps[i]'(by lia) ≤ ps[j] := by
          by_cases he : i = j
          · subst he; exact le_rfl
          · have hrel := List.pairwise_iff_getElem.mp hsorted i j (by simp; lia) (by simp; lia) (by lia)
            simpa [List.getElem_append_left (by lia : i < ps.length), List.getElem_append_left hj] using hrel.le
        lia
      have hqi_gt_qj : qs[j]'(by lia) < qs[i] :=
        List.pairwise_iff_getElem.mp hqs_sorted j i (by lia) hi hj_lt_i
      have hj_bound := ih j hj_lt_i (by lia)
      lia
  -- Compare `∏ q ∈ S = (qs.map f).prod ≤ ((ps.take qs.length).map f).prod ≤ (ps.map f).prod`!
  let f : ℕ → ℝ := fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hprod_S : ∏ p ∈ S, f p = (qs.map f).prod := by
    have hto : qs.toFinset = S := by ext q; simp [hqs_mem]
    rw [← hto, List.prod_toFinset _ hqs_nodup]
  rw [hprod_S]
  have hprod_ge1 : ∀ l : List ℕ, (∀ p ∈ l, 3 ≤ p) → (1 : ℝ) ≤ (l.map f).prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons b t ih2 =>
      intro h3
      simp only [List.map_cons, List.prod_cons]
      have hb := hge1 b (h3 b (by simp))
      have ht := ih2 (fun p hp => h3 p (List.mem_cons_of_mem b hp))
      nlinarith
  have haux_prod : ∀ (l₁ l₂ : List ℕ) (hlen : l₁.length ≤ l₂.length),
      (∀ i (hi : i < l₁.length), 3 ≤ l₂[i]'(lt_of_lt_of_le hi hlen) ∧ l₂[i]'(lt_of_lt_of_le hi hlen) ≤ l₁[i]) →
      (∀ p ∈ l₂, 3 ≤ p) →
      (l₁.map f).prod ≤ (l₂.map f).prod := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ h3
      simpa using hprod_ge1 l₂ h3
    | cons a t₁ ih =>
      intro l₂ hlen hall h3
      cases l₂ with
      | nil => simp at hlen
      | cons b t₂ =>
        simp only [List.map_cons, List.prod_cons]
        have h0 := hall 0 (by simp)
        have hf0 : f a ≤ f b := hdec b a h0.1 h0.2
        have hf_nn : 0 ≤ f a := le_trans zero_le_one (hge1 a (h0.1.trans h0.2))
        have htail := ih t₂ (by simp at hlen; lia) (fun i hi => hall (i + 1) (by simp; lia))
          (fun p hp => h3 p (List.mem_cons_of_mem b hp))
        have ht1_nn : 0 ≤ (t₁.map f).prod := List.prod_nonneg fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          have hi' := hall (i + 1) (by simp; lia)
          exact le_trans zero_le_one (hge1 _ (hi'.1.trans hi'.2))
        exact mul_le_mul hf0 htail ht1_nn (hf_nn.trans hf0)
  exact haux_prod qs ps hqs_len
    (fun i hi => ⟨(hps_pr _ (List.getElem_mem (by lia : i < ps.length))).1, hle_i i hi⟩)
    (fun p hp => (hps_pr p hp).1)

/-- **Soundness of `checkVolumeRatioCert28`**: certifies `sieveVolume N zs / sieveVolume N Z ≤ g.volumeRatioHi / SCALE`
    across all branches (`cutoff == zBin`, consecutive prime witness `missPrimes`, small exact range, and analytic bound). -/
theorem checkVolumeRatioCert28_sound {c : FiniteCellCert} {binOf : ℕ → SwBin18} {g : SwitchGroupCert}
    {missPrimes : List ℕ} {N : ℕ}
    (hchk : checkVolumeRatioCert28 c binOf g missPrimes = true)
    (heven : Even N) (hN_pos : 0 < N)
    (hz2 : 2 ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
    (hlogN : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hb_mod : 16 * c.bNum ≤ c.bDen * 2 ^ 64)
    (hcut_mod : 16 * ((g.cap - 1) / 3) ≤ c.stepInv * 2 ^ 64)
    (hz_mod : 16 * c.zBin ≤ c.stepInv * 2 ^ 64)
    (hvalid : ∀ j ∈ Finset.Icc (c.zBin + 1) ((g.cap - 1) / 3), SwBin18Valid c.stepInv j (binOf j))
    (hMissConsec : missPrimes ≠ [] →
      ∀ q : ℕ, q.Prime → 3 ≤ q → Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) < (q : ℝ) →
        q < missPrimes.getLast! → q ∈ missPrimes.dropLast) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    sieveVolume N zs / sieveVolume N Z ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) := by
  intro Z zs
  unfold checkVolumeRatioCert28 at hchk
  by_cases hbad : c.stepInv = 0 ∨ g.volumeRatioHi < 0
  · have hb : (c.stepInv == 0 || bltInt g.volumeRatioHi 0) = true := by
      rcases hbad with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hb, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
  · push Not at hbad
    rcases hbad with ⟨hsi_ne, hvr_nn⟩
    have hsi : 0 < c.stepInv := Nat.pos_of_ne_zero hsi_ne
    have hsiR : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr hsi
    have hb_fl : (c.stepInv == 0 || bltInt g.volumeRatioHi 0) = false := by
      simp [beq_false_of_ne hsi_ne, decide_eq_false (by lia : ¬ g.volumeRatioHi < 0)]
    simp only [hb_fl, Bool.false_eq_true, ↓reduceIte] at hchk
    set cutoff := (g.cap - 1) / 3
    by_cases hlt : cutoff < c.zBin
    · simp only [hlt, ↓reduceIte] at hchk; exact absurd hchk Bool.false_ne_true
    · simp only [hlt, ↓reduceIte] at hchk
      have hzc : c.zBin ≤ cutoff := by lia
      have hZzs : Z ≤ zs := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hzc) hsiR.le)
      -- 1. Bound survival product over `(Z, zs]` by `prodSurv / SW28`
      have hsurv_loop : ∀ (f j : ℕ) (acc : ℤ) (s : ℝ), 0 ≤ s → s ≤ (acc : ℝ) / (SW28 : ℝ) →
          (∀ k ∈ Finset.Ico j (j + f), SwBin18Valid c.stepInv k (binOf k)) →
          s * (∏ k ∈ Finset.Ico j (j + f), ∏ p ∈ swBinPrimes c.stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1))) ≤
            (checkVolumeRatioCert28.prodSurv binOf f j acc : ℝ) / (SW28 : ℝ) := by
        intro f
        induction f with
        | zero => intro j acc s _ hs _; simpa [checkVolumeRatioCert28.prodSurv] using hs
        | succ f ih =>
          intro j acc s hs0 hs hv
          unfold checkVolumeRatioCert28.prodSurv
          have hjv := hv j (Finset.mem_Ico.mpr ⟨le_rfl, by lia⟩)
          have hp_nn : 0 ≤ ∏ p ∈ swBinPrimes c.stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
            Finset.prod_nonneg fun p hp => by
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
              have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
              linarith
          have hstep := ih (j + 1) (mulHi28 acc (binOf j).survHi28)
            (s * ∏ p ∈ swBinPrimes c.stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)))
            (mul_nonneg hs0 hp_nn) (mulHi28_sound hs0 hp_nn hs hjv.survHi_ge)
            (fun k hk => hv k (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; lia,
              by have := (Finset.mem_Ico.mp hk).2; lia⟩))
          rw [mul_assoc] at hstep
          have hIco : (∏ p ∈ swBinPrimes c.stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
              ∏ k ∈ Finset.Ico (j + 1) (j + 1 + f), ∏ p ∈ swBinPrimes c.stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) =
              ∏ k ∈ Finset.Ico j (j + (f + 1)), ∏ p ∈ swBinPrimes c.stepInv k, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
            rw [show j + 1 + f = j + (f + 1) by lia]
            exact (Finset.prod_eq_prod_Ico_succ_bot (by lia : j < j + (f + 1)) _).symm
          rwa [hIco] at hstep
      set surv28 := checkVolumeRatioCert28.prodSurv binOf (cutoff - c.zBin) (c.zBin + 1) SW28
      have hsurv_le :
          ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Z < (p : ℝ)),
            (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ (surv28 : ℝ) / (SW28 : ℝ) := by
        have h0 := hsurv_loop (cutoff - c.zBin) (c.zBin + 1) SW28 1 zero_le_one
          (by rw [div_self SW28_real_pos.ne'])
          (fun k hk => hvalid k (by simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; lia))
        rw [one_mul, show Finset.Ico (c.zBin + 1) (c.zBin + 1 + (cutoff - c.zBin)) =
          Finset.Icc (c.zBin + 1) cutoff by ext k; simp; lia] at h0
        rw [← Finset.prod_biUnion (binPrimes_pairwiseDisjoint_any c.stepInv hsi _)] at h0
        rw [← oddPrimes_Ioc_eq_biUnion_swBinPrimes hsi hzc] at h0
        by_cases hz0 : c.zBin = 0
        · have hZ1 : Z = 1 := by simp [Z, hz0]
          linarith
        · simpa [hz0, Z, zs] using h0
      -- 2. Unpack `missingFactorHi28`
      cases hmf : missingFactorHi28 c cutoff missPrimes with
      | none => simp [hmf] at hchk
      | some mf28 =>
        simp only [hmf, bleInt_eq, decide_eq_true_eq] at hchk
        have hmf_le :
            ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
              ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (mf28 : ℝ) / (SW28 : ℝ) := by
          unfold missingFactorHi28 at hmf
          by_cases hcz : cutoff = c.zBin
          · simp only [hcz, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmf
            subst hmf
            rw [div_self SW28_real_pos.ne']
            have hempty : (Finset.range (Nat.floor zs + 1)).filter
                (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro p hp
              have hf := Finset.mem_filter.mp hp
              have hp_le : (p : ℝ) ≤ zs :=
                (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hf.1))).trans
                  (Nat.floor_le (Real.exp_pos _).le)
              have hZeq : Z = zs := by dsimp only [Z, zs]; rw [show (g.cap - 1) / 3 = c.zBin from hcz]
              linarith [hf.2.2.2.2]
            simp [hempty]
          · simp only [beq_false_of_ne hcz, Bool.false_eq_true, ↓reduceIte] at hmf
            by_cases hbad2 : c.stepInv = 0 ∨ c.bDen = 0 ∨ c.zBin = 0
            · have hb2 : (c.stepInv == 0 || c.bDen == 0 || c.zBin == 0) = true := by
                rcases hbad2 with h1 | h2 | h3
                · simp [h1]
                · simp [h2]
                · simp [h3]
              simp only [hb2, ↓reduceIte] at hmf; exact absurd hmf (by simp)
            · push Not at hbad2
              rcases hbad2 with ⟨_, hbDen_ne, hzBin_ne⟩
              have hbDen_pos : 0 < c.bDen := Nat.pos_of_ne_zero hbDen_ne
              have hzBin_pos : 0 < c.zBin := Nat.pos_of_ne_zero hzBin_ne
              have hb2_fl : (c.stepInv == 0 || c.bDen == 0 || c.zBin == 0) = false := by
                simp [beq_false_of_ne hsi_ne, beq_false_of_ne hbDen_ne, beq_false_of_ne hzBin_ne]
              simp only [hb2_fl, Bool.false_eq_true, ↓reduceIte] at hmf
              by_cases hmp : missPrimes.isEmpty = false
              · simp only [hmp, Bool.not_false, ↓reduceIte] at hmf
                have hmp_ne : missPrimes ≠ [] := by intro h; simp [h] at hmp
                -- Induction on `checkPrimes`
                have hcp_spec : ∀ (ps : List ℕ) (prev prodAcc : ℕ) (massAcc : ℤ) (pLast prodStop : ℕ) (mass28 : ℤ),
                    0 ≤ massAcc →
                    (prev > 0 → Z < (prev : ℝ)) →
                    missingFactorHi28.checkPrimes (fun p => (SwSci18.normPos (expPosHi20 c.zBin c.stepInv).1 (expPosHi20 c.zBin c.stepInv).2).ltNat p)
                      prev ps prodAcc massAcc = some (pLast, prodStop, mass28) →
                    ps ≠ [] ∧
                    ps.getLast! = pLast ∧
                    prodStop = prodAcc * ps.prod ∧
                    (∀ p ∈ ps, 3 ≤ p ∧ Z < (p : ℝ)) ∧
                    (prev :: ps).Pairwise (· < ·) ∧
                    ((massAcc : ℝ) / (SW28 : ℝ)) * (ps.dropLast.map (fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2))).prod ≤
                      (mass28 : ℝ) / (SW28 : ℝ) := by
                  intro ps
                  induction ps with
                  | nil => intro _ _ _ _ _ _ _ _ hc; simp [missingFactorHi28.checkPrimes] at hc
                  | cons p rest ih =>
                    intro prev prodAcc massAcc pLast prodStop mass28 hma0 hprevZ hc
                    have hgtZ : ∀ x, (SwSci18.normPos (expPosHi20 c.zBin c.stepInv).1 (expPosHi20 c.zBin c.stepInv).2).ltNat x = true →
                        Z < (x : ℝ) := fun x hx => by
                      have hez := expPosHi20_sound hsi hz_mod
                      have hnorm := SwSci18.normPos_mem (expPosHi20 c.zBin c.stepInv).1 (expPosHi20 c.zBin c.stepInv).2 hez.2
                      exact lt_of_le_of_lt hnorm.2 (SwSci18.ltNat_sound hnorm.1 hx)
                    cases rest with
                    | nil =>
                      simp only [missingFactorHi28.checkPrimes] at hc
                      split_ifs at hc with hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hc
                      rcases hc with ⟨rfl, rfl, rfl⟩
                      simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, Bool.or_eq_true] at hcond
                      rcases hcond with ⟨⟨hp3, hltp⟩, hgz⟩
                      have hpZ : Z < (p : ℝ) := by
                        rcases hgz with hpr0 | hgx
                        · exact lt_trans (hprevZ hpr0) (by exact_mod_cast hltp)
                        · exact hgtZ p hgx
                      refine ⟨by simp, by simp, by simp, ?_, ?_, by simp⟩
                      · intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact ⟨hp3, hpZ⟩
                      · simp [hltp]
                    | cons p2 rest2 =>
                      simp only [missingFactorHi28.checkPrimes] at hc
                      split_ifs at hc with hcond
                      simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, Bool.or_eq_true] at hcond
                      rcases hcond with ⟨⟨hp3, hltp⟩, hgz⟩
                      have hpZ : Z < (p : ℝ) := by
                        rcases hgz with hpr0 | hgx
                        · exact lt_trans (hprevZ hpr0) (by exact_mod_cast hltp)
                        · exact hgtZ p hgx
                      have hp2_pos : (0 : ℤ) < ((p - 2 : ℕ) : ℤ) := by lia
                      have hm'_nn : 0 ≤ ceilDiv (massAcc * ((p - 1 : ℕ) : ℤ)) ((p - 2 : ℕ) : ℤ) := by
                        have hcd := le_ceilDiv_real (massAcc * ((p - 1 : ℕ) : ℤ)) hp2_pos
                        have hnn : (0 : ℝ) ≤ ((massAcc * ((p - 1 : ℕ) : ℤ) : ℤ) : ℝ) / (((p - 2 : ℕ) : ℤ) : ℝ) :=
                          div_nonneg (by exact_mod_cast mul_nonneg hma0 (Nat.cast_nonneg _)) (by exact_mod_cast hp2_pos.le)
                        exact_mod_cast hnn.trans hcd
                      have hrec := ih p (prodAcc * p) _ pLast prodStop mass28 hm'_nn (fun _ => hpZ) hc
                      rcases hrec with ⟨hne, hlast, hprod, hall, hpw, hbd⟩
                      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
                      · simpa [List.getLast!] using hlast
                      · rw [hprod]; simp only [List.prod_cons]; ring
                      · intro q hq
                        rcases List.mem_cons.mp hq with rfl | hr
                        · exact ⟨hp3, hpZ⟩
                        · exact hall q hr
                      · rw [List.pairwise_cons] at hpw ⊢
                        refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
                        rcases List.mem_cons.mp hx with rfl | hr
                        · exact hltp
                        · exact lt_trans hltp (hpw.1 x hr)
                      · simp only [List.dropLast_cons_of_ne_nil (by simp : p2 :: rest2 ≠ []), List.map_cons, List.prod_cons]
                        have hstep_m : ((massAcc : ℝ) / (SW28 : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
                            ((ceilDiv (massAcc * ((p - 1 : ℕ) : ℤ)) ((p - 2 : ℕ) : ℤ) : ℤ) : ℝ) / (SW28 : ℝ) := by
                          have hcd := le_ceilDiv_real (massAcc * ((p - 1 : ℕ) : ℤ)) hp2_pos
                          push_cast at hcd
                          have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by lia)
                          have hp2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by lia)
                          rw [hp1, hp2] at hcd
                          rw [le_div_iff₀ SW28_real_pos]
                          calc ((massAcc : ℝ) / (SW28 : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) * (SW28 : ℝ)
                              = (massAcc : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) - 2) := by field_simp [SW28_real_pos.ne']
                            _ ≤ _ := hcd
                        have htail_nn : 0 ≤ ((p2 :: rest2).dropLast.map (fun x : ℕ => ((x : ℝ) - 1) / ((x : ℝ) - 2))).prod :=
                          List.prod_nonneg fun y hy => by
                            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
                            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hall q (List.dropLast_subset _ hq)).1
                            exact div_nonneg (by linarith) (by linarith)
                        calc ((massAcc : ℝ) / (SW28 : ℝ)) * ((((p : ℝ) - 1) / ((p : ℝ) - 2)) * _)
                            = (((massAcc : ℝ) / (SW28 : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) * _ := by ring
                          _ ≤ (((ceilDiv (massAcc * ((p - 1 : ℕ) : ℤ)) ((p - 2 : ℕ) : ℤ) : ℤ) : ℝ) / (SW28 : ℝ)) * _ :=
                              mul_le_mul_of_nonneg_right hstep_m htail_nn
                          _ ≤ (mass28 : ℝ) / (SW28 : ℝ) := hbd
                cases hcp : missingFactorHi28.checkPrimes
                    (fun p => (SwSci18.normPos (expPosHi20 c.zBin c.stepInv).1 (expPosHi20 c.zBin c.stepInv).2).ltNat p)
                    0 missPrimes 1 SW28 with
                | none => simp [hcp] at hmf
                | some res =>
                  rcases res with ⟨pLast, prodStop, mass28⟩
                  simp only [hcp] at hmf
                  split_ifs at hmf with hok
                  simp only [Option.some.injEq] at hmf
                  subst hmf
                  obtain ⟨_, hlast_eq, hprod_eq, hall, hpw, hbd⟩ := hcp_spec missPrimes 0 1 SW28 pLast prodStop mass28
                    SW28_pos.le (by intro h; lia) hcp
                  rw [div_self SW28_real_pos.ne', one_mul] at hbd
                  have hsplit : missPrimes = missPrimes.dropLast ++ [pLast] := by
                    rw [← hlast_eq]
                    have hgl : missPrimes.getLast! = missPrimes.getLast hmp_ne := by
                      cases missPrimes with | nil => contradiction | cons _ _ => rfl
                    rw [hgl, List.dropLast_append_getLast hmp_ne]
                  have hstop : Real.exp ((c.bNum : ℝ) / (c.bDen : ℝ)) ≤ (((missPrimes.dropLast.prod * pLast : ℕ) : ℝ)) ∨
                      zs < (pLast : ℝ) := by
                    simp only [Bool.or_eq_true] at hok
                    rcases hok with h1 | h2
                    · left
                      have heb := expPosHi20_sound hbDen_pos hb_mod
                      have hnorm := SwSci18.normPos_mem (expPosHi20 c.bNum c.bDen).1 (expPosHi20 c.bNum c.bDen).2 heb.2
                      have hle := hnorm.2.trans (SwSci18.leNat_sound hnorm.1 h1)
                      have hpeq : prodStop = missPrimes.dropLast.prod * pLast := by
                        rw [hprod_eq, one_mul]; conv_lhs => rw [hsplit]; simp
                      rwa [← hpeq]
                    · right
                      have hec := expPosHi20_sound hsi hcut_mod
                      have hnorm := SwSci18.normPos_mem (expPosHi20 cutoff c.stepInv).1 (expPosHi20 cutoff c.stepInv).2 hec.2
                      exact lt_of_le_of_lt hnorm.2 (SwSci18.ltNat_sound hnorm.1 h2)
                  have hmb := missing_factor_list_bound heven hN_pos hz2 hlogN missPrimes.dropLast pLast
                    (fun p hp => hall p (List.dropLast_subset _ hp))
                    (hall pLast (by rw [hsplit]; simp))
                    (hsplit ▸ (List.pairwise_cons.mp hpw).2)
                    (fun q hq h3 hqZ hql => hMissConsec hmp_ne q hq h3 hqZ (hlast_eq.symm ▸ hql))
                    hstop
                  exact hmb.trans hbd
              · -- Analytic branch (`missPrimes = []`)
                simp only [hmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmf
                set szHi := expNegHi22 c.zBin c.stepInv
                by_cases hsz : SW22 ≤ 2 * szHi
                · simp only [bleInt_eq, decide_eq_true hsz, ↓reduceIte] at hmf; exact absurd hmf (by simp)
                · simp only [bleInt_eq, decide_eq_false hsz, Bool.false_eq_true, ↓reduceIte] at hmf
                  set ratio := ceilDiv (szHi * SW22) (SW22 - 2 * szHi)
                  set bQ : RatQ := ⟨c.bNum, c.bDen⟩
                  set zQ : RatQ := ⟨c.zBin, c.stepInv⟩
                  set bz22 := ceilDiv ((bQ.div zQ).num * SW22) ((bQ.div zQ).den : ℤ)
                  set expo := mulHi22 bz22 ratio
                  by_cases hbig : SW22 * 4000 ≤ expo
                  · simp only [decide_eq_true hbig, ↓reduceIte] at hmf; exact absurd hmf (by simp)
                  · simp only [decide_eq_false hbig, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmf
                    subst hmf
                    have hzlog_gt : Real.log 2 < (c.zBin : ℝ) / (c.stepInv : ℝ) := by
                      have h2lt : (2 : ℝ) < Z := by
                        have hsz_le := expNegHi22_sound c.zBin hsi
                        have hhalf : Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) < 1 / 2 := by
                          have hlt22 : (2 * szHi : ℝ) < (SW22 : ℝ) := by exact_mod_cast (by lia : 2 * szHi < SW22)
                          have : (szHi : ℝ) / (SW22 : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ SW22_real_pos (by norm_num)]; linarith
                          exact lt_of_le_of_lt hsz_le this
                        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)] at hhalf
                        simpa [Z] using hhalf
                      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact h2lt
                    have hana := missing_factor_analytic_bound hN_pos (zs := zs) hzlog_gt hlogN
                    refine hana.trans ?_
                    have hsz_le := expNegHi22_sound c.zBin hsi
                    have hden_pos : (0 : ℤ) < SW22 - 2 * szHi := by lia
                    have hden_le : (SW22 - 2 * szHi : ℝ) / (SW22 : ℝ) ≤ 1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) := by
                      have : (SW22 - 2 * szHi : ℝ) / (SW22 : ℝ) = 1 - 2 * ((szHi : ℝ) / (SW22 : ℝ)) := by
                        field_simp [SW22_real_pos.ne']
                      linarith
                    have hratio_le : Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) /
                        (1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤ (ratio : ℝ) / (SW22 : ℝ) := by
                      have hcd := le_ceilDiv_real (szHi * SW22) hden_pos
                      push_cast at hcd
                      have h1m_pos : 0 < (SW22 - 2 * szHi : ℝ) / (SW22 : ℝ) :=
                        div_pos (by exact_mod_cast hden_pos) SW22_real_pos
                      calc Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) / (1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))))
                          ≤ ((szHi : ℝ) / (SW22 : ℝ)) / ((SW22 - 2 * szHi : ℝ) / (SW22 : ℝ)) :=
                            div_le_div₀ ((Real.exp_pos _).le.trans hsz_le) hsz_le h1m_pos hden_le
                        _ = ((szHi : ℝ) * (SW22 : ℝ) / ((SW22 : ℝ) - 2 * (szHi : ℝ))) / (SW22 : ℝ) := by
                            field_simp [SW22_real_pos.ne', (by exact_mod_cast hden_pos : (0 : ℝ) < (SW22 : ℝ) - 2 * (szHi : ℝ)).ne']
                        _ ≤ (ratio : ℝ) / (SW22 : ℝ) := div_le_div_of_nonneg_right hcd SW22_real_pos.le
                    have hbz_val : (bQ.div zQ).val = ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
                      rw [RatQ.div_val (show bQ.WF from hbDen_pos) (show zQ.WF from hsi)
                        (by dsimp [zQ]; exact Int.natCast_ne_zero.mpr hzBin_ne)]
                      simp [bQ, zQ, RatQ.val]
                    have hbz_wf : (bQ.div zQ).WF := RatQ.div_wf _ _
                    have hbz_le : ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.zBin : ℝ) / (c.stepInv : ℝ)) ≤
                        (bz22 : ℝ) / (SW22 : ℝ) := by
                      rw [← hbz_val]
                      have hcd := le_ceilDiv_real ((bQ.div zQ).num * SW22) (Int.natCast_pos.mpr hbz_wf)
                      push_cast at hcd
                      rw [le_div_iff₀ SW22_real_pos]
                      calc (bQ.div zQ).val * (SW22 : ℝ)
                          = ((bQ.div zQ).num : ℝ) * (SW22 : ℝ) / ((bQ.div zQ).den : ℝ) := by unfold RatQ.val; ring
                        _ ≤ (bz22 : ℝ) := hcd
                    have hbz_nn : 0 ≤ ((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
                      have hb_nn : 0 ≤ (c.bNum : ℝ) / (c.bDen : ℝ) := (Real.log_nonneg (by exact_mod_cast hN_pos)).trans hlogN
                      positivity
                    have hrat_nn : 0 ≤ Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) /
                        (1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ)))) := by
                      have : 0 < 1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) :=
                        lt_of_lt_of_le (div_pos (by exact_mod_cast hden_pos) SW22_real_pos) hden_le
                      positivity
                    have hexpo_le : (((c.bNum : ℝ) / (c.bDen : ℝ)) / ((c.zBin : ℝ) / (c.stepInv : ℝ))) *
                        (Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))) /
                          (1 - 2 * Real.exp (-((c.zBin : ℝ) / (c.stepInv : ℝ))))) ≤
                        (expo : ℝ) / (SW22 : ℝ) := by
                      unfold expo mulHi22
                      have hcd := le_ceilDiv_real (bz22 * ratio) SW22_pos
                      push_cast at hcd
                      calc _ ≤ ((bz22 : ℝ) / (SW22 : ℝ)) * ((ratio : ℝ) / (SW22 : ℝ)) :=
                            mul_le_mul hbz_le hratio_le hrat_nn (hbz_nn.trans hbz_le)
                        _ = ((bz22 : ℝ) * (ratio : ℝ) / (SW22 : ℝ)) / (SW22 : ℝ) := by ring
                        _ ≤ _ := div_le_div_of_nonneg_right hcd SW22_real_pos.le
                    have hexpo_nn : 0 ≤ expo := by
                      have : (0 : ℝ) ≤ (expo : ℝ) / (SW22 : ℝ) := (mul_nonneg hbz_nn hrat_nn).trans hexpo_le
                      have : (0 : ℝ) ≤ (expo : ℝ) := (div_nonneg_iff.mp this).elim And.left
                        (fun ⟨_, h⟩ => absurd SW22_real_pos (not_lt.mpr h))
                      exact_mod_cast this
                    have hexpo_cast : ((expo.toNat : ℕ) : ℝ) / (SW_PREC : ℝ) = (expo : ℝ) / (SW22 : ℝ) := by
                      rw [show (SW_PREC : ℝ) = (SW22 : ℝ) by exact_mod_cast SW_PREC_eq_SW22]
                      exact_mod_cast congrArg (· / (SW22 : ℝ)) (show ((expo.toNat : ℕ) : ℝ) = (expo : ℝ) by
                        exact_mod_cast Int.toNat_of_nonneg hexpo_nn)
                    refine (Real.exp_le_exp.mpr hexpo_le).trans ?_
                    rw [← hexpo_cast]
                    have hmod_expo : 16 * expo.toNat ≤ SW_PREC * 2 ^ 16 := by
                      have h1 : (expo.toNat : ℤ) < (SW_PREC : ℤ) * 4000 := by
                        rw [SW_PREC_eq_SW22, Int.toNat_of_nonneg hexpo_nn]; lia
                      have h2 : expo.toNat < SW_PREC * 4000 := by exact_mod_cast h1
                      lia
                    exact expPosHi28_sound SW_PREC_pos hmod_expo
        -- 3. Combine `surv28 * mf28` via `sieveVolume_ratio_split` and `mulHi28_sound`
        rw [sieveVolume_ratio_split heven hz2 hZzs]
        have hs_nn : 0 ≤ ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ Z < (p : ℝ)),
            (1 - (1 : ℝ) / ((p : ℝ) - 1)) :=
          Finset.prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
            have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
        have hm_nn : 0 ≤ ∏ p ∈ (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ p ∣ N ∧ Z < (p : ℝ)),
            ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          Finset.prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
            exact div_nonneg (by linarith) (by linarith)
        have hmul := mulHi28_sound hs_nn hm_nn hsurv_le hmf_le
        have hcd := le_ceilDiv_real (mulHi28 surv28 mf28) SW18_pos
        have hS28 : (SW28 : ℝ) = (SW18 : ℝ) * (SCALE : ℝ) := by
          rw [mul_comm]; exact_mod_cast SW28_eq_SCALE_mul_SW18
        calc _ ≤ (mulHi28 surv28 mf28 : ℝ) / (SW28 : ℝ) := hmul
          _ = ((mulHi28 surv28 mf28 : ℝ) / (SW18 : ℝ)) / (SCALE : ℝ) := by rw [hS28, div_div]
          _ ≤ (ceilDiv (mulHi28 surv28 mf28) SW18 : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right hcd SCALE_real_pos.le
          _ ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hchk) SCALE_real_pos.le

/-! ### Certified 28-Digit Rosser Gap DP Soundness (`runSwGapDp28_sound`) -/

/-- Exact elementary symmetric polynomial `e_r(g)` over a prime list `ps`. -/
def elemSymReal (g : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | p :: rest, r + 1 => elemSymReal g rest (r + 1) + g p * elemSymReal g rest r

theorem elemSymReal_nonneg {g : ℕ → ℝ} (ps : List ℕ) (hg : ∀ p ∈ ps, 0 ≤ g p) (r : ℕ) :
    0 ≤ elemSymReal g ps r := by
  induction ps generalizing r with
  | nil => cases r <;> simp [elemSymReal]
  | cons p rest ih =>
    cases r with
    | zero => simp [elemSymReal]
    | succ r =>
      unfold elemSymReal
      exact add_nonneg (ih (fun q hq => hg q (List.mem_cons_of_mem p hq)) (r + 1))
        (mul_nonneg (hg p (by simp)) (ih (fun q hq => hg q (List.mem_cons_of_mem p hq)) r))

theorem elemSymReal_eq_zero_of_gt {g : ℕ → ℝ} (ps : List ℕ) {r : ℕ} (hr : ps.length < r) :
    elemSymReal g ps r = 0 := by
  induction ps generalizing r with
  | nil => cases r with | zero => simp at hr | succ r => rfl
  | cons p rest ih =>
    cases r with
    | zero => simp at hr
    | succ r =>
      simp only [List.length_cons] at hr
      unfold elemSymReal
      rw [ih (by lia), ih (by lia), mul_zero, add_zero]

@[simp] theorem elemSymReal_zero (g : ℕ → ℝ) (ps : List ℕ) : elemSymReal g ps 0 = 1 := by
  cases ps <;> rfl

theorem elemSymReal_append (g : ℕ → ℝ) (l₁ l₂ : List ℕ) (r : ℕ) :
    elemSymReal g (l₁ ++ l₂) r =
      ∑ k ∈ Finset.range (r + 1), elemSymReal g l₁ k * elemSymReal g l₂ (r - k) := by
  induction l₁ generalizing r with
  | nil =>
    cases r with
    | zero => simp [elemSymReal]
    | succ r =>
      rw [Finset.sum_range_succ']
      simp [elemSymReal]
  | cons p rest ih =>
    cases r with
    | zero => simp [elemSymReal_zero]
    | succ r =>
      simp only [List.cons_append, elemSymReal, ih (r + 1), ih r]
      have hL1 : ∑ k ∈ Finset.range (r + 2), elemSymReal g rest k * elemSymReal g l₂ (r + 1 - k) =
          (∑ k ∈ Finset.range (r + 1), elemSymReal g rest (k + 1) * elemSymReal g l₂ (r + 1 - (k + 1))) +
          elemSymReal g rest 0 * elemSymReal g l₂ (r + 1 - 0) := Finset.sum_range_succ' _ (r + 1)
      have hR1 : ∑ k ∈ Finset.range (r + 2), elemSymReal g (p :: rest) k * elemSymReal g l₂ (r + 1 - k) =
          (∑ k ∈ Finset.range (r + 1), elemSymReal g (p :: rest) (k + 1) * elemSymReal g l₂ (r + 1 - (k + 1))) +
          elemSymReal g (p :: rest) 0 * elemSymReal g l₂ (r + 1 - 0) := Finset.sum_range_succ' _ (r + 1)
      rw [hL1, hR1]
      simp only [elemSymReal_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
      have hstep : (∑ k ∈ Finset.range (r + 1), elemSymReal g rest (k + 1) * elemSymReal g l₂ (r + 1 - (k + 1))) +
          ∑ k ∈ Finset.range (r + 1), g p * (elemSymReal g rest k * elemSymReal g l₂ (r - k)) =
          ∑ k ∈ Finset.range (r + 1), elemSymReal g (p :: rest) (k + 1) * elemSymReal g l₂ (r + 1 - (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Nat.succ_sub_succ_eq_sub, elemSymReal]; ring
      linarith

private lemma pow_add_ge_lin {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (n : ℕ) :
    s ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * x * s ^ n ≤ (s + x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (s + x) ^ (n + 1) * (s + x) = (s + x) ^ (n + 2) := (pow_succ (s + x) (n + 1)).symm
    rw [← hmul]
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hs hx)
    have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) * x ^ 2 * s ^ n := by positivity
    push_cast at h1 ⊢
    calc s ^ (n + 2) + ((n : ℝ) + 1 + 1) * x * s ^ (n + 1)
        ≤ (s ^ (n + 1) + ((n : ℝ) + 1) * x * s ^ n) * (s + x) := by
          have : (s ^ (n + 1) + ((n : ℝ) + 1) * x * s ^ n) * (s + x) -
              (s ^ (n + 2) + ((n : ℝ) + 1 + 1) * x * s ^ (n + 1)) =
              ((n : ℝ) + 1) * x ^ 2 * s ^ n := by rw [pow_succ s (n + 1), pow_succ s n]; ring
          linarith [show 0 ≤ ((n : ℝ) + 1) * x ^ 2 * s ^ n by positivity]
      _ ≤ (s + x) ^ (n + 1) * (s + x) := h1

theorem elemSymReal_le_pow_div_factorial {g : ℕ → ℝ} (ps : List ℕ) (hg : ∀ p ∈ ps, 0 ≤ g p) (r : ℕ) :
    elemSymReal g ps r ≤ ((ps.map g).sum) ^ r / (r.factorial : ℝ) := by
  induction ps generalizing r with
  | nil => cases r <;> simp [elemSymReal]
  | cons p rest ih =>
    cases r with
    | zero => simp [elemSymReal]
    | succ r =>
      unfold elemSymReal
      have hgp : 0 ≤ g p := hg p (by simp)
      have hrest : ∀ q ∈ rest, 0 ≤ g q := fun q hq => hg q (List.mem_cons_of_mem p hq)
      set S := (rest.map g).sum
      have hS0 : 0 ≤ S := List.sum_nonneg fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hrest q hq
      have h1 := ih hrest (r + 1)
      have h2 := ih hrest r
      have hfac : (((r + 1).factorial : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_pos : (0 : ℝ) < (((r + 1).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      simp only [List.map_cons, List.sum_cons]
      calc elemSymReal g rest (r + 1) + g p * elemSymReal g rest r
          ≤ S ^ (r + 1) / (((r + 1).factorial : ℕ) : ℝ) + g p * (S ^ r / (r.factorial : ℝ)) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 hgp)
        _ = (S ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * g p * S ^ r) / (((r + 1).factorial : ℕ) : ℝ) := by
            rw [hfac]; field_simp [hrf_pos.ne', (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0)]
        _ ≤ (S + g p) ^ (r + 1) / (((r + 1).factorial : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (pow_add_ge_lin hS0 hgp r) hfac_pos.le
        _ = (g p + S) ^ (r + 1) / (((r + 1).factorial : ℕ) : ℝ) := by rw [add_comm]

private lemma swMinCap_ge_one {side r cost : ℕ} (hr : 1 ≤ r) (_hc : 0 < cost) :
    r * cost ≤ swMinCap side r cost := by
  unfold swMinCap
  split_ifs with h0 h1
  · have h : r ≤ 2 * ((r - 1) / 2) + 3 := by lia
    nlinarith
  · have hr1 : r = 1 := by simpa using h1
    subst hr1; simp
  · have h : r ≤ 2 * ((r - 2) / 2) + 4 := by lia
    nlinarith

private lemma prod_one_sub_le_one {g : ℕ → ℝ} (tl : List ℕ) (htl : ∀ q ∈ tl, 0 ≤ g q ∧ g q < 1) :
    (tl.map (fun q => 1 - g q)).prod ≤ 1 := by
  induction tl with
  | nil => simp
  | cons q t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hq := htl q (by simp)
    have ht1 := ih (fun x hx => htl x (List.mem_cons_of_mem q hx))
    have ht0 : 0 ≤ (t.map (fun q => 1 - g q)).prod := List.prod_nonneg fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; linarith [(htl y (List.mem_cons_of_mem q hy)).2]
    nlinarith

/-- Exact single-bin Rosser expectation-gap transition bound matching `swAddGapBin28`! -/
theorem rosserExpectedGap_sameCost_le {g : ℕ → ℝ} {c : ℕ} (hc : 0 < c)
    (ps : List ℕ) (rest : List (ℕ × ℕ))
    (hps : ∀ p ∈ ps, 0 ≤ g p ∧ g p < 1)
    (hrest : ∀ q ∈ rest, 0 ≤ g q.1 ∧ g q.1 < 1) :
    let tp0 := (rosserExpectedGap g rest).1
    let tm0 := (rosserExpectedGap g rest).2
    let S := (ps.map (fun p => 1 - g p)).prod
    let e := rosserExpectedGap g (ps.map (fun p => (p, c)) ++ rest)
    (∀ k, e.1 k ≤ (1 / S) * (tp0 k + ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal g ps r *
      ((if swMinCap 0 r c ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * c) else 0) +
       (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k ∧ k < (r + 2) * c + 1 then 1 else 0)))) ∧
    (∀ k, e.2 k ≤ (1 / S) * (tm0 k + ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal g ps r *
      ((if swMinCap 1 r c ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * c) else 0) +
       (if r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k ∧ k < (r + 2) * c + 1 then 1 else 0)))) := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    have hgp := hps p (by simp)
    have htl := fun q hq => hps q (List.mem_cons_of_mem p hq)
    obtain ⟨ih0, ih1⟩ := ih htl
    have h1m : 0 < 1 - g p := by linarith [hgp.2]
    set tp0 := (rosserExpectedGap g rest).1
    set tm0 := (rosserExpectedGap g rest).2
    have hnn0 := rosserExpectedGap_nonneg rest hrest
    set Stl := (tl.map (fun q => 1 - g q)).prod
    have hStl_pos : 0 < Stl := List.prod_pos fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; linarith [(htl q hq).2]
    have hStl_le1 : Stl ≤ 1 := prod_one_sub_le_one tl htl
    have hS_eq : ((p :: tl).map (fun q => 1 - g q)).prod = (1 - g p) * Stl := by simp [Stl]
    have he_nn : ∀ r, 0 ≤ elemSymReal g tl r := fun r => elemSymReal_nonneg tl (fun q hq => (htl q hq).1) r
    have he_zero : elemSymReal g tl (tl.length + 1) = 0 := elemSymReal_eq_zero_of_gt tl (by lia)
    -- Index-shift helper for `r ∈ Icc 1 (tl.length + 1)`
    have hsplit_sum : ∀ (F : ℕ → ℝ),
        ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g (p :: tl) r * F r =
          (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F r) +
          g p * F 1 +
          g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F (r + 1) := by
      intro F
      have hIcc1 : Finset.Icc 1 (tl.length + 1) = insert (tl.length + 1) (Finset.Icc 1 tl.length) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hterm : ∀ r ∈ Finset.Icc 1 (tl.length + 1),
          elemSymReal g (p :: tl) r * F r =
          elemSymReal g tl r * F r + g p * (elemSymReal g tl (r - 1) * F r) := fun r hr => by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
        simp only [elemSymReal, Nat.add_sub_cancel]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g tl r * F r =
          ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F r := by
        rw [hIcc1, Finset.sum_insert (by simp), he_zero, zero_mul, zero_add]
      have h2 : ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g tl (r - 1) * F r =
          F 1 + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F (r + 1) := by
        have hIcc0 : Finset.Icc 1 (tl.length + 1) = insert 1 ((Finset.Icc 1 tl.length).image (· + 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hr1 : r = 1
            · left; exact hr1
            · right; exact ⟨r - 1, ⟨by lia, by lia⟩, by lia⟩
          · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> lia
        rw [hIcc0, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; lia)]
        simp only [Nat.sub_self, elemSymReal_zero, one_mul, Nat.add_sub_cancel]
      rw [h1, h2]; ring
    dsimp only
    simp only [List.map_cons, List.cons_append, rosserExpectedGap, List.length_cons]
    constructor
    · -- Side 0 (`tp`)
      intro k
      let F0 : ℕ → ℝ := fun r =>
        (if swMinCap 0 r c ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * c) else 0) +
        (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k ∧ k < (r + 2) * c + 1 then 1 else 0)
      let F1 : ℕ → ℝ := fun r =>
        (if swMinCap 1 r c ≤ k - c then (if r % 2 = 1 then tp0 else tm0) (k - c - r * c) else 0) +
        (if r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k - c ∧ k - c < (r + 2) * c + 1 then 1 else 0)
      change (if c ≤ k ∧ 3 * c < k then _ else _) ≤
        1 / ((1 - g p) * Stl) * (tp0 k + ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g (p :: tl) r * F0 r)
      rw [hsplit_sum F0]
      split_ifs with hacc
      · -- Accepted (`3 * c < k`)
        have hF0_1 : F0 1 = tm0 (k - c) := by
          rcases hacc with ⟨_, h3c⟩
          have hm1 : swMinCap 0 1 c = 3 * c + 1 := by simp [swMinCap]
          have hk1 : swMinCap 0 1 c ≤ k := by rw [hm1]; lia
          have hnot : ¬ k ≤ 3 * c := by lia
          simp [F0, hk1, hnot]
        have hF1_le : ∀ r ∈ Finset.Icc 1 tl.length, F1 r ≤ F0 (r + 1) := by
          intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          dsimp [F1, F0]
          have hsub : k - c - r * c = k - (r + 1) * c := by rw [add_mul, one_mul, Nat.sub_sub, add_comm]
          have hA : (if swMinCap 1 r c ≤ k - c then (if r % 2 = 1 then tp0 else tm0) (k - c - r * c) else 0) ≤
              (if swMinCap 0 (r + 1) c ≤ k then (if (r + 1) % 2 = 1 then tm0 else tp0) (k - (r + 1) * c) else 0) := by
            have hcap_iff : swMinCap 1 r c ≤ k - c ↔ swMinCap 0 (r + 1) c ≤ k := by
              unfold swMinCap
              rcases hacc with ⟨_, h3c⟩
              by_cases hr_eq1 : r = 1
              · subst hr_eq1; simp; lia
              · have h1 : (r == 1) = false := beq_false_of_ne hr_eq1
                simp only [h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.add_sub_cancel]
                have hadd : (2 * ((r - 2) / 2) + 4) * c + 1 + c = (2 * (r / 2) + 3) * c + 1 := by
                  have : 2 * ((r - 2) / 2) + 5 = 2 * (r / 2) + 3 := by lia
                  nlinarith
                lia
            by_cases hcond : swMinCap 1 r c ≤ k - c
            · have hcond' : swMinCap 0 (r + 1) c ≤ k := hcap_iff.mp hcond
              simp only [hcond, hcond', ↓reduceIte, hsub]
              by_cases hodd : r % 2 = 1
              · have hev : (r + 1) % 2 ≠ 1 := by lia
                simp [hodd, hev]
              · have hodd' : (r + 1) % 2 = 1 := by lia
                simp [hodd, hodd']
            · have hcond' : ¬ swMinCap 0 (r + 1) c ≤ k := fun h => hcond (hcap_iff.mpr h)
              simp [hcond, hcond']
          have hB : (if r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k - c ∧ k - c < (r + 2) * c + 1 then (1 : ℝ) else 0) ≤
              (if (r + 1) % 2 = 1 ∧ (if r + 1 = 1 then 0 else swMinCap 0 (r + 1 - 1) c) ≤ k ∧ k < (r + 1 + 2) * c + 1 then 1 else 0) := by
            by_cases h1 : r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k - c ∧ k - c < (r + 2) * c + 1
            · have h2 : (r + 1) % 2 = 1 ∧ (if r + 1 = 1 then 0 else swMinCap 0 (r + 1 - 1) c) ≤ k ∧ k < (r + 1 + 2) * c + 1 := by
                rcases h1 with ⟨hev, hle, hlt⟩
                have hck : c ≤ k := hacc.1
                refine ⟨by lia, ?_, by lia⟩
                simp only [show r + 1 ≠ 1 by lia, ↓reduceIte, Nat.add_sub_cancel]
                have hr2 : 2 ≤ r := by lia
                unfold swMinCap at hle ⊢
                by_cases hr2eq : r = 2
                · subst hr2eq; simp at hle ⊢; lia
                · have hne : (r - 1 == 1) = false := beq_false_of_ne (by lia)
                  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hle
                  have hle' : (2 * ((r - 1 - 2) / 2) + 4) * c + 1 + c ≤ k := by lia
                  have h2eq : 2 * ((r - 1 - 2) / 2) + 4 + 1 = 2 * ((r - 1) / 2) + 3 := by lia
                  have hmul : (2 * ((r - 1 - 2) / 2) + 4) * c + 1 + c = (2 * ((r - 1) / 2) + 3) * c + 1 := by nlinarith
                  lia
              simp only [h1, h2, le_refl]
            · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
          exact add_le_add hA hB
        have hstep : (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).1 k +
            g p * (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).2 (k - c) ≤
            (1 / Stl) * (tp0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
              g p * F0 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1)) := by
          have h0 := ih0 k
          have h1 := ih1 (k - c)
          have hsum_le : ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F1 r ≤
              ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1) :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hF1_le r hr) (he_nn r)
          calc _ ≤ (1 / Stl) * (tp0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
                  g p * ((1 / Stl) * (tm0 (k - c) + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F1 r)) :=
                add_le_add h0 (mul_le_mul_of_nonneg_left h1 hgp.1)
            _ = (1 / Stl) * (tp0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
                  g p * F0 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F1 r) := by
                rw [hF0_1]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hgp.1]) (by positivity)
        rw [div_le_iff₀ h1m]
        have heq : 1 / ((1 - g p) * Stl) *
            (tp0 k + ((∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) + g p * F0 1 +
              g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1))) * (1 - g p) =
            (1 / Stl) * (tp0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
              g p * F0 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1)) := by
          field_simp [h1m.ne', hStl_pos.ne']; ring
        rw [heq]; exact hstep
      · -- Rejected (`k ≤ 3 * c`)
        have hk3 : k ≤ 3 * c := by lia
        have hF0_1 : 1 ≤ F0 1 := by
          have h0 : 0 ≤ (if swMinCap 0 1 c ≤ k then tm0 (k - c) else 0) := by
            split_ifs
            · exact hnn0.2 _
            · exact le_rfl
          simp [F0, hk3]
          linarith
        have hF0_nn : ∀ r, 0 ≤ F0 r := fun r => by
          dsimp [F0]
          refine add_nonneg ?_ ?_
          · split_ifs; exact hnn0.2 _; exact hnn0.1 _; exact le_rfl
          · split_ifs <;> norm_num
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1) :=
          Finset.sum_nonneg fun r _ => mul_nonneg (he_nn r) (hF0_nn (r + 1))
        have hgp_le : g p ≤ (1 / Stl) * (g p * F0 1) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hStl_pos]
          nlinarith [hgp.1, hStl_le1, hF0_1]
        have h0 := ih0 k
        rw [div_le_iff₀ h1m]
        have heq : 1 / ((1 - g p) * Stl) *
            (tp0 k + ((∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) + g p * F0 1 +
              g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1))) * (1 - g p) =
            (1 / Stl) * (tp0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 r) +
            (1 / Stl) * (g p * F0 1) +
            (1 / Stl) * (g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1)) := by
          field_simp [h1m.ne', hStl_pos.ne']; ring
        rw [heq]
        have h3nn : 0 ≤ (1 / Stl) * (g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * F0 (r + 1)) :=
          mul_nonneg (by positivity) (mul_nonneg hgp.1 hsum_nn)
        linarith
    · -- Side 1 (`tm`)
      intro k
      let G1 : ℕ → ℝ := fun r =>
        (if swMinCap 1 r c ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * c) else 0) +
        (if r % 2 = 0 ∧ swMinCap 1 (r - 1) c ≤ k ∧ k < (r + 2) * c + 1 then 1 else 0)
      let G0 : ℕ → ℝ := fun r =>
        (if swMinCap 0 r c ≤ k - c then (if r % 2 = 1 then tm0 else tp0) (k - c - r * c) else 0) +
        (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k - c ∧ k - c < (r + 2) * c + 1 then 1 else 0)
      change (if c ≤ k then _ else _) ≤
        1 / ((1 - g p) * Stl) * (tm0 k + ∑ r ∈ Finset.Icc 1 (tl.length + 1), elemSymReal g (p :: tl) r * G1 r)
      rw [hsplit_sum G1]
      have hG1_nn : ∀ r, 0 ≤ G1 r := fun r => by
        dsimp [G1]
        refine add_nonneg ?_ ?_
        · split_ifs; exact hnn0.1 _; exact hnn0.2 _; exact le_rfl
        · split_ifs <;> norm_num
      split_ifs with hacc
      · -- Accepted (`c ≤ k`)
        have hG1_1 : G1 1 = tp0 (k - c) := by
          have hm1 : swMinCap 1 1 c = c := by unfold swMinCap; simp
          simp [G1, hm1, hacc]
        have hG0_le : ∀ r ∈ Finset.Icc 1 tl.length, G0 r ≤ G1 (r + 1) := by
          intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          dsimp [G0, G1]
          have hsub : k - c - r * c = k - (r + 1) * c := by rw [add_mul, one_mul, Nat.sub_sub, add_comm]
          have hA : (if swMinCap 0 r c ≤ k - c then (if r % 2 = 1 then tm0 else tp0) (k - c - r * c) else 0) ≤
              (if swMinCap 1 (r + 1) c ≤ k then (if (r + 1) % 2 = 1 then tp0 else tm0) (k - (r + 1) * c) else 0) := by
            have hcap_iff : swMinCap 0 r c ≤ k - c ↔ swMinCap 1 (r + 1) c ≤ k := by
              unfold swMinCap
              have hne : (r + 1 == 1) = false := beq_false_of_ne (by lia)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
              have hadd : (2 * ((r - 1) / 2) + 3) * c + 1 + c = (2 * ((r + 1 - 2) / 2) + 4) * c + 1 := by
                have : (r - 1) / 2 = (r + 1 - 2) / 2 := by lia
                rw [this]; ring
              lia
            by_cases hcond : swMinCap 0 r c ≤ k - c
            · have hcond' : swMinCap 1 (r + 1) c ≤ k := hcap_iff.mp hcond
              simp only [hcond, hcond', ↓reduceIte, hsub]
              by_cases hodd : r % 2 = 1
              · have hev : (r + 1) % 2 ≠ 1 := by lia
                simp [hodd, hev]
              · have hodd' : (r + 1) % 2 = 1 := by lia
                simp [hodd, hodd']
            · have hcond' : ¬ swMinCap 1 (r + 1) c ≤ k := fun h => hcond (hcap_iff.mpr h)
              simp [hcond, hcond']
          have hB : (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k - c ∧ k - c < (r + 2) * c + 1 then (1 : ℝ) else 0) ≤
              (if (r + 1) % 2 = 0 ∧ swMinCap 1 (r + 1 - 1) c ≤ k ∧ k < (r + 1 + 2) * c + 1 then 1 else 0) := by
            by_cases h1 : r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) c) ≤ k - c ∧ k - c < (r + 2) * c + 1
            · have h2 : (r + 1) % 2 = 0 ∧ swMinCap 1 (r + 1 - 1) c ≤ k ∧ k < (r + 1 + 2) * c + 1 := by
                rcases h1 with ⟨hodd, hle, hlt⟩
                refine ⟨by lia, ?_, by lia⟩
                rw [Nat.add_sub_cancel]
                by_cases hr1eq : r = 1
                · subst hr1eq; unfold swMinCap; simp; exact hacc
                · simp only [hr1eq, ↓reduceIte] at hle
                  unfold swMinCap at hle ⊢
                  have hne : (r == 1) = false := beq_false_of_ne hr1eq
                  simp only [hne, Bool.false_eq_true, ↓reduceIte]
                  have hle' : (2 * ((r - 1 - 1) / 2) + 3) * c + 1 + c ≤ k := by lia
                  have h2eq : 2 * ((r - 1 - 1) / 2) + 3 + 1 = 2 * ((r - 2) / 2) + 4 := by lia
                  have hmul : (2 * ((r - 1 - 1) / 2) + 3) * c + 1 + c = (2 * ((r - 2) / 2) + 4) * c + 1 := by nlinarith
                  lia
              simp only [h1, h2, le_refl]
            · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
          exact add_le_add hA hB
        have hstep : (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).2 k +
            g p * (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).1 (k - c) ≤
            (1 / Stl) * (tm0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
              g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1)) := by
          have h1 := ih1 k
          have h0 := ih0 (k - c)
          have hsum_le : ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G0 r ≤
              ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1) :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hG0_le r hr) (he_nn r)
          calc _ ≤ (1 / Stl) * (tm0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
                  g p * ((1 / Stl) * (tp0 (k - c) + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G0 r)) :=
                add_le_add h1 (mul_le_mul_of_nonneg_left h0 hgp.1)
            _ = (1 / Stl) * (tm0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
                  g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G0 r) := by
                rw [hG1_1]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hgp.1]) (by positivity)
        rw [div_le_iff₀ h1m]
        have heq : 1 / ((1 - g p) * Stl) *
            (tm0 k + ((∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) + g p * G1 1 +
              g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1))) * (1 - g p) =
            (1 / Stl) * (tm0 k + (∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
              g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1)) := by
          field_simp [h1m.ne', hStl_pos.ne']; ring
        rw [heq]; exact hstep
      · -- Rejected (`k < c`): `tm_tl k ≤ tm_tl k / (1 - g p)` and extra terms are `≥ 0`
        have h1 := ih1 k
        have hbase_nn : 0 ≤ tm0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r :=
          add_nonneg (hnn0.2 k) (Finset.sum_nonneg fun r _ => mul_nonneg (he_nn r) (hG1_nn r))
        have hextra_nn : 0 ≤ g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1) :=
          add_nonneg (mul_nonneg hgp.1 (hG1_nn 1))
            (mul_nonneg hgp.1 (Finset.sum_nonneg fun r _ => mul_nonneg (he_nn r) (hG1_nn (r + 1))))
        have h1m_le1 : 1 - g p ≤ 1 := by linarith [hgp.1]
        have hinv_ge : 1 / Stl ≤ 1 / ((1 - g p) * Stl) :=
          one_div_le_one_div_of_le (mul_pos h1m hStl_pos) (by nlinarith)
        calc (rosserExpectedGap g (tl.map (fun q => (q, c)) ++ rest)).2 k
            ≤ (1 / Stl) * (tm0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) := h1
          _ ≤ (1 / ((1 - g p) * Stl)) * (tm0 k + ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) :=
              mul_le_mul_of_nonneg_right hinv_ge hbase_nn
          _ ≤ (1 / ((1 - g p) * Stl)) * (tm0 k + ((∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 r) +
                g p * G1 1 + g p * ∑ r ∈ Finset.Icc 1 tl.length, elemSymReal g tl r * G1 (r + 1))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Soundness of `exactElemTail28`: every `r`-th coefficient encloses `elemSymReal (fun p => 1/(p-1)) ps r`. -/
theorem exactElemTail28_sound {ps : List ℕ} (hps : ∀ p ∈ ps, 2 ≤ p) (rMax : ℕ) :
    (exactElemTail28 ps rMax).length = min rMax ps.length ∧
    ∀ i (hi : i < (exactElemTail28 ps rMax).length),
      elemSymReal (fun p => 1 / ((p : ℝ) - 1)) ps (i + 1) ≤
        ((exactElemTail28 ps rMax)[i] : ℝ) / (SW28 : ℝ) := by
  unfold exactElemTail28
  by_cases hz : rMax = 0 ∨ ps.isEmpty
  · have hcond : (rMax == 0 || ps.isEmpty) = true := by
      rcases hz with rfl | h
      · simp
      · simp [h]
    simp only [hcond, ↓reduceIte, List.length_nil]
    refine ⟨?_, fun i hi => by simp at hi⟩
    rcases hz with rfl | h
    · simp
    · cases ps with
      | nil => simp
      | cons _ _ => simp at h
  · push Not at hz
    rcases hz with ⟨hr0, hne⟩
    have hcond : (rMax == 0 || ps.isEmpty) = false := by
      simp [beq_false_of_ne hr0, Bool.eq_false_iff.mpr hne]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    set m := min rMax ps.length
    have hfold : ∀ (l : List ℕ) (acc : List ℤ),
        (∀ p ∈ l, 2 ≤ p) →
        ∀ (hlen : acc.length = m + 1),
        ∀ (prev : List ℕ), (∀ p ∈ prev, 2 ≤ p) →
        (∀ k (hk : k < m + 1), elemSymReal (fun p => 1 / ((p : ℝ) - 1)) prev k ≤ (acc[k]'(hlen ▸ hk) : ℝ) / (SW28 : ℝ)) →
        let res := l.foldl (fun coeffs p =>
          let prevs := (0 : ℤ) :: coeffs.take (coeffs.length - 1)
          (coeffs.zip prevs).map fun (c, pr) => c + ceilDiv pr ((p - 1 : ℕ) : ℤ)) acc
        ∃ hrl : res.length = m + 1,
        ∀ k (hk : k < m + 1),
          elemSymReal (fun p => 1 / ((p : ℝ) - 1)) (l.reverse ++ prev) k ≤ (res[k]'(hrl ▸ hk) : ℝ) / (SW28 : ℝ) := by
      intro l
      induction l with
      | nil => intro acc _ hlen prev _ hbd; exact ⟨hlen, hbd⟩
      | cons p rest ih =>
        intro acc hl hlen prev hprev hbd
        simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        have hp2 : 2 ≤ p := hl p (by simp)
        set acc' := (acc.zip ((0 : ℤ) :: acc.take (acc.length - 1))).map fun (c, pr) =>
          c + ceilDiv pr ((p - 1 : ℕ) : ℤ)
        have hlen' : acc'.length = m + 1 := by
          dsimp [acc']; rw [List.length_map, List.length_zip, List.length_cons, List.length_take, hlen]; lia
        apply ih acc' (fun q hq => hl q (List.mem_cons_of_mem p hq)) hlen' (p :: prev)
          (fun q hq => by rcases List.mem_cons.mp hq with rfl | h; exact hp2; exact hprev q h)
        intro k hk
        dsimp [acc']
        rw [List.getElem_map, List.getElem_zip]
        cases k with
        | zero =>
          have h0 : ceilDiv 0 ((p - 1 : ℕ) : ℤ) = 0 := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : p - 1 ≠ 0)
            rw [hd]; unfold ceilDiv
            have : ((0 : ℕ) + (d : ℤ)) / ((d : ℤ) + 1) = 0 := Int.ediv_eq_zero_of_lt (by lia) (by lia)
            simpa using this
          simp only [List.getElem_cons_zero, h0, add_zero, elemSymReal_zero]
          simpa [elemSymReal_zero] using hbd 0 (by lia)
        | succ k =>
          simp only [List.getElem_cons_succ, List.getElem_take]
          unfold elemSymReal
          have h1 := hbd (k + 1) hk
          have h2 := hbd k (by lia)
          have hpm_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by lia
          have hcd := le_ceilDiv_real (acc[k]'(by lia)) hpm_pos
          have hp1R : (((p - 1 : ℕ) : ℤ) : ℝ) = (p : ℝ) - 1 := by
            rw [Int.cast_natCast, Nat.cast_sub (by lia), Nat.cast_one]
          rw [hp1R] at hcd
          have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          push_cast
          rw [add_div]
          refine add_le_add h1 ?_
          calc (1 / ((p : ℝ) - 1)) * elemSymReal (fun p => 1 / ((p : ℝ) - 1)) prev k
              ≤ (1 / ((p : ℝ) - 1)) * ((acc[k]'(by lia) : ℝ) / (SW28 : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = ((acc[k]'(by lia) : ℝ) / ((p : ℝ) - 1)) / (SW28 : ℝ) := by ring
            _ ≤ (ceilDiv (acc[k]'(by lia)) ((p - 1 : ℕ) : ℤ) : ℝ) / (SW28 : ℝ) :=
                div_le_div_of_nonneg_right hcd SW28_real_pos.le
    have hinit : ∀ k (hk : k < m + 1),
        elemSymReal (fun p => 1 / ((p : ℝ) - 1)) [] k ≤
          (((SW28 :: List.replicate m 0)[k]'(by simp; lia) : ℤ) : ℝ) / (SW28 : ℝ) := by
      intro k hk
      cases k with
      | zero => simp [elemSymReal, SW28_real_pos.ne']
      | succ k => simp [elemSymReal]
    have hres := hfold ps (SW28 :: List.replicate m 0) hps (by simp) [] (by simp) hinit
    -- Note `elemSymReal` is permutation-invariant (specifically `ps.reverse` gives same value as `ps`)!
    have hrev : ∀ (l : List ℕ) (r : ℕ), elemSymReal (fun p => 1 / ((p : ℝ) - 1)) l.reverse r =
        elemSymReal (fun p => 1 / ((p : ℝ) - 1)) l r := by
      intro l
      induction l with
      | nil => intro r; simp
      | cons p t ih =>
        intro r
        rw [List.reverse_cons, elemSymReal_append]
        cases r with
        | zero => simp [elemSymReal]
        | succ r =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hvan : ∀ k ∈ Finset.range r, elemSymReal (fun p => 1 / ((p : ℝ) - 1)) [p] (r + 1 - k) = 0 := by
            intro k hk
            exact elemSymReal_eq_zero_of_gt [p] (by simp only [List.length_singleton]; have := Finset.mem_range.mp hk; lia)
          rw [Finset.sum_eq_zero (fun k hk => by rw [hvan k hk, mul_zero]), zero_add, Nat.sub_self,
            show r + 1 - r = 1 by lia]
          simp only [elemSymReal, ih (r + 1), ih r, mul_one, zero_add]
          ring
    rcases hres with ⟨hlen, hbd⟩
    refine ⟨by rw [List.length_drop, hlen]; lia, fun i hi => ?_⟩
    simp only [List.getElem_drop, Nat.add_comm 1 i]
    have h1 := hbd (i + 1) (by rw [List.length_drop, hlen] at hi; lia)
    rw [List.append_nil, hrev ps (i + 1)] at h1
    exact h1

/-- Soundness of `swBinElemCoeffs28`: `r`-th entry encloses `mass^r / r!`. -/
theorem swBinElemCoeffs28_sound {mass : ℝ} {massHi28 : ℤ} (hm0 : 0 ≤ mass)
    (hm : mass ≤ (massHi28 : ℝ) / (SW28 : ℝ)) (rMax : ℕ) :
    (rMax = 0 ∨ massHi28 ≤ 0 → swBinElemCoeffs28 massHi28 rMax = []) ∧
    (0 < rMax → 0 < massHi28 →
      ∃ hlen : (swBinElemCoeffs28 massHi28 rMax).length = rMax,
      ∀ i (hi : i < rMax),
        mass ^ (i + 1) / ((i + 1).factorial : ℝ) ≤
          ((swBinElemCoeffs28 massHi28 rMax)[i]'(by rw [hlen]; exact hi) : ℝ) / (SW28 : ℝ)) := by
  constructor
  · rintro (rfl | hle)
    · unfold swBinElemCoeffs28; simp
    · unfold swBinElemCoeffs28; simp [bleInt_eq, hle]
  · intro hr0 hmpos
    unfold swBinElemCoeffs28
    have hfl : (rMax == 0 || bleInt massHi28 0) = false := by
      simp [beq_false_of_ne hr0.ne', decide_eq_false (by lia : ¬ massHi28 ≤ 0)]
    simp only [hfl, Bool.false_eq_true, ↓reduceIte]
    have hgo : ∀ (f r : ℕ) (topPrev : ℤ) (acc : List ℤ),
        1 ≤ r →
        mass ^ (r - 1) / ((r - 1).factorial : ℝ) ≤ (topPrev : ℝ) / (SW28 : ℝ) →
        ∀ (hlen : acc.length = r - 1),
        (∀ i (hi : i < r - 1), mass ^ (i + 1) / ((i + 1).factorial : ℝ) ≤
          (acc.reverse[i]'(by rw [List.length_reverse, hlen]; exact hi) : ℝ) / (SW28 : ℝ)) →
        ∃ hgl : (swBinElemCoeffs28.go massHi28 f r topPrev acc).length = r - 1 + f,
        ∀ i (hi : i < r - 1 + f), mass ^ (i + 1) / ((i + 1).factorial : ℝ) ≤
          ((swBinElemCoeffs28.go massHi28 f r topPrev acc)[i]'(hgl ▸ hi) : ℝ) / (SW28 : ℝ) := by
      intro f
      induction f with
      | zero =>
        intro r topPrev acc _ _ hlen hacc
        refine ⟨by simp [swBinElemCoeffs28.go, hlen], fun i hi => by simpa [swBinElemCoeffs28.go] using hacc i hi⟩
      | succ f ih =>
        intro r topPrev acc hr1 hprev hlen hacc
        unfold swBinElemCoeffs28.go
        set topR := ceilDiv (topPrev * massHi28) (SW28 * (r : ℤ))
        have htopR : mass ^ r / (r.factorial : ℝ) ≤ (topR : ℝ) / (SW28 : ℝ) := by
          have hr_pos : (0 : ℤ) < (r : ℤ) := by lia
          have hcd := le_ceilDiv_real (topPrev * massHi28) (mul_pos SW28_pos hr_pos)
          push_cast at hcd
          have hprev_nn : 0 ≤ mass ^ (r - 1) / ((r - 1).factorial : ℝ) := by positivity
          have hr_sub : r = (r - 1) + 1 := by lia
          have hpow_eq : mass ^ r / (r.factorial : ℝ) = (mass ^ (r - 1) / ((r - 1).factorial : ℝ)) * (mass / (r : ℝ)) := by
            conv_lhs => rw [hr_sub, pow_succ, Nat.factorial_succ]
            push_cast; rw [show ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) by rw [← Nat.cast_add_one, ← hr_sub]]
            ring
          rw [hpow_eq]
          calc _ ≤ ((topPrev : ℝ) / (SW28 : ℝ)) * (((massHi28 : ℝ) / (SW28 : ℝ)) / (r : ℝ)) :=
                mul_le_mul hprev (div_le_div_of_nonneg_right hm (Nat.cast_nonneg r))
                  (by positivity) (hprev_nn.trans hprev)
            _ = ((topPrev : ℝ) * (massHi28 : ℝ) / ((SW28 : ℝ) * (r : ℝ))) / (SW28 : ℝ) := by ring
            _ ≤ (topR : ℝ) / (SW28 : ℝ) := div_le_div_of_nonneg_right hcd SW28_real_pos.le
        have hstep := ih (r + 1) topR (topR :: acc) (by lia) (by simpa using htopR) (by simp; lia) (fun i hi => by
          simp only [List.reverse_cons]
          by_cases hlt : i < r - 1
          · rw [List.getElem_append_left (by rw [List.length_reverse]; lia)]
            exact hacc i hlt
          · have heq : i = r - 1 := by lia
            subst heq
            rw [List.getElem_append_right (by rw [List.length_reverse]; lia)]
            simp only [List.length_reverse, hlen, Nat.sub_self, List.getElem_singleton]
            rwa [show r - 1 + 1 = r by lia])
        obtain ⟨hgl, hgb⟩ := hstep
        have hidx : r + f = r - 1 + (f + 1) := by lia
        exact ⟨hgl.trans hidx, fun i hi => hgb i (by lia)⟩
    have h0 := hgo rMax 1 SW28 [] le_rfl (by simp [SW28_real_pos.ne']) rfl (fun i hi => by simp at hi)
    simpa using h0

/-- Soundness of `convolveElem28`: encloses `elemSymReal g (small ++ rest)` for `r = 1 .. rMax`! -/
theorem convolveElem28_sound {g : ℕ → ℝ} {psS psR : List ℕ}
    (hS : ∀ p ∈ psS, 0 ≤ g p) (hR : ∀ p ∈ psR, 0 ≤ g p)
    {sTail rTail : List ℤ} {rMax : ℕ}
    (hsLen : sTail.length = min rMax psS.length)
    (hsBd : ∀ i (hi : i < sTail.length), elemSymReal g psS (i + 1) ≤ (sTail[i] : ℝ) / (SW28 : ℝ))
    (hrBd : ∀ r, 1 ≤ r → r ≤ rMax → elemSymReal g psR r ≤ (if h : r - 1 < rTail.length then (rTail[r - 1] : ℝ) / (SW28 : ℝ) else 0)) :
    let conv := convolveElem28 sTail rTail rMax
    ∀ r, 1 ≤ r → r ≤ rMax →
      elemSymReal g (psS ++ psR) r ≤ (if h : r - 1 < conv.length then (conv[r - 1] : ℝ) / (SW28 : ℝ) else 0) := by
  intro conv r hr1 hrm
  rw [elemSymReal_append]
  dsimp only [conv]
  unfold convolveElem28
  by_cases hr0 : rMax = 0
  · lia
  · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsE : sTail.isEmpty
    · simp only [hsE, ↓reduceIte]
      have hpsS0 : psS = [] := by
        have hnil : sTail = [] := by cases sTail with | nil => rfl | cons _ _ => simp at hsE
        have hlen0 : sTail.length = 0 := by rw [hnil]; rfl
        have : psS.length = 0 := by lia
        exact List.eq_nil_of_length_eq_zero this
      subst hpsS0
      have hsum : ∑ k ∈ Finset.range (r + 1), elemSymReal g [] k * elemSymReal g psR (r - k) = elemSymReal g psR r := by
        rw [Finset.sum_range_succ']; simp [elemSymReal]
      rw [hsum]
      have hrb := hrBd r hr1 hrm
      by_cases hlt : r - 1 < rTail.length
      · have hlt' : r - 1 < (rTail.take rMax).length := by rw [List.length_take]; lia
        simp only [hlt, hlt', ↓reduceDIte, List.getElem_take] at hrb ⊢
        exact hrb
      · have hlt' : ¬ r - 1 < (rTail.take rMax).length := by rw [List.length_take]; lia
        simp only [hlt, hlt', ↓reduceDIte] at hrb ⊢
        exact hrb
    · simp only [hsE, Bool.false_eq_true, ↓reduceIte]
      by_cases hrE : rTail.isEmpty
      · simp only [hrE, ↓reduceIte]
        have hr0' : ∀ m, 1 ≤ m → m ≤ rMax → elemSymReal g psR m = 0 := fun m hm1 hmm => by
          have h := hrBd m hm1 hmm
          have hnil : rTail = [] := by cases rTail with | nil => rfl | cons _ _ => simp at hrE
          rw [hnil] at h
          simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte] at h
          exact le_antisymm h (elemSymReal_nonneg psR hR m)
        have hsum : ∑ k ∈ Finset.range (r + 1), elemSymReal g psS k * elemSymReal g psR (r - k) = elemSymReal g psS r := by
          rw [Finset.sum_range_succ, Nat.sub_self, show elemSymReal g psR 0 = 1 by cases psR <;> rfl, mul_one]
          rw [Finset.sum_eq_zero (fun k hk => by
            have hk_lt : k < r := Finset.mem_range.mp hk
            rw [hr0' (r - k) (by lia) (by lia), mul_zero]), zero_add]
        rw [hsum]
        by_cases hlt : r - 1 < sTail.length
        · have hlt' : r - 1 < (sTail.take rMax).length := by rw [List.length_take]; lia
          simp only [hlt', ↓reduceDIte, List.getElem_take]
          simpa [Nat.sub_add_cancel hr1] using hsBd (r - 1) hlt
        · have hlt' : ¬ r - 1 < (sTail.take rMax).length := by rw [List.length_take]; lia
          simp only [hlt', ↓reduceDIte]
          have hgt : psS.length < r := by lia
          rw [elemSymReal_eq_zero_of_gt psS hgt]
      · simp only [hrE, Bool.false_eq_true, ↓reduceIte]
        set sArr := (SW28 :: sTail).toArray
        set rArr := (SW28 :: rTail).toArray
        set maxR := min rMax (sTail.length + rTail.length)
        have hsArr_ge : ∀ k, k ≤ sTail.length → elemSymReal g psS k ≤ (sArr.getD k 0 : ℝ) / (SW28 : ℝ) := by
          intro k hk
          dsimp [sArr]; rw [Array.getD_eq_getD_getElem?]
          have hlt : k < (SW28 :: sTail).toArray.size := by simp; lia
          rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
          cases k with
          | zero => simp [SW28_real_pos.ne']
          | succ k => simpa using hsBd k (by lia)
        have hrArr_ge : ∀ k, k ≤ rMax → k ≤ rTail.length → elemSymReal g psR k ≤ (rArr.getD k 0 : ℝ) / (SW28 : ℝ) := by
          intro k hkm hk
          dsimp [rArr]; rw [Array.getD_eq_getD_getElem?]
          have hlt : k < (SW28 :: rTail).toArray.size := by simp; lia
          rw [Array.getElem?_eq_getElem hlt, Option.getD_some]
          cases k with
          | zero => simp [SW28_real_pos.ne']
          | succ k =>
            have h := hrBd (k + 1) (by lia) hkm
            simp only [Nat.add_sub_cancel, show k < rTail.length by lia, ↓reduceDIte] at h
            simpa using h
        have hzero_s : ∀ k, sTail.length < k → k ≤ rMax → elemSymReal g psS k = 0 := fun k hk hkm =>
          elemSymReal_eq_zero_of_gt psS (by lia)
        have hzero_r : ∀ k, rTail.length < k → k ≤ rMax → elemSymReal g psR k = 0 := fun k hk hkm => by
          have h := hrBd k (by lia) hkm
          simp only [show ¬ k - 1 < rTail.length by lia, ↓reduceDIte] at h
          exact le_antisymm h (elemSymReal_nonneg psR hR k)
        by_cases hlt_max : r - 1 < maxR
        · have hlt_len : r - 1 < ((List.range maxR).map fun idx =>
              let r' := idx + 1
              let lo := if r' ≤ rTail.length then 0 else r' - rTail.length
              let hi := min r' sTail.length
              convolveElem28.sumLoop sArr rArr r' hi (hi + 1 - lo) lo 0).length := by
            rw [List.length_map, List.length_range]; exact hlt_max
          simp only [hlt_len, ↓reduceDIte, List.getElem_map, List.getElem_range, Nat.sub_add_cancel hr1]
          set lo := if r ≤ rTail.length then 0 else r - rTail.length
          set hi := min r sTail.length
          have hsum_restrict : ∑ k ∈ Finset.range (r + 1), elemSymReal g psS k * elemSymReal g psR (r - k) =
              ∑ k ∈ Finset.Ico lo (hi + 1), elemSymReal g psS k * elemSymReal g psR (r - k) := by
            symm
            apply Finset.sum_subset
            · intro k hk
              simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; lia
            · intro k hk hnot
              simp only [Finset.mem_range] at hk
              simp only [Finset.mem_Ico, not_and, not_lt] at hnot
              by_cases hkl : k < lo
              · have hgt : rTail.length < r - k := by dsimp [lo] at hkl; split_ifs at hkl <;> lia
                rw [hzero_r (r - k) hgt (by lia), mul_zero]
              · have hge : hi + 1 ≤ k := hnot (by lia)
                have hgt : sTail.length < k := by dsimp [hi] at hge; lia
                rw [hzero_s k hgt (by lia), zero_mul]
          rw [hsum_restrict]
          have hloop : ∀ (f k : ℕ) (acc : ℤ) (s : ℝ),
              lo ≤ k → k + f = hi + 1 →
              s ≤ (acc : ℝ) / (SW28 : ℝ) →
              s + ∑ j ∈ Finset.Ico k (hi + 1), elemSymReal g psS j * elemSymReal g psR (r - j) ≤
                (convolveElem28.sumLoop sArr rArr r hi f k acc : ℝ) / (SW28 : ℝ) := by
            intro f
            induction f with
            | zero =>
              intro k acc s _ hkf hs
              have : hi + 1 ≤ k := by lia
              simp [convolveElem28.sumLoop, Finset.Ico_eq_empty_of_le this, hs]
            | succ f ih =>
              intro k acc s hlk hkf hs
              unfold convolveElem28.sumLoop
              have hk_le_hi : ¬ hi < k := by lia
              simp only [hk_le_hi, ↓reduceIte]
              have hk_le_s : k ≤ sTail.length := by dsimp [hi] at hk_le_hi; lia
              have hrk_le_r : r - k ≤ rTail.length := by dsimp [lo] at hlk; split_ifs at hlk <;> lia
              have hterm : elemSymReal g psS k * elemSymReal g psR (r - k) ≤
                  (mulHi28 (sArr.getD k 0) (rArr.getD (r - k) 0) : ℝ) / (SW28 : ℝ) :=
                mulHi28_sound (elemSymReal_nonneg psS hS k) (elemSymReal_nonneg psR hR (r - k))
                  (hsArr_ge k hk_le_s) (hrArr_ge (r - k) (by lia) hrk_le_r)
              have hstep := ih (k + 1) (acc + mulHi28 (sArr.getD k 0) (rArr.getD (r - k) 0))
                (s + elemSymReal g psS k * elemSymReal g psR (r - k)) (by lia) (by lia)
                (by push_cast; rw [add_div]; linarith)
              have hIco : elemSymReal g psS k * elemSymReal g psR (r - k) +
                  ∑ j ∈ Finset.Ico (k + 1) (hi + 1), elemSymReal g psS j * elemSymReal g psR (r - j) =
                  ∑ j ∈ Finset.Ico k (hi + 1), elemSymReal g psS j * elemSymReal g psR (r - j) :=
                (Finset.sum_eq_sum_Ico_succ_bot (by lia : k < hi + 1) _).symm
              linarith
          have hlo_le : lo ≤ hi + 1 := by
            dsimp [lo, hi, maxR] at hlt_max ⊢; split_ifs <;> lia
          simpa using hloop (hi + 1 - lo) lo 0 0 le_rfl (by lia) (by simp)
        · -- `r > maxR = sTail.length + rTail.length`: every term in the convolution vanishes!
          have hlt_len : ¬ r - 1 < ((List.range maxR).map fun idx =>
              let r' := idx + 1
              let lo := if r' ≤ rTail.length then 0 else r' - rTail.length
              let hi := min r' sTail.length
              convolveElem28.sumLoop sArr rArr r' hi (hi + 1 - lo) lo 0).length := by
            rw [List.length_map, List.length_range]; exact hlt_max
          simp only [hlt_len, ↓reduceDIte]
          have hgt_sum : sTail.length + rTail.length < r := by dsimp [maxR] at hlt_max; lia
          rw [Finset.sum_eq_zero]
          intro k hk
          have hk_le : k ≤ r := by have := Finset.mem_range.mp hk; lia
          by_cases hks : sTail.length < k
          · rw [hzero_s k hks (by lia), zero_mul]
          · rw [hzero_r (r - k) (by lia) (by lia), mul_zero]

/-- Modular Step 1 helper for `runSwGapDp28_sound`: soundness of `swUpdGapRow28`. -/
private theorem swUpdGapRow28_sound {cap : ℕ} (coeffHi : ℤ) (kStart shift addFirst addStop : ℕ)
    (cur old : List ℤ) (cReal : ℝ) (cF oF : ℕ → ℝ)
    (hc0 : 0 ≤ cReal) (hc : cReal ≤ (coeffHi : ℝ) / (SW28 : ℝ))
    (hcl : cur.length = cap + 1) (hol : old.length = cap + 1)
    (ho : ∀ k (hk : k < cap + 1), 0 ≤ oF k ∧ oF k ≤ (old[k]'(hol ▸ hk) : ℝ) / (SW28 : ℝ))
    (hcf : ∀ k (hk : k < cap + 1), cF k ≤ (cur[k]'(hcl ▸ hk) : ℝ) / (SW28 : ℝ))
    (_hsh : shift ≤ kStart) :
    let out := swUpdGapRow28 coeffHi kStart shift addFirst addStop cur old
    ∃ hout : out.length = cap + 1,
    ∀ k (hk : k < cap + 1),
      cF k + (if kStart ≤ k then cReal * oF (k - shift) else 0) +
        (if addFirst ≤ k ∧ k < addStop then cReal else 0) ≤ (out[k]'(hout ▸ hk) : ℝ) / (SW28 : ℝ) := by
  have hgo : ∀ (k : ℕ) (cs os acc : List ℤ),
      k + cs.length = cap + 1 →
      ∀ (hacc : acc.length = k),
      os = old.drop (k - shift) →
      (∀ j (hj : j < k),
        cF j + (if kStart ≤ j then cReal * oF (j - shift) else 0) +
          (if addFirst ≤ j ∧ j < addStop then cReal else 0) ≤
          (acc.reverse[j]'(by rw [List.length_reverse, hacc]; exact hj) : ℝ) / (SW28 : ℝ)) →
      (∀ j (hj : j < cs.length), cF (k + j) ≤ (cs[j] : ℝ) / (SW28 : ℝ)) →
      let out := swUpdGapRow28.go coeffHi kStart shift addFirst addStop k cs os acc
      ∃ hout : out.length = cap + 1,
      ∀ j (hj : j < cap + 1),
        cF j + (if kStart ≤ j then cReal * oF (j - shift) else 0) +
          (if addFirst ≤ j ∧ j < addStop then cReal else 0) ≤ (out[j]'(hout ▸ hj) : ℝ) / (SW28 : ℝ) := by
    intro k cs
    induction cs generalizing k with
    | nil =>
      intro os acc hlen hacc _ hprev _
      simp only [List.length_nil, Nat.add_zero] at hlen
      subst hlen
      exact ⟨by simp [swUpdGapRow28.go, hacc], fun j hj => by simpa [swUpdGapRow28.go] using hprev j hj⟩
    | cons cVal cs' ih =>
      intro os acc hlen hacc hos hprev hcur
      unfold swUpdGapRow28.go
      set v1 : ℤ := if kStart ≤ k then match (generalizing := false) os with | [] => cVal | oVal :: _ => cVal + mulHi28 coeffHi oVal else cVal
      set v2 : ℤ := if addFirst ≤ k && k < addStop then v1 + coeffHi else v1
      have hlen' : k + cs'.length = cap := by simp only [List.length_cons] at hlen; lia
      have hv1 : cF k + (if kStart ≤ k then cReal * oF (k - shift) else 0) ≤ (v1 : ℝ) / (SW28 : ℝ) := by
        dsimp [v1]
        by_cases hks : kStart ≤ k
        · simp only [hks, ↓reduceIte]
          have hlt_old : k - shift < old.length := by lia
          have hos_ne : os ≠ [] := by rw [hos]; intro h; have := congrArg List.length h; simp at this; lia
          rcases List.exists_cons_of_ne_nil hos_ne with ⟨oVal, os', hos_eq⟩
          simp only [hos_eq]
          have hoVal : oVal = old[k - shift] := by
            have h1 : (oVal :: os')[0]? = (old.drop (k - shift))[0]? := by rw [← hos_eq, hos]
            simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt_old] at h1
            exact Option.some.inj h1
          rw [hoVal]
          have h0c := hcur 0 (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero] at h0c
          have ho_bd := ho (k - shift) (by lia)
          have hmul := mulHi28_sound hc0 ho_bd.1 hc ho_bd.2
          push_cast; rw [add_div]; linarith
        · simp only [hks, ↓reduceIte, add_zero]
          have h0c := hcur 0 (by simp)
          simpa using h0c
      have hv2 : cF k + (if kStart ≤ k then cReal * oF (k - shift) else 0) +
          (if addFirst ≤ k ∧ k < addStop then cReal else 0) ≤ (v2 : ℝ) / (SW28 : ℝ) := by
        dsimp [v2]
        by_cases ha : addFirst ≤ k ∧ k < addStop
        · simp only [ha.1, ha.2, decide_true, Bool.and_self, and_self, ↓reduceIte]
          push_cast; rw [add_div]; linarith [hv1, hc]
        · have hfl : (decide (addFirst ≤ k) && decide (k < addStop)) = false := by
            rw [Bool.and_eq_false_iff]; by_cases h1 : addFirst ≤ k
            · right; exact decide_eq_false (fun h2 => ha ⟨h1, h2⟩)
            · left; exact decide_eq_false h1
          simp only [ha, hfl, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hv1
      have hos_next : (if k < shift then os else os.drop 1) = old.drop (k + 1 - shift) := by
        rw [hos, List.drop_drop]
        by_cases hks : k < shift
        · simp only [hks, ↓reduceIte, show k - shift = 0 by lia, show k + 1 - shift = 0 by lia]
        · simp only [hks, ↓reduceIte, show k - shift + 1 = k + 1 - shift by lia]
      dsimp only
      exact ih (k + 1) (if k < shift then os else os.drop 1) (v2 :: acc)
        (by lia) (by simp [hacc]) hos_next
        (fun j hj => by
          simp only [List.reverse_cons]
          by_cases hjk : j < k
          · rw [List.getElem_append_left (by rw [List.length_reverse]; lia)]
            exact hprev j hjk
          · have heq : j = k := by lia
            subst heq
            rw [List.getElem_append_right (by rw [List.length_reverse]; lia)]
            simp only [List.length_reverse, hacc, Nat.sub_self, List.getElem_singleton]
            exact hv2)
        (fun j hj => by
          have := hcur (j + 1) (by simp; lia)
          simpa [show k + (j + 1) = k + 1 + j by lia] using this)
  exact hgo 0 cur old [] (by lia) rfl (by simp) (fun j hj => by simp at hj)
    (fun j hj => by simpa using hcf j (by lia))

/-- Modular Step 2a helper: fold invariant inside `swAddGapBin28`. -/
private theorem swAddGapBin28_fold_sound {gAll : ℕ → ℝ} {ps : List ℕ}
    {j cap rMax : ℕ} {tp0 tm0 : ℕ → ℝ} {st0 st1 coeffsL : List ℤ}
    (hj1 : 1 ≤ j) (hps_nn : ∀ p ∈ ps, 0 ≤ gAll p)
    (hnn0 : (∀ k, 0 ≤ tp0 k) ∧ (∀ k, 0 ≤ tm0 k))
    (hl0 : st0.length = cap + 1) (hl1 : st1.length = cap + 1)
    (hst0 : ∀ k (hk : k < cap + 1), tp0 k ≤ (st0[k]'(hl0 ▸ hk) : ℝ) / (SW28 : ℝ))
    (hst1 : ∀ k (hk : k < cap + 1), tm0 k ≤ (st1[k]'(hl1 ▸ hk) : ℝ) / (SW28 : ℝ))
    (hlen_coeffs : coeffsL.length ≤ rMax)
    (hconv : ∀ r, 1 ≤ r → r ≤ rMax → elemSymReal gAll ps r ≤
      if h : r - 1 < coeffsL.length then (coeffsL[r - 1] : ℝ) / (SW28 : ℝ) else 0) :
    let out := (coeffsL.foldl (fun ((c0, c1), r) coeffHi =>
      if coeffHi == 0 then ((c0, c1), r + 1)
      else
        let shift := r * j
        let k0 := swMinCap 0 r j
        let k1 := swMinCap 1 r j
        let addEnd := min st0.length ((r + 2) * j + 1)
        let old0 := if r % 2 == 1 then st1 else st0
        let old1 := if r % 2 == 1 then st0 else st1
        let (f0, e0) := if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) j, addEnd) else (st0.length, 0)
        let (f1, e1) := if r % 2 == 0 then (swMinCap 1 (r - 1) j, addEnd) else (st0.length, 0)
        ((swUpdGapRow28 coeffHi k0 shift f0 e0 c0 old0, swUpdGapRow28 coeffHi k1 shift f1 e1 c1 old1), r + 1))
      ((st0, st1), 1)).1
    ∃ hol0 : out.1.length = cap + 1, ∃ hol1 : out.2.length = cap + 1,
    (∀ k (hk : k < cap + 1),
      tp0 k + ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
        ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
         (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
      (out.1[k]'(hol0 ▸ hk) : ℝ) / (SW28 : ℝ)) ∧
    (∀ k (hk : k < cap + 1),
      tm0 k + ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
        ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
         (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
      (out.2[k]'(hol1 ▸ hk) : ℝ) / (SW28 : ℝ)) := by
  have hfold : ∀ (cs : List ℤ) (r0 : ℕ) (c0 c1 : List ℤ),
      1 ≤ r0 → ∀ (hlen : r0 - 1 + cs.length = coeffsL.length),
      (∀ i (hi : i < cs.length), cs[i] = coeffsL[r0 - 1 + i]'(by lia)) →
      ∀ (hc0l : c0.length = cap + 1) (hc1l : c1.length = cap + 1),
      (∀ k (hk : k < cap + 1),
        tp0 k + ∑ r ∈ Finset.Ico 1 r0, elemSymReal gAll ps r *
          ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
           (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
        (c0[k]'(hc0l ▸ hk) : ℝ) / (SW28 : ℝ)) →
      (∀ k (hk : k < cap + 1),
        tm0 k + ∑ r ∈ Finset.Ico 1 r0, elemSymReal gAll ps r *
          ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
           (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
        (c1[k]'(hc1l ▸ hk) : ℝ) / (SW28 : ℝ)) →
      let out := (cs.foldl (fun ((c0, c1), r) coeffHi =>
        if coeffHi == 0 then ((c0, c1), r + 1)
        else
          let shift := r * j
          let k0 := swMinCap 0 r j
          let k1 := swMinCap 1 r j
          let addEnd := min st0.length ((r + 2) * j + 1)
          let old0 := if r % 2 == 1 then st1 else st0
          let old1 := if r % 2 == 1 then st0 else st1
          let (f0, e0) := if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) j, addEnd) else (st0.length, 0)
          let (f1, e1) := if r % 2 == 0 then (swMinCap 1 (r - 1) j, addEnd) else (st0.length, 0)
          ((swUpdGapRow28 coeffHi k0 shift f0 e0 c0 old0, swUpdGapRow28 coeffHi k1 shift f1 e1 c1 old1), r + 1))
        ((c0, c1), r0)).1
      ∃ hol0 : out.1.length = cap + 1, ∃ hol1 : out.2.length = cap + 1,
      (∀ k (hk : k < cap + 1),
        tp0 k + ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
          ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
           (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
        (out.1[k]'(hol0 ▸ hk) : ℝ) / (SW28 : ℝ)) ∧
      (∀ k (hk : k < cap + 1),
        tm0 k + ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
          ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
           (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
        (out.2[k]'(hol1 ▸ hk) : ℝ) / (SW28 : ℝ)) := by
    intro cs
    induction cs with
    | nil =>
      intro r0 c0 c1 hr0 hlen _ hc0l hc1l hc0 hc1
      have hr0_eq : Finset.Ico 1 r0 = Finset.Icc 1 coeffsL.length := by ext r; simp at hlen ⊢; lia
      exact ⟨hc0l, hc1l, fun k hk => by simpa [hr0_eq] using hc0 k hk, fun k hk => by simpa [hr0_eq] using hc1 k hk⟩
    | cons ch cs' ih =>
      intro r0 c0 c1 hr0 hlen hcs hc0l hc1l hc0 hc1
      simp only [List.foldl_cons]
      have hlen_lt : r0 - 1 < coeffsL.length := by simp only [List.length_cons] at hlen; lia
      have hlen_next : r0 + 1 - 1 + cs'.length = coeffsL.length := by simp only [List.length_cons] at hlen; lia
      have hr0_le : r0 ≤ rMax := by simp only [List.length_cons] at hlen; lia
      have hj_pos : 0 < j := Nat.lt_of_lt_of_le Nat.zero_lt_one hj1
      have hch_eq : ch = coeffsL[r0 - 1]'hlen_lt := by
        have h0 := hcs 0 (by simp)
        simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
      have hcs_next : ∀ i (hi : i < cs'.length), cs'[i] = coeffsL[r0 + 1 - 1 + i]'(by lia) := fun i hi => by
        have h1 := hcs (i + 1) (by simp only [List.length_cons]; exact Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ] at h1
        have hidx : r0 - 1 + (i + 1) = r0 + 1 - 1 + i := by lia
        simpa only [hidx] using h1
      have he_le : elemSymReal gAll ps r0 ≤ (ch : ℝ) / (SW28 : ℝ) := by
        have := hconv r0 hr0 hr0_le
        simp only [hlen_lt, ↓reduceDIte] at this
        rwa [hch_eq]
      have he_nn : 0 ≤ elemSymReal gAll ps r0 := elemSymReal_nonneg ps hps_nn r0
      have hIco_step : ∀ F : ℕ → ℝ,
          ∑ r ∈ Finset.Ico 1 (r0 + 1), F r = (∑ r ∈ Finset.Ico 1 r0, F r) + F r0 := fun F =>
        Finset.sum_Ico_succ_top hr0 F
      by_cases hch0 : ch = 0
      · simp only [hch0, beq_self_eq_true, ↓reduceIte]
        have he0 : elemSymReal gAll ps r0 = 0 := by
          rw [hch0, Int.cast_zero, zero_div] at he_le; exact le_antisymm he_le he_nn
        exact ih (r0 + 1) c0 c1 (Nat.le_succ_of_le hr0) hlen_next hcs_next
          hc0l hc1l
          (fun k hk => by rw [hIco_step, he0, zero_mul, add_zero]; exact hc0 k hk)
          (fun k hk => by rw [hIco_step, he0, zero_mul, add_zero]; exact hc1 k hk)
      · simp only [beq_false_of_ne hch0, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hu0l, hu0b⟩ := swUpdGapRow28_sound ch (swMinCap 0 r0 j) (r0 * j)
          (if r0 % 2 == 1 then (if r0 == 1 then 0 else swMinCap 0 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).1
          (if r0 % 2 == 1 then (if r0 == 1 then 0 else swMinCap 0 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).2
          c0 (if r0 % 2 == 1 then st1 else st0)
          (elemSymReal gAll ps r0)
          (fun k => tp0 k + ∑ r ∈ Finset.Ico 1 r0, elemSymReal gAll ps r *
            ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
             (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)))
          (if r0 % 2 = 1 then tm0 else tp0)
          he_nn he_le hc0l (by split_ifs <;> assumption)
          (fun k hk => by
            by_cases hodd : r0 % 2 = 1
            · simp only [hodd, beq_self_eq_true, ↓reduceIte]; exact ⟨hnn0.2 k, hst1 k hk⟩
            · simp only [hodd, beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]; exact ⟨hnn0.1 k, hst0 k hk⟩)
          hc0 (swMinCap_ge_one hr0 hj_pos)
        obtain ⟨hu1l, hu1b⟩ := swUpdGapRow28_sound ch (swMinCap 1 r0 j) (r0 * j)
          (if r0 % 2 == 0 then (swMinCap 1 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).1
          (if r0 % 2 == 0 then (swMinCap 1 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).2
          c1 (if r0 % 2 == 1 then st0 else st1)
          (elemSymReal gAll ps r0)
          (fun k => tm0 k + ∑ r ∈ Finset.Ico 1 r0, elemSymReal gAll ps r *
            ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
             (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)))
          (if r0 % 2 = 1 then tp0 else tm0)
          he_nn he_le hc1l (by split_ifs <;> assumption)
          (fun k hk => by
            by_cases hodd : r0 % 2 = 1
            · simp only [hodd, beq_self_eq_true, ↓reduceIte]; exact ⟨hnn0.1 k, hst0 k hk⟩
            · simp only [hodd, beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]; exact ⟨hnn0.2 k, hst1 k hk⟩)
          hc1 (swMinCap_ge_one hr0 hj_pos)
        exact ih (r0 + 1) _ _ (Nat.le_succ_of_le hr0) hlen_next hcs_next
          hu0l hu1l
          (fun k hk => by
            have h := hu0b k hk
            rw [hIco_step]
            have hcond_eq :
                ((if r0 % 2 == 1 then (if r0 == 1 then 0 else swMinCap 0 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).1 ≤ k ∧
                 k < (if r0 % 2 == 1 then (if r0 == 1 then 0 else swMinCap 0 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).2) ↔
                (r0 % 2 = 1 ∧ (if r0 = 1 then 0 else swMinCap 0 (r0 - 1) j) ≤ k ∧ k < (r0 + 2) * j + 1) := by
              by_cases hodd : r0 % 2 = 1
              · simp only [hodd, beq_self_eq_true, ↓reduceIte, true_and, hl0, lt_min_iff, hk]
                by_cases hr1eq : r0 = 1
                · simp only [hr1eq, beq_self_eq_true, ↓reduceIte]
                · simp only [hr1eq, beq_false_of_ne hr1eq, Bool.false_eq_true, ↓reduceIte]
              · simp [beq_false_of_ne hodd, hodd]
            have hrw :
                elemSymReal gAll ps r0 *
                  ((if swMinCap 0 r0 j ≤ k then (if r0 % 2 = 1 then tm0 else tp0) (k - r0 * j) else 0) +
                   (if r0 % 2 = 1 ∧ (if r0 = 1 then 0 else swMinCap 0 (r0 - 1) j) ≤ k ∧ k < (r0 + 2) * j + 1 then 1 else 0)) =
                (if swMinCap 0 r0 j ≤ k then elemSymReal gAll ps r0 * (if r0 % 2 = 1 then tm0 else tp0) (k - r0 * j) else 0) +
                (if r0 % 2 = 1 ∧ (if r0 = 1 then 0 else swMinCap 0 (r0 - 1) j) ≤ k ∧ k < (r0 + 2) * j + 1 then elemSymReal gAll ps r0 else 0) := by
              split_ifs <;> ring
            rw [hrw]; simp only [hcond_eq] at h; linarith)
          (fun k hk => by
            have h := hu1b k hk
            rw [hIco_step]
            have hcond_eq :
                ((if r0 % 2 == 0 then (swMinCap 1 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).1 ≤ k ∧
                 k < (if r0 % 2 == 0 then (swMinCap 1 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).2) ↔
                (r0 % 2 = 0 ∧ swMinCap 1 (r0 - 1) j ≤ k ∧ k < (r0 + 2) * j + 1) := by
              by_cases hev : r0 % 2 = 0
              · simp only [hev, beq_self_eq_true, ↓reduceIte, true_and, hl0, lt_min_iff, hk]
              · simp [beq_false_of_ne hev, hev]
            have hrw :
                elemSymReal gAll ps r0 *
                  ((if swMinCap 1 r0 j ≤ k then (if r0 % 2 = 1 then tp0 else tm0) (k - r0 * j) else 0) +
                   (if r0 % 2 = 0 ∧ swMinCap 1 (r0 - 1) j ≤ k ∧ k < (r0 + 2) * j + 1 then 1 else 0)) =
                (if swMinCap 1 r0 j ≤ k then elemSymReal gAll ps r0 * (if r0 % 2 = 1 then tp0 else tm0) (k - r0 * j) else 0) +
                (if r0 % 2 = 0 ∧ swMinCap 1 (r0 - 1) j ≤ k ∧ k < (r0 + 2) * j + 1 then elemSymReal gAll ps r0 else 0) := by
              split_ifs <;> ring
            rw [hrw]; simp only [hcond_eq] at h; linarith)
  exact hfold coeffsL 1 st0 st1 le_rfl (by simp) (fun i hi => by simp) hl0 hl1
    (fun k hk => by simpa using hst0 k hk) (fun k hk => by simpa using hst1 k hk)

/-- Modular Step 2b helper: soundness of `swAddGapBin28` for one prime bin `j`. -/
private theorem swAddGapBin28_sound {stepInv cutoff cap j : ℕ} {binOf : ℕ → SwBin18}
    (hcut : 3 * cutoff < cap) (hj1 : 1 ≤ j) (hjcut : j ≤ cutoff)
    (hbv : SwBin18Valid stepInv j (binOf j))
    (rest : List (ℕ × ℕ)) (hrest : ∀ q ∈ rest, 0 ≤ 1 / ((q.1 : ℝ) - 1) ∧ 1 / ((q.1 : ℝ) - 1) < 1)
    (st0 st1 : List ℤ) (hl0 : st0.length = cap + 1) (hl1 : st1.length = cap + 1)
    (hst0 : ∀ k (hk : k < cap + 1), (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) rest).1 k ≤ (st0[k]'(hl0 ▸ hk) : ℝ) / (SW28 : ℝ))
    (hst1 : ∀ k (hk : k < cap + 1), (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) rest).2 k ≤ (st1[k]'(hl1 ▸ hk) : ℝ) / (SW28 : ℝ)) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let binList : List (ℕ × ℕ) :=
      ((binOf j).small ++ ((swBinPrimes stepInv j \ (binOf j).small.toFinset).sort (· ≤ ·))).map (fun p => (p, j))
    let b := binOf j
    let rMax := cap / j
    let coeffs := convolveElem28 (exactElemTail28 b.small rMax) (swBinElemCoeffs28 b.restMassHi28 rMax) rMax
    let res := swAddGapBin28 st0 st1 j coeffs b.survLo28
    ∃ hrl0 : res.1.length = cap + 1, ∃ hrl1 : res.2.length = cap + 1,
    (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll (binList ++ rest)).1 k ≤ (res.1[k]'(hrl0 ▸ hk) : ℝ) / (SW28 : ℝ)) ∧
    (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll (binList ++ rest)).2 k ≤ (res.2[k]'(hrl1 ▸ hk) : ℝ) / (SW28 : ℝ)) := by
  intro gAll binList b rMax coeffs res
  set psS := b.small
  set psR := (swBinPrimes stepInv j \ b.small.toFinset).sort (· ≤ ·)
  set ps := psS ++ psR
  have hps_perm : ∀ p, p ∈ ps ↔ p ∈ swBinPrimes stepInv j := fun p => by
    simp only [ps, psS, psR, List.mem_append, Finset.mem_sort, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro (h | ⟨h, _⟩); exact hbv.small_sub p h; exact h
    · intro hp; by_cases hm : p ∈ b.small; exact Or.inl hm; exact Or.inr ⟨hp, hm⟩
  have hps_nodup : ps.Nodup := by
    refine List.nodup_append.mpr ⟨hbv.small_nodup, Finset.sort_nodup _ _, fun p h1 q h2 heq => ?_⟩
    subst heq
    have := (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp h2)).2
    exact this (List.mem_toFinset.mpr h1)
  have hps_g : ∀ p ∈ ps, 0 ≤ gAll p ∧ gAll p < 1 := fun p hp => by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp ((hps_perm p).mp hp)).2.2.1
    dsimp [gAll]
    exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hS_prod : (ps.map (fun p => 1 - gAll p)).prod =
      ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    have hto : ps.toFinset = swBinPrimes stepInv j := by ext p; simp [hps_perm]
    rw [← hto, List.prod_toFinset _ hps_nodup]
  have hsurv_le : (b.survLo28 : ℝ) / (SW28 : ℝ) ≤ (ps.map (fun p => 1 - gAll p)).prod := by
    rw [hS_prod]; exact hbv.survLo_le
  have hsT := exactElemTail28_sound (fun p hp => by
    have := (Finset.mem_filter.mp (hbv.small_sub p hp)).2.2.1; lia) rMax
  have hR_sum : (psR.map gAll).sum ≤ (b.restMassHi28 : ℝ) / (SW28 : ℝ) := by
    have hto : psR.toFinset = swBinPrimes stepInv j \ b.small.toFinset := by
      ext p; simp [psR]
    have hnd : psR.Nodup := Finset.sort_nodup _ _
    rw [← List.sum_toFinset _ hnd, hto]
    exact hbv.restMass_ge
  have hR_g : ∀ p ∈ psR, 0 ≤ gAll p := fun p hp => (hps_g p (List.mem_append_right psS hp)).1
  have hR_sum_nn : 0 ≤ (psR.map gAll).sum := List.sum_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hR_g p hp
  have hrBd : ∀ r, 1 ≤ r → r ≤ rMax →
      elemSymReal gAll psR r ≤
        if h : r - 1 < (swBinElemCoeffs28 b.restMassHi28 rMax).length
        then ((swBinElemCoeffs28 b.restMassHi28 rMax)[r - 1] : ℝ) / (SW28 : ℝ) else 0 := by
    intro r hr1 hrm
    have h1 := elemSymReal_le_pow_div_factorial psR hR_g r
    have hsw := swBinElemCoeffs28_sound hR_sum_nn hR_sum rMax
    by_cases hmpos : 0 < b.restMassHi28
    · obtain ⟨hlen, hbd⟩ := hsw.2 (by lia) hmpos
      simp only [show r - 1 < (swBinElemCoeffs28 b.restMassHi28 rMax).length by lia, ↓reduceDIte]
      have hb := hbd (r - 1) (by lia)
      rw [Nat.sub_add_cancel hr1] at hb
      exact h1.trans hb
    · have hzero : (psR.map gAll).sum = 0 := by
        have hle0 : (b.restMassHi28 : ℝ) / (SW28 : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by lia : b.restMassHi28 ≤ 0)) SW28_real_pos.le
        exact le_antisymm (hR_sum.trans hle0) hR_sum_nn
      rw [hsw.1 (Or.inr (by lia))]
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
      rw [hzero, zero_pow (by lia), zero_div] at h1
      exact h1
  have hconv := convolveElem28_sound (fun p hp => (hps_g p (List.mem_append_left psR hp)).1) hR_g
    hsT.1 hsT.2 hrBd
  have hgap := rosserExpectedGap_sameCost_le (by lia : 0 < j) ps rest hps_g hrest
  set tp0 := (rosserExpectedGap gAll rest).1
  set tm0 := (rosserExpectedGap gAll rest).2
  have hnn0 := rosserExpectedGap_nonneg (g := gAll) rest hrest
  have hrMax_ge3 : 3 ≤ rMax := by
    dsimp [rMax]
    have : 3 * j ≤ cap := by lia
    exact (Nat.le_div_iff_mul_le (by lia)).mpr this
  have hlen_coeffs : coeffs.length ≤ rMax := by
    dsimp [coeffs, convolveElem28]
    split_ifs <;> simp
  dsimp only [res]
  suffices haux : ∀ (coeffsL : List ℤ), coeffsL.length ≤ rMax →
      (∀ r, 1 ≤ r → r ≤ rMax → elemSymReal gAll ps r ≤
        if h : r - 1 < coeffsL.length then (coeffsL[r - 1] : ℝ) / (SW28 : ℝ) else 0) →
      ∃ hrl0 : (swAddGapBin28 st0 st1 j coeffsL b.survLo28).1.length = cap + 1,
      ∃ hrl1 : (swAddGapBin28 st0 st1 j coeffsL b.survLo28).2.length = cap + 1,
      (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll (binList ++ rest)).1 k ≤
        ((swAddGapBin28 st0 st1 j coeffsL b.survLo28).1[k]'(hrl0 ▸ hk) : ℝ) / (SW28 : ℝ)) ∧
      (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll (binList ++ rest)).2 k ≤
        ((swAddGapBin28 st0 st1 j coeffsL b.survLo28).2[k]'(hrl1 ▸ hk) : ℝ) / (SW28 : ℝ)) from
    haux coeffs hlen_coeffs hconv
  intro coeffsL hlen_coeffs hconv
  have htrunc0 : ∀ k, k < cap + 1 →
      ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal gAll ps r *
        ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
         (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
      ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
        ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
         (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) := by
    intro k hk
    set T0 : ℕ → ℝ := fun r => elemSymReal gAll ps r *
      ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
       (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0))
    have hT0_nn : ∀ r, 0 ≤ T0 r := fun r => mul_nonneg (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
      (add_nonneg (by split_ifs; exact hnn0.2 _; exact hnn0.1 _; exact le_rfl) (by split_ifs <;> norm_num))
    have hT0_zero : ∀ r, coeffsL.length < r → T0 r = 0 := fun r hr => by
      by_cases hrm : r ≤ rMax
      · have hc := hconv r (by lia) hrm
        simp only [show ¬ r - 1 < coeffsL.length by lia, ↓reduceDIte] at hc
        have he0 : elemSymReal gAll ps r = 0 := le_antisymm hc (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
        dsimp only [T0]; rw [he0, zero_mul]
      · have hrj_gt : cap < r * j := by
          have h1 : (cap / j + 1) * j ≤ r * j := Nat.mul_le_mul_right j (by lia)
          have h2 : cap < (cap / j + 1) * j := by
            rw [Nat.add_mul, Nat.one_mul]
            have hdm := Nat.div_add_mod cap j
            have hmlt := Nat.mod_lt cap (by lia : 0 < j)
            rw [Nat.mul_comm] at hdm; lia
          exact lt_of_lt_of_le h2 h1
        have h1 : ¬ swMinCap 0 r j ≤ k := by have := swMinCap_ge_one (side := 0) (by lia : 1 ≤ r) (by lia : 0 < j); lia
        have h2 : ¬ (r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1) := by
          rintro ⟨hodd, hle, _⟩
          have hne1 : r ≠ 1 := by lia
          simp only [hne1, ↓reduceIte] at hle
          unfold swMinCap at hle
          have hrm1 : 2 * ((r - 1 - 1) / 2) + 3 = r := by lia
          rw [hrm1] at hle; lia
        dsimp only [T0]; simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
    by_cases hle : ps.length ≤ coeffsL.length
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle) (fun r _ _ => hT0_nn r)
    · apply le_of_eq; symm
      exact Finset.sum_subset (Finset.Icc_subset_Icc_right (by lia)) fun r hr_mem hnot =>
        hT0_zero r (by simp only [Finset.mem_Icc] at hr_mem hnot; lia)
  have htrunc1 : ∀ k, k < cap + 1 →
      ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal gAll ps r *
        ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
         (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
      ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
        ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
         (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) := by
    intro k hk
    set T1 : ℕ → ℝ := fun r => elemSymReal gAll ps r *
      ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
       (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0))
    have hT1_nn : ∀ r, 0 ≤ T1 r := fun r => mul_nonneg (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
      (add_nonneg (by split_ifs; exact hnn0.1 _; exact hnn0.2 _; exact le_rfl) (by split_ifs <;> norm_num))
    have hT1_zero : ∀ r, coeffsL.length < r → T1 r = 0 := fun r hr => by
      by_cases hrm : r ≤ rMax
      · have hc := hconv r (by lia) hrm
        simp only [show ¬ r - 1 < coeffsL.length by lia, ↓reduceDIte] at hc
        have he0 : elemSymReal gAll ps r = 0 := le_antisymm hc (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
        dsimp only [T1]; rw [he0, zero_mul]
      · have hrj_gt : cap < r * j := by
          have h1 : (cap / j + 1) * j ≤ r * j := Nat.mul_le_mul_right j (by lia)
          have h2 : cap < (cap / j + 1) * j := by
            rw [Nat.add_mul, Nat.one_mul]
            have hdm := Nat.div_add_mod cap j
            have hmlt := Nat.mod_lt cap (by lia : 0 < j)
            rw [Nat.mul_comm] at hdm; lia
          exact lt_of_lt_of_le h2 h1
        have h1 : ¬ swMinCap 1 r j ≤ k := by have := swMinCap_ge_one (side := 1) (by lia : 1 ≤ r) (by lia : 0 < j); lia
        have h2 : ¬ (r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1) := by
          rintro ⟨hev, hle, _⟩
          have hr4 : 4 ≤ r := by lia
          unfold swMinCap at hle
          have hne1 : (r - 1 == 1) = false := beq_false_of_ne (by lia)
          simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hle
          have hrm1 : 2 * ((r - 1 - 2) / 2) + 4 = r := by lia
          rw [hrm1] at hle; lia
        dsimp only [T1]; simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
    by_cases hle : ps.length ≤ coeffsL.length
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle) (fun r _ _ => hT1_nn r)
    · apply le_of_eq; symm
      exact Finset.sum_subset (Finset.Icc_subset_Icc_right (by lia)) fun r hr_mem hnot =>
        hT1_zero r (by simp only [Finset.mem_Icc] at hr_mem hnot; lia)
  unfold swAddGapBin28
  have hsurv_pos : 0 < b.survLo28 := hbv.survLo_pos
  have hfl : (j == 0 || st0.length == 0 || bleInt b.survLo28 0) = false := by
    simp [beq_false_of_ne (by lia : j ≠ 0), hl0, bleInt_eq, decide_eq_false (by lia : ¬ b.survLo28 ≤ 0)]
  simp only [hfl, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hrl0, hrl1, hbd0, hbd1⟩ :=
    swAddGapBin28_fold_sound hj1 (fun p hp => (hps_g p hp).1) hnn0 hl0 hl1 hst0 hst1 hlen_coeffs hconv
  refine ⟨by rw [List.length_map]; exact hrl0, by rw [List.length_map]; exact hrl1, fun k hk => ?_, fun k hk => ?_⟩
  · rw [List.getElem_map]
    have hnum_nn : 0 ≤ tp0 k + ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal gAll ps r *
        ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
         (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) :=
      add_nonneg (hnn0.1 k) (Finset.sum_nonneg fun r _ => mul_nonneg (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
        (add_nonneg (by split_ifs; exact hnn0.2 _; exact hnn0.1 _; exact le_rfl) (by split_ifs <;> norm_num)))
    have hdiv := divHi28_sound hnum_nn hbv.survLo_pos ((add_le_add le_rfl (htrunc0 k hk)).trans (hbd0 k hk)) hsurv_le
    exact (hgap.1 k).trans (by rw [one_div_mul_eq_div]; exact hdiv)
  · rw [List.getElem_map]
    have hnum_nn : 0 ≤ tm0 k + ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal gAll ps r *
        ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
         (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) :=
      add_nonneg (hnn0.2 k) (Finset.sum_nonneg fun r _ => mul_nonneg (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
        (add_nonneg (by split_ifs; exact hnn0.1 _; exact hnn0.2 _; exact le_rfl) (by split_ifs <;> norm_num)))
    have hdiv := divHi28_sound hnum_nn hbv.survLo_pos ((add_le_add le_rfl (htrunc1 k hk)).trans (hbd1 k hk)) hsurv_le
    exact (hgap.2 k).trans (by rw [one_div_mul_eq_div]; exact hdiv)

/-- **Soundness of `runSwGapDp28`**: certifies that `(rosserExpectedGap gAll allPrimes).1 cap ≤ gap28 / SW28`
    for the cost-sorted prime list `allPrimes` across bins `j = cutoff, cutoff - 1, ..., 1` whenever
    `cutoff ≤ (cap - 1) / 3` and every bin `1 ≤ j ≤ cutoff` satisfies `SwBin18Valid`. -/
theorem runSwGapDp28_sound {stepInv cutoff cap : ℕ} {binOf : ℕ → SwBin18} {gap28 : ℤ}
    (_hsi : 0 < stepInv) (hcut : 3 * cutoff < cap)
    (hvalid : ∀ j ∈ Finset.Icc 1 cutoff, SwBin18Valid stepInv j (binOf j))
    (hrun : runSwGapDp28 binOf cutoff cap = some gap28) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let binList (j : ℕ) : List (ℕ × ℕ) :=
      ((binOf j).small ++ ((swBinPrimes stepInv j \ (binOf j).small.toFinset).sort (· ≤ ·))).map (fun p => (p, j))
    let allPrimes : List (ℕ × ℕ) := ((List.range cutoff).reverse.map fun idx => binList (idx + 1)).flatten
    (rosserExpectedGap gAll allPrimes).1 cap ≤ (gap28 : ℝ) / (SW28 : ℝ) := by
  intro gAll binList allPrimes
  have hloop : ∀ (f j : ℕ) (st0 st1 : List ℤ),
      1 ≤ j → j + f = cutoff + 1 →
      let prefixPrimes : List (ℕ × ℕ) := ((List.range (j - 1)).reverse.map fun idx => binList (idx + 1)).flatten
      ∀ (hl0 : st0.length = cap + 1) (hl1 : st1.length = cap + 1),
      (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll prefixPrimes).1 k ≤ (st0[k]'(hl0 ▸ hk) : ℝ) / (SW28 : ℝ)) →
      (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll prefixPrimes).2 k ≤ (st1[k]'(hl1 ▸ hk) : ℝ) / (SW28 : ℝ)) →
      let out := runSwGapDp28.loop binOf cap f j st0 st1
      ∃ hout : out.1.length = cap + 1,
      ∀ k (hk : k < cap + 1), (rosserExpectedGap gAll allPrimes).1 k ≤ (out.1[k]'(hout ▸ hk) : ℝ) / (SW28 : ℝ) := by
    intro f
    induction f with
    | zero =>
      intro j st0 st1 hj1 hjf prefixPrimes hl0 _ h0 _
      have hj_eq : j - 1 = cutoff := by lia
      exact ⟨by simpa [runSwGapDp28.loop] using hl0, fun k hk => by simpa [runSwGapDp28.loop, allPrimes, prefixPrimes, hj_eq] using h0 k hk⟩
    | succ f ih =>
      intro j st0 st1 hj1 hjf prefixPrimes hl0 hl1 h0 h1
      unfold runSwGapDp28.loop
      dsimp only
      have hjcut : j ≤ cutoff := by lia
      have hpref_next : ((List.range j).reverse.map fun idx => binList (idx + 1)).flatten =
          binList j ++ prefixPrimes := by
        dsimp [prefixPrimes]
        rw [show j = (j - 1) + 1 by lia, List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, List.flatten_cons, show j - 1 + 1 = j by lia]
      have hpref_g : ∀ q ∈ prefixPrimes, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := by
        intro q hq
        dsimp [prefixPrimes] at hq
        obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hql
        have hp_bin : p ∈ swBinPrimes stepInv (idx + 1) := by
          rcases List.mem_append.mp hp with hs | hr
          · exact (hvalid (idx + 1) (Finset.mem_Icc.mpr ⟨by lia, by
              have := List.mem_range.mp (List.mem_reverse.mp hidx); lia⟩)).small_sub p hs
          · exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hr)).1
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp_bin).2.2.1
        dsimp [gAll]
        exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      by_cases hskip : cap / j = 0 ∨ ((binOf j).small.isEmpty ∧ (binOf j).restMassHi28 ≤ 0)
      · have hcond : (cap / j == 0 || (binOf j).small.isEmpty && bleInt (binOf j).restMassHi28 0) = true := by
          rcases hskip with h1' | ⟨h2', h3'⟩
          · simp [h1']
          · simp [h2', h3']
        simp only [hcond, ↓reduceIte]
        have hbin_empty : binList j = [] := by
          rcases hskip with h1' | ⟨h2', h3'⟩
          · exfalso; have : 1 ≤ cap / j := (Nat.le_div_iff_mul_le (by lia)).mpr (by lia); lia
          · have hbv := hvalid j (Finset.mem_Icc.mpr ⟨hj1, hjcut⟩)
            have hsm0 : (binOf j).small = [] := by cases hsb : (binOf j).small with | nil => rfl | cons _ _ => simp [hsb] at h2'
            have hsum_le : ∑ p ∈ swBinPrimes stepInv j \ (binOf j).small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) ≤ 0 :=
              hbv.restMass_ge.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3') SW28_real_pos.le)
            have hempty : swBinPrimes stepInv j \ (binOf j).small.toFinset = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro p hp
              have hterm : 0 < (1 : ℝ) / ((p : ℝ) - 1) := by
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2.1
                exact div_pos one_pos (by linarith)
              have hge : (1 : ℝ) / ((p : ℝ) - 1) ≤ ∑ q ∈ swBinPrimes stepInv j \ (binOf j).small.toFinset, (1 : ℝ) / ((q : ℝ) - 1) :=
                Finset.single_le_sum (f := fun q : ℕ => (1 : ℝ) / ((q : ℝ) - 1)) (fun q hq => by
                  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2.2.1
                  exact div_nonneg zero_le_one (by linarith)) hp
              linarith
            rw [hsm0] at hempty
            simp only [List.toFinset_nil, Finset.sdiff_empty] at hempty
            simp [binList, hsm0, hempty]
        exact ih (j + 1) st0 st1 (Nat.succ_pos _) (by rw [Nat.add_right_comm]; exact hjf) hl0 hl1
          (fun k hk => by rw [Nat.add_sub_cancel, hpref_next, hbin_empty, List.nil_append]; exact h0 k hk)
          (fun k hk => by rw [Nat.add_sub_cancel, hpref_next, hbin_empty, List.nil_append]; exact h1 k hk)
      · push Not at hskip
        have hcond : (cap / j == 0 || (binOf j).small.isEmpty && bleInt (binOf j).restMassHi28 0) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff, bleInt_eq, decide_eq_false_iff_not]
          refine ⟨hskip.1, ?_⟩
          by_cases hsm : (binOf j).small.isEmpty = true
          · right; exact not_le.mpr (hskip.2 hsm)
          · left; exact Bool.eq_false_iff.mpr hsm
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hsl0, hsl1, hsb0, hsb1⟩ :=
          swAddGapBin28_sound hcut hj1 hjcut (hvalid j (Finset.mem_Icc.mpr ⟨hj1, hjcut⟩))
            prefixPrimes hpref_g st0 st1 hl0 hl1 h0 h1
        exact ih (j + 1) _ _ (Nat.succ_pos _) (by rw [Nat.add_right_comm]; exact hjf) hsl0 hsl1
          (fun k hk => by rw [Nat.add_sub_cancel, hpref_next]; exact hsb0 k hk)
          (fun k hk => by rw [Nat.add_sub_cancel, hpref_next]; exact hsb1 k hk)
  obtain ⟨hfinl, hfinb⟩ := hloop cutoff 1 (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0)
    le_rfl (by lia) (by simp) (by simp) (by intro k hk; simp [rosserExpectedGap]) (by intro k hk; simp [rosserExpectedGap])
  unfold runSwGapDp28 at hrun
  have hget : (runSwGapDp28.loop binOf cap cutoff 1 (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0)).1[cap]? =
      some ((runSwGapDp28.loop binOf cap cutoff 1 (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0)).1[cap]'(by lia)) :=
    List.getElem?_eq_getElem (by lia)
  rw [hget, Option.some.injEq] at hrun
  rw [← hrun]
  exact hfinb cap (by lia)

/-! ## Section 3: Critical-Line Mellin-Spectral Family Remainder Bounds & `FamilyAnalyticHyp` Constructors -/

/-- Elementary 15-line Cauchy–Schwarz for nonnegative integrals on `Ioi 0`:
    `∫ t in Ioi 0, √(f t * g t) ≤ √((∫ t in Ioi 0, f t) * (∫ t in Ioi 0, g t))`. -/
theorem integral_sqrt_mul_le_Ioi {f g : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    (hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume)
    (hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume)
    (hfg_int : IntegrableOn (fun t => Real.sqrt (f t * g t)) (Ioi (0 : ℝ)) volume) :
    ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t) ≤
      Real.sqrt ((∫ t in Ioi (0 : ℝ), f t) * (∫ t in Ioi (0 : ℝ), g t)) := by
  set A := ∫ t in Ioi (0 : ℝ), f t
  set B := ∫ t in Ioi (0 : ℝ), g t
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun t _ => hf_nn t
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun t _ => hg_nn t
  have hamgm : ∀ (lam : ℝ), 0 < lam →
      ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t) ≤ (lam * A + lam⁻¹ * B) / 2 := by
    intro lam hlam
    have hpw : ∀ t : ℝ, Real.sqrt (f t * g t) ≤ (lam * f t + lam⁻¹ * g t) / 2 := fun t => by
      have h1 := sq_nonneg (Real.sqrt (lam * f t) - Real.sqrt (lam⁻¹ * g t))
      have h2 : Real.sqrt (lam * f t) * Real.sqrt (lam⁻¹ * g t) = Real.sqrt (f t * g t) := by
        rw [← Real.sqrt_mul (mul_nonneg hlam.le (hf_nn t))]
        congr 1; field_simp [hlam.ne']
      rw [sub_sq, Real.sq_sqrt (mul_nonneg hlam.le (hf_nn t)), Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hlam.le) (hg_nn t)), mul_assoc, h2] at h1
      linarith
    have hint_rhs : IntegrableOn (fun t => (lam * f t + lam⁻¹ * g t) / 2) (Ioi (0 : ℝ)) volume :=
      ((hf_int.const_mul lam).add (hg_int.const_mul lam⁻¹)).div_const 2
    calc ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t)
        ≤ ∫ t in Ioi (0 : ℝ), (lam * f t + lam⁻¹ * g t) / 2 :=
          setIntegral_mono_on hfg_int hint_rhs measurableSet_Ioi fun t _ => hpw t
      _ = (lam * A + lam⁻¹ * B) / 2 := by
          rw [integral_div, integral_add (hf_int.const_mul lam) (hg_int.const_mul lam⁻¹),
            integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul, Real.sqrt_zero]
    by_contra hpos
    push Not at hpos
    set I := ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t)
    have h1 := hamgm (B / I + 1) (by positivity)
    rw [hA0, mul_zero, zero_add] at h1
    have hBI : (B / I + 1)⁻¹ * B < 2 * I := by
      rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      have : (B / I + 1) * (2 * I) = 2 * B + 2 * I := by field_simp [hpos.ne']
      linarith
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, mul_zero, Real.sqrt_zero]
      by_contra hpos
      push Not at hpos
      set I := ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t)
      have h1 := hamgm (I / A) (div_pos hpos (lt_of_le_of_ne hA (Ne.symm hA0)))
      rw [hB0, mul_zero, add_zero, div_mul_cancel₀ I hA0] at h1
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have h1 := hamgm (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBp hAp))
      have heq : (Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B) / 2 = Real.sqrt (A * B) := by
        rw [Real.sqrt_div hB, inv_div, Real.sqrt_mul hA]
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBp).ne'
        field_simp [hsA, hsB]
        rw [Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
      rwa [heq] at h1

/-- An even function integrable on `(0, ∞)` is integrable on all of `ℝ`. -/
private theorem integrable_of_even_Ioi {f : ℝ → ℝ}
    (hf_ev : ∀ t, f (-t) = f t) (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) : Integrable f := by
  have hneg : IntegrableOn f (Iio (0 : ℝ)) volume := by
    have h1 : IntegrableOn (f ∘ Neg.neg) (Ioi (0 : ℝ)) volume :=
      hf.congr_fun (fun t _ => (hf_ev t).symm) measurableSet_Ioi
    have hmp := Measure.measurePreserving_neg (G := ℝ) (μ := volume)
    have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Iio (0 : ℝ))).mp
      (hpre.symm ▸ h1)
  have hu : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) = ({(0 : ℝ)}ᶜ : Set ℝ) := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  have hcompl : IntegrableOn f ({(0 : ℝ)}ᶜ) volume := hu ▸ hneg.union hf
  have hae : ({(0 : ℝ)}ᶜ : Set ℝ) =ᵐ[volume] (Set.univ : Set ℝ) := by
    rw [MeasureTheory.ae_eq_univ, compl_compl]; exact MeasureTheory.measure_singleton 0
  rw [← integrableOn_univ]
  exact hcompl.congr_set_ae hae.symm

/-- **Single-Envelope Critical-Line Spectral Integral Bound (`single_spectral_integral_le`)**:
    Converts an even critical-line integral of `K(t) * ∑_i w_i * (c + s * log f_i + f_c * log(4 + |t|))`
    directly into `SwitchedRemainder.singleEnvReal m0 m1 scale c s f_c mass logM`! -/
theorem single_spectral_integral_le {ι : Type*} (S : Finset ι)
    (w logF : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hlogF : ∀ i ∈ S, 0 ≤ logF i)
    {K : ℝ → ℝ} (hK_nn : ∀ t, 0 ≤ K t) (hK_even : ∀ t, K (-t) = K t)
    (hK0_int : IntegrableOn K (Ioi (0 : ℝ)) volume)
    (hK1_int : IntegrableOn (fun t => Real.log (4 + t) * K t) (Ioi (0 : ℝ)) volume)
    {m0 m1 scale c s f_c mass logM : ℝ}
    (hm0_bd : ∫ t in Ioi (0 : ℝ), K t ≤ m0 * scale)
    (hm1_bd : ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t ≤ m1 * scale)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hf : 0 ≤ f_c)
    (hmass : ∑ i ∈ S, w i ≤ mass) (hlogM : ∑ i ∈ S, w i * logF i ≤ logM)
    {G : ℝ → ℝ} (hG_int : Integrable G)
    (hG_le : ∀ t : ℝ, G t ≤ K t * ∑ i ∈ S, w i * (c + s * logF i + f_c * Real.log (4 + |t|))) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, G t ≤ singleEnvReal m0 m1 scale c s f_c mass logM := by
  let M : ℝ → ℝ := fun t => K t * ∑ i ∈ S, w i * (c + s * logF i + f_c * Real.log (4 + |t|))
  have hW : ∑ i ∈ S, w i * (c + s * logF i) = c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hM_eq : ∀ t : ℝ, M t = (c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i)) * K t +
      (f_c * (∑ i ∈ S, w i)) * (Real.log (4 + |t|) * K t) := fun t => by
    dsimp [M]
    have hsplit : ∑ i ∈ S, w i * (c + s * logF i + f_c * Real.log (4 + |t|)) =
        (∑ i ∈ S, w i * (c + s * logF i)) + (f_c * (∑ i ∈ S, w i)) * Real.log (4 + |t|) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, hW]; ring
  have hM_even : ∀ t : ℝ, M (-t) = M t := fun t => by dsimp [M]; rw [hK_even t, abs_neg]
  have hK0_all : Integrable K := integrable_of_even_Ioi hK_even hK0_int
  have hK1_all : Integrable (fun t => Real.log (4 + |t|) * K t) :=
    integrable_of_even_Ioi (fun t => by rw [abs_neg, hK_even t])
      (hK1_int.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi)
  have hM_int : Integrable M := by
    rw [show M = fun t => (c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i)) * K t +
        (f_c * (∑ i ∈ S, w i)) * (Real.log (4 + |t|) * K t) from funext hM_eq]
    exact (hK0_all.const_mul _).add (hK1_all.const_mul _)
  have hG_le_M : ∫ t : ℝ, G t ≤ ∫ t : ℝ, M t := integral_mono hG_int hM_int hG_le
  rw [integral_even_real_eq_two_mul_Ioi hM_int hM_even] at hG_le_M
  have hM_Ioi : ∫ t in Ioi (0 : ℝ), M t =
      (c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i)) * (∫ t in Ioi (0 : ℝ), K t) +
      (f_c * (∑ i ∈ S, w i)) * (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hM_eq t, abs_of_pos ht]),
      integral_add (hK0_int.const_mul _) (hK1_int.const_mul _), integral_const_mul, integral_const_mul]
  have hI0_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), K t := setIntegral_nonneg measurableSet_Ioi fun t _ => hK_nn t
  have hI1_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (hK_nn t)
  have hsw_nn : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw
  have hsl_nn : 0 ≤ ∑ i ∈ S, w i * logF i := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hlogF i hi)
  have hM_bd : ∫ t in Ioi (0 : ℝ), M t ≤ ((m0 * c + m1 * f_c) * mass + (m0 * s) * logM) * scale := by
    rw [hM_Ioi]
    have h1 : (c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i)) * (∫ t in Ioi (0 : ℝ), K t) ≤
        (c * mass + s * logM) * (m0 * scale) :=
      mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hmass hc) (mul_le_mul_of_nonneg_left hlogM hs))
        hm0_bd hI0_nn (add_nonneg (mul_nonneg hc (hsw_nn.trans hmass)) (mul_nonneg hs (hsl_nn.trans hlogM)))
    have h2 : (f_c * (∑ i ∈ S, w i)) * (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t) ≤
        (f_c * mass) * (m1 * scale) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmass hf) hm1_bd hI1_nn (mul_nonneg hf (hsw_nn.trans hmass))
    linarith
  unfold singleEnvReal
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (1 / (2 * Real.pi)) * ∫ t : ℝ, G t
      ≤ (1 / (2 * Real.pi)) * (2 * ∫ t in Ioi (0 : ℝ), M t) :=
        mul_le_mul_of_nonneg_left hG_le_M (by positivity)
    _ = (∫ t in Ioi (0 : ℝ), M t) / Real.pi := by field_simp [hpi.ne']
    _ ≤ (((m0 * c + m1 * f_c) * mass + (m0 * s) * logM) * scale) / Real.pi :=
        div_le_div_of_nonneg_right hM_bd hpi.le

/-- **Double-Envelope Critical-Line Spectral Integral Bound (`double_spectral_integral_le`)**:
    Converts an even critical-line integral of `K(t) * ∑_i w_i * (r0 + rd*log f_i + rt*log(4+|t|)) * (s0 + sd*log f_i + st*log(4+|t|))`
    directly into `SwitchedRemainder.doubleEnvReal m0 m1 m2 scale r0 rd rt s0 sd st mass logM maxLog`! -/
theorem double_spectral_integral_le {ι : Type*} (S : Finset ι)
    (w logF : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hlogF : ∀ i ∈ S, 0 ≤ logF i)
    {maxLog : ℝ} (hmaxLog : 0 ≤ maxLog) (hlogF_le : ∀ i ∈ S, logF i ≤ maxLog)
    {K : ℝ → ℝ} (hK_nn : ∀ t, 0 ≤ K t) (hK_even : ∀ t, K (-t) = K t)
    (hK0_int : IntegrableOn K (Ioi (0 : ℝ)) volume)
    (hK1_int : IntegrableOn (fun t => Real.log (4 + t) * K t) (Ioi (0 : ℝ)) volume)
    (hK2_int : IntegrableOn (fun t => Real.log (4 + t) ^ 2 * K t) (Ioi (0 : ℝ)) volume)
    {m0 m1 m2 scale r0 rd rt s0 sd st mass logM : ℝ}
    (hm0_bd : ∫ t in Ioi (0 : ℝ), K t ≤ m0 * scale)
    (hm1_bd : ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t ≤ m1 * scale)
    (hm2_bd : ∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * K t ≤ m2 * scale)
    (hr0 : 0 ≤ r0) (hrd : 0 ≤ rd) (hrt : 0 ≤ rt)
    (hs0 : 0 ≤ s0) (hsd : 0 ≤ sd) (hst : 0 ≤ st)
    (hmass : ∑ i ∈ S, w i ≤ mass) (hlogM : ∑ i ∈ S, w i * logF i ≤ logM)
    {G : ℝ → ℝ} (hG_int : Integrable G)
    (hG_le : ∀ t : ℝ, G t ≤ K t * ∑ i ∈ S, w i *
      ((r0 + rd * logF i + rt * Real.log (4 + |t|)) * (s0 + sd * logF i + st * Real.log (4 + |t|)))) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, G t ≤
      doubleEnvReal m0 m1 m2 scale r0 rd rt s0 sd st mass logM maxLog := by
  set W0 := ∑ i ∈ S, w i
  set W1 := ∑ i ∈ S, w i * logF i
  set W2 := ∑ i ∈ S, w i * logF i ^ 2
  have hW0_nn : 0 ≤ W0 := Finset.sum_nonneg hw
  have hW1_nn : 0 ≤ W1 := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hlogF i hi)
  have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hW2_le : W2 ≤ maxLog * logM := by
    have h1 : W2 ≤ ∑ i ∈ S, maxLog * (w i * logF i) :=
      Finset.sum_le_sum fun i hi => by
        have hwi := hw i hi; have hli := hlogF i hi; have hlm := hlogF_le i hi
        have hsq : logF i ^ 2 ≤ maxLog * logF i := by rw [sq]; exact mul_le_mul_of_nonneg_right hlm hli
        calc w i * logF i ^ 2 ≤ w i * (maxLog * logF i) := mul_le_mul_of_nonneg_left hsq hwi
          _ = maxLog * (w i * logF i) := by ring
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hlogM hmaxLog)
  set C0 := r0 * s0 * W0 + (rd * s0 + r0 * sd) * W1 + rd * sd * W2
  set C1 := (rt * s0 + r0 * st) * W0 + (rd * st + rt * sd) * W1
  set C2 := rt * st * W0
  let M : ℝ → ℝ := fun t => C0 * K t + C1 * (Real.log (4 + |t|) * K t) + C2 * (Real.log (4 + |t|) ^ 2 * K t)
  have hM_eq : ∀ t : ℝ,
      K t * ∑ i ∈ S, w i * ((r0 + rd * logF i + rt * Real.log (4 + |t|)) *
        (s0 + sd * logF i + st * Real.log (4 + |t|))) = M t := fun t => by
    set L := Real.log (4 + |t|)
    have hsum : ∑ i ∈ S, w i * ((r0 + rd * logF i + rt * L) * (s0 + sd * logF i + st * L)) =
        C0 + C1 * L + C2 * L ^ 2 := by
      have hexp : ∀ i ∈ S,
          w i * ((r0 + rd * logF i + rt * L) * (s0 + sd * logF i + st * L)) =
          (r0 * s0 + (rt * s0 + r0 * st) * L + rt * st * L ^ 2) * w i +
          ((rd * s0 + r0 * sd) + (rd * st + rt * sd) * L) * (w i * logF i) +
          (rd * sd) * (w i * logF i ^ 2) := fun i _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [C0, C1, C2, W0, W1, W2]; ring
    rw [hsum]; dsimp [M, L]; ring
  have hM_even : ∀ t : ℝ, M (-t) = M t := fun t => by dsimp [M]; rw [hK_even t, abs_neg]
  have hK0_all : Integrable K := integrable_of_even_Ioi hK_even hK0_int
  have hK1_all : Integrable (fun t => Real.log (4 + |t|) * K t) :=
    integrable_of_even_Ioi (fun t => by rw [abs_neg, hK_even t])
      (hK1_int.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi)
  have hK2_all : Integrable (fun t => Real.log (4 + |t|) ^ 2 * K t) :=
    integrable_of_even_Ioi (fun t => by rw [abs_neg, hK_even t])
      (hK2_int.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi)
  have hM_int : Integrable M := ((hK0_all.const_mul C0).add (hK1_all.const_mul C1)).add (hK2_all.const_mul C2)
  have hG_le_M : ∫ t : ℝ, G t ≤ ∫ t : ℝ, M t := integral_mono hG_int hM_int fun t => by
    rw [← hM_eq t]; exact hG_le t
  rw [integral_even_real_eq_two_mul_Ioi hM_int hM_even] at hG_le_M
  have hM_Ioi : ∫ t in Ioi (0 : ℝ), M t =
      C0 * (∫ t in Ioi (0 : ℝ), K t) +
      C1 * (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t) +
      C2 * (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * K t) := by
    have hcongr : ∫ t in Ioi (0 : ℝ), M t =
        ∫ t in Ioi (0 : ℝ), (C0 * K t + C1 * (Real.log (4 + t) * K t)) + C2 * (Real.log (4 + t) ^ 2 * K t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by dsimp [M]; rw [abs_of_pos ht]
    have h1 : IntegrableOn (fun t => C0 * K t) (Ioi (0 : ℝ)) volume := hK0_int.const_mul C0
    have h2 : IntegrableOn (fun t => C1 * (Real.log (4 + t) * K t)) (Ioi (0 : ℝ)) volume := hK1_int.const_mul C1
    have h12 : IntegrableOn (fun t => C0 * K t + C1 * (Real.log (4 + t) * K t)) (Ioi (0 : ℝ)) volume := h1.add h2
    have h3 : IntegrableOn (fun t => C2 * (Real.log (4 + t) ^ 2 * K t)) (Ioi (0 : ℝ)) volume := hK2_int.const_mul C2
    rw [hcongr,
      MeasureTheory.integral_add h12 h3,
      MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hI0_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), K t := setIntegral_nonneg measurableSet_Ioi fun t _ => hK_nn t
  have hI1_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (hK_nn t)
  have hI2_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * K t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (hK_nn t)
  have hC0_le : C0 ≤ r0 * s0 * mass + (rd * s0 + r0 * sd) * logM + rd * sd * (maxLog * logM) := by
    dsimp [C0]; nlinarith [mul_nonneg hr0 hs0, mul_nonneg hrd hs0, mul_nonneg hr0 hsd, mul_nonneg hrd hsd]
  have hC1_le : C1 ≤ (rt * s0 + r0 * st) * mass + (rd * st + rt * sd) * logM := by
    dsimp [C1]; nlinarith [mul_nonneg hrt hs0, mul_nonneg hr0 hst, mul_nonneg hrd hst, mul_nonneg hrt hsd]
  have hC2_le : C2 ≤ rt * st * mass := by dsimp [C2]; nlinarith [mul_nonneg hrt hst]
  have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
  have hM_bd : ∫ t in Ioi (0 : ℝ), M t ≤
      ((m0 * r0 * s0 + m1 * (rt * s0 + r0 * st) + m2 * rt * st) * mass +
       (m0 * (rd * s0 + r0 * sd) + m1 * (rd * st + rt * sd)) * logM +
       (m0 * rd * sd) * (maxLog * logM)) * scale := by
    rw [hM_Ioi]
    have h0 := mul_le_mul hC0_le hm0_bd hI0_nn (hC0_nn.trans hC0_le)
    have h1 := mul_le_mul hC1_le hm1_bd hI1_nn (hC1_nn.trans hC1_le)
    have h2 := mul_le_mul hC2_le hm2_bd hI2_nn (hC2_nn.trans hC2_le)
    linarith
  unfold doubleEnvReal
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (1 / (2 * Real.pi)) * ∫ t : ℝ, G t
      ≤ (1 / (2 * Real.pi)) * (2 * ∫ t in Ioi (0 : ℝ), M t) :=
        mul_le_mul_of_nonneg_left hG_le_M (by positivity)
    _ = (∫ t in Ioi (0 : ℝ), M t) / Real.pi := by field_simp [hpi.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hM_bd hpi.le

/-- **Hybrid Branch Critical-Line Spectral Integral Bound (`hybrid_branch_spectral_integral_le`)**:
    Combines pointwise `SwitchedRemainder.hybrid_geometric_mean_cap` with `integral_sqrt_mul_le_Ioi`
    to bound a hybrid branch integral directly by the exact `evalHybridBranch_sound` formula! -/
theorem hybrid_branch_spectral_integral_le {ι : Type*} (S : Finset ι)
    (w D C : ι → ℝ) (E_R E_S : ι → ℝ → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hD : ∀ i ∈ S, 0 ≤ D i) (hC : ∀ i ∈ S, 0 ≤ C i)
    (hR : ∀ i ∈ S, ∀ t, 0 ≤ E_R i t) (hS : ∀ i ∈ S, ∀ t, 0 ≤ E_S i t)
    (_hR_even : ∀ i ∈ S, ∀ t, E_R i (-t) = E_R i t)
    (_hS_even : ∀ i ∈ S, ∀ t, E_S i (-t) = E_S i t)
    {K : ℝ → ℝ} (hK_nn : ∀ t, 0 ≤ K t) (_hK_even : ∀ t, K (-t) = K t)
    {r1Val sQVal dQVal sHVal d0Val : ℝ} (hr1 : 0 ≤ r1Val)
    (hsQ_int : IntegrableOn (fun t => K t * (r1Val * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t)) (Ioi (0 : ℝ)) volume)
    (hdQ_int : IntegrableOn (fun t => K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_R i t * E_S i t) (Ioi (0 : ℝ)) volume)
    (hsqrt_int : IntegrableOn (fun t => Real.sqrt ((K t * (r1Val * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t)) *
      (K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_R i t * E_S i t))) (Ioi (0 : ℝ)) volume)
    (hb1_int : IntegrableOn (fun t => K t * (r1Val * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t)) (Ioi (0 : ℝ)) volume)
    (hb2_int : IntegrableOn (fun t => K t * ∑ i ∈ S, w i * Real.sqrt (D i) * E_R i t * E_S i t) (Ioi (0 : ℝ)) volume)
    (hsH_bd : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t ≤ sHVal)
    (hd0_bd : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (D i) * E_R i t * E_S i t ≤ d0Val)
    (hsQ_bd : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t ≤ sQVal)
    (hdQ_bd : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_R i t * E_S i t ≤ dQVal)
    {G : ℝ → ℝ} (hG_int : Integrable G) (hG_even : ∀ t, G (-t) = G t)
    (hG_le : ∀ t : ℝ, G t ≤ K t * ∑ i ∈ S, w i *
      min (Real.sqrt (C i) * r1Val * E_S i t) (Real.sqrt (D i) * E_R i t * E_S i t)) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, G t ≤
      min (r1Val * sHVal) (min d0Val (Real.sqrt ((r1Val * sQVal) * dQVal))) := by
  rw [integral_even_real_eq_two_mul_Ioi hG_int hG_even]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpre : (1 / (2 * Real.pi)) * (2 * ∫ t in Ioi (0 : ℝ), G t) =
      (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), G t := by field_simp [hpi.ne']
  rw [hpre]
  have hG_ioi : IntegrableOn G (Ioi (0 : ℝ)) volume := hG_int.integrableOn
  refine le_min ?_ (le_min ?_ ?_)
  · -- Branch 1
    have hle1 : ∫ t in Ioi (0 : ℝ), G t ≤ ∫ t in Ioi (0 : ℝ), K t * (r1Val * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t) :=
      setIntegral_mono_on hG_ioi hb1_int measurableSet_Ioi fun t _ =>
        (hG_le t).trans (mul_le_mul_of_nonneg_left
          ((hybrid_geometric_mean_cap S w D C (fun i => E_R i t) (fun i => E_S i t) hr1 hw hD hC
            (fun i hi => hR i hi t) (fun i hi => hS i hi t)).trans (min_le_left _ _)) (hK_nn t))
    have hpull : ∫ t in Ioi (0 : ℝ), K t * (r1Val * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t) =
        r1Val * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    calc (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), G t
        ≤ (1 / Real.pi) * (r1Val * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t) :=
          mul_le_mul_of_nonneg_left (hpull ▸ hle1) (by positivity)
      _ = r1Val * ((1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t) := by ring
      _ ≤ r1Val * sHVal := mul_le_mul_of_nonneg_left hsH_bd hr1
  · -- Branch 2
    have hle2 : ∫ t in Ioi (0 : ℝ), G t ≤ ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (D i) * E_R i t * E_S i t :=
      setIntegral_mono_on hG_ioi hb2_int measurableSet_Ioi fun t _ =>
        (hG_le t).trans (mul_le_mul_of_nonneg_left
          ((hybrid_geometric_mean_cap S w D C (fun i => E_R i t) (fun i => E_S i t) hr1 hw hD hC
            (fun i hi => hR i hi t) (fun i hi => hS i hi t)).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (hK_nn t))
    exact (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans hd0_bd
  · -- Branch 3: geometric mean via `integral_sqrt_mul_le_Ioi`!
    let f1 : ℝ → ℝ := fun t => K t * (r1Val * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t)
    let f2 : ℝ → ℝ := fun t => K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_R i t * E_S i t
    have hf1_nn : ∀ t, 0 ≤ f1 t := fun t => mul_nonneg (hK_nn t) (mul_nonneg hr1 (Finset.sum_nonneg fun i hi => by
      have := hw i hi; have := hD i hi; have := hC i hi; have := hS i hi t; positivity))
    have hf2_nn : ∀ t, 0 ≤ f2 t := fun t => mul_nonneg (hK_nn t) (Finset.sum_nonneg fun i hi => by
      have := hw i hi; have := hD i hi; have := hC i hi; have := hR i hi t; have := hS i hi t; positivity)
    have hle3 : ∫ t in Ioi (0 : ℝ), G t ≤ ∫ t in Ioi (0 : ℝ), Real.sqrt (f1 t * f2 t) :=
      setIntegral_mono_on hG_ioi hsqrt_int measurableSet_Ioi fun t _ => by
        have hcap := (hybrid_geometric_mean_cap S w D C (fun i => E_R i t) (fun i => E_S i t) hr1 hw hD hC
          (fun i hi => hR i hi t) (fun i hi => hS i hi t)).trans ((min_le_right _ _).trans (min_le_right _ _))
        refine (hG_le t).trans ((mul_le_mul_of_nonneg_left hcap (hK_nn t)).trans (le_of_eq ?_))
        rw [← Real.sqrt_sq (hK_nn t), ← Real.sqrt_mul (sq_nonneg (K t))]
        congr 1; dsimp [f1, f2]; ring
    have hcs := integral_sqrt_mul_le_Ioi hf1_nn hf2_nn hsQ_int hdQ_int hsqrt_int
    have hpull1 : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f1 t ≤ r1Val * sQVal := by
      have heq : ∫ t in Ioi (0 : ℝ), f1 t = r1Val * ∫ t in Ioi (0 : ℝ),
          K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp [f1]; ring
      rw [heq]; calc (1 / Real.pi) * (r1Val * _) = r1Val * ((1 / Real.pi) * _) := by ring
        _ ≤ r1Val * sQVal := mul_le_mul_of_nonneg_left hsQ_bd hr1
    have hpull2 : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f2 t ≤ dQVal := hdQ_bd
    have hA1_nn : 0 ≤ (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f1 t :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => hf1_nn t)
    have hA2_nn : 0 ≤ (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f2 t :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => hf2_nn t)
    calc (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), G t
        ≤ (1 / Real.pi) * Real.sqrt ((∫ t in Ioi (0 : ℝ), f1 t) * (∫ t in Ioi (0 : ℝ), f2 t)) :=
          mul_le_mul_of_nonneg_left (hle3.trans hcs) (by positivity)
      _ = Real.sqrt (((1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f1 t) * ((1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f2 t)) := by
          have hpi_sq : (1 / Real.pi) = Real.sqrt ((1 / Real.pi) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          conv_lhs => rw [hpi_sq]
          rw [← Real.sqrt_mul (sq_nonneg (1 / Real.pi))]
          congr 1; ring
      _ ≤ Real.sqrt ((r1Val * sQVal) * dQVal) :=
          Real.sqrt_le_sqrt (mul_le_mul hpull1 hpull2 hA2_nn (hA1_nn.trans hpull1))

/-- **Constructor `construct_familyAnalyticHyp_single`**:
    Builds `FamilyAnalyticHyp` for a `.single` family directly from verified `checkKernelMomentsCert`,
    `QrTab` enclosures, Rosser conductor moment enclosures `m0, mHalf, m1`, and `EnvTab` enclosure! -/
theorem construct_familyAnalyticHyp_single
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv facDen qrIdx sIdx : ℕ}
    (hkm : checkKernelMomentsCert grids = true)
    {remReal q0 qh r0 rh m0 l0 mH lH m1 l1 c s f_c : ℝ}
    (hrem0 : 0 ≤ remReal)
    (hq0 : 0 ≤ q0) (hqh : 0 ≤ qh) (hr0 : 0 ≤ r0) (hrh : 0 ≤ rh)
    (hm0 : 0 ≤ m0) (hl0 : 0 ≤ l0) (hmH : 0 ≤ mH) (hlH : 0 ≤ lH) (hm1 : 0 ≤ m1) (hl1 : 0 ≤ l1)
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hf0 : 0 ≤ f_c)
    (hQr : ∀ qr, qrTab.get qrIdx = some qr →
      SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh ∧
      SciHi.MemUpper r0 qr.r0 ∧ SciHi.MemUpper rh qr.rh)
    (hEnv : ∀ e, envTab.get sIdx = some e →
      SciHi.MemUpper c e.1 ∧ SciHi.MemUpper s e.2.1 ∧ SciHi.MemUpper f_c e.2.2)
    (hM0 : SciHi.MemUpper m0 g.m0.1) (hL0 : SciHi.MemUpper l0 g.m0.2)
    (hMH : SciHi.MemUpper mH g.mHalf.1) (hLH : SciHi.MemUpper lH g.mHalf.2)
    (hM1 : SciHi.MemUpper m1 g.m1.1) (hL1 : SciHi.MemUpper l1 g.m1.2)
    (hSpec :
      let (km0, km1, ksc) := match mode with
        | .quad =>
          (∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           (1 : ℝ))
        | .linear =>
          ((∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           Real.exp (3 / 2000 : ℝ))
      remReal ≤ (1 / (facDen : ℝ)) * singleEnvReal km0 km1 ksc c s f_c
        ((q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1)
        ((q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1)) :
    FamilyAnalyticHyp grids envTab qrTab mode g stepInv (.single facDen qrIdx sIdx) remReal 0 := by
  have hkmS := checkKernelMomentsCert_sound hkm
  refine ⟨hrem0, le_rfl, fun tSci exHi heval => ?_⟩
  have hmass_nn : 0 ≤ (q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1 := by positivity
  have hlog_nn : 0 ≤ (q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1 := by positivity
  cases mode with
  | quad =>
    set km0 : ℝ := ∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    set km1 : ℝ := ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hkm0_nn : 0 ≤ km0 := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
    have hkm1_nn : 0 ≤ km1 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)
    have hint_nn : 0 ≤ singleEnvReal km0 km1 1 c s f_c
        ((q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1)
        ((q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1) := by
      unfold singleEnvReal; exact div_nonneg (by positivity) Real.pi_pos.le
    obtain ⟨hex0, hmem⟩ := evalFamilyWitness_single_sound heval hq0 hqh hr0 hrh hm0 hl0 hmH hlH hm1 hl1 hint_nn
      hQr hM0 hL0 hMH hLH hM1 hL1
      (fun cntS lcntS intS hcnt hlcnt hes =>
        evalSingleEnv_sound hes hkm0_nn hkm1_nn zero_le_one hc0 hs0 hf0 hmass_nn hlog_nn
          ⟨hkmS.2.2.1, hkmS.2.2.2.1, SciHi.ofNat_mem 1⟩ hEnv hcnt hlcnt)
    exact ⟨⟨hmem.1, hSpec.trans hmem.2⟩, by rw [hex0]; simp⟩
  | linear =>
    set km0 : ℝ := (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set km1 : ℝ := (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set ksc : ℝ := Real.exp (3 / 2000 : ℝ)
    have hkm0_nn : 0 ≤ km0 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) (Real.exp_pos _).le
    have hkm1_nn : 0 ≤ km1 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)) (Real.exp_pos _).le
    have hksc_nn : 0 ≤ ksc := (Real.exp_pos _).le
    have hint_nn : 0 ≤ singleEnvReal km0 km1 ksc c s f_c
        ((q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1)
        ((q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1) := by
      unfold singleEnvReal; exact div_nonneg (by positivity) Real.pi_pos.le
    obtain ⟨hex0, hmem⟩ := evalFamilyWitness_single_sound heval hq0 hqh hr0 hrh hm0 hl0 hmH hlH hm1 hl1 hint_nn
      hQr hM0 hL0 hMH hLH hM1 hL1
      (fun cntS lcntS intS hcnt hlcnt hes =>
        evalSingleEnv_sound hes hkm0_nn hkm1_nn hksc_nn hc0 hs0 hf0 hmass_nn hlog_nn
          ⟨hkmS.2.1.1, hkmS.2.1.2.1, hkmS.1⟩ hEnv hcnt hlcnt)
    exact ⟨⟨hmem.1, hSpec.trans hmem.2⟩, by rw [hex0]; simp⟩

/-- **Constructor `construct_familyAnalyticHyp_double`**:
    Builds `FamilyAnalyticHyp` for a `.double` family directly from verified `checkKernelMomentsCert`,
    `QrTab`, both `EnvTab` entries, Rosser moments `m0, mHalf`, and `extraMainHi`! -/
theorem construct_familyAnalyticHyp_double
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv facDen qrIdx rIdx sIdx : ℕ} {extraMainHi : ℤ}
    (hstep : 0 < stepInv)
    (hkm : checkKernelMomentsCert grids = true)
    {remReal extraMainReal q0 qh m0 l0 mH lH r0 rd rt s0 sd st : ℝ}
    (hrem0 : 0 ≤ remReal) (hex0 : 0 ≤ extraMainReal)
    (hex_bd : extraMainReal ≤ (extraMainHi : ℝ) / (SCALE : ℝ))
    (hq0 : 0 ≤ q0) (hqh : 0 ≤ qh) (hm0 : 0 ≤ m0) (hl0 : 0 ≤ l0) (hmH : 0 ≤ mH) (hlH : 0 ≤ lH)
    (hr0 : 0 ≤ r0) (hrd : 0 ≤ rd) (hrt : 0 ≤ rt) (hs0 : 0 ≤ s0) (hsd : 0 ≤ sd) (hst : 0 ≤ st)
    (hQr : ∀ qr, qrTab.get qrIdx = some qr → SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh)
    (hEnvR : ∀ e, envTab.get rIdx = some e →
      SciHi.MemUpper r0 e.1 ∧ SciHi.MemUpper rd e.2.1 ∧ SciHi.MemUpper rt e.2.2)
    (hEnvS : ∀ e, envTab.get sIdx = some e →
      SciHi.MemUpper s0 e.1 ∧ SciHi.MemUpper sd e.2.1 ∧ SciHi.MemUpper st e.2.2)
    (hM0 : SciHi.MemUpper m0 g.m0.1) (hL0 : SciHi.MemUpper l0 g.m0.2)
    (hMH : SciHi.MemUpper mH g.mHalf.1) (hLH : SciHi.MemUpper lH g.mHalf.2)
    (hSpec :
      let (km0, km1, km2, ksc) := match mode with
        | .quad =>
          (∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           ∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           (1 : ℝ))
        | .linear =>
          ((∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           Real.exp (3 / 2000 : ℝ))
      remReal ≤ (1 / (facDen : ℝ)) * doubleEnvReal km0 km1 km2 ksc r0 rd rt s0 sd st
        (q0 * m0 + qh * mH) (q0 * l0 + qh * lH) ((g.cap : ℝ) / (stepInv : ℝ))) :
    FamilyAnalyticHyp grids envTab qrTab mode g stepInv (.double facDen qrIdx rIdx sIdx extraMainHi) remReal extraMainReal := by
  have hkmS := checkKernelMomentsCert_sound hkm
  refine ⟨hrem0, hex0, fun tSci exHi heval => ?_⟩
  cases mode with
  | quad =>
    set km0 : ℝ := ∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    set km1 : ℝ := ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    set km2 : ℝ := ∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hkm0_nn : 0 ≤ km0 := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
    have hkm1_nn : 0 ≤ km1 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)
    have hkm2_nn : 0 ≤ km2 := setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hpair_nn : 0 ≤ doubleEnvReal km0 km1 km2 1 r0 rd rt s0 sd st
        (q0 * m0 + qh * mH) (q0 * l0 + qh * lH) ((g.cap : ℝ) / (stepInv : ℝ)) := by
      unfold doubleEnvReal; exact div_nonneg (by positivity) Real.pi_pos.le
    obtain ⟨hex_eq, _, hmem⟩ := evalFamilyWitness_double_sound heval hq0 hqh hm0 hl0 hmH hlH hpair_nn
      hQr hM0 hL0 hMH hLH
      (fun qCntS qLogS pairS hqCnt hqLog hed =>
        evalDoubleEnv_sound hstep hed hkm0_nn hkm1_nn hkm2_nn zero_le_one hr0 hrd hrt hs0 hsd hst
          (by positivity) (by positivity)
          ⟨hkmS.2.2.1, hkmS.2.2.2.1, hkmS.2.2.2.2, SciHi.ofNat_mem 1⟩ hEnvR hEnvS hqCnt hqLog)
    exact ⟨⟨hmem.1, hSpec.trans hmem.2⟩, hex_eq ▸ hex_bd⟩
  | linear =>
    set km0 : ℝ := (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set km1 : ℝ := (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set km2 : ℝ := (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set ksc : ℝ := Real.exp (3 / 2000 : ℝ)
    have hkm0_nn : 0 ≤ km0 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) (Real.exp_pos _).le
    have hkm1_nn : 0 ≤ km1 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)) (Real.exp_pos _).le
    have hkm2_nn : 0 ≤ km2 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ =>
      mul_nonneg (sq_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    have hksc_nn : 0 ≤ ksc := (Real.exp_pos _).le
    have hpair_nn : 0 ≤ doubleEnvReal km0 km1 km2 ksc r0 rd rt s0 sd st
        (q0 * m0 + qh * mH) (q0 * l0 + qh * lH) ((g.cap : ℝ) / (stepInv : ℝ)) := by
      unfold doubleEnvReal; exact div_nonneg (by positivity) Real.pi_pos.le
    obtain ⟨hex_eq, _, hmem⟩ := evalFamilyWitness_double_sound heval hq0 hqh hm0 hl0 hmH hlH hpair_nn
      hQr hM0 hL0 hMH hLH
      (fun qCntS qLogS pairS hqCnt hqLog hed =>
        evalDoubleEnv_sound hstep hed hkm0_nn hkm1_nn hkm2_nn hksc_nn hr0 hrd hrt hs0 hsd hst
          (by positivity) (by positivity)
          ⟨hkmS.2.1.1, hkmS.2.1.2.1, hkmS.2.1.2.2, hkmS.1⟩ hEnvR hEnvS hqCnt hqLog)
    exact ⟨⟨hmem.1, hSpec.trans hmem.2⟩, hex_eq ▸ hex_bd⟩

/-- **Constructor `construct_familyAnalyticHyp_hybrid`**:
    Builds `FamilyAnalyticHyp` for a `.hybrid` family (sharp or smooth) directly from
    `evalFamilyWitness_hybrid_sound` and `evalHybridBranch_sound`! -/
theorem construct_familyAnalyticHyp_hybrid
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv facDen : ℕ} {sharp : Bool} {qrIdx : ℕ}
    {br0 br1 : HybridBranch} {extraMainHi : ℤ}
    {remReal extraMainReal diagVal t0Val t1Val : ℝ}
    (hrem0 : 0 ≤ remReal) (hex0 : 0 ≤ extraMainReal)
    (ht0 : 0 ≤ t0Val) (ht1 : 0 ≤ t1Val)
    (hex_bd : extraMainReal ≤ (extraMainHi : ℝ) / (SCALE : ℝ))
    (hrem_bd : remReal ≤ (1 / (facDen : ℝ)) * (t0Val + t1Val))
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
    FamilyAnalyticHyp grids envTab qrTab mode g stepInv
      (.hybrid facDen sharp qrIdx br0 br1 extraMainHi) remReal extraMainReal := by
  refine ⟨hrem0, hex0, fun tSci exHi heval => ?_⟩
  obtain ⟨hex_eq, _, _, hmem⟩ := evalFamilyWitness_hybrid_sound heval ht0 ht1 hDiag hBranches
  exact ⟨⟨hmem.1, hrem_bd.trans hmem.2⟩, hex_eq ▸ hex_bd⟩

/-! ## Section 4: `SwitchGroupAnalyticHyp`, `switchedTripleSum_le_of_certs` & `cell_chen_1p2_of_certs` -/

/-- **Certified Switch-Group Analytic Hypothesis Constructor (`construct_switchGroupAnalyticHyp`)**:
    Assembles `SwitchedRemainder.SwitchGroupAnalyticHyp` directly from verified pure-Init checkers
    (`checkSwNormCert28`, `checkEndFeeCert`, `checkVolumeRatioCert28`, `runSwGapDp28`) plus the
    group's sieved-sum decomposition and per-family `FamilyAnalyticHyp` witnesses! -/
noncomputable def construct_switchGroupAnalyticHyp
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab}
    {c : FiniteCellCert} {g : SwitchGroupCert} {binOf : ℕ → SwBin18} {missPrimes : List ℕ}
    {N : ℕ} {Qlo Qhi : ℝ} {incZero : Bool} {v28 gap28 : ℤ}
    (heven : Even N) (hN_pos : 0 < N)
    (hsi : 0 < c.stepInv)
    (ha2 : 2 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hz2 : 2 ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
    (hb_mod : 16 * c.bNum ≤ c.bDen * 2 ^ 64)
    (hcut_mod : 16 * ((g.cap - 1) / 3) ≤ c.stepInv * 2 ^ 64)
    (hz_mod : 16 * c.zBin ≤ c.stepInv * 2 ^ 64)
    (hcut_lt : 3 * ((g.cap - 1) / 3) < g.cap)
    (hJ4 : c.mode = .quad → c.primeLogSteps ≤ 4 ∧ harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hBinsVol : ∀ j ∈ Finset.Icc 1 c.zBin, SwBin18Valid c.stepInv j (binOf j))
    (hBinsAll : ∀ j ∈ Finset.Icc 1 ((g.cap - 1) / 3), SwBin18Valid c.stepInv j (binOf j))
    (hv28_eq : v28 = computeVolLo28 binOf c.zBin)
    (hv_lo : (c.volumeLo : ℝ) / (SCALE : ℝ) ≤ sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
    (hNormChk : checkSwNormCert28 c v28 = true)
    (hEndChk : checkEndFeeCert c g = true)
    (hVRChk : checkVolumeRatioCert28 c binOf g missPrimes = true)
    (hMissConsec : missPrimes ≠ [] →
      ∀ q : ℕ, q.Prime → 3 ≤ q → Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) < (q : ℝ) →
        q < missPrimes.getLast! → q ∈ missPrimes.dropLast)
    (hGapRun : runSwGapDp28 binOf ((g.cap - 1) / 3) g.cap = some gap28)
    (hGapChk : ceilDiv gap28 SW18 ≤ g.sieveGapHi)
    {smoothedMass : ℝ} {remOf extraOf : FamilyWitness → ℝ}
    (hsm0 : 0 ≤ smoothedMass)
    (hsm_encl : smoothedMass ≤ (g.smoothedMassHi : ℝ) / (SCALE : ℝ))
    (hfam_encl : ∀ f ∈ g.families, FamilyAnalyticHyp grids envTab qrTab c.mode g c.stepInv f (remOf f) (extraOf f))
    (hsieved_decomp :
      let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
      let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
      let cutoff := (g.cap - 1) / 3
      let zs := Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ))
      let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
      let binList (j : ℕ) : List (ℕ × ℕ) :=
        ((binOf j).small ++ ((swBinPrimes c.stepInv j \ (binOf j).small.toFinset).sort (· ≤ ·))).map (fun p => (p, j))
      let allPrimes : List (ℕ × ℕ) := ((List.range cutoff).reverse.map fun idx => binList (idx + 1)).flatten
      groupSievedSum c.mode N Z Y Qlo Qhi zs incZero ≤
        ((smoothedMass * ((sieveVolume N zs / sieveVolume N Z) * (1 + (rosserExpectedGap gAll allPrimes).1 g.cap)) +
          (g.families.map extraOf).sum) +
         swMellinNorm c N Z * (g.families.map remOf).sum) *
        (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z)) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    SwitchGroupAnalyticHyp grids envTab qrTab c g N (sieveVolume N Z)
      (groupTripleSum c.mode N Z Y Qlo Qhi incZero) := by
  intro Z Y
  set cutoff := (g.cap - 1) / 3
  set zs := Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ))
  set gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
  set binList : ℕ → List (ℕ × ℕ) := fun j =>
    ((binOf j).small ++ ((swBinPrimes c.stepInv j \ (binOf j).small.toFinset).sort (· ≤ ·))).map (fun p => (p, j))
  set allPrimes : List (ℕ × ℕ) := ((List.range cutoff).reverse.map fun idx => binList (idx + 1)).flatten
  have hVNz_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hVzs_pos : 0 < sieveVolume N zs := sieveVolume_pos_of_even heven zs
  have hv28_le : (v28 : ℝ) / (SW28 : ℝ) ≤ sieveVolume N Z :=
    hv28_eq ▸ computeVolLo28_sound hsi heven hBinsVol
  have hnorm_encl : SciHi.MemUpper (swMellinNorm c N Z) c.swNormSci :=
    checkSwNormCert28_sound hNormChk heven hN_pos ha2 hlo hhi hJ4 hv28_le
  have hend_sum := checkEndFeeCert_sound (Z := Z) (Y := Y) (Qlo := Qlo) (Qhi := Qhi) incZero
    hEndChk heven hN_pos hlo hhi hv_lo
  have hvr_encl : sieveVolume N zs / sieveVolume N Z ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) :=
    checkVolumeRatioCert28_sound hVRChk heven hN_pos hz2 hhi hb_mod hcut_mod hz_mod
      (fun j hj => hBinsAll j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; lia, (Finset.mem_Icc.mp hj).2⟩))
      hMissConsec
  have hgap_le28 : (rosserExpectedGap gAll allPrimes).1 g.cap ≤ (gap28 : ℝ) / (SW28 : ℝ) :=
    runSwGapDp28_sound hsi hcut_lt hBinsAll hGapRun
  have hgap_encl : (rosserExpectedGap gAll allPrimes).1 g.cap ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ) := by
    have hcd := le_ceilDiv_real gap28 SW18_pos
    have hS28 : (SW28 : ℝ) = (SW18 : ℝ) * (SCALE : ℝ) := by
      rw [mul_comm]; exact_mod_cast SW28_eq_SCALE_mul_SW18
    calc (rosserExpectedGap gAll allPrimes).1 g.cap
        ≤ (gap28 : ℝ) / (SW28 : ℝ) := hgap_le28
      _ = ((gap28 : ℝ) / (SW18 : ℝ)) / (SCALE : ℝ) := by rw [hS28, div_div]
      _ ≤ (ceilDiv gap28 SW18 : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right hcd SCALE_real_pos.le
      _ ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hGapChk) SCALE_real_pos.le
  have hgap_nn : 0 ≤ (rosserExpectedGap gAll allPrimes).1 g.cap := by
    refine (rosserExpectedGap_nonneg allPrimes ?_).1 g.cap
    intro q hq
    obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hql
    have hidx_le : idx + 1 ≤ cutoff := by have := List.mem_range.mp (List.mem_reverse.mp hidx); lia
    have hp_bin : p ∈ swBinPrimes c.stepInv (idx + 1) := by
      rcases List.mem_append.mp hp with hs | hr
      · exact (hBinsAll (idx + 1) (Finset.mem_Icc.mpr ⟨by lia, hidx_le⟩)).small_sub p hs
      · exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hr)).1
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp_bin).2.2.1
    dsimp [gAll]; exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hswNorm_nn : 0 ≤ swMellinNorm c N Z := by
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    unfold swMellinNorm
    cases hmode : c.mode with
    | quad =>
      obtain ⟨hK4, hHK⟩ := hJ4 hmode
      have hbm_nn : 0 ≤ betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps := by
        unfold betaLogMellinBound; simp only [hK4, ↓reduceIte]
        have h1 : harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have hsum_le : ∑ j ∈ Finset.Icc 1 c.primeLogSteps,
            (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) ≤ harmonicSum c.primeLogSteps := by
          unfold harmonicSum
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h15 : (15 : ℝ) ≤ (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right h15 (by linarith : (0 : ℝ) ≤ (j : ℝ))
          linarith
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 c.primeLogSteps,
            (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) :=
          Finset.sum_nonneg fun j _ => by positivity
        have hH_nn : 0 ≤ harmonicSum c.primeLogSteps := by unfold harmonicSum; exact Finset.sum_nonneg fun _ _ => by positivity
        have hprod_le : (1 - harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ))) *
            (∑ j ∈ Finset.Icc 1 c.primeLogSteps, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) ≤
            Real.log (N : ℝ) := by
          have hfac_le1 : 1 - harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ)) ≤ 1 := by
            have : 0 ≤ harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ)) := by positivity
            linarith
          nlinarith
        have hdiv_le1 : (1 - harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ))) *
            (∑ j ∈ Finset.Icc 1 c.primeLogSteps, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) /
            Real.log (N : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hprod_le
        linarith
      exact div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hVNz_pos.le)
    | linear =>
      -- In `.linear` mode, `mScale ≥ 0` follows from `normQ.isPos` inside `checkSwNormCert28`!
      have hlin_nn : 0 ≤ ∑ i ∈ Finset.range (c.primeLogSteps + 1),
          linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i := by
        -- Actually even if `K * log 2 > log N`, wait: from `normQ.isPos` we know `(log2Lo/b)*(1 - 2^{-K}) < 1`,
        -- and `linearProfileCoeff` sum is `1 - (log 2 / log N) * (1 - 2^{-K})`: wait, let's check `linearProfileCoeff`!
        have heq : ∑ i ∈ Finset.range (c.primeLogSteps + 1),
            linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i =
            1 - (Real.log 2 / Real.log (N : ℝ)) * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
          rw [Finset.sum_range_succ']
          have h0 : linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) 0 * linearProfileScale 0 =
              1 - (c.primeLogSteps : ℝ) * (Real.log 2 / Real.log (N : ℝ)) := by
            simp [linearProfileCoeff, linearProfileScale]
          rw [h0]
          have hrest : ∑ i ∈ Finset.range c.primeLogSteps,
              linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) (i + 1) * linearProfileScale (i + 1) =
              ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (Real.log 2 / Real.log (N : ℝ)) * (1 - (1 / 2 : ℝ) ^ i) := by
            refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩
            · intro i₁ _ i₂ _ h; lia
            · intro j hj
              obtain ⟨h1, hK⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
              exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by lia)), by lia⟩
            · intro i _; simp [linearProfileCoeff, linearProfileScale]
          rw [hrest]
          have hsum1 : ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (Real.log 2 / Real.log (N : ℝ)) * (1 - (1 / 2 : ℝ) ^ i) =
              (c.primeLogSteps : ℝ) * (Real.log 2 / Real.log (N : ℝ)) -
                (Real.log 2 / Real.log (N : ℝ)) * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
            have hcard : ((Finset.Icc 1 c.primeLogSteps).card : ℝ) = (c.primeLogSteps : ℝ) := by simp
            calc _ = ∑ i ∈ Finset.Icc 1 c.primeLogSteps,
                  ((Real.log 2 / Real.log (N : ℝ)) - (Real.log 2 / Real.log (N : ℝ)) * (1 / 2 : ℝ) ^ i) :=
                    Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
          linarith
        rw [heq]
        have hgeom_le1 : ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i ≤ 1 := by
          rw [sum_Icc_half_pow]
          rw [div_le_one (by positivity)]
          exact_mod_cast Nat.sub_le (2 ^ c.primeLogSteps) 1
        have hl2_le2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
        have hdiv_le1 : Real.log 2 / Real.log (N : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
        have hgeom_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i :=
          Finset.sum_nonneg fun _ _ => by positivity
        nlinarith
      exact div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hVNz_pos.le)
  exact {
    smoothedMass := smoothedMass
    volRatio := sieveVolume N zs / sieveVolume N Z
    sieveGap := (rosserExpectedGap gAll allPrimes).1 g.cap
    swNorm := swMellinNorm c N Z
    remOf := remOf
    extraOf := extraOf
    endFee := (g.endHi : ℝ) / (SCALE : ℝ)
    hVNz_pos := hVNz_pos
    hsm0 := hsm0
    hvr0 := div_nonneg hVzs_pos.le hVNz_pos.le
    hgap0 := by linarith
    hswNorm0 := hswNorm_nn
    hdecomp := by
      rw [groupTripleSum_eq_endpoint_add_sieved c.mode N Z Y Qlo Qhi zs incZero]
      have h1 := hend_sum
      have h2 := hsieved_decomp
      dsimp only at h1 h2
      linarith
    hsm_encl := hsm_encl
    hvr_encl := hvr_encl
    hgap_encl := hgap_encl
    hnorm_encl := hnorm_encl
    hend_encl := le_rfl
    hfam_encl := hfam_encl
  }

/-- **Top-Level Switched Triple-Sum Bound (`switchedTripleSum_le_of_certs`)**:
    Matches the exact `hSwBound` signature of `OrdinaryBudget.cell_chen_1p2_of_ordinary_and_switched`! -/
theorem switchedTripleSum_le_of_certs
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {totMainHi totRemHi totEndHi : ℤ} {N : ℕ}
    (hsw : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi))
    (heven : Even N) (hN_pos : 0 < N)
    (hstep : 0 < c.stepInv) (hzy : c.zBin ≤ c.yBin)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (qLo qHi : SwitchGroupCert → ℝ) (incZero : SwitchGroupCert → Bool)
    (hCoverOne : ∀ t ∈ oneMedTriples N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
        (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))),
        ∃ g ∈ c.switchGroups, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g)
    (hCoverZero : (zeroMedTriples N (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ)))).Nonempty →
        ∃ g ∈ c.switchGroups, incZero g = true)
    (hGroups : ∀ g ∈ c.switchGroups,
        SwitchGroupAnalyticHyp grids envTab qrTab c g N
          (sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
          (groupTripleSum c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
            (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))) (qLo g) (qHi g) (incZero g))) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    switchedTripleSum c.mode N Z Y ≤
      (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) *
        (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  intro Z Y
  have hZY : Z ≤ Y := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast hzy) (Nat.cast_pos.mpr hstep).le)
  have h1 := switchedTripleSum_le_sum_groups c.mode N hZY c.switchGroups qLo qHi incZero hCoverOne hCoverZero
  have h2 := foldSwitchGroups_sound hGRH c.switchGroups hsw heven hN_pos hlo hhi
    (fun g => groupTripleSum c.mode N Z Y (qLo g) (qHi g) (incZero g)) hGroups
  simp only [sub_zero] at h2
  rw [modeVolumeX_eq_weightNormalizer]
  exact h1.trans h2

/-- **End-to-End Cell Chen `1 + 2` Theorem (`cell_chen_1p2_of_certs`)**:
    Plugs `switchedTripleSum_le_of_certs` directly into `OrdinaryBudget.cell_chen_1p2_of_ordinary_and_switched`
    to prove `N = p + m` (`p` prime, `2 ≤ m`, `Ω(m) ≤ 2`, `m` prime or semiprime) for any certified cell! -/
theorem cell_chen_1p2_of_certs
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {grid : SharedPrimeGrid} {totMainHi totRemHi totEndHi : ℤ} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hfg : findPrimeGrid grids c.stepInv = some grid)
    (hsw : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi))
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (qLo qHi : SwitchGroupCert → ℝ) (incZero : SwitchGroupCert → Bool)
    (hCoverOne : ∀ t ∈ oneMedTriples N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
        (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))),
        ∃ g ∈ c.switchGroups, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g)
    (hCoverZero : (zeroMedTriples N (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ)))).Nonempty →
        ∃ g ∈ c.switchGroups, incZero g = true)
    (hGroups : ∀ g ∈ c.switchGroups,
        SwitchGroupAnalyticHyp grids envTab qrTab c g N
          (sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
          (groupTripleSum c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
            (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))) (qLo g) (qHi g) (incZero g))) :
    ∃ p m : ℕ, p.Prime ∧ p + m = N ∧ 2 ≤ m ∧ omegaMult m ≤ 2 ∧
      (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r) := by
  obtain ⟨d⟩ := checkCellCert_extract hchk
  have haDenR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr d.haDen
  have ha42R : (4283 / 100 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) haDenR]; exact_mod_cast d.ha42
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by lia
    subst hN0; simp at hlo; linarith
  exact cell_chen_1p2_of_ordinary_and_switched hchk hfg hsw heven hlo hhi hGrid hProg
    (switchedTripleSum_le_of_certs hGRH hsw heven hN_pos d.hstepInv d.hz_lt_y.le hlo hhi
      qLo qHi incZero hCoverOne hCoverZero hGroups)

end
end BuchstabSwitchingK2.FiniteSlabs

