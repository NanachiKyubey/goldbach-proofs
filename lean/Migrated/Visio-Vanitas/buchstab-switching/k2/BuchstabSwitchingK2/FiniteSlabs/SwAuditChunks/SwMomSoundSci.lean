import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajEvalCore
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of Outward `SwSci18`, Exponential, and Fixed-Point Ops (`SwMomSoundSci`)
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

private theorem sci_one_shl (n : ℕ) : 1 <<< n = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem sci_mone_eq : MONE = 2 ^ MP := sci_one_shl MP

private theorem sci_mone_pos : (0 : ℝ) < (MONE : ℝ) :=
  Nat.cast_pos.mpr (by rw [sci_mone_eq]; exact Nat.two_pow_pos MP)

/-! ## 2. Outward `SwSci18` Arithmetic & Fixed-Point Conversions -/

/-- Normalized non-negative `SwSci18` invariant (`0 ≤ mant < 10^19`). -/
def SwSci18.Norm (a : SwSci18) : Prop :=
  0 ≤ a.mant ∧ a.mant < SWSCI18_HI

private theorem ceilDiv_le_real {n d : ℤ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (ceilDiv n d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  have h : n ≤ ceilDiv n d * d := by
    cases n with
    | ofNat nn =>
      cases d with
      | ofNat dd =>
        cases dd with
        | zero => lia
        | succ dd' =>
          have hdm := Nat.div_add_mod (nn + dd') (dd' + 1)
          have hml := Nat.mod_lt (nn + dd') (Nat.succ_pos dd')
          have hnat : nn ≤ ((nn + dd') / (dd' + 1)) * (dd' + 1) := by rw [Nat.mul_comm] at hdm; lia
          change Int.ofNat nn ≤ Int.ofNat ((nn + dd') / (dd' + 1)) * Int.ofNat (dd' + 1)
          exact Int.ofNat_le.mpr hnat
      | negSucc _ => lia
    | negSucc nn =>
      unfold ceilDiv
      have hdm := Int.mul_ediv_add_emod (-Int.negSucc nn) d
      have hrem : 0 ≤ (-Int.negSucc nn) % d := Int.emod_nonneg _ hd.ne'
      have h1 : (-Int.negSucc nn) / d * d ≤ -Int.negSucc nn := by rw [Int.mul_comm]; lia
      have : -((-Int.negSucc nn) / d) * d = -((-Int.negSucc nn) / d * d) := by ring
      rw [this]; lia
  exact_mod_cast h

private theorem ceilDiv_nonneg {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) : 0 ≤ ceilDiv n d := by
  cases n with
  | ofNat nn =>
    cases d with
    | ofNat dd =>
      cases dd with
      | zero => lia
      | succ dd' => unfold ceilDiv; exact Int.natCast_nonneg _
    | negSucc _ => lia
  | negSucc _ => lia

private theorem ceilDiv_le_of_mul_le {n d b : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (h : n ≤ b * d) :
    ceilDiv n d ≤ b := by
  cases n with
  | ofNat nn =>
    cases d with
    | ofNat dd =>
      cases dd with
      | zero => lia
      | succ dd' =>
        unfold ceilDiv
        have hb0 : 0 ≤ b := by nlinarith
        cases b with
        | ofNat bb =>
          have hnat : nn ≤ bb * (dd' + 1) := Int.ofNat_le.mp h
          have hdiv : (nn + dd') / (dd' + 1) ≤ bb := by
            have : nn + dd' < (bb + 1) * (dd' + 1) := by nlinarith
            have hlt := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ this)
            lia
          exact Int.ofNat_le.mpr hdiv
        | negSucc _ => lia
    | negSucc _ => lia
  | negSucc _ => lia

private theorem swsci18_hi_eq : (SWSCI18_HI : ℤ) = 10 ^ 19 := by decide
private theorem sw18_eq_pow18 : (SW18 : ℤ) = 10 ^ 18 := by decide

private theorem upLoop_norm_exp : ∀ (f : ℕ) (m e : ℤ), 0 ≤ m → m < SWSCI18_HI →
    SwSci18.Norm (SwSci18.upLoop f m e) ∧ (SwSci18.upLoop f m e).exp10 ≤ e
  | 0, m, e, hm0, hm1 => ⟨⟨hm0, hm1⟩, le_rfl⟩
  | f + 1, m, e, hm0, hm1 => by
    unfold SwSci18.upLoop
    by_cases hlt : m < SW18
    · simp only [bltInt_eq, decide_eq_true hlt, ↓reduceIte]
      have hm1' : m * 10 < SWSCI18_HI := by unfold SW18 SWSCI18_HI at *; lia
      have hrec := upLoop_norm_exp f (m * 10) (e - 1) (by lia) hm1'
      exact ⟨hrec.1, by lia⟩
    · simp only [bltInt_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨hm0, hm1⟩, le_rfl⟩

private theorem downLoop_norm_exp : ∀ (f : ℕ) (m e : ℤ), 0 ≤ m → m ≤ (SWSCI18_HI - 1) * (10 : ℤ) ^ f →
    SwSci18.Norm (SwSci18.downLoop f m e) ∧ (SwSci18.downLoop f m e).exp10 ≤ e + f
  | 0, m, e, hm0, hm1 => by
    simp only [pow_zero, mul_one] at hm1
    unfold SwSci18.downLoop
    exact ⟨⟨hm0, by lia⟩, by simp⟩
  | f + 1, m, e, hm0, hm1 => by
    unfold SwSci18.downLoop
    by_cases hge : SWSCI18_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true hge, ↓reduceIte]
      have hc0 : 0 ≤ ceilDiv m 10 := ceilDiv_nonneg hm0 (by decide)
      have hbd : ceilDiv m 10 ≤ (SWSCI18_HI - 1) * (10 : ℤ) ^ f := by
        apply ceilDiv_le_of_mul_le hm0 (by decide)
        rw [pow_succ, ← mul_assoc] at hm1; exact hm1
      have hrec := downLoop_norm_exp f (ceilDiv m 10) (e + 1) hc0 hbd
      exact ⟨hrec.1, by push_cast; lia⟩
    · simp only [bleInt_eq, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨hm0, by lia⟩, by lia⟩

theorem SwSci18.normPos_norm_exp {m e : ℤ} (hm : m ≤ (10 : ℤ) ^ 146) :
    SwSci18.Norm (SwSci18.normPos m e) ∧ (SwSci18.normPos m e).exp10 ≤ max 0 (e + 128) := by
  unfold SwSci18.normPos
  by_cases hm0 : m ≤ 0
  · simp only [bleInt_eq, decide_eq_true hm0, ↓reduceIte]
    exact ⟨⟨le_rfl, by decide⟩, le_max_left 0 _⟩
  · simp only [bleInt_eq, decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : m < SW18
    · simp only [bltInt_eq, decide_eq_true hlt, ↓reduceIte]
      have h1 := upLoop_norm_exp 128 m e (by lia) (by unfold SW18 SWSCI18_HI at *; lia)
      exact ⟨h1.1, le_trans h1.2 (le_trans (by lia) (le_max_right 0 _))⟩
    · simp only [bltInt_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases hge : SWSCI18_HI ≤ m
      · simp only [decide_eq_true hge, ↓reduceIte]
        have hm' : m ≤ (SWSCI18_HI - 1) * (10 : ℤ) ^ 128 := by
          have h1 : (10 : ℤ) ^ 146 ≤ (SWSCI18_HI - 1) * (10 : ℤ) ^ 128 := by
            rw [show (146 : ℕ) = 18 + 128 by rfl, pow_add]
            exact Int.mul_le_mul_of_nonneg_right (by unfold SWSCI18_HI; decide) (by positivity)
          exact hm.trans h1
        have h1 := downLoop_norm_exp 128 m e (by lia) hm'
        exact ⟨h1.1, le_trans h1.2 (le_max_right 0 _)⟩
      · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨by lia, by lia⟩, le_trans (by lia) (le_max_right 0 _)⟩

theorem SwSci18.one_norm : SwSci18.Norm SwSci18.one := ⟨by decide, by decide⟩

theorem SwSci18.ofNat_norm_exp {n : ℕ} (hn : n ≤ 10 ^ 146) :
    SwSci18.Norm (SwSci18.ofNat n) ∧ (SwSci18.ofNat n).exp10 ≤ 128 := by
  unfold SwSci18.ofNat
  have h := SwSci18.normPos_norm_exp (m := (n : ℤ)) (e := 0) (by exact_mod_cast hn)
  exact ⟨h.1, by simpa using h.2⟩

theorem SwSci18.mom_mul_mem {x y : ℝ} {a b : SwSci18} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : SwSci18.MemUpper x a) (hb : SwSci18.MemUpper y b) :
    SwSci18.MemUpper (x * y) (a.mul b) := by
  unfold SwSci18.mul
  by_cases hz : (a.mant == 0 || b.mant == 0) = true
  · rw [ite_eq_left hz]
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    have hxy : x * y ≤ 0 := by
      rcases hz with h | h
      · have hxle : x ≤ 0 := by have := ha.2; unfold SwSci18.val at this; rw [h] at this; simpa using this
        exact mul_nonpos_of_nonpos_of_nonneg hxle hy0
      · have hyle : y ≤ 0 := by have := hb.2; unfold SwSci18.val at this; rw [h] at this; simpa using this
        exact mul_nonpos_of_nonneg_of_nonpos hx0 hyle
    exact SwSci18.zero_mem hxy
  · rw [ite_eq_right hz]
    have h10 : (0 : ℝ) < 10 := by norm_num
    have hsw : (SW18 : ℝ) = (10 : ℝ) ^ (18 : ℤ) := by norm_num [SW18]
    have hprod_nn : 0 ≤ a.mant * b.mant := Int.mul_nonneg ha.1 hb.1
    set q := ceilDiv (a.mant * b.mant) SW18
    have hq_nn : 0 ≤ q := ceilDiv_nonneg hprod_nn (by decide)
    have hq_ge : (a.mant : ℝ) * (b.mant : ℝ) / (SW18 : ℝ) ≤ (q : ℝ) := by
      have := ceilDiv_le_real (n := a.mant * b.mant) (d := SW18) (by decide)
      simpa using this
    have hbase : x * y ≤ (q : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) := by
      calc x * y ≤ a.val * b.val := mul_le_mul ha.2 hb.2 hy0 (SwSci18.val_nonneg ha.1)
        _ = ((a.mant : ℝ) * (b.mant : ℝ) / (SW18 : ℝ)) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) := by
          unfold SwSci18.val
          rw [zpow_add₀ h10.ne', zpow_add₀ h10.ne', ← hsw]
          have hne : (SW18 : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        _ ≤ (q : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) :=
          mul_le_mul_of_nonneg_right hq_ge (zpow_nonneg h10.le _)
    dsimp only
    by_cases hhi : SWSCI18_HI ≤ q
    · have hhi' : bleInt SWSCI18_HI q = true := by simp [bleInt_eq, hhi]
      rw [ite_eq_left hhi']
      refine ⟨ceilDiv_nonneg hq_nn (by decide), ?_⟩
      unfold SwSci18.val
      have hc : (q : ℝ) / 10 ≤ (ceilDiv q 10 : ℝ) := by
        simpa using ceilDiv_le_real (n := q) (d := 10) (by decide)
      calc x * y ≤ (q : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 18) := hbase
        _ = ((q : ℝ) / 10) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 19) := by
          rw [show a.exp10 + b.exp10 + 19 = (a.exp10 + b.exp10 + 18) + 1 by lia, zpow_add_one₀ h10.ne']; ring
        _ ≤ (ceilDiv q 10 : ℝ) * (10 : ℝ) ^ (a.exp10 + b.exp10 + 19) :=
          mul_le_mul_of_nonneg_right hc (zpow_nonneg h10.le _)
    · have hhi' : bleInt SWSCI18_HI q = false := by simp [bleInt_eq, hhi]
      rw [hhi', ite_eq_right Bool.false_ne_true]
      exact ⟨hq_nn, hbase⟩

theorem SwSci18.mul_norm_exp {a b : SwSci18} (ha : SwSci18.Norm a) (hb : SwSci18.Norm b) :
    SwSci18.Norm (a.mul b) ∧ (a.mul b).exp10 ≤ max 0 (a.exp10 + b.exp10 + 19) := by
  unfold SwSci18.mul
  by_cases hz : (a.mant == 0 || b.mant == 0) = true
  · rw [ite_eq_left hz]
    exact ⟨⟨le_rfl, by decide⟩, le_max_left 0 _⟩
  · rw [ite_eq_right hz]
    have hprod_nn : 0 ≤ a.mant * b.mant := Int.mul_nonneg ha.1 hb.1
    have ha2 := ha.2; have hb2 := hb.2
    have hprod_lt : a.mant * b.mant ≤ (SWSCI18_HI - 1) * (SWSCI18_HI - 1) :=
      Int.mul_le_mul (by lia) (by lia) hb.1 (by unfold SWSCI18_HI; lia)
    set q := ceilDiv (a.mant * b.mant) SW18
    have hq_nn : 0 ≤ q := ceilDiv_nonneg hprod_nn (by decide)
    have hq_le : q ≤ (SWSCI18_HI - 1) * 10 := by
      apply ceilDiv_le_of_mul_le hprod_nn (by decide)
      unfold SWSCI18_HI SW18 at *; nlinarith
    dsimp only
    by_cases hhi : SWSCI18_HI ≤ q
    · have hhi' : bleInt SWSCI18_HI q = true := by simp [bleInt_eq, hhi]
      rw [ite_eq_left hhi']
      have hq10 : ceilDiv q 10 ≤ SWSCI18_HI - 1 :=
        ceilDiv_le_of_mul_le hq_nn (by decide) hq_le
      exact ⟨⟨ceilDiv_nonneg hq_nn (by decide), by lia⟩, le_max_right 0 _⟩
    · have hhi' : bleInt SWSCI18_HI q = false := by simp [bleInt_eq, hhi]
      rw [hhi', ite_eq_right Bool.false_ne_true]
      exact ⟨⟨hq_nn, by lia⟩, le_trans (by lia) (le_max_right 0 _)⟩

theorem SwSci18.mulNat_mem {x : ℝ} {a : SwSci18} (c : ℕ) (ha : SwSci18.MemUpper x a) :
    SwSci18.MemUpper ((c : ℝ) * x) (a.mulNat c) := by
  unfold SwSci18.mulNat
  by_cases hz : (c == 0 || a.mant == 0) = true
  · rw [ite_eq_left hz]
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    apply SwSci18.zero_mem
    rcases hz with rfl | h
    · simp
    · have hx0 : x ≤ 0 := by have := ha.2; unfold SwSci18.val at this; rw [h] at this; simpa using this
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg c) hx0
  · rw [ite_eq_right hz]
    apply SwSci18.normPos_mem
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg c)

theorem SwSci18.mulNat_norm_exp {c : ℕ} {a : SwSci18} (hc : c ≤ 10 ^ 100) (ha : SwSci18.Norm a) :
    SwSci18.Norm (a.mulNat c) ∧ (a.mulNat c).exp10 ≤ max 0 (a.exp10 + 128) := by
  unfold SwSci18.mulNat
  by_cases hz : (c == 0 || a.mant == 0) = true
  · rw [ite_eq_left hz]; exact ⟨⟨le_rfl, by decide⟩, le_max_left 0 _⟩
  · rw [ite_eq_right hz]
    have hbd : (c : ℤ) * a.mant ≤ (10 : ℤ) ^ 146 := by
      have hcI : (c : ℤ) ≤ (10 : ℤ) ^ 100 := by exact_mod_cast hc
      have ha2 := ha.2; have haI : a.mant ≤ (10 : ℤ) ^ 19 - 1 := by rw [← swsci18_hi_eq]; lia
      have h1 : (c : ℤ) * a.mant ≤ (10 : ℤ) ^ 100 * ((10 : ℤ) ^ 19 - 1) :=
        Int.mul_le_mul hcI haI ha.1 (by positivity)
      have h2 : (10 : ℤ) ^ 100 * ((10 : ℤ) ^ 19 - 1) ≤ (10 : ℤ) ^ 146 := by norm_num
      lia
    exact SwSci18.normPos_norm_exp hbd

theorem SwSci18.mom_divNatCeil_mem {x : ℝ} {a : SwSci18} {d : ℕ} (hd : 0 < d)
    (ha : SwSci18.MemUpper x a) :
    SwSci18.MemUpper (x / (d : ℝ)) (a.divNatCeil d) := by
  unfold SwSci18.divNatCeil
  by_cases hz : (a.mant == 0 || d == 0) = true
  · rw [ite_eq_left hz]
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    have hm0 : a.mant = 0 := hz.resolve_right hd.ne'
    have hx0 : x ≤ 0 := by have := ha.2; unfold SwSci18.val at this; rw [hm0] at this; simpa using this
    exact SwSci18.zero_mem (div_nonpos_of_nonpos_of_nonneg hx0 (Nat.cast_nonneg d))
  · rw [ite_eq_right hz]
    apply SwSci18.normPos_mem
    have h10 : (0 : ℝ) < 10 := by norm_num
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hsw : (SW18 : ℝ) = (10 : ℝ) ^ (18 : ℤ) := by norm_num [SW18]
    have hceil := ceilDiv_le_real (n := a.mant * SW18) (d := (d : ℤ)) (by exact_mod_cast hd)
    calc x / (d : ℝ)
        ≤ a.val / (d : ℝ) := div_le_div_of_nonneg_right ha.2 hdR.le
      _ = (((a.mant * SW18 : ℤ) : ℝ) / ((d : ℤ) : ℝ)) * (10 : ℝ) ^ (a.exp10 - 18) := by
        unfold SwSci18.val
        rw [zpow_sub₀ h10.ne', ← hsw]; push_cast
        have hne : (SW18 : ℝ) ≠ 0 := by positivity
        field_simp [hne, hdR.ne']
      _ ≤ (ceilDiv (a.mant * SW18) (d : ℤ) : ℝ) * (10 : ℝ) ^ (a.exp10 - 18) :=
        mul_le_mul_of_nonneg_right hceil (zpow_nonneg h10.le _)

theorem SwSci18.divNatCeil_norm_exp {a : SwSci18} {d : ℕ} (hd : 0 < d) (ha : SwSci18.Norm a) :
    SwSci18.Norm (a.divNatCeil d) ∧ (a.divNatCeil d).exp10 ≤ max 0 (a.exp10 + 110) := by
  unfold SwSci18.divNatCeil
  by_cases hz : (a.mant == 0 || d == 0) = true
  · rw [ite_eq_left hz]; exact ⟨⟨le_rfl, by decide⟩, le_max_left 0 _⟩
  · rw [ite_eq_right hz]
    have hbd : ceilDiv (a.mant * SW18) (d : ℤ) ≤ (10 : ℤ) ^ 146 := by
      apply ceilDiv_le_of_mul_le (Int.mul_nonneg ha.1 (by decide)) (by exact_mod_cast hd)
      have ha2 := ha.2; have haI : a.mant * SW18 ≤ (10 : ℤ) ^ 37 := by unfold SWSCI18_HI SW18 at *; nlinarith
      have h1 : (10 : ℤ) ^ 37 ≤ ((10 : ℤ) ^ 146) * (d : ℤ) := by
        have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
        nlinarith [show (10 : ℤ) ^ 37 ≤ (10 : ℤ) ^ 146 by norm_num]
      lia
    have h := SwSci18.normPos_norm_exp (e := a.exp10 - 18) hbd
    exact ⟨h.1, by simpa [show a.exp10 - 18 + 128 = a.exp10 + 110 by lia] using h.2⟩

theorem SwSci18.sub18Lo_mem {x : ℝ} {a : SwSci18} {lo18 : ℤ}
    (ha : SwSci18.MemUpper x a) (han : a.mant < SWSCI18_HI) (hlo : 0 ≤ lo18) :
    SwSci18.MemUpper (x - (lo18 : ℝ) / (SW18 : ℝ)) (a.sub18Lo lo18) := by
  unfold SwSci18.sub18Lo
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hsw : (SW18 : ℝ) = (10 : ℝ) ^ (18 : ℤ) := by norm_num [SW18]
  have hloR : (0 : ℝ) ≤ (lo18 : ℝ) / (SW18 : ℝ) := div_nonneg (by exact_mod_cast hlo) (by positivity)
  by_cases hskip : (bleInt a.mant 0 || bleInt lo18 0) = true
  · rw [ite_eq_left hskip]
    exact ⟨ha.1, by linarith [ha.2]⟩
  · rw [ite_eq_right hskip]
    have ham_pos : 0 < a.mant := by
      by_cases h1 : a.mant ≤ 0; exact absurd (by simp [bleInt_eq, h1]) hskip; lia
    have hlo_pos : 0 < lo18 := by
      by_cases h1 : lo18 ≤ 0; exact absurd (by simp [bleInt_eq, h1]) hskip; lia
    set diff := a.exp10 - (-18)
    by_cases hd0 : 0 ≤ diff
    · simp only [bleInt_eq, decide_eq_true hd0, ↓reduceIte]
      by_cases hd25 : 25 < diff
      · simp only [bltInt_eq, decide_eq_true hd25, ↓reduceIte]
        exact ⟨ha.1, by linarith [ha.2]⟩
      · simp only [bltInt_eq, decide_eq_false hd25, Bool.false_eq_true, ↓reduceIte]
        set dN := diff.toNat
        have hdN_eq : (dN : ℤ) = diff := Int.toNat_of_nonneg hd0
        have hdN_lt : dN < 2 ^ 64 := by lia
        have hp10_pos : (0 : ℤ) < swPow10Int dN := swPow10Int_pos hdN_lt
        have hp10_R : (swPow10Int dN : ℝ) = (10 : ℝ) ^ dN := swPow10Int_real hdN_lt
        set subM := lo18 / swPow10Int dN
        have hsubM_le : (subM : ℝ) * (10 : ℝ) ^ a.exp10 ≤ (lo18 : ℝ) / (SW18 : ℝ) := by
          have hdiv : subM * swPow10Int dN ≤ lo18 := by
            have h1 := Int.mul_ediv_add_emod lo18 (swPow10Int dN)
            have h2 := Int.emod_nonneg lo18 hp10_pos.ne'
            rw [Int.mul_comm (swPow10Int dN)] at h1; lia
          have hdivR : (subM : ℝ) * (10 : ℝ) ^ dN ≤ (lo18 : ℝ) := by
            have := (Int.cast_le (R := ℝ)).mpr hdiv
            simpa [hp10_R] using this
          have hexp : a.exp10 = (dN : ℤ) - 18 := by lia
          rw [hexp, zpow_sub₀ h10.ne', zpow_natCast, ← hsw, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hdivR (by positivity)
        have hbound : x - (lo18 : ℝ) / (SW18 : ℝ) ≤ ((a.mant - subM : ℤ) : ℝ) * (10 : ℝ) ^ a.exp10 := by
          push_cast; rw [sub_mul]
          have := ha.2; unfold SwSci18.val at this; linarith
        by_cases hle : a.mant ≤ subM
        · simp only [decide_eq_true hle, ↓reduceIte]
          apply SwSci18.zero_mem
          exact hbound.trans (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show a.mant - subM ≤ 0 by lia))
            (zpow_nonneg h10.le _))
        · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
          exact SwSci18.normPos_mem _ _ hbound
    · simp only [bleInt_eq, decide_eq_false hd0, Bool.false_eq_true, ↓reduceIte]
      set negD := (-diff).toNat
      have hnegD_eq : (negD : ℤ) = -diff := Int.toNat_of_nonneg (by lia)
      by_cases hn25 : 25 ≤ negD
      · have hn25' : Nat.ble 25 negD = true := Nat.ble_eq.mpr hn25
        rw [ite_eq_left hn25']
        apply SwSci18.zero_mem
        have ha_small : a.val ≤ (lo18 : ℝ) / (SW18 : ℝ) := by
          unfold SwSci18.val
          have hmR : (a.mant : ℝ) ≤ (10 : ℝ) ^ (19 : ℤ) := by
            have : a.mant ≤ (10 : ℤ) ^ 19 := by rw [← swsci18_hi_eq]; lia
            exact_mod_cast this
          have he_le : a.exp10 ≤ -43 := by lia
          have hp_le : (10 : ℝ) ^ a.exp10 ≤ (10 : ℝ) ^ (-43 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) he_le
          have h1 : (a.mant : ℝ) * (10 : ℝ) ^ a.exp10 ≤ (10 : ℝ) ^ (-24 : ℤ) := by
            calc (a.mant : ℝ) * (10 : ℝ) ^ a.exp10
                ≤ (10 : ℝ) ^ (19 : ℤ) * (10 : ℝ) ^ (-43 : ℤ) :=
                  mul_le_mul hmR hp_le (zpow_nonneg h10.le _) (by positivity)
              _ = (10 : ℝ) ^ (-24 : ℤ) := by rw [← zpow_add₀ h10.ne']; norm_num
          have h2 : (10 : ℝ) ^ (-24 : ℤ) ≤ (1 : ℝ) / (SW18 : ℝ) := by norm_num [SW18]
          have h3 : (1 : ℝ) / (SW18 : ℝ) ≤ (lo18 : ℝ) / (SW18 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlo_pos) (by positivity)
          exact h1.trans (h2.trans h3)
        linarith [ha.2]
      · have hn25' : Nat.ble 25 negD = false := by
          cases hb : Nat.ble 25 negD; · rfl
          · exact absurd (Nat.ble_eq.mp hb) hn25
        rw [hn25', ite_eq_right Bool.false_ne_true]
        have hnegD_lt : negD < 2 ^ 64 := by lia
        have hp10_R : (swPow10Int negD : ℝ) = (10 : ℝ) ^ negD := swPow10Int_real hnegD_lt
        set subM := lo18 * swPow10Int negD
        have hsubM_eq : (subM : ℝ) * (10 : ℝ) ^ a.exp10 = (lo18 : ℝ) / (SW18 : ℝ) := by
          dsimp only [subM]; push_cast; rw [hp10_R]
          have hexp : a.exp10 = -(negD : ℤ) - 18 := by lia
          rw [hexp, zpow_sub₀ h10.ne', zpow_neg, zpow_natCast, ← hsw]
          have hne1 : (10 : ℝ) ^ negD ≠ 0 := by positivity
          have hne2 : (SW18 : ℝ) ≠ 0 := by positivity
          field_simp [hne1, hne2]
        have hbound : x - (lo18 : ℝ) / (SW18 : ℝ) ≤ ((a.mant - subM : ℤ) : ℝ) * (10 : ℝ) ^ a.exp10 := by
          push_cast; rw [sub_mul, hsubM_eq]
          have := ha.2; unfold SwSci18.val at this; linarith
        by_cases hle : a.mant ≤ subM
        · simp only [decide_eq_true hle, ↓reduceIte]
          apply SwSci18.zero_mem
          exact hbound.trans (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show a.mant - subM ≤ 0 by lia))
            (zpow_nonneg h10.le _))
        · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
          exact SwSci18.normPos_mem _ _ hbound

private theorem pow10Small_eq {n : ℕ} (hn : n ≤ 22) : pow10Small n = (10 : ℤ) ^ n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 => decide
  | _ + 23 => lia

private theorem fastAddOrdered_mem_norm {x y : ℝ} {am ae bm be : ℤ}
    (ham : 0 ≤ am ∧ am < SWSCI18_HI) (hbm : 0 ≤ bm ∧ bm < SWSCI18_HI)
    (he : be ≤ ae) (hx : x ≤ (am : ℝ) * (10 : ℝ) ^ ae) (hy : y ≤ (bm : ℝ) * (10 : ℝ) ^ be) :
    SwSci18.MemUpper (x + y) (fastAddOrdered am ae bm be) ∧
    SwSci18.Norm (fastAddOrdered am ae bm be) ∧
    (fastAddOrdered am ae bm be).exp10 ≤ ae + 1 := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  unfold fastAddOrdered
  dsimp only
  set diff := ae - be
  have hdiff0 : 0 ≤ diff := by lia
  by_cases h22 : 22 < diff
  · have hcond : (bltInt 22 diff && bleInt bm SWSCI18_HI) = true := by
      simp [bltInt_eq, bleInt_eq, h22, hbm.2.le]
    rw [ite_eq_left hcond]
    have hbm_small : (bm : ℝ) * (10 : ℝ) ^ be ≤ (10 : ℝ) ^ ae := by
      have hmR : (bm : ℝ) ≤ (10 : ℝ) ^ (19 : ℤ) := by
        have : bm ≤ (10 : ℤ) ^ 19 := by rw [← swsci18_hi_eq]; lia
        exact_mod_cast this
      have hbe : be + 19 ≤ ae := by lia
      calc (bm : ℝ) * (10 : ℝ) ^ be
          ≤ (10 : ℝ) ^ (19 : ℤ) * (10 : ℝ) ^ be := mul_le_mul_of_nonneg_right hmR (zpow_nonneg h10.le _)
        _ = (10 : ℝ) ^ (be + 19) := by rw [← zpow_add₀ h10.ne', add_comm]
        _ ≤ (10 : ℝ) ^ ae := zpow_le_zpow_right₀ (by norm_num) hbe
    set s := am + 1
    have hs_ge : x + y ≤ (s : ℝ) * (10 : ℝ) ^ ae := by
      dsimp only [s]; push_cast; rw [add_mul, one_mul]; linarith
    by_cases hhi : SWSCI18_HI ≤ s
    · simp only [bleInt_eq, decide_eq_true hhi, ↓reduceIte]
      have hc0 := ceilDiv_nonneg (show 0 ≤ s by lia) (by decide : (0 : ℤ) < 10)
      have hc1 : ceilDiv s 10 < SWSCI18_HI := by
        have : ceilDiv s 10 ≤ SWSCI18_HI - 1 := ceilDiv_le_of_mul_le (by lia) (by decide) (by unfold SWSCI18_HI at *; lia)
        lia
      have hval : x + y ≤ (ceilDiv s 10 : ℝ) * (10 : ℝ) ^ (ae + 1) := by
        have hc : (s : ℝ) / 10 ≤ (ceilDiv s 10 : ℝ) := by simpa using ceilDiv_le_real (n := s) (d := 10) (by decide)
        calc x + y ≤ (s : ℝ) * (10 : ℝ) ^ ae := hs_ge
          _ = ((s : ℝ) / 10) * (10 : ℝ) ^ (ae + 1) := by rw [zpow_add_one₀ h10.ne']; ring
          _ ≤ (ceilDiv s 10 : ℝ) * (10 : ℝ) ^ (ae + 1) := mul_le_mul_of_nonneg_right hc (zpow_nonneg h10.le _)
      exact ⟨⟨hc0, hval⟩, ⟨hc0, hc1⟩, le_rfl⟩
    · simp only [bleInt_eq, decide_eq_false hhi, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨by lia, hs_ge⟩, ⟨by lia, by lia⟩, by lia⟩
  · have hcond1 : (bltInt 22 diff && bleInt bm SWSCI18_HI) = false := by simp [bltInt_eq, h22]
    have hcond2 : bltInt 22 diff = false := by simp [bltInt_eq, h22]
    rw [hcond1, ite_eq_right Bool.false_ne_true, hcond2, ite_eq_right Bool.false_ne_true]
    set dN := diff.toNat
    have hdN_eq : (dN : ℤ) = diff := Int.toNat_of_nonneg hdiff0
    have hdN_le : dN ≤ 22 := by lia
    have hp10 : pow10Small dN = (10 : ℤ) ^ dN := pow10Small_eq hdN_le
    have hp10_pos : (0 : ℤ) < pow10Small dN := by rw [hp10]; positivity
    have hceil_ge : (bm : ℝ) * (10 : ℝ) ^ be ≤ (ceilDiv bm (pow10Small dN) : ℝ) * (10 : ℝ) ^ ae := by
      have hc := ceilDiv_le_real (n := bm) (d := pow10Small dN) hp10_pos
      have hexp : ae = be + (dN : ℤ) := by lia
      rw [hexp, zpow_add₀ h10.ne', zpow_natCast]
      calc (bm : ℝ) * (10 : ℝ) ^ be
          = ((bm : ℝ) / ((10 : ℝ) ^ dN)) * ((10 : ℝ) ^ be * (10 : ℝ) ^ dN) := by
            have hne : (10 : ℝ) ^ dN ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ (ceilDiv bm (pow10Small dN) : ℝ) * ((10 : ℝ) ^ be * (10 : ℝ) ^ dN) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa [hp10] using hc
    set s := am + ceilDiv bm (pow10Small dN)
    have hcb_le : ceilDiv bm (pow10Small dN) ≤ bm := by
      apply ceilDiv_le_of_mul_le hbm.1 hp10_pos
      have h1 : (1 : ℤ) ≤ pow10Small dN := by lia
      nlinarith
    have hs_nn : 0 ≤ s := by have := ceilDiv_nonneg hbm.1 hp10_pos; lia
    have hs_ge : x + y ≤ (s : ℝ) * (10 : ℝ) ^ ae := by
      dsimp only [s]; push_cast; rw [add_mul]; linarith
    by_cases hhi : SWSCI18_HI ≤ s
    · simp only [bleInt_eq, decide_eq_true hhi, ↓reduceIte]
      have hc0 := ceilDiv_nonneg hs_nn (by decide : (0 : ℤ) < 10)
      have hc1 : ceilDiv s 10 < SWSCI18_HI := by
        have : ceilDiv s 10 ≤ SWSCI18_HI - 1 :=
          ceilDiv_le_of_mul_le hs_nn (by decide) (by unfold SWSCI18_HI at *; lia)
        lia
      have hval : x + y ≤ (ceilDiv s 10 : ℝ) * (10 : ℝ) ^ (ae + 1) := by
        have hc : (s : ℝ) / 10 ≤ (ceilDiv s 10 : ℝ) := by simpa using ceilDiv_le_real (n := s) (d := 10) (by decide)
        calc x + y ≤ (s : ℝ) * (10 : ℝ) ^ ae := hs_ge
          _ = ((s : ℝ) / 10) * (10 : ℝ) ^ (ae + 1) := by rw [zpow_add_one₀ h10.ne']; ring
          _ ≤ (ceilDiv s 10 : ℝ) * (10 : ℝ) ^ (ae + 1) := mul_le_mul_of_nonneg_right hc (zpow_nonneg h10.le _)
      exact ⟨⟨hc0, hval⟩, ⟨hc0, hc1⟩, le_rfl⟩
    · simp only [bleInt_eq, decide_eq_false hhi, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨hs_nn, hs_ge⟩, ⟨hs_nn, by lia⟩, by lia⟩

theorem fastAdd_mem_norm_exp {x y : ℝ} {a b : SwSci18}
    (ha : SwSci18.MemUpper x a) (hb : SwSci18.MemUpper y b)
    (han : SwSci18.Norm a) (hbn : SwSci18.Norm b) :
    SwSci18.MemUpper (x + y) (fastAdd a b) ∧
    SwSci18.Norm (fastAdd a b) ∧
    (fastAdd a b).exp10 ≤ max a.exp10 b.exp10 + 1 := by
  unfold fastAdd
  by_cases ha0 : a.mant = 0
  · simp only [ha0, beq_self_eq_true, ↓reduceIte]
    have hx0 : x ≤ 0 := by have := ha.2; unfold SwSci18.val at this; rw [ha0] at this; simpa using this
    exact ⟨⟨hb.1, by linarith [hb.2]⟩, hbn, by lia⟩
  · simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
    by_cases hb0 : b.mant = 0
    · simp only [hb0, beq_self_eq_true, ↓reduceIte]
      have hy0 : y ≤ 0 := by have := hb.2; unfold SwSci18.val at this; rw [hb0] at this; simpa using this
      exact ⟨⟨ha.1, by linarith [ha.2]⟩, han, by lia⟩
    · simp only [beq_false_of_ne hb0, Bool.false_eq_true, ↓reduceIte]
      by_cases hba : b.exp10 ≤ a.exp10
      · simp only [bleInt_eq, decide_eq_true hba, ↓reduceIte]
        have h := fastAddOrdered_mem_norm han hbn hba ha.2 hb.2
        exact ⟨h.1, h.2.1, le_trans h.2.2 (by lia)⟩
      · simp only [bleInt_eq, decide_eq_false hba, Bool.false_eq_true, ↓reduceIte]
        have h := fastAddOrdered_mem_norm hbn han (by lia) hb.2 ha.2
        rw [add_comm y x] at h
        exact ⟨h.1, h.2.1, le_trans h.2.2 (by lia)⟩

/-! ### Exponential and Fixed-Point Conversion Soundness -/

private theorem swDownCeil_lt : ∀ (f : ℕ) (m e : ℤ), 0 ≤ m → m ≤ (SW_NORM_HI - 1) * (10 : ℤ) ^ f →
    (swDownCeil f m e).1 < SW_NORM_HI
  | 0, m, _, _, hm1 => by
    simp only [pow_zero, mul_one] at hm1
    unfold swDownCeil; lia
  | f + 1, m, e, hm0, hm1 => by
    unfold swDownCeil
    by_cases hge : SW_NORM_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true hge, ↓reduceIte]
      have hc0 := ceilDiv_nonneg hm0 (by decide : (0 : ℤ) < 10)
      have hc1 : ceilDiv m 10 ≤ (SW_NORM_HI - 1) * (10 : ℤ) ^ f := by
        apply ceilDiv_le_of_mul_le hm0 (by decide)
        rw [pow_succ, ← mul_assoc] at hm1; exact hm1
      exact swDownCeil_lt f _ _ hc0 hc1
    · simp only [bleInt_eq, decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
      lia

private theorem swSquareHi_lt : ∀ (k : ℕ) (m e : ℤ), 0 ≤ m → m < (10 : ℤ) ^ 40 →
    (swSquareHi k m e).1 < (10 : ℤ) ^ 40
  | 0, _, _, _, hm1 => hm1
  | k + 1, m, e, hm0, hm1 => by
    unfold swSquareHi
    have hsq0 : 0 ≤ m * m := Int.mul_nonneg hm0 hm0
    have hsq1 : m * m ≤ (SW_NORM_HI - 1) * (10 : ℤ) ^ 64 := by
      have h1 : m * m < (10 : ℤ) ^ 40 * (10 : ℤ) ^ 40 := by nlinarith
      have h2 : (10 : ℤ) ^ 40 * (10 : ℤ) ^ 40 ≤ (SW_NORM_HI - 1) * (10 : ℤ) ^ 64 := by
        unfold SW_NORM_HI; norm_num
      lia
    have hd_lt := swDownCeil_lt 64 (m * m) (2 * e) hsq0 hsq1
    have hd_nn : 0 ≤ (swDownCeil 64 (m * m) (2 * e)).1 := by
      have haux : ∀ (f : ℕ) (a b : ℤ), 0 ≤ a → 0 ≤ (swDownCeil f a b).1 := by
        intro f; induction f with
        | zero => intro a b ha; exact ha
        | succ f ih =>
          intro a b ha; unfold swDownCeil; split
          · exact ih _ _ (ceilDiv_nonneg ha (by decide))
          · exact ha
      exact haux 64 _ _ hsq0
    exact swSquareHi_lt k _ _ hd_nn (lt_trans hd_lt (by unfold SW_NORM_HI; norm_num))

private theorem swCeilDivN_le_of_mul_le {a b c : ℕ} (hb : 0 < b) (h : a ≤ c * b) :
    swCeilDivN a b ≤ c := by
  unfold swCeilDivN
  have hlt : a + (b - 1) < (c + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul]; lia
  have hsub : a + b - 1 = a + (b - 1) := by lia
  rw [hsub]
  have hdiv : (a + (b - 1)) / b < c + 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hlt)
  lia

-- Clean parametric version of `swExpTaylorHi_lt`:
private theorem swExpTaylorHi_bound : ∀ (f j num den2k term acc : ℕ),
    1 ≤ j → 16 * num ≤ den2k → term ≤ SW_PREC →
    (swExpTaylorHi f j num den2k term acc).1 ≤ SW_PREC ∧
    (swExpTaylorHi f j num den2k term acc).2 ≤ acc + f * SW_PREC
  | 0, _, _, _, _, _, _, _, ht => ⟨ht, by simp [swExpTaylorHi]⟩
  | f + 1, j, num, den2k, term, acc, hj, hnd, ht => by
    unfold swExpTaylorHi
    have hnext : swCeilDivN (term * num) (den2k * j) ≤ SW_PREC := by
      by_cases hd0 : den2k * j = 0
      · unfold swCeilDivN; simp [hd0]
      · have hpos : 0 < den2k * j := Nat.pos_of_ne_zero hd0
        have hmul : term * num ≤ SW_PREC * (den2k * j) :=
          Nat.mul_le_mul ht (Nat.le_trans (by lia) (Nat.le_mul_of_pos_right den2k hj))
        exact swCeilDivN_le_of_mul_le hpos hmul
    have hrec := swExpTaylorHi_bound f (j + 1) num den2k
      (swCeilDivN (term * num) (den2k * j)) (acc + swCeilDivN (term * num) (den2k * j))
      (by lia) hnd hnext
    exact ⟨hrec.1, by calc _ ≤ acc + swCeilDivN (term * num) (den2k * j) + f * SW_PREC := hrec.2
      _ ≤ acc + SW_PREC + f * SW_PREC := Nat.add_le_add_right (Nat.add_le_add_left hnext acc) _
      _ = acc + (f + 1) * SW_PREC := by ring⟩

private theorem swExpHalvings_spec : ∀ (f num den k : ℕ), 0 < den → 16 * num ≤ den * 2 ^ f →
    16 * num ≤ den * 2 ^ (swExpHalvings f num den k - k)
  | 0, num, den, k, _, h => by simpa [swExpHalvings] using h
  | f + 1, num, den, k, hden, h => by
    unfold swExpHalvings
    by_cases hle : 16 * num ≤ den
    · rw [Nat.ble_eq.mpr hle, ite_eq_left rfl, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      exact hle
    · have hbf : Nat.ble (16 * num) den = false := by
        cases hb : Nat.ble (16 * num) den; · rfl
        · exact absurd (Nat.ble_eq.mp hb) hle
      rw [hbf, ite_eq_right Bool.false_ne_true]
      have hge : k + 1 ≤ swExpHalvings f num (2 * den) (k + 1) := by
        have haux : ∀ (g a b c : ℕ), c ≤ swExpHalvings g a b c := by
          intro g; induction g with
          | zero => intro _ _ c; exact Nat.le_refl c
          | succ g ih =>
            intro a b c; unfold swExpHalvings; split
            · exact Nat.le_refl c
            · exact Nat.le_trans (Nat.le_succ c) (ih a (2 * b) (c + 1))
        exact haux f num (2 * den) (k + 1)
      have hrec := swExpHalvings_spec f num (2 * den) (k + 1) (by lia) (by
        have h2 : 2 * den * 2 ^ f = den * 2 ^ (f + 1) := by rw [Nat.pow_succ]; ring
        rw [h2]; exact h)
      have heq : 2 * den * 2 ^ (swExpHalvings f num (2 * den) (k + 1) - (k + 1)) =
          den * 2 ^ (swExpHalvings f num (2 * den) (k + 1) - k) := by
        have hsub : swExpHalvings f num (2 * den) (k + 1) - k =
            (swExpHalvings f num (2 * den) (k + 1) - (k + 1)) + 1 := by lia
        rw [hsub, Nat.pow_succ]; ring
      rw [← heq]; exact hrec

theorem mom_expPosHiSci18_sound {num den : ℕ} (hden : 0 < den) (hsmall : 16 * num ≤ den * 2 ^ 64) :
    SwSci18.MemUpper (Real.exp ((num : ℝ) / (den : ℝ))) (expPosHiSci18 num den) ∧
    SwSci18.Norm (expPosHiSci18 num den) := by
  have hs := expPosHi20_sound hden hsmall
  dsimp only at hs
  unfold expPosHiSci18
  have hmem := SwSci18.normPos_mem (expPosHi20 num den).1 (expPosHi20 num den).2 hs.2
  have hm_lt : (expPosHi20 num den).1 ≤ (10 : ℤ) ^ 146 := by
    unfold expPosHi20
    simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
    by_cases hnum : num = 0
    · subst hnum; simp only [beq_self_eq_true, ↓reduceIte]; unfold SW_PREC; norm_num
    · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
      set k := swExpHalvings 64 num den 0
      have hnd : 16 * num ≤ den * 2 ^ k := by
        simpa [k] using swExpHalvings_spec 64 num den 0 hden hsmall
      have ht := swExpTaylorHi_bound 16 1 num (den * 2 ^ k) SW_PREC SW_PREC (Nat.le_refl 1) hnd (Nat.le_refl _)
      have hrem : swCeilDivN ((swExpTaylorHi 16 1 num (den * 2 ^ k) SW_PREC SW_PREC).1 * num * 18)
          (den * 2 ^ k * 17 * 17) ≤ SW_PREC := by
        have hpos : 0 < den * 2 ^ k * 17 * 17 := by positivity
        have hmul : (swExpTaylorHi 16 1 num (den * 2 ^ k) SW_PREC SW_PREC).1 * num * 18 ≤
            SW_PREC * (den * 2 ^ k * 17 * 17) := by
          have h1 : num * 18 ≤ den * 2 ^ k * 17 * 17 := by
            have : 18 * num ≤ 16 * num * 2 := by lia
            have : 16 * num * 2 ≤ den * 2 ^ k * 2 := Nat.mul_le_mul_right 2 hnd
            have : den * 2 ^ k * 2 ≤ den * 2 ^ k * (17 * 17) := Nat.mul_le_mul_left _ (by decide)
            rw [Nat.mul_assoc (den * 2 ^ k) 17 17]; rw [Nat.mul_comm num 18]
            exact Nat.le_trans ‹18 * num ≤ _› (Nat.le_trans ‹_ ≤ den * 2 ^ k * 2› ‹_›)
          have h2 := Nat.mul_le_mul ht.1 h1
          simpa [Nat.mul_assoc] using h2
        exact swCeilDivN_le_of_mul_le hpos hmul
      have hbase_lt : (((swExpTaylorHi 16 1 num (den * 2 ^ k) SW_PREC SW_PREC).2 +
          swCeilDivN ((swExpTaylorHi 16 1 num (den * 2 ^ k) SW_PREC SW_PREC).1 * num * 18)
            (den * 2 ^ k * 17 * 17) : ℕ) : ℤ) < (10 : ℤ) ^ 40 := by
        have h1 : (swExpTaylorHi 16 1 num (den * 2 ^ k) SW_PREC SW_PREC).2 +
            swCeilDivN ((swExpTaylorHi 16 1 num (den * 2 ^ k) SW_PREC SW_PREC).1 * num * 18)
              (den * 2 ^ k * 17 * 17) ≤ 18 * SW_PREC := by
          calc _ ≤ (SW_PREC + 16 * SW_PREC) + SW_PREC := Nat.add_le_add ht.2 hrem
            _ = 18 * SW_PREC := by ring
        have h2 : (18 * SW_PREC : ℕ) < 10 ^ 40 := by unfold SW_PREC; decide
        exact_mod_cast Nat.lt_of_le_of_lt h1 h2
      have hsq := swSquareHi_lt k _ (-22) (Int.natCast_nonneg _) hbase_lt
      exact le_trans hsq.le (by norm_num)
  exact ⟨hmem, (SwSci18.normPos_norm_exp hm_lt).1⟩

private theorem swDownFloor_ge_prec : ∀ (f : ℕ) (m e : ℤ),
    SW_PREC ≤ m → SW_PREC ≤ (swDownFloor f m e).1
  | 0, _, _, hm => hm
  | f + 1, m, e, hm => by
    unfold swDownFloor
    by_cases h1 : SW_NORM_HI ≤ m
    · simp only [bleInt_eq, decide_eq_true h1, ↓reduceIte]
      apply swDownFloor_ge_prec f
      have hd := Int.mul_ediv_add_emod m 10
      have hm1 := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 10)
      unfold SW_NORM_HI SW_PREC at *; lia
    · simp only [bleInt_eq, decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]; exact hm

private theorem swDownFloor_exp_ge : ∀ (d f : ℕ) (m e : ℤ),
    d ≤ f → (SW_PREC : ℤ) * (10 : ℤ) ^ d ≤ m → e + d ≤ (swDownFloor f m e).2
  | 0, f, m, e, _, _ => by
    have hmono : ∀ (g : ℕ) (a b : ℤ), b ≤ (swDownFloor g a b).2 := by
      intro g; induction g with
      | zero => intro _ b; exact le_rfl
      | succ g ih =>
        intro a b; unfold swDownFloor; split
        · exact le_trans (by lia) (ih _ _)
        · exact le_rfl
    simpa using hmono f m e
  | d + 1, 0, _, _, hdf, _ => by lia
  | d + 1, f + 1, m, e, hdf, hm => by
    unfold swDownFloor
    have h10d : (10 : ℤ) ^ (d + 1) = (10 : ℤ) ^ d * 10 := pow_succ 10 d
    have hge : SW_NORM_HI ≤ m := by
      have h10_1 : (1 : ℤ) ≤ (10 : ℤ) ^ d := one_le_pow₀ (by decide)
      have hmul : (SW_PREC : ℤ) * 10 ≤ (SW_PREC : ℤ) * ((10 : ℤ) ^ d * 10) := by
        have hsp : (0 : ℤ) ≤ (SW_PREC : ℤ) := Int.natCast_nonneg _
        nlinarith
      rw [h10d] at hm
      have hnh : (SW_NORM_HI : ℤ) = (SW_PREC : ℤ) * 10 := by decide
      lia
    simp only [bleInt_eq, decide_eq_true hge, ↓reduceIte]
    have hm' : (SW_PREC : ℤ) * (10 : ℤ) ^ d ≤ m / 10 := by
      have hd := Int.mul_ediv_add_emod m 10
      have hm1 := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 10)
      rw [h10d] at hm; nlinarith
    have hrec := swDownFloor_exp_ge d f (m / 10) (e + 1) (by lia) hm'
    push_cast; lia

private theorem swSquareLo_ge : ∀ (k : ℕ) (m e : ℤ),
    SW_PREC ≤ m → -22 ≤ e → SW_PREC ≤ (swSquareLo k m e).1 ∧ -22 ≤ (swSquareLo k m e).2
  | 0, _, _, hm, he => ⟨hm, he⟩
  | k + 1, m, e, hm, he => by
    unfold swSquareLo; dsimp only
    have hsq : (SW_PREC : ℤ) * (10 : ℤ) ^ 22 ≤ m * m := by
      have h1 : (SW_PREC : ℤ) = (10 : ℤ) ^ 22 := by decide
      rw [← h1]; nlinarith
    have hm' := swDownFloor_ge_prec 64 (m * m) (2 * e) (by unfold SW_PREC at *; nlinarith)
    have he' := swDownFloor_exp_ge 22 64 (m * m) (2 * e) (by decide) hsq
    have he2 : -22 ≤ (swDownFloor 64 (m * m) (2 * e)).2 := by lia
    exact swSquareLo_ge k _ _ hm' he2

private theorem swExpTaylorLo_ge : ∀ (f j num den2k term acc : ℕ),
    acc ≤ swExpTaylorLo f j num den2k term acc
  | 0, _, _, _, _, _ => Nat.le_refl _
  | f + 1, j, num, den2k, _term, acc =>
    Nat.le_trans (Nat.le_add_right acc _) (swExpTaylorLo_ge f (j + 1) num den2k _ _)

theorem expNegHiSci18_sound (num : ℕ) {den : ℕ} (hden : 0 < den) :
    SwSci18.MemUpper (Real.exp (-((num : ℝ) / (den : ℝ)))) (expNegHiSci18 num den) ∧
    SwSci18.Norm (expNegHiSci18 num den) ∧
    (expNegHiSci18 num den).exp10 ≤ 128 := by
  have hs := swExpPosLo20_sound num hden
  dsimp only at hs
  have hge : SW_PREC ≤ (swExpPosLo20 num den).1 ∧ -22 ≤ (swExpPosLo20 num den).2 := by
    unfold swExpPosLo20
    simp only [beq_false_of_ne hden.ne', Bool.false_eq_true, ↓reduceIte]
    by_cases hnum : num = 0
    · subst hnum; simp
    · simp only [beq_false_of_ne hnum, Bool.false_eq_true, ↓reduceIte]
      exact swSquareLo_ge _ _ (-22) (by exact_mod_cast swExpTaylorLo_ge 16 1 _ _ SW_PREC SW_PREC) le_rfl
  unfold expNegHiSci18
  have hmlo_pos : 0 < (swExpPosLo20 num den).1 := hs.1
  have hnot0 : ¬ (swExpPosLo20 num den).1 ≤ 0 := by lia
  simp only [bleInt_eq, decide_eq_false hnot0, Bool.false_eq_true, ↓reduceIte]
  set mLo := (swExpPosLo20 num den).1
  set eLo := (swExpPosLo20 num den).2
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hmem : SwSci18.MemUpper (Real.exp (-((num : ℝ) / (den : ℝ))))
      (SwSci18.normPos (ceilDiv ((SW_PREC : ℤ) * SW18) mLo) (-eLo - 40)) := by
    apply SwSci18.normPos_mem
    have hmul_pos : 0 < (mLo : ℝ) * (10 : ℝ) ^ eLo :=
      mul_pos (Int.cast_pos.mpr hmlo_pos) (zpow_pos h10 eLo)
    have hinv : Real.exp (-((num : ℝ) / (den : ℝ))) ≤ ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hmul_pos hs.2
    have hceil := ceilDiv_le_real (n := (SW_PREC : ℤ) * SW18) (d := mLo) hmlo_pos
    have h40 : (((SW_PREC : ℤ) * SW18 : ℤ) : ℝ) = (10 : ℝ) ^ (40 : ℤ) := by
      norm_num [SW_PREC, SW18]
    calc Real.exp (-((num : ℝ) / (den : ℝ)))
        ≤ ((mLo : ℝ) * (10 : ℝ) ^ eLo)⁻¹ := hinv
      _ = ((((SW_PREC : ℤ) * SW18 : ℤ) : ℝ) / (mLo : ℝ)) * (10 : ℝ) ^ (-eLo - 40) := by
        rw [h40, zpow_sub₀ h10.ne', zpow_neg]
        have hne1 : (mLo : ℝ) ≠ 0 := (Int.cast_pos.mpr hmlo_pos).ne'
        have hne2 : (10 : ℝ) ^ eLo ≠ 0 := (zpow_pos h10 eLo).ne'
        have hne3 : (10 : ℝ) ^ (40 : ℤ) ≠ 0 := by positivity
        field_simp [hne1, hne2, hne3]
      _ ≤ (ceilDiv ((SW_PREC : ℤ) * SW18) mLo : ℝ) * (10 : ℝ) ^ (-eLo - 40) :=
        mul_le_mul_of_nonneg_right hceil (zpow_nonneg h10.le _)
  have hceil_bd : ceilDiv ((SW_PREC : ℤ) * SW18) mLo ≤ (10 : ℤ) ^ 146 := by
    apply ceilDiv_le_of_mul_le (by unfold SW_PREC SW18; decide) hmlo_pos
    have h1 : (1 : ℤ) ≤ mLo := by lia
    have h2 : (SW_PREC : ℤ) * SW18 ≤ (10 : ℤ) ^ 146 := by unfold SW_PREC SW18; norm_num
    nlinarith
  have hne := SwSci18.normPos_norm_exp (e := -eLo - 40) hceil_bd
  exact ⟨hmem, hne.1, le_trans hne.2 (by lia)⟩

theorem ceilDivN_ge_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivN a b : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have hnat : a ≤ ceilDivN a b * b := by
    unfold ceilDivN
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hml := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdm; lia
  exact_mod_cast hnat

theorem swSciToFix_sound {x : ℝ} {a : SwSci18}
    (ha : SwSci18.MemUpper x a) (han : a.mant < SWSCI18_HI) (he : a.exp10 < 2 ^ 60) :
    x ≤ (swSciToFix a : ℝ) / (MONE : ℝ) := by
  unfold swSciToFix
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h2p : (0 : ℝ) < (MONE : ℝ) := sci_mone_pos
  by_cases hm0 : a.mant ≤ 0
  · simp only [bleInt_eq, decide_eq_true hm0, ↓reduceIte, Nat.cast_zero, zero_div]
    exact ha.2.trans (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) (zpow_nonneg h10.le _))
  · simp only [bleInt_eq, decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    have hm_nn : (a.mant.toNat : ℤ) = a.mant := Int.toNat_of_nonneg (by lia)
    have hm_R : (a.mant.toNat : ℝ) = (a.mant : ℝ) := by exact_mod_cast hm_nn

    by_cases he0 : 0 ≤ a.exp10
    · rw [decide_eq_true he0, ite_eq_left rfl]
      have he_eq : (a.exp10.toNat : ℤ) = a.exp10 := Int.toNat_of_nonneg he0
      have he_lt : a.exp10.toNat < 2 ^ 64 := by
        have h1 : (a.exp10.toNat : ℤ) < 2 ^ 60 := by rw [he_eq]; exact he
        have h2 : a.exp10.toNat < 2 ^ 60 := by exact_mod_cast h1
        exact Nat.lt_trans h2 (by decide)
      have hp_pos : 0 ≤ swPow10Int a.exp10.toNat := (swPow10Int_pos he_lt).le
      have hp_R : ((swPow10Int a.exp10.toNat).toNat : ℝ) = (10 : ℝ) ^ a.exp10.toNat := by
        rw [← swPow10Int_real he_lt]; exact_mod_cast Int.toNat_of_nonneg hp_pos
      rw [Nat.cast_mul, Nat.cast_mul, hm_R, hp_R, mul_div_cancel_right₀ _ h2p.ne']
      have := ha.2; unfold SwSci18.val at this
      rw [← he_eq, zpow_natCast] at this; exact this
    · rw [decide_eq_false he0, ite_eq_right Bool.false_ne_true]
      set negE := (-a.exp10).toNat
      have hnegE_eq : (negE : ℤ) = -a.exp10 := Int.toNat_of_nonneg (by lia)
      by_cases h60 : negE ≤ 60
      · rw [Nat.ble_eq.mpr h60, ite_eq_left rfl]
        have hlt64 : negE < 2 ^ 64 := Nat.lt_of_le_of_lt h60 (by decide)
        have hp_pos : 0 < (swPow10Int negE).toNat := by
          have h1 := swPow10Int_pos hlt64
          have h2 : ((swPow10Int negE).toNat : ℤ) = swPow10Int negE := Int.toNat_of_nonneg h1.le
          lia
        have hp_R : ((swPow10Int negE).toNat : ℝ) = (10 : ℝ) ^ negE := by
          rw [← swPow10Int_real hlt64]; exact_mod_cast Int.toNat_of_nonneg (swPow10Int_pos hlt64).le
        have hceil := ceilDivN_ge_real (a.mant.toNat * MONE) (swPow10Int negE).toNat hp_pos
        calc x ≤ a.val := ha.2
          _ = (((a.mant.toNat * MONE : ℕ) : ℝ) / ((swPow10Int negE).toNat : ℝ)) / (MONE : ℝ) := by
            unfold SwSci18.val
            have hexp : a.exp10 = -(negE : ℤ) := by
              rw [hnegE_eq, neg_neg]
            rw [hexp, zpow_neg, zpow_natCast, Nat.cast_mul, hm_R, hp_R,
              div_right_comm, mul_div_cancel_right₀ _ h2p.ne', div_eq_mul_inv]
          _ ≤ (ceilDivN (a.mant.toNat * MONE) (swPow10Int negE).toNat : ℝ) / (MONE : ℝ) :=
            div_le_div_of_nonneg_right hceil h2p.le
      · have hbf : Nat.ble negE 60 = false := by
          cases hb : Nat.ble negE 60; · rfl
          · exact absurd (Nat.ble_eq.mp hb) h60
        rw [hbf, ite_eq_right Bool.false_ne_true, Nat.cast_one]
        have hmR : (a.mant : ℝ) ≤ (10 : ℝ) ^ (19 : ℤ) := by
          have : a.mant ≤ (10 : ℤ) ^ 19 := by rw [← swsci18_hi_eq]; exact Int.le_of_lt han
          exact_mod_cast this
        have he_le : a.exp10 ≤ -61 := by
          have h61 : (61 : ℤ) ≤ (negE : ℤ) := by exact_mod_cast (show 61 ≤ negE by exact Nat.succ_le_of_lt (Nat.lt_of_not_ge h60))
          rw [hnegE_eq] at h61; exact Int.le_neg_of_le_neg (by simpa using h61)
        calc x ≤ a.val := ha.2
          _ ≤ (10 : ℝ) ^ (19 : ℤ) * (10 : ℝ) ^ (-61 : ℤ) :=
            mul_le_mul hmR (zpow_le_zpow_right₀ (by norm_num) he_le) (zpow_nonneg h10.le _) (by positivity)
          _ = (10 : ℝ) ^ (-42 : ℤ) := by rw [← zpow_add₀ h10.ne']; norm_num
          _ ≤ 1 / (MONE : ℝ) := by
            have h2_128 : MONE ≤ 10 ^ 42 := by rw [sci_mone_eq]; decide
            have h2_128R : (MONE : ℝ) ≤ (10 : ℝ) ^ (42 : ℕ) := by exact_mod_cast h2_128
            rw [show (-42 : ℤ) = -((42 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
            exact one_div_le_one_div_of_le h2p h2_128R

theorem fixToSwSci18_sound {v : ℕ} (hv : v < 2 ^ MH) :
    SwSci18.MemUpper ((v : ℝ) / (MONE : ℝ)) (fixToSwSci18 v) ∧
    SwSci18.Norm (fixToSwSci18 v) := by
  unfold fixToSwSci18
  by_cases hv0 : v = 0
  · subst hv0; simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
    exact ⟨SwSci18.zero_mem le_rfl, ⟨le_rfl, by decide⟩⟩
  · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte]
    have hpow2 : SwSci18.MemUpper (1 / (MONE : ℝ)) SW_POW2_128_SCI := by
      refine ⟨by decide, ?_⟩
      unfold SW_POW2_128_SCI SwSci18.val
      have h10 : (0 : ℝ) < (10 : ℝ) ^ (57 : ℕ) := pow_pos (by norm_num) 57
      have hnat : 10 ^ 57 ≤ MONE * 2938735877055718770 := by rw [sci_mone_eq]; decide
      have hR : (10 : ℝ) ^ (57 : ℕ) ≤ (2938735877055718770 : ℝ) * (MONE : ℝ) := by
        rw [mul_comm]; exact_mod_cast hnat
      rw [show (-57 : ℤ) = -((57 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
        div_le_div_iff₀ sci_mone_pos h10]
      change (1 : ℝ) * (10 : ℝ) ^ (57 : ℕ) ≤ (2938735877055718770 : ℝ) * (MONE : ℝ)
      rwa [one_mul]
    have hpow2_n : SwSci18.Norm SW_POW2_128_SCI := ⟨by decide, by decide⟩
    have hv_le : v ≤ 10 ^ 146 := by
      have h1 : 2 ^ MH < 10 ^ 146 := by unfold MH; decide
      lia
    have hmem := SwSci18.mom_mul_mem (Nat.cast_nonneg v) (by positivity) (SwSci18.ofNat_mem v) hpow2
    have hnorm := (SwSci18.mul_norm_exp (SwSci18.ofNat_norm_exp hv_le).1 hpow2_n).1
    rw [mul_one_div] at hmem
    exact ⟨hmem, hnorm⟩


theorem sw_exp_small_bound {si sn cap : ℕ} (hsi : 0 < si) (hcap : cap < 2048) :
    16 * ((4 - sn) * cap) ≤ 4 * si * 2 ^ 64 := by
  have h1 : 16 * ((4 - sn) * cap) ≤ 16 * (4 * 2048) :=
    Nat.mul_le_mul_left 16 (Nat.mul_le_mul (Nat.sub_le 4 sn) (Nat.le_of_lt hcap))
  have h2 : 16 * (4 * 2048) ≤ 4 * 2 ^ 64 := by decide
  have h3 : 4 * 2 ^ 64 ≤ 4 * si * 2 ^ 64 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hsi)
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

theorem mEPosStep_sound {si sn : ℕ} (hsi : 0 < si) :
    let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
    SwSci18.MemUpper (Real.exp β) (mEPosStep si sn) ∧ SwSci18.Norm (mEPosStep si sn) := by
  intro β
  unfold mEPosStep
  by_cases h4 : sn = 4
  · subst h4; simp only [beq_self_eq_true, ↓reduceIte]
    have hβ : β = 0 := by simp [β]
    rw [hβ, Real.exp_zero]; exact ⟨SwSci18.one_mem, SwSci18.one_norm⟩
  · simp only [beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
    have hsm : 16 * (4 - sn) ≤ 4 * si * 2 ^ 64 := by
      simpa [Nat.mul_one] using sw_exp_small_bound (cap := 1) hsi (by decide)
    have h := mom_expPosHiSci18_sound (num := 4 - sn) (den := 4 * si) (by lia) hsm
    have harg : ((4 - sn : ℕ) : ℝ) / ((4 * si : ℕ) : ℝ) = β := by dsimp [β]; push_cast; ring
    rw [harg] at h; exact h

theorem mEPosPow_sound {si sn : ℕ} (hsi : 0 < si) :
    let β : ℝ := ((4 - sn : ℕ) : ℝ) / (4 * (si : ℝ))
    ∀ (k : ℕ), SwSci18.MemUpper (Real.exp (β * (k : ℝ))) (mEPosPow si sn k) ∧
               SwSci18.Norm (mEPosPow si sn k) := by
  intro β k
  induction k with
  | zero =>
    simp only [mEPosPow, Nat.cast_zero, mul_zero, Real.exp_zero]
    exact ⟨SwSci18.one_mem, SwSci18.one_norm⟩
  | succ k ih =>
    unfold mEPosPow
    have hst := mEPosStep_sound (sn := sn) hsi
    have hmul := SwSci18.mom_mul_mem (Real.exp_pos _).le (Real.exp_pos _).le ih.1 hst.1
    have hexp : Real.exp (β * (k : ℝ)) * Real.exp β = Real.exp (β * ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp] at hmul
    exact ⟨hmul, (SwSci18.mul_norm_exp ih.2 hst.2).1⟩

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
