import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajEvalCore
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of Tilted-SWAR Arithmetic, `SwSci18` Ops, and Tilted Bin Coefficients (`SwMomSoundArith`)

Bridges the pure-`Init` tilted SWAR moment DP (`SwMomTrajCore`) to real inequalities:
1. `MW = 320`-bit lane arithmetic and exactness of `mShiftSrc`, `mAccTerms`, `mDivP`, `mBinStep`.
2. Outward `SwSci18` arithmetic (`mul`, `mulNat`, `divNatCeil`, `sub18Lo`, `fastAdd`,
   `expPosHiSci18`, `expNegHiSci18`, `swSciToFix`, `fixToSwSci18`) with mantissa/exponent bounds.
3. Tilted bin coefficient bounds (`mBinCoeffs_sound`) from `SwBinFullValid` and
   initial-row bounds (`mInitRows_sound`) from `SwHeadSeedValid` (or `fp = 0`).
4. Final per-group untilt + subtraction + scaling soundness (`momCheck_sound`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. SWAR `MW = 320` Lane Arithmetic -/

/-- Well-formedness of a `sz`-lane tilted SWAR vector: every lane is `< 2^MH = 2^160`. -/
def MWF (sz x : ℕ) : Prop :=
  x < 2 ^ (MW * sz) ∧ ∀ k < sz, mLaneRaw x k < 2 ^ MH

theorem m_one_shl (n : ℕ) : 1 <<< n = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem m_pow_lt {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem m_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem m_pow_mul_lt {a b c : ℕ} (h : a + b < c) : 2 ^ a * 2 ^ b < 2 ^ c := by
  rw [← Nat.pow_add]; exact m_pow_lt h

private theorem m_pow_mul_le {a b c : ℕ} (h : a + b ≤ c) : 2 ^ a * 2 ^ b ≤ 2 ^ c := by
  rw [← Nat.pow_add]; exact m_pow_le h

private theorem m_w_pos : 0 < MW := by decide
theorem m_mh_lt_w : MH < MW := by decide
private theorem m_mp_lt_w : MP < MW := by decide

private theorem m_lt_two_pow_of_testBit {n x : ℕ} (h : ∀ i, n ≤ i → x.testBit i = false) :
    x < 2 ^ n := by
  have hmod : x % 2 ^ n = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · simp [hi]
    · simp only [hi, decide_false, Bool.false_and]
      exact (h i (by lia)).symm
  rw [← hmod]
  exact Nat.mod_lt x (Nat.two_pow_pos n)

theorem testBit_mLaneRaw (x k b : ℕ) :
    (mLaneRaw x k).testBit b = (decide (b < MW) && x.testBit (MW * k + b)) := by
  unfold mLaneRaw
  rw [m_one_shl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

/-- Packed lane sum `∑_{k < n} f k * 2^(MW * k)`. -/
def mPackSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => mPackSum f n + f n * 2 ^ (MW * n)

theorem mPackSum_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, f k = g k) :
    mPackSum f n = mPackSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mPackSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem mPackSum_lt (f : ℕ → ℕ) (n : ℕ) (hf : ∀ k < n, f k < 2 ^ MW) :
    mPackSum f n < 2 ^ (MW * n) := by
  induction n with
  | zero => simp [mPackSum]
  | succ n ih =>
    simp only [mPackSum]
    have h1 := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have h2 : f n ≤ 2 ^ MW - 1 := Nat.le_sub_one_of_lt (hf n (Nat.lt_succ_self n))
    have hmul : MW * (n + 1) = MW * n + MW := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul, Nat.pow_add, Nat.mul_comm (2 ^ (MW * n)) (2 ^ MW)]
    have h3 : f n * 2 ^ (MW * n) ≤ (2 ^ MW - 1) * 2 ^ (MW * n) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ (MW * n) + (2 ^ MW - 1) * 2 ^ (MW * n) = 2 ^ MW * 2 ^ (MW * n) := by
      rw [Nat.add_comm, ← Nat.add_one_mul, Nat.sub_add_cancel (Nat.two_pow_pos _)]
    calc mPackSum f n + f n * 2 ^ (MW * n)
        < 2 ^ (MW * n) + f n * 2 ^ (MW * n) := Nat.add_lt_add_right h1 _
      _ ≤ 2 ^ (MW * n) + (2 ^ MW - 1) * 2 ^ (MW * n) := Nat.add_le_add_left h3 _
      _ = 2 ^ MW * 2 ^ (MW * n) := h4

theorem mLaneRaw_mPackSum (f : ℕ → ℕ) (n : ℕ) (hf : ∀ k < n, f k < 2 ^ MW) :
    ∀ k, mLaneRaw (mPackSum f n) k = if k < n then f k else 0 := by
  induction n with
  | zero =>
    intro k; simp [mPackSum, mLaneRaw]
  | succ n ih =>
    intro k
    have hlt_n := mPackSum_lt f n (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hfn := hf n (Nat.lt_succ_self n)
    unfold mLaneRaw
    rw [m_one_shl, Nat.shiftRight_eq_div_pow]
    simp only [mPackSum]
    by_cases hkn : k < n
    · have hklt : k < n + 1 := Nat.lt_succ_of_lt hkn
      rw [ite_eq_left hklt]
      have hsub : MW * n = MW * k + MW * (n - k) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (Nat.le_of_lt hkn)]
      have hsub1 : MW * (n - k) = MW + MW * (n - k - 1) := by
        rw [show MW + MW * (n - k - 1) = MW * (1 + (n - k - 1)) by rw [Nat.mul_add, Nat.mul_one], Nat.add_comm 1, Nat.sub_add_cancel (by lia)]
      have hpow1 : 2 ^ (MW * n) = 2 ^ (MW * k) * 2 ^ (MW * (n - k)) := by rw [hsub, Nat.pow_add]
      have hpow2 : 2 ^ (MW * (n - k)) = 2 ^ MW * 2 ^ (MW * (n - k - 1)) := by rw [hsub1, Nat.pow_add]
      have hterm : f n * 2 ^ (MW * n) = (f n * 2 ^ (MW * (n - k - 1)) * 2 ^ MW) * 2 ^ (MW * k) := by
        rw [hpow1, hpow2]; ring
      rw [hterm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
      have hih := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) k
      unfold mLaneRaw at hih
      rw [m_one_shl, Nat.shiftRight_eq_div_pow, ite_eq_left hkn] at hih
      exact hih
    · by_cases hkeq : k = n
      · subst hkeq
        rw [ite_eq_left (Nat.lt_succ_self k)]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt_n, Nat.zero_add,
          Nat.mod_eq_of_lt hfn]
      · have hnot : ¬ k < n + 1 := by lia
        rw [ite_eq_right hnot]
        have hlt_all : mPackSum f n + f n * 2 ^ (MW * n) < 2 ^ (MW * k) := by
          have h1 : mPackSum f (n + 1) < 2 ^ (MW * (n + 1)) := mPackSum_lt f (n + 1) hf
          have h2 : 2 ^ (MW * (n + 1)) ≤ 2 ^ (MW * k) := m_pow_le (Nat.mul_le_mul_left MW (by lia))
          exact Nat.lt_of_lt_of_le h1 h2
        rw [Nat.div_eq_of_lt hlt_all, Nat.zero_mod]

theorem eq_mPackSum (sz x : ℕ) (hx : x < 2 ^ (MW * sz)) :
    x = mPackSum (mLaneRaw x) sz := by
  induction sz generalizing x with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hx
    simp only [mPackSum]; lia
  | succ n ih =>
    have hmul : MW * (n + 1) = MW * n + MW := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul, Nat.pow_add] at hx
    let lo := x % 2 ^ (MW * n)
    let hi := x / 2 ^ (MW * n)
    have hlo_lt : lo < 2 ^ (MW * n) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hhi_lt : hi < 2 ^ MW := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hx)
    have hx_split : x = lo + hi * 2 ^ (MW * n) := by
      have h := Nat.div_add_mod x (2 ^ (MW * n))
      rw [Nat.mul_comm] at h; rw [Nat.add_comm]; exact h.symm
    have hlo_lane : ∀ k < n, mLaneRaw x k = mLaneRaw lo k := fun k hk => by
      unfold mLaneRaw
      rw [m_one_shl, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hx_split]
      have hsub : MW * n = MW * k + MW * (n - k) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
      have hsub1 : MW * (n - k) = MW + MW * (n - k - 1) := by
        rw [show MW + MW * (n - k - 1) = MW * (1 + (n - k - 1)) by rw [Nat.mul_add, Nat.mul_one], Nat.add_comm 1, Nat.sub_add_cancel (by lia)]
      have hpow1 : 2 ^ (MW * n) = 2 ^ (MW * k) * 2 ^ (MW * (n - k)) := by rw [hsub, Nat.pow_add]
      have hpow2 : 2 ^ (MW * (n - k)) = 2 ^ MW * 2 ^ (MW * (n - k - 1)) := by rw [hsub1, Nat.pow_add]
      have hterm : hi * 2 ^ (MW * n) = (hi * 2 ^ (MW * (n - k - 1)) * 2 ^ MW) * 2 ^ (MW * k) := by
        rw [hpow1, hpow2]; ring
      rw [hterm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
    have hhi_lane : mLaneRaw x n = hi := by
      unfold mLaneRaw
      rw [m_one_shl, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hhi_lt]
    simp only [mPackSum]
    rw [mPackSum_congr hlo_lane, ← ih lo hlo_lt, hhi_lane]
    exact hx_split

private theorem mPackSum_add (f g : ℕ → ℕ) (n : ℕ) :
    mPackSum f n + mPackSum g n = mPackSum (fun k => f k + g k) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mPackSum]; rw [← ih]; ring

private theorem mPackSum_mul (f : ℕ → ℕ) (c n : ℕ) :
    mPackSum f n * c = mPackSum (fun k => f k * c) n := by
  induction n with
  | zero => simp [mPackSum]
  | succ n ih => simp only [mPackSum]; rw [Nat.add_mul, ih]; ring

private theorem mPackSum_split (f : ℕ → ℕ) (a b : ℕ) :
    mPackSum f (a + b) = mPackSum f a + mPackSum (fun k => f (a + k)) b * 2 ^ (MW * a) := by
  induction b with
  | zero => simp [mPackSum]
  | succ b ih =>
    rw [← Nat.add_assoc]; simp only [mPackSum]
    rw [ih, Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_add, Nat.add_comm b a]

private theorem mRepMask_succ_succ (val m : ℕ) :
    mRepMask val (m + 2) =
      let half := (m + 2) / 2
      let m0 := mRepMask val half
      let dbl := m0 + (m0 <<< (MW * half))
      if (m + 2) % 2 == 0 then dbl else dbl + (val <<< (MW * (2 * half))) := by
  rw [mRepMask]; exact Nat.succ_ne_zero m

theorem mRepMask_eq_mPackSum (val : ℕ) : ∀ n, mRepMask val n = mPackSum (fun _ => val) n
  | 0 => by simp [mRepMask, mPackSum]
  | 1 => by simp [mRepMask, mPackSum]
  | m + 2 => by
    have ih := mRepMask_eq_mPackSum val ((m + 2) / 2)
    let half := (m + 2) / 2
    have hdbl : mPackSum (fun _ => val) half + (mPackSum (fun _ => val) half <<< (MW * half)) =
        mPackSum (fun _ => val) (2 * half) := by
      rw [Nat.shiftLeft_eq, Nat.two_mul, mPackSum_split]
    rw [mRepMask_succ_succ]; dsimp only
    rw [ih, hdbl]
    by_cases hev : ((m + 2) % 2 == 0) = true
    · rw [ite_eq_left hev]
      have hmod : (m + 2) % 2 = 0 := beq_iff_eq.mp hev
      have h2h : 2 * half = m + 2 := by dsimp [half]; lia
      rw [h2h]
    · rw [ite_eq_right hev]
      have h2h : 2 * half + 1 = m + 2 := by
        have hmod : (m + 2) % 2 ≠ 0 := fun hc => hev (beq_iff_eq.mpr hc)
        dsimp [half]; lia
      rw [Nat.shiftLeft_eq]; conv => rhs; rw [← h2h, mPackSum]

theorem mLaneRaw_mRepMask {val : ℕ} (hval : val < 2 ^ MW) (n k : ℕ) :
    mLaneRaw (mRepMask val n) k = if k < n then val else 0 := by
  rw [mRepMask_eq_mPackSum]
  exact mLaneRaw_mPackSum (fun _ => val) n (fun _ _ => hval) k

private theorem testBit_mRepMask {val : ℕ} (hval : val < 2 ^ MW) (n i : ℕ) :
    (mRepMask val n).testBit i = (decide (i / MW < n) && val.testBit (i % MW)) := by
  have h1 := testBit_mLaneRaw (mRepMask val n) (i / MW) (i % MW)
  have hmod : i % MW < MW := Nat.mod_lt i m_w_pos
  have hdm : MW * (i / MW) + i % MW = i := Nat.div_add_mod i MW
  rw [hdm, decide_eq_true hmod, Bool.true_and, mLaneRaw_mRepMask hval n (i / MW)] at h1
  rw [← h1]
  by_cases hlt : i / MW < n
  · simp [hlt]
  · simp [hlt]

private theorem m_hmask1_lt : M_HMASK1 < 2 ^ MW := by
  unfold M_HMASK1
  rw [Nat.shiftLeft_eq, m_one_shl]
  have h1 : 2 ^ (MW - MH) - 1 < 2 ^ (MW - MH) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos MH)
  rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt m_mh_lt_w)] at h2
  exact h2

theorem mCheckWF_sound {sz x : ℕ} (h : mCheckWF sz (mRepMask M_HMASK1 sz) x = true) :
    MWF sz x := by
  unfold mCheckWF at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hhi, hmid⟩ := h
  have hlt : x < 2 ^ (MW * sz) := by
    rw [Nat.shiftRight_eq_div_pow] at hhi
    exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) hhi
  refine ⟨hlt, fun k hk => ?_⟩
  apply m_lt_two_pow_of_testBit
  intro b hb
  rw [testBit_mLaneRaw]
  by_cases hbw : b < MW
  · simp only [hbw, decide_true, Bool.true_and]
    have hbit := congrArg (fun z => z.testBit (MW * k + b)) hmid
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_mRepMask m_hmask1_lt] at hbit
    have hdiv : (MW * k + b) / MW = k := by
      rw [Nat.mul_add_div m_w_pos, Nat.div_eq_of_lt hbw, Nat.add_zero]
    have hmod : (MW * k + b) % MW = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
    have hmask : M_HMASK1.testBit b = true := by
      unfold M_HMASK1
      rw [Nat.testBit_shiftLeft, m_one_shl, Nat.testBit_two_pow_sub_one]
      have h1 : b - MH < MW - MH := by lia
      simp [hb, h1]
    rw [hdiv, hmod, hmask, decide_eq_true hk, Bool.true_and, Bool.and_true] at hbit
    exact hbit
  · simp [hbw]

theorem mLaneRaw_add {sz a b : ℕ} (ha : a < 2 ^ (MW * sz)) (hb : b < 2 ^ (MW * sz))
    (hsum : ∀ k < sz, mLaneRaw a k + mLaneRaw b k < 2 ^ MW) :
    a + b < 2 ^ (MW * sz) ∧ ∀ k < sz, mLaneRaw (a + b) k = mLaneRaw a k + mLaneRaw b k := by
  have heq : a + b = mPackSum (fun k => mLaneRaw a k + mLaneRaw b k) sz := by
    conv => lhs; rw [eq_mPackSum sz a ha, eq_mPackSum sz b hb, mPackSum_add]
  refine ⟨heq ▸ mPackSum_lt _ sz hsum, fun k hk => ?_⟩
  rw [heq, mLaneRaw_mPackSum _ sz hsum k, ite_eq_left hk]

theorem mLaneRaw_mul {sz a c : ℕ} (ha : a < 2 ^ (MW * sz))
    (hmul : ∀ k < sz, mLaneRaw a k * c < 2 ^ MW) :
    a * c < 2 ^ (MW * sz) ∧ ∀ k < sz, mLaneRaw (a * c) k = mLaneRaw a k * c := by
  have heq : a * c = mPackSum (fun k => mLaneRaw a k * c) sz := by
    conv => lhs; rw [eq_mPackSum sz a ha, mPackSum_mul]
  refine ⟨heq ▸ mPackSum_lt _ sz hmul, fun k hk => ?_⟩
  rw [heq, mLaneRaw_mPackSum _ sz hmul k, ite_eq_left hk]

theorem mLaneRaw_shiftLeft_MP {sz x : ℕ} (hx : MWF sz x) :
    x <<< MP < 2 ^ (MW * sz) ∧ ∀ k < sz, mLaneRaw (x <<< MP) k = mLaneRaw x k * 2 ^ MP := by
  rw [Nat.shiftLeft_eq]
  exact mLaneRaw_mul hx.1 fun k hk =>
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (hx.2 k hk) (Nat.two_pow_pos MP))
      (m_pow_mul_lt (by decide : MH + MP < MW))

theorem mLaneRaw_mShiftSrc {sz x kStart shift : ℕ} (hsh : shift ≤ kStart) :
    let out := mShiftSrc (mkMMasks sz) x kStart shift
    out < 2 ^ (MW * sz) ∧
    ∀ k < sz, mLaneRaw out k = if kStart ≤ k then mLaneRaw x (k - shift) else 0 := by
  intro out
  have hlt : out < 2 ^ (MW * sz) := by
    apply m_lt_two_pow_of_testBit
    intro i hi
    dsimp only [out, mShiftSrc, mkMMasks]
    rw [Nat.testBit_and, m_one_shl, Nat.testBit_two_pow_sub_one]
    have hni : ¬ i < MW * sz := by lia
    simp [hni]
  refine ⟨hlt, fun k hk => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_mLaneRaw]
  by_cases hbw : b < MW
  · simp only [hbw, decide_true, Bool.true_and]
    dsimp only [out, mShiftSrc, mkMMasks]
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      m_one_shl, Nat.testBit_two_pow_sub_one]
    have hidx_lt : MW * k + b < MW * sz := by
      have : MW * (k + 1) ≤ MW * sz := Nat.mul_le_mul_left MW (by lia)
      rw [Nat.mul_add, Nat.mul_one] at this; lia
    simp only [hidx_lt, decide_true, Bool.and_true]
    by_cases hks : kStart ≤ k
    · have hge : MW * kStart ≤ MW * k + b := by
        have := Nat.mul_le_mul_left MW hks; lia
      have hidx : MW * (kStart - shift) + (MW * k + b - MW * kStart) = MW * (k - shift) + b := by
        have h1 : MW * kStart ≤ MW * k := Nat.mul_le_mul_left MW hks
        have h2 : MW * (kStart - shift) = MW * kStart - MW * shift := Nat.mul_sub_left_distrib MW kStart shift
        have h3 : MW * (k - shift) = MW * k - MW * shift := Nat.mul_sub_left_distrib MW k shift
        have h4 : MW * shift ≤ MW * kStart := Nat.mul_le_mul_left MW hsh
        lia
      rw [ite_eq_left hks, testBit_mLaneRaw, decide_eq_true hbw, Bool.true_and,
        decide_eq_true hge, Bool.true_and, hidx]
    · have hlt_a : ¬ MW * kStart ≤ MW * k + b := by
        have : MW * (k + 1) ≤ MW * kStart := Nat.mul_le_mul_left MW (by lia)
        rw [Nat.mul_add, Nat.mul_one] at this; lia
      rw [ite_eq_right hks, decide_eq_false hlt_a, Bool.false_and, Nat.zero_testBit]
  · simp only [hbw, decide_false, Bool.false_and]
    split
    · rw [testBit_mLaneRaw, decide_eq_false hbw, Bool.false_and]
    · exact (Nat.zero_testBit b).symm

theorem mLaneRaw_mDivP {sz z : ℕ} (hz : z < 2 ^ (MW * sz))
    (hbd : ∀ k < sz, mLaneRaw z k + (2 ^ MP - 1) < 2 ^ MW) :
    let out := mDivP (mkMMasks sz) z
    out < 2 ^ (MW * sz) ∧
    ∀ k < sz, mLaneRaw out k = (mLaneRaw z k + (2 ^ MP - 1)) / 2 ^ MP := by
  intro out
  have hpm1_lt : M_PMASK1 < 2 ^ MW := by
    unfold M_PMASK1; rw [m_one_shl]
    exact Nat.lt_trans (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (m_pow_lt m_mp_lt_w)
  have hlm1_lt : M_LMASK1 < 2 ^ MW := by
    unfold M_LMASK1; rw [m_one_shl]
    exact Nat.lt_trans (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (m_pow_lt (by decide : MW - MP < MW))
  have hpm_lt : mRepMask M_PMASK1 sz < 2 ^ (MW * sz) := by
    rw [mRepMask_eq_mPackSum]; exact mPackSum_lt _ sz (fun _ _ => hpm1_lt)
  have hadd := mLaneRaw_add hz hpm_lt fun k hk => by
    rw [mLaneRaw_mRepMask hpm1_lt sz k, ite_eq_left hk]
    unfold M_PMASK1; rw [m_one_shl]; exact hbd k hk
  let y := z + mRepMask M_PMASK1 sz
  have hout_lt : out < 2 ^ (MW * sz) := by
    apply m_lt_two_pow_of_testBit
    intro i hi
    dsimp only [out, mDivP, mkMMasks]
    rw [Nat.testBit_and, testBit_mRepMask hlm1_lt]
    have hni : ¬ i / MW < sz := by
      intro hlt
      have : MW * (i / MW + 1) ≤ MW * sz := Nat.mul_le_mul_left MW hlt
      have hdm := Nat.div_add_mod i MW
      have hmd := Nat.mod_lt i m_w_pos
      rw [Nat.mul_add, Nat.mul_one] at this; lia
    simp [hni]
  refine ⟨hout_lt, fun k hk => ?_⟩
  have hq_eq : (mLaneRaw z k + (2 ^ MP - 1)) / 2 ^ MP = mLaneRaw y k >>> MP := by
    rw [Nat.shiftRight_eq_div_pow, hadd.2 k hk, mLaneRaw_mRepMask hpm1_lt sz k, ite_eq_left hk]
    unfold M_PMASK1; rw [m_one_shl]
  rw [hq_eq]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_mLaneRaw, Nat.testBit_shiftRight, testBit_mLaneRaw]
  by_cases hbw : b < MW
  · simp only [hbw, decide_true, Bool.true_and]
    dsimp only [out, mDivP, mkMMasks]
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_mRepMask hlm1_lt]
    have hdiv : (MW * k + b) / MW = k := by
      rw [Nat.mul_add_div m_w_pos, Nat.div_eq_of_lt hbw, Nat.add_zero]
    have hmod : (MW * k + b) % MW = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
    rw [hdiv, hmod, decide_eq_true hk, Bool.true_and]
    unfold M_LMASK1; rw [m_one_shl, Nat.testBit_two_pow_sub_one]
    by_cases hbm : b < MW - MP
    · have hbp : MP + b < MW := by lia
      have hidx : MP + (MW * k + b) = MW * k + (MP + b) := by lia
      simp only [hbm, hbp, decide_true, Bool.and_true, Bool.true_and, hidx]; rfl
    · have hbp : ¬ MP + b < MW := by lia
      simp [hbm, hbp]
  · have hbp : ¬ MP + b < MW := by lia
    simp [hbw, hbp]

/-! ### Exact lane equations for `mAccTerms` and `mBinStep` -/

private theorem swMinCap_ge_mul (side r cost : ℕ) (hr : 1 ≤ r) : r * cost ≤ swMinCap side r cost := by
  unfold swMinCap
  cases side with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte]
    have : r ≤ 2 * ((r - 1) / 2) + 3 := by lia
    have h1 := Nat.mul_le_mul_right cost this; lia
  | succ s' =>
    have hne : (s' + 1 == 0) = false := by simp
    rw [hne, ite_eq_right Bool.false_ne_true]
    by_cases hr1 : r = 1
    · subst hr1; simp
    · simp only [beq_false_of_ne hr1, Bool.false_eq_true, ↓reduceIte]
      have : r ≤ 2 * ((r - 2) / 2) + 4 := by lia
      have h1 := Nat.mul_le_mul_right cost this; lia

private theorem m_step_budget_lt (prev : ℕ) (hprev : prev + 1 ≤ 2047) :
    2 ^ (MH + MP) + prev * 2 ^ (MH + MC + 12) + 2 ^ (MH + MC + 12) < 2 ^ MW := by
  have h1 : 2 ^ (MH + MP) ≤ 2 ^ (MH + MC + 12) := m_pow_le (by decide)
  have h2 : 2 ^ (MH + MP) + prev * 2 ^ (MH + MC + 12) + 2 ^ (MH + MC + 12) ≤
      2048 * 2 ^ (MH + MC + 12) := by
    have hstep : prev + 2 ≤ 2048 := by lia
    calc 2 ^ (MH + MP) + prev * 2 ^ (MH + MC + 12) + 2 ^ (MH + MC + 12)
        ≤ 2 ^ (MH + MC + 12) + prev * 2 ^ (MH + MC + 12) + 2 ^ (MH + MC + 12) :=
          Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
      _ = (prev + 2) * 2 ^ (MH + MC + 12) := by ring
      _ ≤ 2048 * 2 ^ (MH + MC + 12) := Nat.mul_le_mul_right _ hstep
  have h3 : 2048 * 2 ^ (MH + MC + 12) < 2 ^ MW := by
    rw [show (2048 : ℕ) = 2 ^ 11 by rfl]
    exact m_pow_mul_lt (by decide : 11 + (MH + MC + 12) < MW)
  exact Nat.lt_of_le_of_lt h2 h3

private theorem m_term_deg_lt {s1 s2 c shift : ℕ}
    (hs1 : s1 < 2 ^ MH) (hs2 : s2 < 2 ^ MH) (hc : c < 2 ^ MC) (hsh : shift < 2 ^ 11) :
    s1 * c + s2 * (c * shift) < 2 ^ (MH + MC + 12) := by
  have h1 : s1 * c < 2 ^ (MH + MC) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' hs1 hc
  have h2 : c * shift < 2 ^ (MC + 11) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' hc hsh
  have h3 : s2 * (c * shift) < 2 ^ (MH + (MC + 11)) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' hs2 h2
  have h4 : 2 ^ (MH + MC) + 2 ^ (MH + (MC + 11)) ≤ 2 ^ (MH + MC + 12) := by
    have ha : 2 ^ (MH + MC) ≤ 2 ^ (MH + MC + 11) := m_pow_le (by decide)
    have hb : 2 ^ (MH + (MC + 11)) = 2 ^ (MH + MC + 11) := by rw [Nat.add_assoc]
    have hc2 : 2 ^ (MH + MC + 11) + 2 ^ (MH + MC + 11) = 2 ^ (MH + MC + 12) := by
      conv => rhs; rw [show MH + MC + 12 = (MH + MC + 11) + 1 by decide, Nat.pow_succ, Nat.mul_two]
    rw [hb, ← hc2]; exact Nat.add_le_add_right ha _
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add h1 h3) h4

private theorem mAccTerms_spec {sz cost : ℕ} {b0 b1 d0 d1 : ℕ}
    (hb0 : MWF sz b0) (hb1 : MWF sz b1) (hd0 : MWF sz d0) (hd1 : MWF sz d1) :
    ∀ (r0 prev : ℕ) (cs : List ℕ) (a0 a1 e0 e1 f0 f1 g0 g1 : ℕ),
      1 ≤ r0 →
      prev + cs.length ≤ 2047 →
      (r0 + cs.length - 1) * cost < 2048 →
      a0 < 2 ^ (MW * sz) → a1 < 2 ^ (MW * sz) → e0 < 2 ^ (MW * sz) → e1 < 2 ^ (MW * sz) →
      (∀ k < sz, mLaneRaw a0 k < 2 ^ (MH + MP) + prev * 2 ^ (MH + MC + 12)) →
      (∀ k < sz, mLaneRaw a1 k < 2 ^ (MH + MP) + prev * 2 ^ (MH + MC + 12)) →
      (∀ k < sz, mLaneRaw e0 k < 2 ^ (MH + MP) + prev * 2 ^ (MH + MC + 12)) →
      (∀ k < sz, mLaneRaw e1 k < 2 ^ (MH + MP) + prev * 2 ^ (MH + MC + 12)) →
      mAccTerms (mkMMasks sz) b0 b1 d0 d1 cost r0 cs a0 a1 e0 e1 = some (f0, f1, g0, g1) →
      f0 < 2 ^ (MW * sz) ∧ f1 < 2 ^ (MW * sz) ∧ g0 < 2 ^ (MW * sz) ∧ g1 < 2 ^ (MW * sz) ∧
      (∀ k < sz, mLaneRaw f0 k < 2 ^ (MH + MP) + (prev + cs.length) * 2 ^ (MH + MC + 12)) ∧
      (∀ k < sz, mLaneRaw f1 k < 2 ^ (MH + MP) + (prev + cs.length) * 2 ^ (MH + MC + 12)) ∧
      (∀ k < sz, mLaneRaw g0 k < 2 ^ (MH + MP) + (prev + cs.length) * 2 ^ (MH + MC + 12)) ∧
      (∀ k < sz, mLaneRaw g1 k < 2 ^ (MH + MP) + (prev + cs.length) * 2 ^ (MH + MC + 12)) ∧
      (∀ k < sz,
        mLaneRaw f0 k = mLaneRaw a0 k + ∑ i ∈ Finset.range cs.length,
          if swMinCap 0 (r0 + i) cost ≤ k then
            mLaneRaw (if (r0 + i) % 2 = 1 then b1 else b0) (k - (r0 + i) * cost) * cs.getD i 0
          else 0) ∧
      (∀ k < sz,
        mLaneRaw f1 k = mLaneRaw a1 k + ∑ i ∈ Finset.range cs.length,
          if swMinCap 1 (r0 + i) cost ≤ k then
            mLaneRaw (if (r0 + i) % 2 = 1 then b0 else b1) (k - (r0 + i) * cost) * cs.getD i 0
          else 0) ∧
      (∀ k < sz,
        mLaneRaw g0 k = mLaneRaw e0 k + ∑ i ∈ Finset.range cs.length,
          if swMinCap 0 (r0 + i) cost ≤ k then
            mLaneRaw (if (r0 + i) % 2 = 1 then d1 else d0) (k - (r0 + i) * cost) * cs.getD i 0 +
            mLaneRaw (if (r0 + i) % 2 = 1 then b1 else b0) (k - (r0 + i) * cost) * (cs.getD i 0 * ((r0 + i) * cost))
          else 0) ∧
      (∀ k < sz,
        mLaneRaw g1 k = mLaneRaw e1 k + ∑ i ∈ Finset.range cs.length,
          if swMinCap 1 (r0 + i) cost ≤ k then
            mLaneRaw (if (r0 + i) % 2 = 1 then d0 else d1) (k - (r0 + i) * cost) * cs.getD i 0 +
            mLaneRaw (if (r0 + i) % 2 = 1 then b0 else b1) (k - (r0 + i) * cost) * (cs.getD i 0 * ((r0 + i) * cost))
          else 0) := by
  intro r0 prev cs
  induction cs generalizing r0 prev with
  | nil =>
    intro a0 a1 e0 e1 f0 f1 g0 g1 _ _ _ ha0 ha1 he0 he1 hba0 hba1 hbe0 hbe1 hrun
    simp only [mAccTerms, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    simp only [List.length_nil, Nat.add_zero, Finset.range_zero, Finset.sum_empty]
    exact ⟨ha0, ha1, he0, he1, hba0, hba1, hbe0, hbe1,
      fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  | cons c rest ih =>
    intro a0 a1 e0 e1 f0 f1 g0 g1 hr0 hlen hshMax ha0 ha1 he0 he1 hba0 hba1 hbe0 hbe1 hrun
    simp only [List.length_cons] at hlen hshMax ⊢
    have hprev1 : prev + 1 ≤ 2047 := Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) prev) hlen
    have hsh_lt : r0 * cost < 2 ^ 11 := by
      have hrle : r0 ≤ r0 + (rest.length + 1) - 1 := by
        rw [Nat.add_sub_assoc (Nat.succ_le_succ (Nat.zero_le _))]; exact Nat.le_add_right _ _
      rw [show (2 ^ 11 : ℕ) = 2048 by decide]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right cost hrle) hshMax
    have hlen_next : (prev + 1) + rest.length ≤ 2047 := by
      rw [Nat.add_right_comm]; exact hlen
    have hsh_next : (r0 + 1 + rest.length - 1) * cost < 2048 := by
      have : r0 + 1 + rest.length - 1 = r0 + (rest.length + 1) - 1 := by
        rw [Nat.add_right_comm, Nat.add_assoc]
      rw [this]; exact hshMax
    have hsum_shift : ∀ (F : ℕ → ℕ),
        ∑ i ∈ Finset.range (rest.length + 1), F i =
          F 0 + ∑ i ∈ Finset.range rest.length, F (i + 1) := by
      intro F; rw [Finset.sum_range_succ']
      rw [Nat.add_comm]
    unfold mAccTerms at hrun
    by_cases hc0 : c = 0
    · subst hc0
      simp only [beq_self_eq_true, ↓reduceIte] at hrun
      have hba0' : ∀ k < sz, mLaneRaw a0 k < 2 ^ (MH + MP) + (prev + 1) * 2 ^ (MH + MC + 12) := fun k hk => by
        exact Nat.lt_of_lt_of_le (hba0 k hk) (by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _)
      have hba1' : ∀ k < sz, mLaneRaw a1 k < 2 ^ (MH + MP) + (prev + 1) * 2 ^ (MH + MC + 12) := fun k hk => by
        exact Nat.lt_of_lt_of_le (hba1 k hk) (by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _)
      have hbe0' : ∀ k < sz, mLaneRaw e0 k < 2 ^ (MH + MP) + (prev + 1) * 2 ^ (MH + MC + 12) := fun k hk => by
        exact Nat.lt_of_lt_of_le (hbe0 k hk) (by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _)
      have hbe1' : ∀ k < sz, mLaneRaw e1 k < 2 ^ (MH + MP) + (prev + 1) * 2 ^ (MH + MC + 12) := fun k hk => by
        exact Nat.lt_of_lt_of_le (hbe1 k hk) (by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _)
      have hrec := ih (r0 + 1) (prev + 1) a0 a1 e0 e1 f0 f1 g0 g1 (Nat.le_succ_of_le hr0) hlen_next hsh_next
        ha0 ha1 he0 he1 hba0' hba1' hbe0' hbe1' hrun
      have hadd_eq : prev + 1 + rest.length = prev + (rest.length + 1) := Nat.add_right_comm prev 1 rest.length
      rw [hadd_eq] at hrec
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
        hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro k hk; rw [hsum_shift, hrec.2.2.2.2.2.2.2.2.1 k hk]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Nat.mul_zero, ite_self, Nat.zero_add, Nat.add_assoc]
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [Nat.add_comm 1 i]
      · intro k hk; rw [hsum_shift, hrec.2.2.2.2.2.2.2.2.2.1 k hk]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Nat.mul_zero, ite_self, Nat.zero_add, Nat.add_assoc]
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [Nat.add_comm 1 i]
      · intro k hk; rw [hsum_shift, hrec.2.2.2.2.2.2.2.2.2.2.1 k hk]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, ite_self, Nat.zero_add, Nat.add_assoc]
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [Nat.add_comm 1 i]
      · intro k hk; rw [hsum_shift, hrec.2.2.2.2.2.2.2.2.2.2.2 k hk]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, ite_self, Nat.zero_add, Nat.add_assoc]
        congr 1; apply Finset.sum_congr rfl; intro i _
        rw [Nat.add_comm 1 i]
    · have hstep_lt := m_step_budget_lt prev hprev1
      simp only [beq_false_of_ne hc0, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hbig : Nat.ble (1 <<< MC) c = true
      · rw [ite_eq_left hbig] at hrun; cases hrun
      · rw [ite_eq_right hbig] at hrun
        have hc_lt : c < 2 ^ MC := by
          rw [← m_one_shl]; by_cases hc1 : 1 <<< MC ≤ c
          · exact absurd (Nat.ble_eq.mpr hc1) hbig
          · exact Nat.lt_of_not_ge hc1
        let shift := r0 * cost
        let k0 := swMinCap 0 r0 cost
        let k1 := swMinCap 1 r0 cost
        let ob0 := if r0 % 2 == 1 then b1 else b0
        let od0 := if r0 % 2 == 1 then d1 else d0
        let ob1 := if r0 % 2 == 1 then b0 else b1
        let od1 := if r0 % 2 == 1 then d0 else d1
        have hob0 : MWF sz ob0 := by dsimp [ob0]; split <;> assumption
        have hod0 : MWF sz od0 := by dsimp [od0]; split <;> assumption
        have hob1 : MWF sz ob1 := by dsimp [ob1]; split <;> assumption
        have hod1 : MWF sz od1 := by dsimp [od1]; split <;> assumption
        have hsb0 := mLaneRaw_mShiftSrc (sz := sz) (x := ob0) (swMinCap_ge_mul 0 r0 cost hr0)
        have hsd0 := mLaneRaw_mShiftSrc (sz := sz) (x := od0) (swMinCap_ge_mul 0 r0 cost hr0)
        have hsb1 := mLaneRaw_mShiftSrc (sz := sz) (x := ob1) (swMinCap_ge_mul 1 r0 cost hr0)
        have hsd1 := mLaneRaw_mShiftSrc (sz := sz) (x := od1) (swMinCap_ge_mul 1 r0 cost hr0)
        dsimp only at hsb0 hsd0 hsb1 hsd1
        let sb0 := mShiftSrc (mkMMasks sz) ob0 k0 shift
        let sd0 := mShiftSrc (mkMMasks sz) od0 k0 shift
        let sb1 := mShiftSrc (mkMMasks sz) ob1 k1 shift
        let sd1 := mShiftSrc (mkMMasks sz) od1 k1 shift
        have hsb0_lt : ∀ k < sz, mLaneRaw sb0 k < 2 ^ MH := fun k hk => by
          rw [hsb0.2 k hk]; split; exact hob0.2 _ (Nat.lt_of_le_of_lt (Nat.sub_le k shift) hk); exact Nat.two_pow_pos _
        have hsd0_lt : ∀ k < sz, mLaneRaw sd0 k < 2 ^ MH := fun k hk => by
          rw [hsd0.2 k hk]; split; exact hod0.2 _ (Nat.lt_of_le_of_lt (Nat.sub_le k shift) hk); exact Nat.two_pow_pos _
        have hsb1_lt : ∀ k < sz, mLaneRaw sb1 k < 2 ^ MH := fun k hk => by
          rw [hsb1.2 k hk]; split; exact hob1.2 _ (Nat.lt_of_le_of_lt (Nat.sub_le k shift) hk); exact Nat.two_pow_pos _
        have hsd1_lt : ∀ k < sz, mLaneRaw sd1 k < 2 ^ MH := fun k hk => by
          rw [hsd1.2 k hk]; split; exact hod1.2 _ (Nat.lt_of_le_of_lt (Nat.sub_le k shift) hk); exact Nat.two_pow_pos _
        have hmb0 := mLaneRaw_mul hsb0.1 fun k hk =>
          Nat.lt_trans (Nat.mul_lt_mul'' (hsb0_lt k hk) hc_lt) (m_pow_mul_lt (by decide : MH + MC < MW))
        have hmb1 := mLaneRaw_mul hsb1.1 fun k hk =>
          Nat.lt_trans (Nat.mul_lt_mul'' (hsb1_lt k hk) hc_lt) (m_pow_mul_lt (by decide : MH + MC < MW))
        have hmd0 := mLaneRaw_mul hsd0.1 fun k hk =>
          Nat.lt_trans (Nat.mul_lt_mul'' (hsd0_lt k hk) hc_lt) (m_pow_mul_lt (by decide : MH + MC < MW))
        have hmd1 := mLaneRaw_mul hsd1.1 fun k hk =>
          Nat.lt_trans (Nat.mul_lt_mul'' (hsd1_lt k hk) hc_lt) (m_pow_mul_lt (by decide : MH + MC < MW))
        have hcs_lt : c * shift < 2 ^ (MC + 11) := by rw [Nat.pow_add]; exact Nat.mul_lt_mul'' hc_lt hsh_lt
        have hmb0s := mLaneRaw_mul hsb0.1 fun k hk =>
          Nat.lt_trans (Nat.mul_lt_mul'' (hsb0_lt k hk) hcs_lt) (m_pow_mul_lt (by decide : MH + (MC + 11) < MW))
        have hmb1s := mLaneRaw_mul hsb1.1 fun k hk =>
          Nat.lt_trans (Nat.mul_lt_mul'' (hsb1_lt k hk) hcs_lt) (m_pow_mul_lt (by decide : MH + (MC + 11) < MW))
        have hlt_comb : ∀ {x y : ℕ}, x < 2 ^ (MH + MP) + prev * 2 ^ (MH + MC + 12) →
            y < 2 ^ (MH + MC + 12) → x + y < 2 ^ (MH + MP) + (prev + 1) * 2 ^ (MH + MC + 12) := by
          intro x y hx hy
          rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact Nat.add_lt_add hx hy
        have hlt_mw : ∀ {x y : ℕ}, x < 2 ^ (MH + MP) + prev * 2 ^ (MH + MC + 12) →
            y < 2 ^ (MH + MC + 12) → x + y < 2 ^ MW := fun hx hy =>
          Nat.lt_trans (Nat.add_lt_add hx hy) hstep_lt
        have hna0 := mLaneRaw_add ha0 hmb0.1 fun k hk => by
          rw [hmb0.2 k hk]
          have ht := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (m_term_deg_lt (hsb0_lt k hk) (hsb0_lt k hk) hc_lt hsh_lt)
          exact hlt_mw (hba0 k hk) ht
        have hna1 := mLaneRaw_add ha1 hmb1.1 fun k hk => by
          rw [hmb1.2 k hk]
          have ht := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (m_term_deg_lt (hsb1_lt k hk) (hsb1_lt k hk) hc_lt hsh_lt)
          exact hlt_mw (hba1 k hk) ht
        have hne0a := mLaneRaw_add he0 hmd0.1 fun k hk => by
          rw [hmd0.2 k hk]
          have ht := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (m_term_deg_lt (hsd0_lt k hk) (hsb0_lt k hk) hc_lt hsh_lt)
          exact hlt_mw (hbe0 k hk) ht
        have hne0 := mLaneRaw_add hne0a.1 hmb0s.1 fun k hk => by
          rw [hne0a.2 k hk, hmd0.2 k hk, hmb0s.2 k hk, Nat.add_assoc]
          exact hlt_mw (hbe0 k hk) (m_term_deg_lt (hsd0_lt k hk) (hsb0_lt k hk) hc_lt hsh_lt)
        have hne1a := mLaneRaw_add he1 hmd1.1 fun k hk => by
          rw [hmd1.2 k hk]
          have ht := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (m_term_deg_lt (hsd1_lt k hk) (hsb1_lt k hk) hc_lt hsh_lt)
          exact hlt_mw (hbe1 k hk) ht
        have hne1 := mLaneRaw_add hne1a.1 hmb1s.1 fun k hk => by
          rw [hne1a.2 k hk, hmd1.2 k hk, hmb1s.2 k hk, Nat.add_assoc]
          exact hlt_mw (hbe1 k hk) (m_term_deg_lt (hsd1_lt k hk) (hsb1_lt k hk) hc_lt hsh_lt)
        have hrec := ih (r0 + 1) (prev + 1) (a0 + sb0 * c) (a1 + sb1 * c)
          (e0 + sd0 * c + sb0 * (c * shift)) (e1 + sd1 * c + sb1 * (c * shift)) f0 f1 g0 g1
          (Nat.le_succ_of_le hr0) hlen_next hsh_next hna0.1 hna1.1 hne0.1 hne1.1
          (fun k hk => by
            rw [hna0.2 k hk, hmb0.2 k hk]
            exact hlt_comb (hba0 k hk) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (m_term_deg_lt (hsb0_lt k hk) (hsb0_lt k hk) hc_lt hsh_lt)))
          (fun k hk => by
            rw [hna1.2 k hk, hmb1.2 k hk]
            exact hlt_comb (hba1 k hk) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (m_term_deg_lt (hsb1_lt k hk) (hsb1_lt k hk) hc_lt hsh_lt)))
          (fun k hk => by
            rw [hne0.2 k hk, hne0a.2 k hk, hmd0.2 k hk, hmb0s.2 k hk, Nat.add_assoc]
            exact hlt_comb (hbe0 k hk) (m_term_deg_lt (hsd0_lt k hk) (hsb0_lt k hk) hc_lt hsh_lt))
          (fun k hk => by
            rw [hne1.2 k hk, hne1a.2 k hk, hmd1.2 k hk, hmb1s.2 k hk, Nat.add_assoc]
            exact hlt_comb (hbe1 k hk) (m_term_deg_lt (hsd1_lt k hk) (hsb1_lt k hk) hc_lt hsh_lt))
          hrun
        have hadd_eq : prev + 1 + rest.length = prev + (rest.length + 1) := Nat.add_right_comm prev 1 rest.length
        rw [hadd_eq] at hrec
        have hpar : (r0 % 2 == 1) = true ↔ r0 % 2 = 1 := beq_iff_eq
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
          hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
        · intro k hk; rw [hsum_shift, hrec.2.2.2.2.2.2.2.2.1 k hk, hna0.2 k hk, hmb0.2 k hk, hsb0.2 k hk]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Nat.add_zero, Nat.add_assoc]
          congr 1; congr 1
          · dsimp only [k0, shift, ob0]
            by_cases hk0 : swMinCap 0 r0 cost ≤ k
            · simp [hk0, hpar]
            · simp [hk0]
          · apply Finset.sum_congr rfl; intro i _
            rw [Nat.add_comm 1 i]
        · intro k hk; rw [hsum_shift, hrec.2.2.2.2.2.2.2.2.2.1 k hk, hna1.2 k hk, hmb1.2 k hk, hsb1.2 k hk]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Nat.add_zero, Nat.add_assoc]
          congr 1; congr 1
          · dsimp only [k1, shift, ob1]
            by_cases hk1 : swMinCap 1 r0 cost ≤ k
            · simp [hk1, hpar]
            · simp [hk1]
          · apply Finset.sum_congr rfl; intro i _
            rw [Nat.add_comm 1 i]
        · intro k hk
          rw [hsum_shift, hrec.2.2.2.2.2.2.2.2.2.2.1 k hk, hne0.2 k hk, hne0a.2 k hk,
            hmd0.2 k hk, hmb0s.2 k hk, hsd0.2 k hk, hsb0.2 k hk]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Nat.add_zero]
          rw [Nat.add_assoc (mLaneRaw e0 k), Nat.add_assoc (mLaneRaw e0 k)]
          congr 1; congr 1
          · dsimp only [k0, shift, ob0, od0]
            by_cases hk0 : swMinCap 0 r0 cost ≤ k
            · simp [hk0, hpar]
            · simp [hk0]
          · apply Finset.sum_congr rfl; intro i _
            rw [Nat.add_right_comm r0 1 i, Nat.add_assoc]
        · intro k hk
          rw [hsum_shift, hrec.2.2.2.2.2.2.2.2.2.2.2 k hk, hne1.2 k hk, hne1a.2 k hk,
            hmd1.2 k hk, hmb1s.2 k hk, hsd1.2 k hk, hsb1.2 k hk]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, Nat.add_zero]
          rw [Nat.add_assoc (mLaneRaw e1 k), Nat.add_assoc (mLaneRaw e1 k)]
          congr 1; congr 1
          · dsimp only [k1, shift, ob1, od1]
            by_cases hk1 : swMinCap 1 r0 cost ≤ k
            · simp [hk1, hpar]
            · simp [hk1]
          · apply Finset.sum_congr rfl; intro i _
            rw [Nat.add_right_comm r0 1 i, Nat.add_assoc]

private theorem nat_div_ge_real (n P : ℕ) (hP : 0 < P) :
    (n : ℝ) / (P : ℝ) ≤ (((n + (P - 1)) / P : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  rw [div_le_iff₀ hp]
  have hnat : n ≤ ((n + (P - 1)) / P) * P := by
    have hdm := Nat.div_add_mod (n + (P - 1)) P
    have hml := Nat.mod_lt (n + (P - 1)) hP
    rw [Nat.mul_comm] at hdm; lia
  exact_mod_cast hnat

theorem mone_eq_two_pow : MONE = 2 ^ MP := m_one_shl MP

theorem mone_pos_real : (0 : ℝ) < (MONE : ℝ) :=
  Nat.cast_pos.mpr (by rw [mone_eq_two_pow]; exact Nat.two_pow_pos MP)

private theorem nat_div_pow_ge_real (n : ℕ) :
    (n : ℝ) / (MONE : ℝ) ≤ (((n + (2 ^ MP - 1)) / 2 ^ MP : ℕ) : ℝ) := by
  have h := nat_div_ge_real n (2 ^ MP) (Nat.two_pow_pos MP)
  rwa [← mone_eq_two_pow] at h

private theorem sum_range_eq_sum_Icc_getD {cs : List ℕ} {rMax : ℕ} (hle : cs.length ≤ rMax)
    (F : ℕ → ℕ → ℝ) (hF0 : ∀ r, F r 0 = 0) :
    (∑ i ∈ Finset.range cs.length, F (i + 1) (cs.getD i 0)) =
      ∑ r ∈ Finset.Icc 1 rMax, F r (cs.getD (r - 1) 0) := by
  have h1 : (∑ i ∈ Finset.range cs.length, F (i + 1) (cs.getD i 0)) =
      ∑ r ∈ Finset.Icc 1 cs.length, F r (cs.getD (r - 1) 0) := by
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; lia
    · intro a _ b _ h; lia
    · intro r hr; rw [Finset.mem_coe, Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by lia)), by lia⟩
    · intro i _; simp
  rw [h1]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun r hr hnot => ?_
  rw [Finset.mem_Icc] at hr hnot
  have hge : cs.length ≤ r - 1 := by lia
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none, hF0]

private theorem swar_div_mul_div (a b P : ℝ) : a / P * (b / P) = b * a / P / P := by ring
private theorem swar_div_mul_deg (a b c d P : ℝ) :
    a / P * (b / P + c * (d / P)) = (b * a + d * (a * c)) / P / P := by ring

/-- Real-valued soundness of one checked tilted-SWAR bin step `mBinStep`. -/
theorem mBinStep_spec {sz cost rMax : ℕ} {cs : List ℕ} {b0 b1 d0 d1 n0 n1 n2 n3 : ℕ}
    (hb0 : MWF sz b0) (hb1 : MWF sz b1) (hd0 : MWF sz d0) (hd1 : MWF sz d1)
    (hcs_le : cs.length ≤ rMax)
    (hrun : mBinStep (mkMMasks sz) cost cs b0 b1 d0 d1 = some (n0, n1, n2, n3)) :
    let B0 : ℕ → ℝ := fun k => (mLaneRaw b0 k : ℝ) / (MONE : ℝ)
    let B1 : ℕ → ℝ := fun k => (mLaneRaw b1 k : ℝ) / (MONE : ℝ)
    let D0 : ℕ → ℝ := fun k => (mLaneRaw d0 k : ℝ) / (MONE : ℝ)
    let D1 : ℕ → ℝ := fun k => (mLaneRaw d1 k : ℝ) / (MONE : ℝ)
    let cR : ℕ → ℝ := fun r => (cs.getD (r - 1) 0 : ℝ) / (MONE : ℝ)
    let pick (r : ℕ) (X Y : ℕ → ℝ) : ℕ → ℝ := if r % 2 = 1 then Y else X
    MWF sz n0 ∧ MWF sz n1 ∧ MWF sz n2 ∧ MWF sz n3 ∧
    ∀ k < sz,
      B0 k + (∑ r ∈ Finset.Icc 1 rMax, if swMinCap 0 r cost ≤ k then cR r * pick r B0 B1 (k - r * cost) else 0) ≤
        (mLaneRaw n0 k : ℝ) / (MONE : ℝ) ∧
      B1 k + (∑ r ∈ Finset.Icc 1 rMax, if swMinCap 1 r cost ≤ k then cR r * pick r B1 B0 (k - r * cost) else 0) ≤
        (mLaneRaw n1 k : ℝ) / (MONE : ℝ) ∧
      D0 k + (∑ r ∈ Finset.Icc 1 rMax, if swMinCap 0 r cost ≤ k then
        cR r * (pick r D0 D1 (k - r * cost) + ((r * cost : ℕ) : ℝ) * pick r B0 B1 (k - r * cost)) else 0) ≤
        (mLaneRaw n2 k : ℝ) / (MONE : ℝ) ∧
      D1 k + (∑ r ∈ Finset.Icc 1 rMax, if swMinCap 1 r cost ≤ k then
        cR r * (pick r D1 D0 (k - r * cost) + ((r * cost : ℕ) : ℝ) * pick r B1 B0 (k - r * cost)) else 0) ≤
        (mLaneRaw n3 k : ℝ) / (MONE : ℝ) := by
  intro B0 B1 D0 D1 cR pick
  unfold mBinStep at hrun
  by_cases hemp : cs.isEmpty = true
  · rw [ite_eq_left hemp] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    have hnil : cs = [] := List.isEmpty_iff.mp hemp
    subst hnil
    refine ⟨hb0, hb1, hd0, hd1, fun k _ => ?_⟩
    have hc0 : ∀ r, cR r = 0 := fun r => by simp [cR]
    simp [hc0, B0, B1, D0, D1]
  · rw [ite_eq_right hemp] at hrun
    by_cases hguard : (Nat.ble 2048 (cost * cs.length) || Nat.ble 2048 cs.length) = true
    · rw [ite_eq_left hguard] at hrun; cases hrun
    · rw [ite_eq_right hguard] at hrun
      have hlen_lt : cs.length ≤ 2047 := by
        by_cases h1 : 2048 ≤ cs.length
        · exact absurd (by rw [Nat.ble_eq.mpr h1]; simp) hguard
        · lia
      have hsh_lt : (1 + cs.length - 1) * cost < 2048 := by
        have h1 : ¬ 2048 ≤ cost * cs.length := fun hc => hguard (by rw [Nat.ble_eq.mpr hc]; simp)
        rw [Nat.add_sub_cancel_left, Nat.mul_comm]; lia
      cases hacc : mAccTerms (mkMMasks sz) b0 b1 d0 d1 cost 1 cs
          (b0 <<< MP) (b1 <<< MP) (d0 <<< MP) (d1 <<< MP) with
      | none => rw [hacc] at hrun; cases hrun
      | some acc =>
        rcases acc with ⟨a0, a1, e0, e1⟩
        rw [hacc] at hrun; dsimp only at hrun
        set m := mkMMasks sz
        set o0 := mDivP m a0
        set o1 := mDivP m a1
        set o2 := mDivP m e0
        set o3 := mDivP m e1
        cases hck : (mCheckWF m.sz m.hm o0 && mCheckWF m.sz m.hm o1 &&
            mCheckWF m.sz m.hm o2 && mCheckWF m.sz m.hm o3) with
        | false => rw [hck] at hrun; cases hrun
        | true =>
          rw [hck] at hrun
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true] at hck
          have hwf0 := mCheckWF_sound hck.1.1.1
          have hwf1 := mCheckWF_sound hck.1.1.2
          have hwf2 := mCheckWF_sound hck.1.2
          have hwf3 := mCheckWF_sound hck.2
          have hs0 := mLaneRaw_shiftLeft_MP hb0
          have hs1 := mLaneRaw_shiftLeft_MP hb1
          have hs2 := mLaneRaw_shiftLeft_MP hd0
          have hs3 := mLaneRaw_shiftLeft_MP hd1
          have hinit_bd : ∀ x, MWF sz x → ∀ k < sz, mLaneRaw (x <<< MP) k < 2 ^ (MH + MP) + 0 * 2 ^ (MH + MC + 12) :=
            fun x hx k hk => by
              rw [(mLaneRaw_shiftLeft_MP hx).2 k hk, Nat.zero_mul, Nat.add_zero, Nat.pow_add]
              exact Nat.mul_lt_mul_of_pos_right (hx.2 k hk) (Nat.two_pow_pos MP)
          have hsp := mAccTerms_spec hb0 hb1 hd0 hd1 1 0 cs
            (b0 <<< MP) (b1 <<< MP) (d0 <<< MP) (d1 <<< MP) a0 a1 e0 e1
            (Nat.le_refl 1) (by lia) hsh_lt hs0.1 hs1.1 hs2.1 hs3.1
            (hinit_bd b0 hb0) (hinit_bd b1 hb1) (hinit_bd d0 hd0) (hinit_bd d1 hd1) hacc
          have hdiv_bd : ∀ u, (∀ k < sz, mLaneRaw u k < 2 ^ (MH + MP) + (0 + cs.length) * 2 ^ (MH + MC + 12)) →
              ∀ k < sz, mLaneRaw u k + (2 ^ MP - 1) < 2 ^ MW := fun u hu k hk => by
            have h1 := hu k hk; rw [Nat.zero_add] at h1
            have hmp1 : 2 ^ MP - 1 < 2 ^ (MH + MP) :=
              Nat.lt_trans (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (m_pow_lt (by decide))
            have h_t : 2 ^ (MH + MP) + (2 ^ MP - 1) < 2 ^ (MH + MC + 12) := by
              have hdbl : 2 ^ (MH + MP) + 2 ^ (MH + MP) = 2 ^ (MH + MP + 1) := by
                rw [Nat.pow_succ, Nat.mul_two]
              exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmp1 _) (Nat.le_of_eq hdbl))
                (m_pow_lt (by decide : MH + MP + 1 < MH + MC + 12))
            have h_fin : 2048 * 2 ^ (MH + MC + 12) < 2 ^ MW := by
              rw [show (2048 : ℕ) = 2 ^ 11 by rfl]
              exact m_pow_mul_lt (by decide : 11 + (MH + MC + 12) < MW)
            calc mLaneRaw u k + (2 ^ MP - 1)
                < (2 ^ (MH + MP) + cs.length * 2 ^ (MH + MC + 12)) + (2 ^ MP - 1) := Nat.add_lt_add_right h1 _
              _ = (2 ^ (MH + MP) + (2 ^ MP - 1)) + cs.length * 2 ^ (MH + MC + 12) := by ring
              _ < 2 ^ (MH + MC + 12) + cs.length * 2 ^ (MH + MC + 12) := Nat.add_lt_add_right h_t _
              _ = (cs.length + 1) * 2 ^ (MH + MC + 12) := by ring
              _ ≤ 2048 * 2 ^ (MH + MC + 12) := Nat.mul_le_mul_right _ (by lia)
              _ < 2 ^ MW := h_fin
          have hd0p := mLaneRaw_mDivP hsp.1 (hdiv_bd a0 hsp.2.2.2.2.1)
          have hd1p := mLaneRaw_mDivP hsp.2.1 (hdiv_bd a1 hsp.2.2.2.2.2.1)
          have hd2p := mLaneRaw_mDivP hsp.2.2.1 (hdiv_bd e0 hsp.2.2.2.2.2.2.1)
          have hd3p := mLaneRaw_mDivP hsp.2.2.2.1 (hdiv_bd e1 hsp.2.2.2.2.2.2.2.1)
          have hp_pos : (0 : ℝ) < (MONE : ℝ) := mone_pos_real
          have hp_ne : (MONE : ℝ) ≠ 0 := hp_pos.ne'
          refine ⟨hwf0, hwf1, hwf2, hwf3, fun k hk => ⟨?_, ?_, ?_, ?_⟩⟩
          · rw [hd0p.2 k hk]
            calc B0 k + (∑ r ∈ Finset.Icc 1 rMax, if swMinCap 0 r cost ≤ k then cR r * pick r B0 B1 (k - r * cost) else 0)
                = ((mLaneRaw a0 k : ℝ) / (MONE : ℝ)) / (MONE : ℝ) := by
                  rw [hsp.2.2.2.2.2.2.2.2.1 k hk, hs0.2 k hk]
                  rw [← sum_range_eq_sum_Icc_getD hcs_le (fun r c => if swMinCap 0 r cost ≤ k then ((c : ℝ) / (MONE : ℝ)) * pick r B0 B1 (k - r * cost) else 0) (fun _ => by simp)]
                  rw [← mone_eq_two_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
                    add_div, add_div, Finset.sum_div, Finset.sum_div]
                  refine congrArg₂ (· + ·) ?_ ?_
                  · dsimp only [B0]; rw [mul_div_cancel_right₀ _ hp_ne]
                  · apply Finset.sum_congr rfl; intro i _
                    have h1i : 1 + i = i + 1 := Nat.add_comm 1 i
                    rw [h1i]
                    by_cases hk0 : swMinCap 0 (i + 1) cost ≤ k
                    · simp only [hk0, ↓reduceIte, pick, B0, B1, Nat.cast_mul]
                      by_cases hpar : (i + 1) % 2 = 1 <;> simp only [hpar, ↓reduceIte] <;> exact swar_div_mul_div _ _ _
                    · simp [hk0]
              _ ≤ (((mLaneRaw a0 k + (2 ^ MP - 1)) / 2 ^ MP : ℕ) : ℝ) / (MONE : ℝ) :=
                  div_le_div_of_nonneg_right (nat_div_pow_ge_real _) hp_pos.le
          · rw [hd1p.2 k hk]
            calc B1 k + (∑ r ∈ Finset.Icc 1 rMax, if swMinCap 1 r cost ≤ k then cR r * pick r B1 B0 (k - r * cost) else 0)
                = ((mLaneRaw a1 k : ℝ) / (MONE : ℝ)) / (MONE : ℝ) := by
                  rw [hsp.2.2.2.2.2.2.2.2.2.1 k hk, hs1.2 k hk]
                  rw [← sum_range_eq_sum_Icc_getD hcs_le (fun r c => if swMinCap 1 r cost ≤ k then ((c : ℝ) / (MONE : ℝ)) * pick r B1 B0 (k - r * cost) else 0) (fun _ => by simp)]
                  rw [← mone_eq_two_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
                    add_div, add_div, Finset.sum_div, Finset.sum_div]
                  refine congrArg₂ (· + ·) ?_ ?_
                  · dsimp only [B1]; rw [mul_div_cancel_right₀ _ hp_ne]
                  · apply Finset.sum_congr rfl; intro i _
                    have h1i : 1 + i = i + 1 := Nat.add_comm 1 i
                    rw [h1i]
                    by_cases hk1 : swMinCap 1 (i + 1) cost ≤ k
                    · simp only [hk1, ↓reduceIte, pick, B0, B1, Nat.cast_mul]
                      by_cases hpar : (i + 1) % 2 = 1 <;> simp only [hpar, ↓reduceIte] <;> exact swar_div_mul_div _ _ _
                    · simp [hk1]
              _ ≤ (((mLaneRaw a1 k + (2 ^ MP - 1)) / 2 ^ MP : ℕ) : ℝ) / (MONE : ℝ) :=
                  div_le_div_of_nonneg_right (nat_div_pow_ge_real _) hp_pos.le
          · rw [hd2p.2 k hk]
            calc D0 k + (∑ r ∈ Finset.Icc 1 rMax, if swMinCap 0 r cost ≤ k then
                  cR r * (pick r D0 D1 (k - r * cost) + ((r * cost : ℕ) : ℝ) * pick r B0 B1 (k - r * cost)) else 0)
                = ((mLaneRaw e0 k : ℝ) / (MONE : ℝ)) / (MONE : ℝ) := by
                  rw [hsp.2.2.2.2.2.2.2.2.2.2.1 k hk, hs2.2 k hk]
                  rw [← sum_range_eq_sum_Icc_getD hcs_le (fun r c => if swMinCap 0 r cost ≤ k then ((c : ℝ) / (MONE : ℝ)) * (pick r D0 D1 (k - r * cost) + ((r * cost : ℕ) : ℝ) * pick r B0 B1 (k - r * cost)) else 0) (fun _ => by simp)]
                  rw [← mone_eq_two_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
                    add_div, add_div, Finset.sum_div, Finset.sum_div]
                  refine congrArg₂ (· + ·) ?_ ?_
                  · dsimp only [D0]; rw [mul_div_cancel_right₀ _ hp_ne]
                  · apply Finset.sum_congr rfl; intro i _
                    have h1i : 1 + i = i + 1 := Nat.add_comm 1 i
                    rw [h1i]
                    by_cases hk0 : swMinCap 0 (i + 1) cost ≤ k
                    · simp only [hk0, ↓reduceIte, pick, B0, B1, D0, D1, Nat.cast_add, Nat.cast_mul]
                      by_cases hpar : (i + 1) % 2 = 1 <;> simp only [hpar, ↓reduceIte] <;> exact swar_div_mul_deg _ _ _ _ _
                    · simp [hk0]
              _ ≤ (((mLaneRaw e0 k + (2 ^ MP - 1)) / 2 ^ MP : ℕ) : ℝ) / (MONE : ℝ) :=
                  div_le_div_of_nonneg_right (nat_div_pow_ge_real _) hp_pos.le
          · rw [hd3p.2 k hk]
            calc D1 k + (∑ r ∈ Finset.Icc 1 rMax, if swMinCap 1 r cost ≤ k then
                  cR r * (pick r D1 D0 (k - r * cost) + ((r * cost : ℕ) : ℝ) * pick r B1 B0 (k - r * cost)) else 0)
                = ((mLaneRaw e1 k : ℝ) / (MONE : ℝ)) / (MONE : ℝ) := by
                  rw [hsp.2.2.2.2.2.2.2.2.2.2.2 k hk, hs3.2 k hk]
                  rw [← sum_range_eq_sum_Icc_getD hcs_le (fun r c => if swMinCap 1 r cost ≤ k then ((c : ℝ) / (MONE : ℝ)) * (pick r D1 D0 (k - r * cost) + ((r * cost : ℕ) : ℝ) * pick r B1 B0 (k - r * cost)) else 0) (fun _ => by simp)]
                  rw [← mone_eq_two_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
                    add_div, add_div, Finset.sum_div, Finset.sum_div]
                  refine congrArg₂ (· + ·) ?_ ?_
                  · dsimp only [D1]; rw [mul_div_cancel_right₀ _ hp_ne]
                  · apply Finset.sum_congr rfl; intro i _
                    have h1i : 1 + i = i + 1 := Nat.add_comm 1 i
                    rw [h1i]
                    by_cases hk1 : swMinCap 1 (i + 1) cost ≤ k
                    · simp only [hk1, ↓reduceIte, pick, B0, B1, D0, D1, Nat.cast_add, Nat.cast_mul]
                      by_cases hpar : (i + 1) % 2 = 1 <;> simp only [hpar, ↓reduceIte] <;> exact swar_div_mul_deg _ _ _ _ _
                    · simp [hk1]
              _ ≤ (((mLaneRaw e1 k + (2 ^ MP - 1)) / 2 ^ MP : ℕ) : ℝ) / (MONE : ℝ) :=
                  div_le_div_of_nonneg_right (nat_div_pow_ge_real _) hp_pos.le


end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
