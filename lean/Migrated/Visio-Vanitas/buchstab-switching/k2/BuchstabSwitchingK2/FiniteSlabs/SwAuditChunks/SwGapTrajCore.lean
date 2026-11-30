import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwBinData
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Barrett-SWAR Exact Pure-Init Gap DP Engine (`SwAuditChunks/SwGapTrajCore.lean`)

Zero-Mathlib (`Init`-only) Barrett-multiplier SWAR engine computing `exactElemTail28`
and `runSwGapDp28.loop` bit-for-bit identically to `SwitchedCertCheck.runSwGapDp28`
at ~500× kernel speed, with machine-checked exactness theorems bridging directly to
`runSwGapDp28_of_big` and `SwitchedAnalyticBridge.runSwGapDp28_sound`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-! ## 1. Barrett-SWAR Constants & Masks -/

def BG_W : Nat := 424
def BG_K : Nat := 304
def BG_2K : Nat := 1 <<< 304
def BG_SW28 : Nat := 10000000000000000000000000000
def BG_SW28M1 : Nat := 9999999999999999999999999999
def BG_M28 : Nat := BG_2K / BG_SW28 + 1
def BG_LBITS : Nat := 108
def BG_DBITS : Nat := 112
def BG_LMASK1 : Nat := (1 <<< 108) - 1
def BG_DMASK1 : Nat := (1 <<< 112) - 1
def BG_HMASK1 : Nat := ((1 <<< (BG_W - BG_LBITS)) - 1) <<< BG_LBITS
def BG_MINSURV : Nat := 1 <<< 90
def BG_MAXP : Nat := 1 <<< 20

def bgRepMask (val : Nat) : Nat → Nat
  | 0 => 0
  | 1 => val
  | n + 1 =>
    let half := (n + 1) / 2
    let m := bgRepMask val half
    let dbl := m + (m <<< (BG_W * half))
    if (n + 1) % 2 == 0 then dbl else dbl + (val <<< (BG_W * (2 * half)))

def bgLaneRaw (x k : Nat) : Nat := (x >>> (BG_W * k)) % (1 <<< BG_W)
def bgLane (x k : Nat) : Nat := (x >>> (BG_W * k)) &&& BG_LMASK1

def bgCheckWF (sz hiMask x : Nat) : Bool :=
  ((x >>> (BG_W * sz)) == 0) && ((x &&& hiMask) == 0)

def bgDecode (sz x : Nat) : List Int :=
  (List.range sz).map fun k => Int.ofNat (bgLane x k)

/-! ## 2. Exact `Nat` Barrett Division & SWAR Lane Lemmas -/

private theorem one_shiftLeft_eq_pow (n : Nat) : 1 <<< n = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem two_pow_div_two_pow {a b c : Nat} (h : a = b + c) : 2 ^ a / 2 ^ b = 2 ^ c := by
  rw [h, Nat.pow_add, Nat.mul_div_right _ (Nat.two_pow_pos b)]

private theorem bg_2k_eq : BG_2K = 2 ^ BG_K := by
  change 1 <<< BG_K = 2 ^ BG_K
  exact one_shiftLeft_eq_pow BG_K

private theorem bg_2k_pos : 0 < BG_2K := by rw [bg_2k_eq]; exact Nat.two_pow_pos _
private theorem bg_w_pos : 0 < BG_W := by decide
private theorem bg_lmask1_eq : BG_LMASK1 = 2 ^ BG_LBITS - 1 := by
  unfold BG_LMASK1 BG_LBITS; rw [one_shiftLeft_eq_pow]
private theorem bg_lbits_lt_w : BG_LBITS < BG_W := by decide
private theorem bg_k_add_d_le_w : BG_K + BG_DBITS ≤ BG_W := by decide
private theorem bg_sw28_lt_2_94 : BG_SW28 < 2 ^ 94 := by decide
private theorem bg_sw28_pos : 0 < BG_SW28 := by decide
private theorem bg_minsurv_eq : BG_MINSURV = 2 ^ 90 := one_shiftLeft_eq_pow 90
private theorem bg_maxp_eq : BG_MAXP = 2 ^ 20 := one_shiftLeft_eq_pow 20

private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem two_pow_mul_two_pow {a b c : Nat} (h : a + b = c) : 2 ^ a * 2 ^ b = 2 ^ c := by
  rw [← Nat.pow_add, h]

private theorem two_pow_mul_lt_two_pow {a b c : Nat} (h : a + b < c) : 2 ^ a * 2 ^ b < 2 ^ c := by
  rw [← Nat.pow_add]; exact two_pow_lt_two_pow h

private theorem nat_div_lt_of_lt_mul_right {a b c : Nat} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm b c ▸ h)

private theorem div_lt_of_ge_mul_w {i sz : Nat} (hi : BG_W * sz ≤ i) : ¬ i / BG_W < sz := by
  intro hlt
  have h1 : BG_W * (i / BG_W) + i % BG_W = i := Nat.div_add_mod i BG_W
  have h2 : i % BG_W < BG_W := Nat.mod_lt i bg_w_pos
  have h3 : BG_W * (i / BG_W + 1) ≤ BG_W * sz := Nat.mul_le_mul_left BG_W hlt
  rw [Nat.mul_add, Nat.mul_one] at h3
  lia

theorem barrett_exact {d y : Nat} (hd : 0 < d) (hbound : y * d < BG_2K) :
    (y * (BG_2K / d + 1)) >>> BG_K = y / d := by
  rw [Nat.shiftRight_eq_div_pow, ← bg_2k_eq]
  let M := BG_2K / d + 1
  let q := y / d
  let r := y % d
  have hdm_gt : BG_2K < d * M := by
    have h1 := Nat.div_add_mod BG_2K d
    have h2 := Nat.mod_lt BG_2K hd
    show BG_2K < d * (BG_2K / d + 1)
    rw [Nat.mul_add, Nat.mul_one]; lia
  have hdm_le : d * M ≤ BG_2K + d := by
    have h1 := Nat.mul_div_le BG_2K d
    show d * (BG_2K / d + 1) ≤ BG_2K + d
    rw [Nat.mul_add, Nat.mul_one]; lia
  have hy_eq : d * q + r = y := Nat.div_add_mod y d
  have hr_lt : r < d := Nat.mod_lt y hd
  have hlo : q * BG_2K ≤ y * M := by
    have hmul : d * (q * BG_2K) ≤ d * (y * M) := by
      calc d * (q * BG_2K) = (d * q) * BG_2K := by rw [Nat.mul_assoc]
        _ ≤ y * BG_2K := Nat.mul_le_mul_right BG_2K (by lia)
        _ ≤ y * (d * M) := Nat.mul_le_mul_left y (Nat.le_of_lt hdm_gt)
        _ = d * (y * M) := by rw [← Nat.mul_assoc, Nat.mul_comm y d, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hmul hd
  have hhi : y * M < (q + 1) * BG_2K := by
    have hmul : d * (y * M) < d * ((q + 1) * BG_2K) := by
      have hstep1 : d * (y * M) ≤ y * BG_2K + y * d := by
        calc d * (y * M) = y * (d * M) := by rw [← Nat.mul_assoc, Nat.mul_comm d y, Nat.mul_assoc]
          _ ≤ y * (BG_2K + d) := Nat.mul_le_mul_left y hdm_le
          _ = y * BG_2K + y * d := Nat.mul_add y BG_2K d
      have hstep2 : y * BG_2K + y * d < d * ((q + 1) * BG_2K) := by
        have h1 : (d * q + r) * BG_2K + BG_2K ≤ (d * q + d) * BG_2K := by
          have heq1 : (d * q + r) * BG_2K + BG_2K = (d * q + (r + 1)) * BG_2K := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          rw [heq1]
          exact Nat.mul_le_mul_right BG_2K (Nat.add_le_add_left hr_lt _)
        have h2 : (d * q + d) * BG_2K = d * ((q + 1) * BG_2K) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add]
        have h3 : y * BG_2K + y * d < (d * q + r) * BG_2K + BG_2K := by
          rw [hy_eq]; exact Nat.add_lt_add_left hbound _
        exact Nat.lt_of_lt_of_le h3 (h2 ▸ h1)
      exact Nat.lt_of_le_of_lt hstep1 hstep2
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h1 := Nat.div_add_mod (y * M) BG_2K
  have h2 := Nat.mod_lt (y * M) bg_2k_pos
  have hq1 : (y * M) / BG_2K * BG_2K ≤ y * M := by rw [Nat.mul_comm]; lia
  have hq2 : y * M < ((y * M) / BG_2K + 1) * BG_2K := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((y * M) / BG_2K) BG_2K]; lia
  have hge : q ≤ (y * M) / BG_2K := by
    rcases Nat.lt_or_ge ((y * M) / BG_2K) q with h | h
    · have := Nat.mul_le_mul_right BG_2K h
      exact absurd hlo (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hq2 this))
    · exact h
  have hle : (y * M) / BG_2K ≤ q := by
    rcases Nat.lt_or_ge q ((y * M) / BG_2K) with h | h
    · have := Nat.mul_le_mul_right BG_2K h
      exact absurd hhi (Nat.not_lt_of_ge (Nat.le_trans this hq1))
    · exact h
  exact Nat.le_antisymm hle hge

private theorem lt_two_pow_of_testBit_zero {n x : Nat} (h : ∀ i, n ≤ i → x.testBit i = false) :
    x < 2 ^ n := by
  rcases Nat.lt_or_ge x (2 ^ n) with hlt | hge
  · exact hlt
  · have hpos : 0 < x / 2 ^ n := Nat.div_pos hge (Nat.two_pow_pos n)
    have hne : x / 2 ^ n ≠ 0 := Nat.ne_of_gt hpos
    have htb : (x / 2 ^ n).testBit (Nat.log2 (x / 2 ^ n)) = true := Nat.testBit_log2 hne
    have htb' : x.testBit (n + Nat.log2 (x / 2 ^ n)) = true := by
      rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]; exact htb
    rw [h _ (Nat.le_add_right n _)] at htb'
    cases htb'

theorem testBit_bgLaneRaw (x k b : Nat) :
    (bgLaneRaw x k).testBit b = (decide (b < BG_W) && x.testBit (BG_W * k + b)) := by
  unfold bgLaneRaw
  rw [one_shiftLeft_eq_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem bgLane_eq_mod (x k : Nat) : bgLane x k = bgLaneRaw x k % 2 ^ BG_LBITS := by
  apply Nat.eq_of_testBit_eq; intro b
  unfold bgLane
  rw [bg_lmask1_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, testBit_bgLaneRaw]
  by_cases hb : b < BG_LBITS
  · have hbw : b < BG_W := Nat.lt_trans hb bg_lbits_lt_w
    simp [hb, hbw]
  · simp [hb]

theorem bgLane_eq_raw {x k : Nat} (h : bgLaneRaw x k < 2 ^ BG_LBITS) :
    bgLane x k = bgLaneRaw x k := by
  rw [bgLane_eq_mod, Nat.mod_eq_of_lt h]

def bgPackSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bgPackSum f n + f n * 2 ^ (BG_W * n)

theorem bgPackSum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ k < n, f k = g k) :
    bgPackSum f n = bgPackSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold bgPackSum
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem bgPackSum_lt (f : Nat → Nat) (n : Nat) (hf : ∀ k < n, f k < 2 ^ BG_W) :
    bgPackSum f n < 2 ^ (BG_W * n) := by
  induction n with
  | zero => simp [bgPackSum]
  | succ n ih =>
    unfold bgPackSum
    have h1 := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have h2 := hf n (Nat.lt_succ_self n)
    have hmul : BG_W * (n + 1) = BG_W * n + BG_W := Nat.mul_add BG_W n 1
    rw [hmul, Nat.pow_add, Nat.mul_comm (2 ^ (BG_W * n)) (2 ^ BG_W)]
    have h3 : (f n + 1) * 2 ^ (BG_W * n) ≤ 2 ^ BG_W * 2 ^ (BG_W * n) :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 _) (Nat.add_comm _ _ ▸ h3)

theorem bgLaneRaw_bgPackSum (f : Nat → Nat) (n : Nat) (hf : ∀ k < n, f k < 2 ^ BG_W) :
    ∀ k < n, bgLaneRaw (bgPackSum f n) k = f k := by
  induction n with
  | zero => intro k hk; cases hk
  | succ n ih =>
    intro k hk
    unfold bgPackSum
    have hih_lt := bgPackSum_lt f n (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hfn_lt := hf n (Nat.lt_succ_self n)
    by_cases hkn : k = n
    · subst hkn
      unfold bgLaneRaw
      rw [one_shiftLeft_eq_pow, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hih_lt, Nat.zero_add, Nat.mod_eq_of_lt hfn_lt]
    · have hklt : k < n := by lia
      have h1 := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) k hklt
      unfold bgLaneRaw at h1 ⊢
      rw [one_shiftLeft_eq_pow, Nat.shiftRight_eq_div_pow] at h1 ⊢
      have hpow : 2 ^ (BG_W * n) = 2 ^ (BG_W * (n - k)) * 2 ^ (BG_W * k) := by
        rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hklt)]
      have hpow2 : 2 ^ (BG_W * (n - k)) = 2 ^ BG_W * 2 ^ (BG_W * (n - k - 1)) := by
        rw [← Nat.pow_add]
        have heq : BG_W * (n - k) = BG_W + BG_W * (n - k - 1) := by
          calc BG_W * (n - k) = BG_W * (1 + (n - k - 1)) := by congr 1; lia
            _ = BG_W * 1 + BG_W * (n - k - 1) := Nat.mul_add _ _ _
            _ = BG_W + BG_W * (n - k - 1) := by rw [Nat.mul_one]
        rw [heq]
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        hpow2, ← Nat.mul_assoc, Nat.mul_comm (f n) (2 ^ BG_W), Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
      exact h1

theorem eq_bgPackSum (sz x : Nat) (hx : x < 2 ^ (BG_W * sz)) :
    x = bgPackSum (bgLaneRaw x) sz := by
  induction sz generalizing x with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hx
    simp [bgPackSum]; lia
  | succ sz ih =>
    unfold bgPackSum
    have hmul : BG_W * (sz + 1) = BG_W * sz + BG_W := Nat.mul_add BG_W sz 1
    let lo := x % 2 ^ (BG_W * sz)
    let hi := x / 2 ^ (BG_W * sz)
    have hlo_lt : lo < 2 ^ (BG_W * sz) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hhi_lt : hi < 2 ^ BG_W := by
      rw [hmul, Nat.pow_add] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hx_split : x = lo + hi * 2 ^ (BG_W * sz) := by
      have h := Nat.div_add_mod x (2 ^ (BG_W * sz))
      rw [Nat.mul_comm] at h; rw [Nat.add_comm]; exact h.symm
    have hhi_lane : bgLaneRaw x sz = hi := by
      unfold bgLaneRaw
      rw [one_shiftLeft_eq_pow, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hhi_lt]
    have hlo_lanes : ∀ k < sz, bgLaneRaw x k = bgLaneRaw lo k := by
      intro k hk
      unfold bgLaneRaw
      rw [one_shiftLeft_eq_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hx_split]
      have hpow : 2 ^ (BG_W * sz) = 2 ^ (BG_W * (sz - k)) * 2 ^ (BG_W * k) := by
        rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
      have hpow2 : 2 ^ (BG_W * (sz - k)) = 2 ^ BG_W * 2 ^ (BG_W * (sz - k - 1)) := by
        rw [← Nat.pow_add]
        have heq : BG_W * (sz - k) = BG_W + BG_W * (sz - k - 1) := by
          calc BG_W * (sz - k) = BG_W * (1 + (sz - k - 1)) := by congr 1; lia
            _ = BG_W * 1 + BG_W * (sz - k - 1) := Nat.mul_add _ _ _
            _ = BG_W + BG_W * (sz - k - 1) := by rw [Nat.mul_one]
        rw [heq]
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        hpow2, ← Nat.mul_assoc, Nat.mul_comm hi (2 ^ BG_W), Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
    rw [hhi_lane, bgPackSum_congr hlo_lanes, ← ih lo hlo_lt]
    exact hx_split

theorem bgPackSum_add (f g : Nat → Nat) (n : Nat) :
    bgPackSum f n + bgPackSum g n = bgPackSum (fun k => f k + g k) n := by
  induction n with
  | zero => simp [bgPackSum]
  | succ n ih =>
    unfold bgPackSum; rw [Nat.add_mul, ← ih]; lia

theorem bgPackSum_mul (f : Nat → Nat) (c n : Nat) :
    bgPackSum f n * c = bgPackSum (fun k => f k * c) n := by
  induction n with
  | zero => simp [bgPackSum]
  | succ n ih =>
    unfold bgPackSum
    rw [Nat.add_mul, ih, Nat.mul_assoc, Nat.mul_comm (2 ^ (BG_W * n)) c, ← Nat.mul_assoc]

theorem bgPackSum_split (f : Nat → Nat) (a b : Nat) :
    bgPackSum f (a + b) = bgPackSum f a + bgPackSum (fun k => f (a + k)) b * 2 ^ (BG_W * a) := by
  induction b with
  | zero => simp [bgPackSum]
  | succ b ih =>
    rw [Nat.add_succ]
    change bgPackSum f (a + b) + f (a + b) * 2 ^ (BG_W * (a + b)) =
      bgPackSum f a + (bgPackSum (fun k => f (a + k)) b + f (a + b) * 2 ^ (BG_W * b)) * 2 ^ (BG_W * a)
    rw [ih, Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_add, Nat.add_comm b a]

theorem bgRepMask_eq_bgPackSum (val : Nat) :
    ∀ n, bgRepMask val n = bgPackSum (fun _ => val) n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [bgRepMask, bgPackSum]
    | 1 => simp [bgRepMask, bgPackSum]
    | m + 2 =>
      unfold bgRepMask
      dsimp only
      let half := (m + 2) / 2
      have hhalf_lt : half < m + 2 := Nat.div_lt_self (by lia) (by decide)
      have ihm := ih half hhalf_lt
      have hdbl : bgRepMask val half + (bgRepMask val half <<< (BG_W * half)) =
          bgPackSum (fun _ => val) (2 * half) := by
        rw [Nat.shiftLeft_eq, ihm, show 2 * half = half + half by lia, bgPackSum_split]
      by_cases hpar : (m + 2) % 2 = 0
      · have h2h : 2 * half = m + 2 := by
          have := Nat.div_add_mod (m + 2) 2; lia
        simp only [hpar, beq_self_eq_true, ↓reduceIte]
        rw [hdbl, h2h]
      · have hne : ((m + 2) % 2 == 0) = false := beq_false_of_ne hpar
        have h2h : 2 * half + 1 = m + 2 := by
          have := Nat.div_add_mod (m + 2) 2; have := Nat.mod_lt (m + 2) (by decide : 0 < 2); lia
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [hdbl, Nat.shiftLeft_eq]
        change bgPackSum (fun _ => val) (2 * half) + val * 2 ^ (BG_W * (2 * half)) =
          bgPackSum (fun _ => val) (m + 2)
        rw [← h2h]; rfl

theorem bgLaneRaw_bgRepMask {val : Nat} (hval : val < 2 ^ BG_W) (n k : Nat) :
    bgLaneRaw (bgRepMask val n) k = if k < n then val else 0 := by
  rw [bgRepMask_eq_bgPackSum val n]
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte]
    exact bgLaneRaw_bgPackSum (fun _ => val) n (fun _ _ => hval) k hk
  · simp only [hk, ↓reduceIte]
    unfold bgLaneRaw
    rw [one_shiftLeft_eq_pow, Nat.shiftRight_eq_div_pow]
    have hlt := bgPackSum_lt (fun _ => val) n (fun _ _ => hval)
    have hle : 2 ^ (BG_W * n) ≤ 2 ^ (BG_W * k) := two_pow_le_two_pow (Nat.mul_le_mul_left BG_W (by lia))
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hle), Nat.zero_mod]

theorem testBit_bgRepMask {val : Nat} (hval : val < 2 ^ BG_W) (n i : Nat) :
    (bgRepMask val n).testBit i = (decide (i / BG_W < n) && val.testBit (i % BG_W)) := by
  have hdiv := Nat.div_add_mod i BG_W
  have hmod := Nat.mod_lt i bg_w_pos
  have h1 := testBit_bgLaneRaw (bgRepMask val n) (i / BG_W) (i % BG_W)
  rw [hdiv, bgLaneRaw_bgRepMask hval n (i / BG_W)] at h1
  simp only [hmod, decide_true, Bool.true_and] at h1
  rw [← h1]
  by_cases hk : i / BG_W < n <;> simp [hk]

/-- Well-formedness predicate for a `sz`-lane Barrett-SWAR vector (`< 2^BG_LBITS` per lane). -/
def BgWF (sz x : Nat) : Prop :=
  x < 2 ^ (BG_W * sz) ∧ ∀ k < sz, bgLaneRaw x k < 2 ^ BG_LBITS

theorem bgWF_zero (sz : Nat) : BgWF sz 0 :=
  ⟨Nat.two_pow_pos _, fun _ _ => by simp only [bgLaneRaw, Nat.zero_shiftRight, Nat.zero_mod]; exact Nat.two_pow_pos _⟩

private theorem bg_hmask1_lt : BG_HMASK1 < 2 ^ BG_W := by
  unfold BG_HMASK1
  rw [Nat.shiftLeft_eq, one_shiftLeft_eq_pow]
  have h1 : 2 ^ (BG_W - BG_LBITS) - 1 < 2 ^ (BG_W - BG_LBITS) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos BG_LBITS)
  rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt bg_lbits_lt_w)] at h2
  exact h2

theorem bgCheckWF_sound {sz x : Nat} (h : bgCheckWF sz (bgRepMask BG_HMASK1 sz) x = true) :
    BgWF sz x := by
  unfold bgCheckWF at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hhi, hguard⟩ := h
  have hlt : x < 2 ^ (BG_W * sz) := by
    rw [Nat.shiftRight_eq_div_pow] at hhi
    rcases Nat.lt_or_ge x (2 ^ (BG_W * sz)) with h1 | h1
    · exact h1
    · have hpos : 0 < x / 2 ^ (BG_W * sz) := Nat.div_pos h1 (Nat.two_pow_pos _)
      lia
  refine ⟨hlt, fun k hk => ?_⟩
  apply lt_two_pow_of_testBit_zero
  intro b hb
  rw [testBit_bgLaneRaw]
  by_cases hbw : b < BG_W
  · simp only [hbw, decide_true, Bool.true_and]
    have hmask_tb : (bgRepMask BG_HMASK1 sz).testBit (BG_W * k + b) = true := by
      rw [testBit_bgRepMask bg_hmask1_lt sz (BG_W * k + b)]
      rw [Nat.mul_add_div bg_w_pos, Nat.div_eq_of_lt hbw, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
      simp only [hk, decide_true, Bool.true_and]
      unfold BG_HMASK1
      rw [Nat.testBit_shiftLeft, one_shiftLeft_eq_pow, Nat.testBit_two_pow_sub_one]
      have hsub : b - BG_LBITS < BG_W - BG_LBITS := by lia
      simp [hb, hsub]
    have h0 := congrArg (fun n => n.testBit (BG_W * k + b)) hguard
    rw [Nat.testBit_and, Nat.zero_testBit, hmask_tb, Bool.and_true] at h0
    exact h0
  · simp [hbw]

theorem bgLaneRaw_add {sz a b : Nat} (ha : a < 2 ^ (BG_W * sz)) (hb : b < 2 ^ (BG_W * sz))
    (hsum : ∀ k < sz, bgLaneRaw a k + bgLaneRaw b k < 2 ^ BG_W) :
    a + b < 2 ^ (BG_W * sz) ∧ ∀ k < sz, bgLaneRaw (a + b) k = bgLaneRaw a k + bgLaneRaw b k := by
  have heq : a + b = bgPackSum (fun k => bgLaneRaw a k + bgLaneRaw b k) sz := by
    rw [← bgPackSum_add, ← eq_bgPackSum sz a ha, ← eq_bgPackSum sz b hb]
  rw [heq]
  exact ⟨bgPackSum_lt _ sz hsum, bgLaneRaw_bgPackSum _ sz hsum⟩

theorem bgLaneRaw_mul {sz a c : Nat} (ha : a < 2 ^ (BG_W * sz))
    (hmul : ∀ k < sz, bgLaneRaw a k * c < 2 ^ BG_W) :
    a * c < 2 ^ (BG_W * sz) ∧ ∀ k < sz, bgLaneRaw (a * c) k = bgLaneRaw a k * c := by
  have heq : a * c = bgPackSum (fun k => bgLaneRaw a k * c) sz := by
    rw [← bgPackSum_mul, ← eq_bgPackSum sz a ha]
  rw [heq]
  exact ⟨bgPackSum_lt _ sz hmul, bgLaneRaw_bgPackSum _ sz hmul⟩

theorem bgLaneRaw_divShiftGen {sz z mBits : Nat} (hm : BG_K + mBits ≤ BG_W)
    (hq : ∀ k < sz, bgLaneRaw z k >>> BG_K < 2 ^ mBits) :
    let m1 := (1 <<< mBits) - 1
    let out := (z >>> BG_K) &&& bgRepMask m1 sz
    out < 2 ^ (BG_W * sz) ∧ ∀ k < sz, bgLaneRaw out k = bgLaneRaw z k >>> BG_K := by
  intro m1 out
  have hm_lt_w : mBits < BG_W := by unfold BG_K at hm; lia
  have hm1_eq : m1 = 2 ^ mBits - 1 := by dsimp [m1]; rw [one_shiftLeft_eq_pow]
  have hm1_lt : m1 < 2 ^ BG_W := by
    rw [hm1_eq]
    exact Nat.lt_trans (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (two_pow_lt_two_pow hm_lt_w)
  have htb_out : ∀ i, out.testBit i =
      (decide (i / BG_W < sz) && decide (i % BG_W < mBits) && z.testBit (BG_K + i)) := by
    intro i
    dsimp [out]
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_bgRepMask hm1_lt sz i,
      hm1_eq, Nat.testBit_two_pow_sub_one]
    cases z.testBit (BG_K + i) <;> cases decide (i / BG_W < sz) <;> cases decide (i % BG_W < mBits) <;> rfl
  have hout_lt : out < 2 ^ (BG_W * sz) := by
    apply lt_two_pow_of_testBit_zero
    intro i hi
    rw [htb_out i]
    have hdiv : ¬ i / BG_W < sz := div_lt_of_ge_mul_w hi
    simp [hdiv]
  refine ⟨hout_lt, fun k hk => ?_⟩
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_bgLaneRaw, Nat.testBit_shiftRight, testBit_bgLaneRaw]
  by_cases hbl : b < mBits
  · have hbw : b < BG_W := Nat.lt_trans hbl hm_lt_w
    have hbk : BG_K + b < BG_W := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbl BG_K) hm
    rw [htb_out (BG_W * k + b), Nat.mul_add_div bg_w_pos, Nat.div_eq_of_lt hbw, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
    simp only [hk, hbl, hbw, hbk, decide_true, Bool.true_and]
    have : BG_K + (BG_W * k + b) = BG_W * k + (BG_K + b) := by lia
    rw [this]
  · have hrhs : (bgLaneRaw z k >>> BG_K).testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hq k hk) (two_pow_le_two_pow (by lia)))
    rw [Nat.testBit_shiftRight, testBit_bgLaneRaw] at hrhs
    rw [hrhs]
    by_cases hbw : b < BG_W
    · rw [htb_out (BG_W * k + b), Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
      simp [hbl]
    · simp [hbw]

theorem bgLaneRaw_shift_range {sz x a b : Nat} (hba : b ≤ a) :
    let fm := (1 <<< (BG_W * sz)) - 1
    let out := ((x >>> (BG_W * (a - b))) <<< (BG_W * a)) &&& fm
    out < 2 ^ (BG_W * sz) ∧
    ∀ k < sz, bgLaneRaw out k = if a ≤ k then bgLaneRaw x (k - b) else 0 := by
  intro fm out
  have hfm : fm = 2 ^ (BG_W * sz) - 1 := by dsimp [fm]; rw [one_shiftLeft_eq_pow]
  have hout_lt : out < 2 ^ (BG_W * sz) := by
    apply lt_two_pow_of_testBit_zero; intro i hi
    dsimp [out]; rw [Nat.testBit_and, hfm, Nat.testBit_two_pow_sub_one]
    simp [show ¬ i < BG_W * sz by lia]
  refine ⟨hout_lt, fun k hk => ?_⟩
  apply Nat.eq_of_testBit_eq; intro bit
  rw [testBit_bgLaneRaw]
  by_cases hbw : bit < BG_W
  · simp only [hbw, decide_true, Bool.true_and]
    dsimp [out]
    rw [Nat.testBit_and, hfm, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    have hlt_sz : BG_W * k + bit < BG_W * sz := by
      have : BG_W * (k + 1) ≤ BG_W * sz := Nat.mul_le_mul_left BG_W hk
      rw [Nat.mul_add, Nat.mul_one] at this; lia
    simp only [hlt_sz, decide_true, Bool.and_true]
    by_cases hak : a ≤ k
    · simp only [hak, ↓reduceIte, testBit_bgLaneRaw, hbw, decide_true, Bool.true_and]
      have hge_mul : BG_W * a ≤ BG_W * k := Nat.mul_le_mul_left BG_W hak
      have hge : BG_W * a ≤ BG_W * k + bit := Nat.le_trans hge_mul (Nat.le_add_right _ _)
      simp only [hge, decide_true, Bool.true_and]
      have heq : BG_W * (a - b) + (BG_W * k + bit - BG_W * a) = BG_W * (k - b) + bit := by
        have h1 : BG_W * k + bit - BG_W * a = (BG_W * k - BG_W * a) + bit := Nat.sub_add_comm hge_mul
        rw [h1, ← Nat.mul_sub_left_distrib, ← Nat.add_assoc, ← Nat.mul_add]
        have : (a - b) + (k - a) = k - b := by lia
        rw [this]
      rw [heq]
    · simp only [hak, ↓reduceIte, Nat.zero_testBit]
      have hlt_a : BG_W * k + bit < BG_W * a := by
        have : BG_W * (k + 1) ≤ BG_W * a := Nat.mul_le_mul_left BG_W (by lia)
        rw [Nat.mul_add, Nat.mul_one] at this; lia
      simp [show ¬ BG_W * a ≤ BG_W * k + bit by lia]
  · simp only [hbw, decide_false, Bool.false_and]
    by_cases hak : a ≤ k
    · simp [hak, testBit_bgLaneRaw, hbw]
    · simp [hak]

theorem bgLaneRaw_shift_mask {val : Nat} (hval : val < 2 ^ BG_W) (sz a : Nat) :
    let out := ((bgRepMask val sz) >>> (BG_W * a)) <<< (BG_W * a)
    out < 2 ^ (BG_W * sz) ∧
    ∀ k < sz, bgLaneRaw out k = if a ≤ k then val else 0 := by
  intro out
  have hlt : out < 2 ^ (BG_W * sz) := by
    apply lt_two_pow_of_testBit_zero; intro i hi
    dsimp [out]; rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hia : BG_W * a ≤ i
    · simp only [hia, decide_true, Bool.true_and, Nat.add_sub_cancel' hia]
      rw [testBit_bgRepMask hval sz i]
      have hdiv : ¬ i / BG_W < sz := div_lt_of_ge_mul_w hi
      simp [hdiv]
    · simp [hia]
  refine ⟨hlt, fun k hk => ?_⟩
  apply Nat.eq_of_testBit_eq; intro bit
  rw [testBit_bgLaneRaw]
  by_cases hbw : bit < BG_W
  · simp only [hbw, decide_true, Bool.true_and]
    dsimp [out]; rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hak : a ≤ k
    · have hge : BG_W * a ≤ BG_W * k + bit := Nat.le_trans (Nat.mul_le_mul_left BG_W hak) (Nat.le_add_right _ _)
      simp only [hak, ↓reduceIte, hge, decide_true, Bool.true_and, Nat.add_sub_cancel' hge]
      rw [testBit_bgRepMask hval sz (BG_W * k + bit), Nat.mul_add_div bg_w_pos,
        Nat.div_eq_of_lt hbw, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
      simp [hk]
    · have hlt_a : BG_W * k + bit < BG_W * a := by
        have : BG_W * (k + 1) ≤ BG_W * a := Nat.mul_le_mul_left BG_W (by lia)
        rw [Nat.mul_add, Nat.mul_one] at this; lia
      simp [hak, show ¬ BG_W * a ≤ BG_W * k + bit by lia]
  · simp only [hbw, decide_false, Bool.false_and]
    by_cases hak : a ≤ k
    · simp only [hak, ↓reduceIte]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hval (two_pow_le_two_pow (by lia)))).symm
    · simp [hak]

def bgRangeOnes (onesMask sz a b : Nat) : Nat :=
  let b' := min sz b
  if a < b' then (onesMask >>> (BG_W * (sz - (b' - a)))) <<< (BG_W * a)
  else 0

theorem bgLaneRaw_bgRangeOnes (sz a b : Nat) :
    let out := bgRangeOnes (bgRepMask 1 sz) sz a b
    out < 2 ^ (BG_W * sz) ∧
    ∀ k < sz, bgLaneRaw out k = if a ≤ k ∧ k < b then 1 else 0 := by
  intro out
  have h1_lt : (1 : Nat) < 2 ^ BG_W := Nat.one_lt_two_pow (by decide)
  dsimp [out]; unfold bgRangeOnes
  by_cases hab : a < min sz b
  · simp only [hab, ↓reduceIte]
    have hlt : ((bgRepMask 1 sz >>> (BG_W * (sz - (min sz b - a)))) <<< (BG_W * a)) < 2 ^ (BG_W * sz) := by
      apply lt_two_pow_of_testBit_zero; intro i hi
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases hia : BG_W * a ≤ i
      · simp only [hia, decide_true, Bool.true_and]
        rw [testBit_bgRepMask h1_lt sz]
        have hb_le : min sz b ≤ sz := Nat.min_le_left sz b
        have hge_sz : BG_W * sz ≤ BG_W * (sz - (min sz b - a)) + (i - BG_W * a) := by
          have h2 : BG_W * (sz - (min sz b - a)) + (BG_W * sz - BG_W * a) ≤
              BG_W * (sz - (min sz b - a)) + (i - BG_W * a) :=
            Nat.add_le_add_left (Nat.sub_le_sub_right hi _) _
          have h3 : BG_W * (sz - (min sz b - a)) + (BG_W * sz - BG_W * a) = BG_W * (sz - (min sz b - a) + (sz - a)) := by
            rw [← Nat.mul_sub_left_distrib, ← Nat.mul_add]
          have h4 : sz ≤ sz - (min sz b - a) + (sz - a) := by lia
          exact Nat.le_trans (Nat.mul_le_mul_left BG_W h4) (h3 ▸ h2)
        have hdiv : ¬ (BG_W * (sz - (min sz b - a)) + (i - BG_W * a)) / BG_W < sz := div_lt_of_ge_mul_w hge_sz
        simp [hdiv]
      · simp [hia]
    refine ⟨hlt, fun k hk => ?_⟩
    apply Nat.eq_of_testBit_eq; intro bit
    rw [testBit_bgLaneRaw]
    by_cases hbw : bit < BG_W
    · simp only [hbw, decide_true, Bool.true_and]
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases hka : a ≤ k
      · have hge_mul : BG_W * a ≤ BG_W * k := Nat.mul_le_mul_left BG_W hka
        have hge : BG_W * a ≤ BG_W * k + bit := Nat.le_trans hge_mul (Nat.le_add_right _ _)
        simp only [hge, decide_true, Bool.true_and]
        have heq : BG_W * (sz - (min sz b - a)) + (BG_W * k + bit - BG_W * a) =
            BG_W * (sz - (min sz b - a) + (k - a)) + bit := by
          have h1 : BG_W * k + bit - BG_W * a = (BG_W * k - BG_W * a) + bit := Nat.sub_add_comm hge_mul
          rw [h1, ← Nat.mul_sub_left_distrib, ← Nat.add_assoc, ← Nat.mul_add]
        rw [heq, testBit_bgRepMask h1_lt sz, Nat.mul_add_div bg_w_pos, Nat.div_eq_of_lt hbw,
          Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
        have hiff : (sz - (min sz b - a) + (k - a) < sz) ↔ k < b := by lia
        by_cases hkb : k < b
        · have h1 : sz - (min sz b - a) + (k - a) < sz := hiff.mpr hkb
          simp [hka, hkb, h1]
        · have h1 : ¬ sz - (min sz b - a) + (k - a) < sz := fun h => hkb (hiff.mp h)
          simp [hka, hkb, h1]
      · have hlt_a : BG_W * k + bit < BG_W * a := by
          have : BG_W * (k + 1) ≤ BG_W * a := Nat.mul_le_mul_left BG_W (by lia)
          rw [Nat.mul_add, Nat.mul_one] at this; lia
        simp [hka, show ¬ BG_W * a ≤ BG_W * k + bit by lia]
    · simp only [hbw, decide_false, Bool.false_and]
      by_cases h : a ≤ k ∧ k < b
      · simp only [h, and_self, ↓reduceIte]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1_lt (two_pow_le_two_pow (by lia)))).symm
      · simp [h]
  · simp only [hab, ↓reduceIte]
    refine ⟨Nat.two_pow_pos _, fun k hk => ?_⟩
    have hnot : ¬ (a ≤ k ∧ k < b) := by lia
    simp [hnot, bgLaneRaw]

/-! ## 3. Exact Equivalence to `exactElemTail28`, `swUpdGapRow28`, and `swAddGapBin28` -/

private theorem ceilDiv_ofNat_eq (n d : Nat) (hd : 0 < d) :
    ceilDiv (Int.ofNat n) (Int.ofNat d) = Int.ofNat ((n + (d - 1)) / d) := by
  cases d with
  | zero => cases hd
  | succ dd => rfl

private theorem bg_m28_lt : BG_M28 < 2 ^ 214 := by
  have hlo : 2 ^ 91 < BG_SW28 := by decide
  have hdiv : BG_2K / BG_SW28 ≤ BG_2K / 2 ^ 91 := Nat.div_le_div_left (Nat.le_of_lt hlo) (Nat.two_pow_pos 91)
  have h2 : BG_2K / 2 ^ 91 = 2 ^ 213 := by rw [bg_2k_eq]; exact two_pow_div_two_pow (by decide)
  unfold BG_M28
  have h3 : 2 ^ 213 + 1 < 2 ^ 214 := by
    rw [show (214 : Nat) = 213 + 1 by rfl, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_left (Nat.one_lt_two_pow (by decide)) _
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (h2 ▸ hdiv) 1) h3

theorem bgDecode_length (sz x : Nat) : (bgDecode sz x).length = sz := by
  unfold bgDecode; rw [List.length_map, List.length_range]

theorem bgDecode_getElem (sz x k : Nat) (hk : k < sz) :
    (bgDecode sz x)[k]'(by rw [bgDecode_length]; exact hk) = Int.ofNat (bgLane x k) := by
  simp [bgDecode]

/-- Barrett-SWAR checked exact mirror of `exactElemTail28`. -/
def bgExactElemStep (sz lm hm fm rOnes p acc : Nat) : Option Nat :=
  if p < 2 || BG_MAXP < p then none
  else
    let d := p - 1
    let mP := BG_2K / d + 1
    let prev := (acc <<< BG_W) &&& fm
    let q := (((prev + rOnes * (d - 1)) * mP) >>> BG_K) &&& lm
    let nxt := acc + q
    if bgCheckWF sz hm nxt then some nxt else none

def bgExactElemLoop (sz lm hm fm rOnes : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | p :: rest, acc =>
    match bgExactElemStep sz lm hm fm rOnes p acc with
    | none => none
    | some nxt => bgExactElemLoop sz lm hm fm rOnes rest nxt

def bgExactElemTail28Checked (ps : List Nat) (rMax : Nat) : Option (List Int) :=
  if rMax == 0 || ps.isEmpty then some []
  else
    let kMax := min rMax ps.length
    let sz := kMax + 1
    let lm := bgRepMask BG_LMASK1 sz
    let hm := bgRepMask BG_HMASK1 sz
    let om := bgRepMask 1 sz
    let fm := (1 <<< (BG_W * sz)) - 1
    let rOnes := (om >>> BG_W) <<< BG_W
    match bgExactElemLoop sz lm hm fm rOnes ps BG_SW28 with
    | none => none
    | some fin => some ((bgDecode sz fin).drop 1)

private theorem bgExactElemStep_eq {kMax acc p nxt : Nat}
    (hacc : BgWF (kMax + 1) acc)
    (hstep : bgExactElemStep (kMax + 1) (bgRepMask BG_LMASK1 (kMax + 1)) (bgRepMask BG_HMASK1 (kMax + 1))
      ((1 <<< (BG_W * (kMax + 1))) - 1) ((bgRepMask 1 (kMax + 1) >>> BG_W) <<< BG_W) p acc = some nxt) :
    let sz := kMax + 1
    let coeffs := bgDecode sz acc
    BgWF sz nxt ∧
    bgDecode sz nxt =
      (coeffs.zip ((0 : Int) :: coeffs.take (coeffs.length - 1))).map
        fun x => x.1 + ceilDiv x.2 ((p - 1 : Nat) : Int) := by
  intro sz coeffs
  unfold bgExactElemStep at hstep
  by_cases hp : (p < 2 || BG_MAXP < p) = true
  · simp [hp] at hstep
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hstep
    have hp2 : 2 ≤ p := by by_cases h1 : p < 2; simp [h1] at hp; lia
    have hpMax : p ≤ BG_MAXP := by by_cases h1 : BG_MAXP < p; simp [h1] at hp; lia
    let d := p - 1
    let mP := BG_2K / d + 1
    let prev := (acc <<< BG_W) &&& ((1 <<< (BG_W * sz)) - 1)
    let rOnes := ((bgRepMask 1 sz) >>> BG_W) <<< BG_W
    let q := (((prev + rOnes * (d - 1)) * mP) >>> BG_K) &&& bgRepMask BG_LMASK1 sz
    let nxt0 := acc + q
    have hwf0 : bgCheckWF sz (bgRepMask BG_HMASK1 sz) nxt0 = true ∧ nxt0 = nxt := by
      change (if bgCheckWF sz (bgRepMask BG_HMASK1 sz) nxt0 = true then some nxt0 else none) = some nxt at hstep
      cases hck : bgCheckWF sz (bgRepMask BG_HMASK1 sz) nxt0 with
      | false => rw [hck] at hstep; cases hstep
      | true => rw [hck] at hstep; simp only [↓reduceIte, Option.some.injEq] at hstep; exact ⟨rfl, hstep⟩
    have hwf_nxt : BgWF sz nxt := hwf0.2 ▸ bgCheckWF_sound hwf0.1
    have hd_pos : 0 < d := by dsimp [d]; lia
    have hd_lt20 : d < 2 ^ 20 := by have h1 : p ≤ 2 ^ 20 := bg_maxp_eq ▸ hpMax; dsimp [d]; lia
    have h1_lt : (1 : Nat) < 2 ^ BG_W := Nat.one_lt_two_pow (by decide)
    have hprev := bgLaneRaw_shift_range (sz := sz) (x := acc) (a := 1) (b := 1) (Nat.le_refl 1)
    have hprev_eq : prev = ((acc >>> (BG_W * (1 - 1))) <<< (BG_W * 1)) &&& ((1 <<< (BG_W * sz)) - 1) := by
      dsimp [prev]; simp [Nat.mul_one]
    dsimp only at hprev; rw [← hprev_eq] at hprev
    have hro := bgLaneRaw_shift_mask h1_lt sz 1
    have hro_eq : rOnes = ((bgRepMask 1 sz) >>> (BG_W * 1)) <<< (BG_W * 1) := by
      dsimp [rOnes]; simp [Nat.mul_one]
    dsimp only at hro; rw [← hro_eq] at hro
    have hprev_lt : ∀ k < sz, bgLaneRaw prev k < 2 ^ BG_LBITS := fun k hk => by
      rw [hprev.2 k hk]; split; exact hacc.2 (k - 1) (by lia); exact Nat.two_pow_pos _
    have hrp := bgLaneRaw_mul hro.1 fun k hk => by
      rw [hro.2 k hk]
      split
      · rw [Nat.one_mul]; exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hd_lt20) (two_pow_lt_two_pow (by decide))
      · rw [Nat.zero_mul]; exact Nat.two_pow_pos _
    have hy_bd : ∀ k < sz, bgLaneRaw prev k + bgLaneRaw (rOnes * (d - 1)) k < 2 ^ 109 := fun k hk => by
      rw [hrp.2 k hk, hro.2 k hk]
      have h2 : (if 1 ≤ k then 1 else 0) * (d - 1) < 2 ^ BG_LBITS := by
        split
        · rw [Nat.one_mul]; exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hd_lt20) (two_pow_lt_two_pow (by decide))
        · rw [Nat.zero_mul]; exact Nat.two_pow_pos _
      have hsum : 2 ^ BG_LBITS + 2 ^ BG_LBITS = 2 ^ 109 := by
        rw [show (109 : Nat) = BG_LBITS + 1 by rfl, Nat.pow_succ, Nat.mul_two]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add (hprev_lt k hk) h2) (Nat.le_of_eq hsum)
    have hy := bgLaneRaw_add hprev.1 hrp.1 fun k hk =>
      Nat.lt_trans (hy_bd k hk) (two_pow_lt_two_pow (by decide))
    have hmp_lt : mP < 2 ^ (BG_K + 1) := by
      have h1 : BG_2K / d ≤ BG_2K := Nat.div_le_self BG_2K d
      have h2 : BG_2K + 1 < 2 ^ (BG_K + 1) := by
        rw [bg_2k_eq, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_lt_add_left (Nat.one_lt_two_pow (by decide)) _
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 1) h2
    have hzm := bgLaneRaw_mul hy.1 fun k hk => by
      have h1 : bgLaneRaw (prev + rOnes * (d - 1)) k < 2 ^ 109 := by rw [hy.2 k hk]; exact hy_bd k hk
      have h2 : 2 ^ 109 * 2 ^ (BG_K + 1) = 2 ^ (109 + (BG_K + 1)) := (Nat.pow_add 2 109 (BG_K + 1)).symm
      exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' h1 hmp_lt) (Nat.le_of_eq h2))
        (two_pow_lt_two_pow (by decide : 109 + (BG_K + 1) < BG_W))
    have hq_exact : ∀ k < sz, bgLaneRaw ((prev + rOnes * (d - 1)) * mP) k >>> BG_K =
        (bgLaneRaw prev k + bgLaneRaw (rOnes * (d - 1)) k) / d := fun k hk => by
      rw [hzm.2 k hk, hy.2 k hk]
      have hbd : (bgLaneRaw prev k + bgLaneRaw (rOnes * (d - 1)) k) * d < BG_2K := by
        rw [bg_2k_eq]
        have h2 : 2 ^ 109 * 2 ^ 20 = 2 ^ 129 := two_pow_mul_two_pow rfl
        exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' (hy_bd k hk) hd_lt20) (Nat.le_of_eq h2))
          (two_pow_lt_two_pow (by decide))
      exact barrett_exact hd_pos hbd
    have hq_lt : ∀ k < sz, bgLaneRaw ((prev + rOnes * (d - 1)) * mP) k >>> BG_K < 2 ^ BG_LBITS := fun k hk => by
      rw [hq_exact k hk]
      have hr_lt : bgLaneRaw (rOnes * (d - 1)) k < d := by
        rw [hrp.2 k hk, hro.2 k hk]; split; rw [Nat.one_mul]; exact Nat.sub_lt hd_pos (by decide); rw [Nat.zero_mul]; exact hd_pos
      have h1 : bgLaneRaw prev k ≤ (2 ^ BG_LBITS - 1) * d :=
        Nat.le_trans (Nat.le_sub_one_of_lt (hprev_lt k hk)) (Nat.le_mul_of_pos_right _ hd_pos)
      have hsum : (2 ^ BG_LBITS - 1) * d + d = 2 ^ BG_LBITS * d := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have hlt : bgLaneRaw prev k + bgLaneRaw (rOnes * (d - 1)) k < 2 ^ BG_LBITS * d := by
        calc bgLaneRaw prev k + bgLaneRaw (rOnes * (d - 1)) k
            ≤ (2 ^ BG_LBITS - 1) * d + bgLaneRaw (rOnes * (d - 1)) k := Nat.add_le_add_right h1 _
          _ < (2 ^ BG_LBITS - 1) * d + d := Nat.add_lt_add_left hr_lt _
          _ = 2 ^ BG_LBITS * d := hsum
      exact nat_div_lt_of_lt_mul_right hlt
    have hq_div := bgLaneRaw_divShiftGen (mBits := BG_LBITS) (by decide) hq_lt
    have hadd_nxt := bgLaneRaw_add hacc.1 hq_div.1 fun k hk => by
      have h2 : bgLaneRaw q k < 2 ^ BG_LBITS := by
        have hq1 := hq_div.2 k hk; change bgLaneRaw q k = _ at hq1; rw [hq1]; exact hq_lt k hk
      have h3 : 2 ^ BG_LBITS + 2 ^ BG_LBITS = 2 ^ 109 := by rw [show (109 : Nat) = BG_LBITS + 1 by rfl, Nat.pow_succ, Nat.mul_two]
      exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add (hacc.2 k hk) h2) (Nat.le_of_eq h3))
        (two_pow_lt_two_pow (by decide))
    refine ⟨hwf_nxt, ?_⟩
    have hlen_rhs : ((coeffs.zip ((0 : Int) :: coeffs.take (coeffs.length - 1))).map
        fun x => x.1 + ceilDiv x.2 ((p - 1 : Nat) : Int)).length = sz := by
      rw [List.length_map, List.length_zip, List.length_cons, List.length_take]
      dsimp [coeffs]; rw [bgDecode_length]; lia
    apply List.ext_getElem (by rw [bgDecode_length, hlen_rhs])
    intro k hk1 hk2
    have hksz : k < sz := by rw [bgDecode_length] at hk1; exact hk1
    rw [bgDecode_getElem sz nxt k hksz, List.getElem_map, List.getElem_zip]
    have hnxt_k : bgLaneRaw nxt0 k = bgLaneRaw acc k + bgLaneRaw q k := hadd_nxt.2 k hksz
    rw [bgLane_eq_raw (hwf_nxt.2 k hksz), ← hwf0.2, hnxt_k]
    have hq_k : bgLaneRaw q k = (bgLaneRaw prev k + bgLaneRaw (rOnes * (d - 1)) k) / d := by
      have h1 := hq_div.2 k hksz; change bgLaneRaw q k = _ at h1; rw [h1, hq_exact k hksz]
    rw [hq_k]
    have hc_k : coeffs[k]'(by dsimp [coeffs]; rw [bgDecode_length]; exact hksz) = Int.ofNat (bgLaneRaw acc k) := by
      dsimp [coeffs]; rw [bgDecode_getElem sz acc k hksz, bgLane_eq_raw (hacc.2 k hksz)]; rfl
    rw [hc_k]
    cases k with
    | zero =>
      rw [hprev.2 0 hksz, hrp.2 0 hksz, hro.2 0 hksz]
      have h10 : ¬ (1 ≤ 0) := by decide
      simp only [h10, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.zero_div,
        List.getElem_cons_zero]
      rw [show ((p - 1 : Nat) : Int) = Int.ofNat d from rfl,
          show (0 : Int) = Int.ofNat 0 from rfl, ceilDiv_ofNat_eq 0 d hd_pos]
      rw [Nat.zero_add, Nat.div_eq_of_lt (Nat.sub_lt hd_pos (by decide))]; rfl
    | succ k' =>
      have h1le : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
      rw [hprev.2 (k' + 1) hksz, hrp.2 (k' + 1) hksz, hro.2 (k' + 1) hksz]
      simp only [h1le, ↓reduceIte, Nat.add_sub_cancel, Nat.one_mul, List.getElem_cons_succ, List.getElem_take]
      have hck' : coeffs[k']'(by dsimp [coeffs]; rw [bgDecode_length]; lia) = Int.ofNat (bgLaneRaw acc k') := by
        dsimp [coeffs]; rw [bgDecode_getElem sz acc k' (by lia), bgLane_eq_raw (hacc.2 k' (by lia))]; rfl
      rw [hck', show ((p - 1 : Nat) : Int) = Int.ofNat d from rfl, ceilDiv_ofNat_eq _ d hd_pos]
      rfl

theorem bgExactElemTail28Checked_eq {ps : List Nat} {rMax : Nat} {cs : List Int}
    (h : bgExactElemTail28Checked ps rMax = some cs) :
    cs = exactElemTail28 ps rMax := by
  unfold bgExactElemTail28Checked at h
  unfold exactElemTail28
  by_cases hemp : (rMax == 0 || ps.isEmpty) = true
  · simp only [hemp, ↓reduceIte, Option.some.injEq] at h ⊢; exact h.symm
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    let kMax := min rMax ps.length
    let sz := kMax + 1
    let initAcc : Nat := BG_SW28
    have hinit_wf : BgWF sz initAcc := by
      have h1 : BG_SW28 < 2 ^ BG_LBITS := Nat.lt_trans bg_sw28_lt_2_94 (two_pow_lt_two_pow (by decide))
      have h2 : BG_SW28 < 2 ^ BG_W := Nat.lt_trans h1 (two_pow_lt_two_pow bg_lbits_lt_w)
      refine ⟨Nat.lt_of_lt_of_le h2 (two_pow_le_two_pow (Nat.le_mul_of_pos_right BG_W (Nat.succ_pos _))), fun k hk => ?_⟩
      cases k with
      | zero =>
        unfold bgLaneRaw; rw [Nat.mul_zero, Nat.shiftRight_zero, one_shiftLeft_eq_pow, Nat.mod_eq_of_lt h2]; exact h1
      | succ k' =>
        unfold bgLaneRaw; rw [one_shiftLeft_eq_pow, Nat.shiftRight_eq_div_pow]
        have hle : 2 ^ BG_W ≤ 2 ^ (BG_W * (k' + 1)) := two_pow_le_two_pow (Nat.le_mul_of_pos_right BG_W (Nat.succ_pos _))
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h2 hle), Nat.zero_mod]; exact Nat.two_pow_pos _
    have hinit_dec : bgDecode sz initAcc = SW28 :: List.replicate kMax 0 := by
      apply List.ext_getElem (by rw [bgDecode_length, List.length_cons, List.length_replicate])
      intro k hk1 hk2
      have hksz : k < sz := by rw [bgDecode_length] at hk1; exact hk1
      rw [bgDecode_getElem sz initAcc k hksz, bgLane_eq_raw (hinit_wf.2 k hksz)]
      have h2 : BG_SW28 < 2 ^ BG_W := Nat.lt_trans bg_sw28_lt_2_94 (two_pow_lt_two_pow (by decide))
      cases k with
      | zero =>
        unfold bgLaneRaw; rw [Nat.mul_zero, Nat.shiftRight_zero, one_shiftLeft_eq_pow, Nat.mod_eq_of_lt h2]; rfl
      | succ k' =>
        have hle : 2 ^ BG_W ≤ 2 ^ (BG_W * (k' + 1)) := two_pow_le_two_pow (Nat.le_mul_of_pos_right BG_W (Nat.succ_pos _))
        unfold bgLaneRaw; rw [one_shiftLeft_eq_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h2 hle), Nat.zero_mod]
        simp [List.getElem_replicate]
    have hgo : ∀ (xs : List Nat) (acc fin : Nat),
        BgWF sz acc →
        bgExactElemLoop sz (bgRepMask BG_LMASK1 sz) (bgRepMask BG_HMASK1 sz)
          ((1 <<< (BG_W * sz)) - 1) ((bgRepMask 1 sz >>> BG_W) <<< BG_W) xs acc = some fin →
        bgDecode sz fin = xs.foldl (fun coeffs p =>
          (coeffs.zip ((0 : Int) :: coeffs.take (coeffs.length - 1))).map
            fun x => x.1 + ceilDiv x.2 ((p - 1 : Nat) : Int)) (bgDecode sz acc) := by
      intro xs
      induction xs with
      | nil =>
        intro acc fin _ hrun
        simp only [bgExactElemLoop, Option.some.injEq] at hrun
        subst hrun; rfl
      | cons p rest ih =>
        intro acc fin hacc hrun
        unfold bgExactElemLoop at hrun
        cases hst0 : bgExactElemStep sz (bgRepMask BG_LMASK1 sz) (bgRepMask BG_HMASK1 sz)
            ((1 <<< (BG_W * sz)) - 1) ((bgRepMask 1 sz >>> BG_W) <<< BG_W) p acc with
        | none => rw [hst0] at hrun; cases hrun
        | some nxt =>
          rw [hst0] at hrun
          have hst := bgExactElemStep_eq hacc hst0
          have hrec := ih nxt fin hst.1 hrun
          simp only [List.foldl_cons]
          rw [← hst.2]; exact hrec
    cases hrun : bgExactElemLoop sz (bgRepMask BG_LMASK1 sz) (bgRepMask BG_HMASK1 sz)
        ((1 <<< (BG_W * sz)) - 1) ((bgRepMask 1 sz >>> BG_W) <<< BG_W) ps initAcc with
    | none => rw [hrun] at h; cases h
    | some fin =>
      rw [hrun] at h; simp only [Option.some.injEq] at h
      rw [← h, hgo ps initAcc fin hinit_wf hrun, hinit_dec]

private theorem swUpdGapRow28_go_rev (coeffHi : Int) (kStart shift addFirst addStop : Nat) :
    ∀ (k : Nat) (cs os acc : List Int),
      swUpdGapRow28.go coeffHi kStart shift addFirst addStop k cs os acc =
      acc.reverse ++ swUpdGapRow28.go coeffHi kStart shift addFirst addStop k cs os []
  | _, [], _, acc => by simp [swUpdGapRow28.go]
  | k, _ :: cs', os, acc => by
    simp only [swUpdGapRow28.go]
    rw [swUpdGapRow28_go_rev coeffHi kStart shift addFirst addStop (k + 1) cs' _ (_ :: acc),
        swUpdGapRow28_go_rev coeffHi kStart shift addFirst addStop (k + 1) cs' _ [_]]
    simp [List.reverse_cons, List.append_assoc]

private theorem swUpdGapRow28_go_getElem? (coeffHi : Int) (kStart shift addFirst addStop : Nat)
    (old : List Int) :
    ∀ (k : Nat) (cs acc : List Int) (i : Nat) (hi : i < cs.length),
      (swUpdGapRow28.go coeffHi kStart shift addFirst addStop k cs (old.drop (k - shift)) acc)[acc.length + i]? =
        some (
          let cVal := cs[i]'hi
          let v1 :=
            if kStart ≤ k + i then
              match old[k + i - shift]? with
              | none => cVal
              | some oVal => cVal + mulHi28 coeffHi oVal
            else cVal
          if addFirst ≤ k + i && k + i < addStop then v1 + coeffHi else v1) := by
  intro k cs
  induction cs generalizing k with
  | nil => intro _ i hi; cases hi
  | cons cVal cs' ih =>
    intro acc i hi
    have hdrop_next : (if k < shift then old.drop (k - shift) else (old.drop (k - shift)).drop 1) =
        old.drop (k + 1 - shift) := by
      by_cases hlt : k < shift
      · simp only [hlt, ↓reduceIte]
        have h1 : k - shift = 0 := by lia
        have h2 : k + 1 - shift = 0 := by lia
        rw [h1, h2]
      · simp only [hlt, ↓reduceIte, List.drop_drop]
        have h1 : k - shift + 1 = k + 1 - shift := by lia
        rw [h1]
    unfold swUpdGapRow28.go; dsimp only
    rw [hdrop_next]
    let v1 := if kStart ≤ k then match old.drop (k - shift) with
      | [] => cVal | oVal :: _ => cVal + mulHi28 coeffHi oVal else cVal
    let v2 := if addFirst ≤ k && k < addStop then v1 + coeffHi else v1
    cases i with
    | zero =>
      change (swUpdGapRow28.go coeffHi kStart shift addFirst addStop (k + 1) cs'
          (old.drop (k + 1 - shift)) (v2 :: acc))[acc.length + 0]? = _
      rw [swUpdGapRow28_go_rev, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hidx : acc.length + 0 = acc.reverse.length := by simp
      rw [hidx, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hhead : (match old.drop (k - shift) with
          | [] => cVal | oVal :: _ => cVal + mulHi28 coeffHi oVal) =
          (match old[k - shift]? with
          | none => cVal | some oVal => cVal + mulHi28 coeffHi oVal) := by
        cases hd : old.drop (k - shift) with
        | nil =>
          have hge : old.length ≤ k - shift := List.drop_eq_nil_iff.mp hd
          rw [List.getElem?_eq_none hge]
        | cons oVal _ =>
          have h0 : (old.drop (k - shift))[0]? = some oVal := by rw [hd]; rfl
          rw [List.getElem?_drop, Nat.add_zero] at h0
          rw [h0]
      dsimp [v2, v1]; rw [hhead]
    | succ i' =>
      have hi' : i' < cs'.length := by simp at hi; exact hi
      have hrec := ih (k + 1) (v2 :: acc) i' hi'
      have hlen_acc : (v2 :: acc).length + i' = acc.length + (i' + 1) := by simp; lia
      have hki : k + 1 + i' = k + (i' + 1) := by lia
      change (swUpdGapRow28.go coeffHi kStart shift addFirst addStop (k + 1) cs'
          (old.drop (k + 1 - shift)) (v2 :: acc))[acc.length + (i' + 1)]? = _
      rw [← hlen_acc, hrec]
      simp only [hki, List.getElem_cons_succ]

private theorem swUpdGapRow28_getElem {coeffHi : Int} {kStart shift addFirst addStop : Nat}
    {cur old : List Int} (hlen : old.length = cur.length) (hsh : shift ≤ kStart)
    (k : Nat) (hk : k < cur.length) :
    (swUpdGapRow28 coeffHi kStart shift addFirst addStop cur old)[k]'(by
      rw [swUpdGapRow28_length]; exact hk) =
      let cVal := cur[k]'hk
      let v1 :=
        if hks : kStart ≤ k then
          cVal + mulHi28 coeffHi (old[k - shift]'(by lia))
        else cVal
      if addFirst ≤ k && k < addStop then v1 + coeffHi else v1 := by
  have h := swUpdGapRow28_go_getElem? coeffHi kStart shift addFirst addStop old 0 cur [] k hk
  simp only [Nat.zero_sub, List.drop_zero, List.length_nil, Nat.zero_add] at h
  have hget : (swUpdGapRow28 coeffHi kStart shift addFirst addStop cur old)[k]? =
      some ((swUpdGapRow28 coeffHi kStart shift addFirst addStop cur old)[k]'(by rw [swUpdGapRow28_length]; exact hk)) :=
    List.getElem?_eq_getElem (by rw [swUpdGapRow28_length]; exact hk)
  unfold swUpdGapRow28 at hget ⊢
  rw [hget, Option.some.injEq] at h
  rw [h]
  by_cases hks : kStart ≤ k
  · have hlt : k - shift < old.length := by lia
    simp only [hks, ↓reduceDIte, ↓reduceIte, List.getElem?_eq_getElem hlt]
  · simp only [hks, ↓reduceDIte, ↓reduceIte]

/-- First phase of `bgUpdRowChecked`: shift `old`, multiply by `c`, ceiling-divide by `10^28`, add to `cur`. -/
private def bgUpdRowV1 (c kStart shift sz swm lm fm cur old : Nat) : Nat :=
  if kStart < sz then
    let src := ((old >>> (BG_W * (kStart - shift))) <<< (BG_W * kStart)) &&& fm
    if src == 0 then cur
    else
      let rSw := (swm >>> (BG_W * kStart)) <<< (BG_W * kStart)
      let q := (((src * c + rSw) * BG_M28) >>> BG_K) &&& lm
      cur + q
  else cur

private theorem bgUpdRowV1_spec {c kStart shift sz cur old : Nat}
    (hcur : BgWF sz cur) (hold : BgWF sz old)
    (hc_le : c ≤ BG_SW28) (hsh : shift ≤ kStart) :
    let v1 := bgUpdRowV1 c kStart shift sz
      (bgRepMask BG_SW28M1 sz) (bgRepMask BG_LMASK1 sz) ((1 <<< (BG_W * sz)) - 1) cur old
    v1 < 2 ^ (BG_W * sz) ∧
    (∀ k < sz, bgLaneRaw v1 k < 2 ^ 110) ∧
    ∀ k < sz, bgLaneRaw v1 k =
      bgLaneRaw cur k + if kStart ≤ k then (c * bgLaneRaw old (k - shift) + BG_SW28M1) / BG_SW28 else 0 := by
  intro v1
  have hc_lt94 : c < 2 ^ 94 := Nat.lt_of_le_of_lt hc_le bg_sw28_lt_2_94
  have hsw_lt94 : BG_SW28M1 < 2 ^ 94 := by decide
  have hsw_lt_sw : BG_SW28M1 < BG_SW28 := by decide
  have hsw_lt : BG_SW28M1 < 2 ^ BG_W := Nat.lt_trans hsw_lt94 (two_pow_lt_two_pow (by decide))
  dsimp only [v1]; unfold bgUpdRowV1
  by_cases hksz : kStart < sz
  · rw [ite_eq_left hksz]
    let fm := (1 <<< (BG_W * sz)) - 1
    let src := ((old >>> (BG_W * (kStart - shift))) <<< (BG_W * kStart)) &&& fm
    have hsrc := bgLaneRaw_shift_range (sz := sz) (x := old) (a := kStart) (b := shift) hsh
    dsimp only at hsrc
    by_cases hsrc0 : src = 0
    · have hbeq : (src == 0) = true := beq_iff_eq.mpr hsrc0
      have hbranch : (let src := ((old >>> (BG_W * (kStart - shift))) <<< (BG_W * kStart)) &&& fm
          if src == 0 then cur
          else
            let rSw := ((bgRepMask BG_SW28M1 sz) >>> (BG_W * kStart)) <<< (BG_W * kStart)
            let q := (((src * c + rSw) * BG_M28) >>> BG_K) &&& bgRepMask BG_LMASK1 sz
            cur + q) = cur := by
        change (if (src == 0) = true then cur else _) = cur
        rw [ite_eq_left hbeq]
      rw [hbranch]
      refine ⟨hcur.1, fun k hk => Nat.lt_trans (hcur.2 k hk) (two_pow_lt_two_pow (by decide : BG_LBITS < 110)),
        fun k hk => ?_⟩
      by_cases hks : kStart ≤ k
      · have h0 : bgLaneRaw src k = 0 := by rw [hsrc0]; simp only [bgLaneRaw, Nat.zero_shiftRight, Nat.zero_mod]
        have h1 : bgLaneRaw src k = if kStart ≤ k then bgLaneRaw old (k - shift) else 0 := hsrc.2 k hk
        rw [h0, ite_eq_left hks] at h1
        rw [ite_eq_left hks, ← h1, Nat.mul_zero, Nat.zero_add, Nat.div_eq_of_lt hsw_lt_sw, Nat.add_zero]
      · rw [ite_eq_right hks, Nat.add_zero]
    · have hbeq : (src == 0) = false := beq_false_of_ne hsrc0
      let rSw := ((bgRepMask BG_SW28M1 sz) >>> (BG_W * kStart)) <<< (BG_W * kStart)
      let q := (((src * c + rSw) * BG_M28) >>> BG_K) &&& bgRepMask BG_LMASK1 sz
      have hbranch : (let src := ((old >>> (BG_W * (kStart - shift))) <<< (BG_W * kStart)) &&& fm
          if src == 0 then cur
          else
            let rSw := ((bgRepMask BG_SW28M1 sz) >>> (BG_W * kStart)) <<< (BG_W * kStart)
            let q := (((src * c + rSw) * BG_M28) >>> BG_K) &&& bgRepMask BG_LMASK1 sz
            cur + q) = cur + q := by
        change (if (src == 0) = true then cur else cur + q) = cur + q
        rw [hbeq, ite_eq_right Bool.false_ne_true]
      rw [hbranch]
      have hrsw := bgLaneRaw_shift_mask hsw_lt sz kStart
      dsimp only at hrsw
      have hsrc_lt : ∀ k < sz, bgLaneRaw src k < 2 ^ BG_LBITS := fun k hk => by
        have h1 : bgLaneRaw src k = if kStart ≤ k then bgLaneRaw old (k - shift) else 0 := hsrc.2 k hk
        rw [h1]; split; exact hold.2 (k - shift) (by lia); exact Nat.two_pow_pos _
      have hmul_bd : ∀ k < sz, bgLaneRaw src k * c < 2 ^ 202 := fun k hk => by
        have h2 : 2 ^ BG_LBITS * 2 ^ 94 = 2 ^ 202 := two_pow_mul_two_pow rfl
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' (hsrc_lt k hk) hc_lt94) (Nat.le_of_eq h2)
      have hmul := bgLaneRaw_mul hsrc.1 fun k hk =>
        Nat.lt_trans (hmul_bd k hk) (two_pow_lt_two_pow (by decide))
      have hy_bd : ∀ k < sz, bgLaneRaw (src * c) k + bgLaneRaw rSw k < 2 ^ 203 := fun k hk => by
        rw [hmul.2 k hk]
        have h1 : bgLaneRaw rSw k = if kStart ≤ k then BG_SW28M1 else 0 := hrsw.2 k hk
        rw [h1]
        have h2 : (if kStart ≤ k then BG_SW28M1 else 0) < 2 ^ 202 := by
          split
          · exact Nat.lt_trans hsw_lt94 (two_pow_lt_two_pow (by decide))
          · exact Nat.two_pow_pos _
        have hsum : 2 ^ 202 + 2 ^ 202 = 2 ^ 203 := by rw [show (203 : Nat) = 202 + 1 by rfl, Nat.pow_succ, Nat.mul_two]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add (hmul_bd k hk) h2) (Nat.le_of_eq hsum)
      have hy := bgLaneRaw_add hmul.1 hrsw.1 fun k hk =>
        Nat.lt_trans (hy_bd k hk) (two_pow_lt_two_pow (by decide))
      have hzm := bgLaneRaw_mul hy.1 fun k hk => by
        have h1 : bgLaneRaw (src * c + rSw) k < 2 ^ 203 := by rw [hy.2 k hk]; exact hy_bd k hk
        exact Nat.lt_trans (Nat.mul_lt_mul'' h1 bg_m28_lt) (two_pow_mul_lt_two_pow (by decide : 203 + 214 < BG_W))
      have hq_ex : ∀ k < sz, bgLaneRaw ((src * c + rSw) * BG_M28) k >>> BG_K =
          (bgLaneRaw src k * c + bgLaneRaw rSw k) / BG_SW28 := fun k hk => by
        rw [hzm.2 k hk, hy.2 k hk, hmul.2 k hk]
        have hbd : (bgLaneRaw src k * c + bgLaneRaw rSw k) * BG_SW28 < BG_2K := by
          have h1 := hy_bd k hk; rw [hmul.2 k hk] at h1; rw [bg_2k_eq]
          exact Nat.lt_trans (Nat.mul_lt_mul'' h1 bg_sw28_lt_2_94) (two_pow_mul_lt_two_pow (by decide : 203 + 94 < BG_K))
        exact barrett_exact bg_sw28_pos hbd
      have hq_lt : ∀ k < sz, bgLaneRaw ((src * c + rSw) * BG_M28) k >>> BG_K < 2 ^ BG_LBITS := fun k hk => by
        rw [hq_ex k hk]
        have hsw_le : bgLaneRaw rSw k < BG_SW28 := by
          have h1 : bgLaneRaw rSw k = if kStart ≤ k then BG_SW28M1 else 0 := hrsw.2 k hk
          rw [h1]; split; exact hsw_lt_sw; exact bg_sw28_pos
        have hpw : bgLaneRaw src k * c ≤ (2 ^ BG_LBITS - 1) * BG_SW28 :=
          Nat.mul_le_mul (Nat.le_sub_one_of_lt (hsrc_lt k hk)) hc_le
        have hsum : (2 ^ BG_LBITS - 1) * BG_SW28 + BG_SW28 = 2 ^ BG_LBITS * BG_SW28 := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.two_pow_pos _)]
        have hlt : bgLaneRaw src k * c + bgLaneRaw rSw k < 2 ^ BG_LBITS * BG_SW28 := by
          calc bgLaneRaw src k * c + bgLaneRaw rSw k
              ≤ (2 ^ BG_LBITS - 1) * BG_SW28 + bgLaneRaw rSw k := Nat.add_le_add_right hpw _
            _ < (2 ^ BG_LBITS - 1) * BG_SW28 + BG_SW28 := Nat.add_lt_add_left hsw_le _
            _ = 2 ^ BG_LBITS * BG_SW28 := hsum
        exact nat_div_lt_of_lt_mul_right hlt
      have hq_div := bgLaneRaw_divShiftGen (mBits := BG_LBITS) (by decide) hq_lt
      dsimp only at hq_div
      have hq_lane : ∀ k < sz, bgLaneRaw q k = (bgLaneRaw src k * c + bgLaneRaw rSw k) / BG_SW28 := fun k hk => by
        have h1 : bgLaneRaw q k = bgLaneRaw ((src * c + rSw) * BG_M28) k >>> BG_K := hq_div.2 k hk
        rw [h1, hq_ex k hk]
      have hq_bound : ∀ k < sz, bgLaneRaw q k < 2 ^ BG_LBITS := fun k hk => by
        have h1 : bgLaneRaw q k = bgLaneRaw ((src * c + rSw) * BG_M28) k >>> BG_K := hq_div.2 k hk
        rw [h1]; exact hq_lt k hk
      have hadd := bgLaneRaw_add hcur.1 hq_div.1 fun k hk => by
        have h3 : 2 ^ BG_LBITS + 2 ^ BG_LBITS = 2 ^ 109 := by
          rw [show (109 : Nat) = BG_LBITS + 1 by rfl, Nat.pow_succ, Nat.mul_two]
        exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add (hcur.2 k hk) (hq_bound k hk)) (Nat.le_of_eq h3))
          (two_pow_lt_two_pow (by decide))
      have hadd_lane : ∀ k < sz, bgLaneRaw (cur + q) k = bgLaneRaw cur k + bgLaneRaw q k := hadd.2
      refine ⟨hadd.1, fun k hk => ?_, fun k hk => ?_⟩
      · rw [hadd_lane k hk]
        have h3 : 2 ^ BG_LBITS + 2 ^ BG_LBITS = 2 ^ 109 := by
          rw [show (109 : Nat) = BG_LBITS + 1 by rfl, Nat.pow_succ, Nat.mul_two]
        exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add (hcur.2 k hk) (hq_bound k hk)) (Nat.le_of_eq h3))
          (two_pow_lt_two_pow (by decide : 109 < 110))
      · rw [hadd_lane k hk, hq_lane k hk]
        have hs1 : bgLaneRaw src k = if kStart ≤ k then bgLaneRaw old (k - shift) else 0 := hsrc.2 k hk
        have hr1 : bgLaneRaw rSw k = if kStart ≤ k then BG_SW28M1 else 0 := hrsw.2 k hk
        rw [hs1, hr1]
        by_cases hks : kStart ≤ k
        · rw [ite_eq_left hks, ite_eq_left hks, ite_eq_left hks, Nat.mul_comm _ c]
        · rw [ite_eq_right hks, ite_eq_right hks, ite_eq_right hks, Nat.zero_mul, Nat.add_zero, Nat.zero_div]
  · rw [ite_eq_right hksz]
    refine ⟨hcur.1, fun k hk => Nat.lt_trans (hcur.2 k hk) (two_pow_lt_two_pow (by decide : BG_LBITS < 110)),
      fun k hk => ?_⟩
    have hnk : ¬ kStart ≤ k := by lia
    rw [ite_eq_right hnk, Nat.add_zero]

/-- Checked Barrett-SWAR exact mirror of `swUpdGapRow28`. -/
def bgUpdRowChecked (c kStart shift f e sz om swm lm hm fm cur old : Nat) : Option Nat :=
  if BG_SW28 < c || kStart < shift then none
  else
    let v1 := bgUpdRowV1 c kStart shift sz swm lm fm cur old
    let out := if f < e then v1 + bgRangeOnes om sz f e * c else v1
    if bgCheckWF sz hm out then some out else none

private theorem bg_sw28_sub_one : BG_SW28 - 1 = BG_SW28M1 := rfl

private theorem upd_lane_combine (a b c f e k : Nat) :
    Int.ofNat (a + b + if f ≤ k ∧ k < e then c else 0) =
      if (f ≤ k && k < e) then Int.ofNat a + Int.ofNat b + Int.ofNat c else Int.ofNat a + Int.ofNat b := by
  by_cases hfe : f ≤ k ∧ k < e
  · simp only [hfe.1, hfe.2, decide_true, Bool.and_self, ↓reduceIte, and_self]; rfl
  · have hbf : (decide (f ≤ k) && decide (k < e)) = false := by
      by_cases h1 : f ≤ k
      · have h2 : ¬ k < e := fun hc => hfe ⟨h1, hc⟩; simp [h1, h2]
      · simp [h1]
    simp only [hfe, hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rfl

private theorem upd_lane_combine0 (a c f e k : Nat) :
    Int.ofNat (a + if f ≤ k ∧ k < e then c else 0) =
      if (f ≤ k && k < e) then Int.ofNat a + Int.ofNat c else Int.ofNat a := by
  by_cases hfe : f ≤ k ∧ k < e
  · simp only [hfe.1, hfe.2, decide_true, Bool.and_self, ↓reduceIte, and_self]; rfl
  · have hbf : (decide (f ≤ k) && decide (k < e)) = false := by
      by_cases h1 : f ≤ k
      · have h2 : ¬ k < e := fun hc => hfe ⟨h1, hc⟩; simp [h1, h2]
      · simp [h1]
    simp only [hfe, hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

theorem bgUpdRowChecked_eq {c kStart shift f e sz cur old out : Nat}
    (hcur : BgWF sz cur) (hold : BgWF sz old)
    (hrun : bgUpdRowChecked c kStart shift f e sz
      (bgRepMask 1 sz) (bgRepMask BG_SW28M1 sz) (bgRepMask BG_LMASK1 sz)
      (bgRepMask BG_HMASK1 sz) ((1 <<< (BG_W * sz)) - 1) cur old = some out) :
    BgWF sz out ∧
    bgDecode sz out =
      swUpdGapRow28 (Int.ofNat c) kStart shift f e (bgDecode sz cur) (bgDecode sz old) := by
  unfold bgUpdRowChecked at hrun
  by_cases hbad : (BG_SW28 < c || kStart < shift) = true
  · simp [hbad] at hrun
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrun
    have hc_le : c ≤ BG_SW28 := by by_cases h1 : BG_SW28 < c; simp [h1] at hbad; lia
    have hc_lt94 : c < 2 ^ 94 := Nat.lt_of_le_of_lt hc_le bg_sw28_lt_2_94
    have hsh : shift ≤ kStart := by by_cases h1 : kStart < shift; simp [h1] at hbad; lia
    let om := bgRepMask 1 sz
    let hm := bgRepMask BG_HMASK1 sz
    let v1 := bgUpdRowV1 c kStart shift sz
      (bgRepMask BG_SW28M1 sz) (bgRepMask BG_LMASK1 sz) ((1 <<< (BG_W * sz)) - 1) cur old
    let out0 := if f < e then v1 + bgRangeOnes om sz f e * c else v1
    change (if bgCheckWF sz hm out0 = true then some out0 else none) = some out at hrun
    have hwf_out : bgCheckWF sz hm out0 = true ∧ out0 = out := by
      cases hck : bgCheckWF sz hm out0 with
      | false => rw [hck] at hrun; cases hrun
      | true => rw [hck] at hrun; simp only [↓reduceIte, Option.some.injEq] at hrun; exact ⟨rfl, hrun⟩
    have hbg_out : BgWF sz out := hwf_out.2 ▸ bgCheckWF_sound hwf_out.1
    have hv1 := bgUpdRowV1_spec hcur hold hc_le hsh
    dsimp only at hv1
    have hout_lanes : ∀ k < sz, bgLaneRaw out k =
        bgLaneRaw v1 k + if f ≤ k ∧ k < e then c else 0 := by
      rw [← hwf_out.2]; dsimp [out0]
      by_cases hfe : f < e
      · rw [ite_eq_left hfe]
        have hro := bgLaneRaw_bgRangeOnes sz f e
        have hrc := bgLaneRaw_mul hro.1 fun k hk => by
          rw [hro.2 k hk]
          split
          · rw [Nat.one_mul]; exact Nat.lt_trans hc_lt94 (two_pow_lt_two_pow (by decide))
          · rw [Nat.zero_mul]; exact Nat.two_pow_pos _
        have hadd := bgLaneRaw_add hv1.1 hrc.1 fun k hk => by
          rw [hrc.2 k hk, hro.2 k hk]
          have h1 := hv1.2.1 k hk
          have h2 : (if f ≤ k ∧ k < e then 1 else 0) * c < 2 ^ 110 := by
            split
            · rw [Nat.one_mul]; exact Nat.lt_trans hc_lt94 (two_pow_lt_two_pow (by decide))
            · rw [Nat.zero_mul]; exact Nat.two_pow_pos _
          have h3 : 2 ^ 110 + 2 ^ 110 = 2 ^ 111 := by rw [show (111 : Nat) = 110 + 1 by rfl, Nat.pow_succ, Nat.mul_two]
          exact Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add h1 h2) (Nat.le_of_eq h3))
            (two_pow_lt_two_pow (by decide))
        intro k hk
        rw [hadd.2 k hk, hrc.2 k hk, hro.2 k hk]
        split <;> simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] <;> rfl
      · rw [ite_eq_right hfe]
        intro k _
        have hnot : ¬ (f ≤ k ∧ k < e) := by lia
        rw [ite_eq_right hnot, Nat.add_zero]
    refine ⟨hbg_out, ?_⟩
    apply List.ext_getElem (by rw [bgDecode_length, swUpdGapRow28_length, bgDecode_length])
    intro k hk1 hk2
    have hksz : k < sz := by rw [bgDecode_length] at hk1; exact hk1
    rw [bgDecode_getElem sz out k hksz, bgLane_eq_raw (hbg_out.2 k hksz), hout_lanes k hksz, hv1.2.2 k hksz]
    rw [swUpdGapRow28_getElem (by rw [bgDecode_length, bgDecode_length]) hsh k (by rw [bgDecode_length]; exact hksz)]
    have hcur_k : (bgDecode sz cur)[k]'(by rw [bgDecode_length]; exact hksz) = Int.ofNat (bgLaneRaw cur k) := by
      rw [bgDecode_getElem sz cur k hksz, bgLane_eq_raw (hcur.2 k hksz)]
    rw [hcur_k]
    by_cases hks : kStart ≤ k
    · simp only [hks, ↓reduceDIte, ↓reduceIte]
      have hold_k : (bgDecode sz old)[k - shift]'(by rw [bgDecode_length]; lia) = Int.ofNat (bgLaneRaw old (k - shift)) := by
        rw [bgDecode_getElem sz old (k - shift) (by lia), bgLane_eq_raw (hold.2 (k - shift) (by lia))]
      rw [hold_k]
      have hmul28 : mulHi28 (Int.ofNat c) (Int.ofNat (bgLaneRaw old (k - shift))) =
          Int.ofNat ((c * bgLaneRaw old (k - shift) + BG_SW28M1) / BG_SW28) := by
        unfold mulHi28
        have hsw : SW28 = Int.ofNat BG_SW28 := rfl
        have hmul_int : Int.ofNat c * Int.ofNat (bgLaneRaw old (k - shift)) = Int.ofNat (c * bgLaneRaw old (k - shift)) := rfl
        rw [hsw, hmul_int, ceilDiv_ofNat_eq _ BG_SW28 bg_sw28_pos, bg_sw28_sub_one]
      rw [hmul28]
      exact upd_lane_combine _ _ c f e k
    · simp only [hks, ↓reduceDIte, ↓reduceIte, Nat.add_zero]
      exact upd_lane_combine0 _ c f e k

/-- Checked Barrett-SWAR exact mirror of `divHi28 v survLo28` across all `sz` lanes. -/
def bgDivSurvChecked (x survLo28 sz om dm hm : Nat) : Option Nat :=
  if survLo28 < BG_MINSURV || BG_SW28 < survLo28 then none
  else
    let mSurv := BG_2K / survLo28 + 1
    let out := (((x * BG_SW28 + om * (survLo28 - 1)) * mSurv) >>> BG_K) &&& dm
    if bgCheckWF sz hm out then some out else none

theorem bgDivSurvChecked_eq {x survLo28 sz out : Nat} (hx : BgWF sz x)
    (hrun : bgDivSurvChecked x survLo28 sz
      (bgRepMask 1 sz) (bgRepMask BG_DMASK1 sz) (bgRepMask BG_HMASK1 sz) = some out) :
    BgWF sz out ∧
    bgDecode sz out = (bgDecode sz x).map (fun v => divHi28 v (Int.ofNat survLo28)) := by
  unfold bgDivSurvChecked at hrun
  by_cases hbad : (survLo28 < BG_MINSURV || BG_SW28 < survLo28) = true
  · simp [hbad] at hrun
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hrun
    have hs_ge : 2 ^ 90 ≤ survLo28 := by
      rw [← bg_minsurv_eq]; by_cases h1 : survLo28 < BG_MINSURV; simp [h1] at hbad; lia
    have hs_le : survLo28 ≤ BG_SW28 := by
      by_cases h1 : BG_SW28 < survLo28; simp [h1] at hbad; lia
    have hs_pos : 0 < survLo28 := Nat.lt_of_lt_of_le (Nat.two_pow_pos 90) hs_ge
    have hs_lt94 : survLo28 < 2 ^ 94 := Nat.lt_of_le_of_lt hs_le bg_sw28_lt_2_94
    let om := bgRepMask 1 sz
    let dm := bgRepMask BG_DMASK1 sz
    let hm := bgRepMask BG_HMASK1 sz
    let mSurv := BG_2K / survLo28 + 1
    let out0 := (((x * BG_SW28 + om * (survLo28 - 1)) * mSurv) >>> BG_K) &&& dm
    change (if bgCheckWF sz hm out0 = true then some out0 else none) = some out at hrun
    have hwf_out : bgCheckWF sz hm out0 = true ∧ out0 = out := by
      cases hck : bgCheckWF sz hm out0 with
      | false => rw [hck] at hrun; cases hrun
      | true => rw [hck] at hrun; simp only [↓reduceIte, Option.some.injEq] at hrun; exact ⟨rfl, hrun⟩
    have hbg_out : BgWF sz out := hwf_out.2 ▸ bgCheckWF_sound hwf_out.1
    have hmSurv_lt : mSurv < 2 ^ 215 := by
      have hdiv : BG_2K / survLo28 ≤ BG_2K / 2 ^ 90 := Nat.div_le_div_left hs_ge (Nat.two_pow_pos 90)
      have h2 : BG_2K / 2 ^ 90 = 2 ^ 214 := by rw [bg_2k_eq]; exact two_pow_div_two_pow (by decide)
      dsimp [mSurv]
      have h3 : 2 ^ 214 + 1 < 2 ^ 215 := by
        rw [show (215 : Nat) = 214 + 1 by rfl, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_lt_add_left (Nat.one_lt_two_pow (by decide)) _
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (h2 ▸ hdiv) 1) h3
    have hmul_bd : ∀ k < sz, bgLaneRaw x k * BG_SW28 < 2 ^ 202 := fun k hk => by
      have h2 : 2 ^ BG_LBITS * 2 ^ 94 = 2 ^ 202 := two_pow_mul_two_pow rfl
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' (hx.2 k hk) bg_sw28_lt_2_94) (Nat.le_of_eq h2)
    have hmul := bgLaneRaw_mul hx.1 fun k hk =>
      Nat.lt_trans (hmul_bd k hk) (two_pow_lt_two_pow (by decide))
    have h1_lt : (1 : Nat) < 2 ^ BG_W := Nat.one_lt_two_pow (by decide)
    have hom_lt : om < 2 ^ (BG_W * sz) := by
      dsimp [om]; rw [bgRepMask_eq_bgPackSum]; exact bgPackSum_lt _ sz (fun _ _ => h1_lt)
    have hs1 := bgLaneRaw_mul hom_lt fun k hk => by
      dsimp [om]; rw [bgLaneRaw_bgRepMask h1_lt sz k]; simp only [hk, ↓reduceIte, Nat.one_mul]
      exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hs_lt94) (two_pow_lt_two_pow (by decide))
    have hy_bd : ∀ k < sz, bgLaneRaw (x * BG_SW28) k + bgLaneRaw (om * (survLo28 - 1)) k < 2 ^ 203 := fun k hk => by
      rw [hmul.2 k hk, hs1.2 k hk]; dsimp [om]
      rw [bgLaneRaw_bgRepMask h1_lt sz k]; simp only [hk, ↓reduceIte, Nat.one_mul]
      have h2 : survLo28 - 1 < 2 ^ 202 := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hs_lt94) (two_pow_lt_two_pow (by decide))
      have h3 : 2 ^ 202 + 2 ^ 202 = 2 ^ 203 := by rw [show (203 : Nat) = 202 + 1 by rfl, Nat.pow_succ, Nat.mul_two]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add (hmul_bd k hk) h2) (Nat.le_of_eq h3)
    have hy := bgLaneRaw_add hmul.1 hs1.1 fun k hk =>
      Nat.lt_trans (hy_bd k hk) (two_pow_lt_two_pow (by decide))
    have hzm := bgLaneRaw_mul hy.1 fun k hk => by
      have h1 : bgLaneRaw (x * BG_SW28 + om * (survLo28 - 1)) k < 2 ^ 203 := by rw [hy.2 k hk]; exact hy_bd k hk
      exact Nat.lt_trans (Nat.mul_lt_mul'' h1 hmSurv_lt)
        (two_pow_mul_lt_two_pow (by decide : 203 + 215 < BG_W))
    have hq_ex : ∀ k < sz, bgLaneRaw ((x * BG_SW28 + om * (survLo28 - 1)) * mSurv) k >>> BG_K =
        (bgLaneRaw x k * BG_SW28 + (survLo28 - 1)) / survLo28 := fun k hk => by
      rw [hzm.2 k hk, hy.2 k hk, hmul.2 k hk, hs1.2 k hk]
      dsimp [om]; rw [bgLaneRaw_bgRepMask h1_lt sz k]; simp only [hk, ↓reduceIte, Nat.one_mul]
      have hbd : (bgLaneRaw x k * BG_SW28 + (survLo28 - 1)) * survLo28 < BG_2K := by
        have h1 := hy_bd k hk; rw [hmul.2 k hk, hs1.2 k hk] at h1
        dsimp [om] at h1; rw [bgLaneRaw_bgRepMask h1_lt sz k] at h1; simp only [hk, ↓reduceIte, Nat.one_mul] at h1
        rw [bg_2k_eq]
        exact Nat.lt_trans (Nat.mul_lt_mul'' h1 hs_lt94)
          (two_pow_mul_lt_two_pow (by decide : 203 + 94 < BG_K))
      exact barrett_exact hs_pos hbd
    have hq_lt : ∀ k < sz, bgLaneRaw ((x * BG_SW28 + om * (survLo28 - 1)) * mSurv) k >>> BG_K < 2 ^ BG_DBITS := fun k hk => by
      rw [hq_ex k hk]
      have hsw_le16 : BG_SW28 ≤ 16 * survLo28 := by
        have h1 : 16 * 2 ^ 90 = 2 ^ 94 := by rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_add]
        exact Nat.le_trans (Nat.le_of_lt bg_sw28_lt_2_94) (h1 ▸ Nat.mul_le_mul_left 16 hs_ge)
      have h1 : bgLaneRaw x k * BG_SW28 ≤ (2 ^ BG_LBITS - 1) * (16 * survLo28) :=
        Nat.mul_le_mul (Nat.le_sub_one_of_lt (hx.2 k hk)) hsw_le16
      have h2 : (2 ^ BG_LBITS - 1) * (16 * survLo28) + survLo28 ≤ 2 ^ BG_DBITS * survLo28 := by
        have hmul16 : (2 ^ BG_LBITS - 1) * 16 + 1 ≤ 2 ^ BG_DBITS := by
          have ha : 2 ^ BG_LBITS * 16 = 2 ^ BG_DBITS :=
            two_pow_mul_two_pow (a := BG_LBITS) (b := 4) (c := BG_DBITS) rfl
          rw [Nat.sub_mul, Nat.one_mul, ha]
          have h16 : 16 ≤ 2 ^ BG_DBITS := by rw [show (16 : Nat) = 2 ^ 4 by rfl]; exact two_pow_le_two_pow (by decide)
          lia
        have h3 : (2 ^ BG_LBITS - 1) * (16 * survLo28) + survLo28 = ((2 ^ BG_LBITS - 1) * 16 + 1) * survLo28 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        rw [h3]; exact Nat.mul_le_mul_right survLo28 hmul16
      have hlt : bgLaneRaw x k * BG_SW28 + (survLo28 - 1) < 2 ^ BG_DBITS * survLo28 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.sub_lt hs_pos (by decide)) _)
          (Nat.le_trans (Nat.add_le_add_right h1 survLo28) h2)
      exact nat_div_lt_of_lt_mul_right ( hlt)
    have hdiv := bgLaneRaw_divShiftGen (mBits := BG_DBITS) bg_k_add_d_le_w hq_lt
    refine ⟨hbg_out, ?_⟩
    apply List.ext_getElem (by rw [bgDecode_length, List.length_map, bgDecode_length])
    intro k hk1 hk2
    have hksz : k < sz := by rw [bgDecode_length] at hk1; exact hk1
    rw [bgDecode_getElem sz out k hksz, List.getElem_map, bgDecode_getElem sz x k hksz]
    rw [bgLane_eq_raw (hbg_out.2 k hksz), bgLane_eq_raw (hx.2 k hksz), ← hwf_out.2]
    have h1 := hdiv.2 k hksz; change bgLaneRaw out0 k = _ at h1
    rw [h1, hq_ex k hksz]
    unfold divHi28
    have hsw : SW28 = Int.ofNat BG_SW28 := rfl
    have hmul_int : Int.ofNat (bgLaneRaw x k) * Int.ofNat BG_SW28 = Int.ofNat (bgLaneRaw x k * BG_SW28) := rfl
    rw [hsw, hmul_int, ceilDiv_ofNat_eq _ survLo28 hs_pos]

/-! ## 4. Composable Slice, Single-Bin, and Diagonal-Collecting Trajectory Loops -/

structure BgMasks where
  sz  : Nat
  om  : Nat
  swm : Nat
  lm  : Nat
  dm  : Nat
  hm  : Nat
  fm  : Nat

def mkBgMasks (cap : Nat) : BgMasks :=
  let sz := cap + 1
  { sz := sz
    om := bgRepMask 1 sz
    swm := bgRepMask BG_SW28M1 sz
    lm := bgRepMask BG_LMASK1 sz
    dm := bgRepMask BG_DMASK1 sz
    hm := bgRepMask BG_HMASK1 sz
    fm := (1 <<< (BG_W * sz)) - 1 }

def bgAddBinSliceChecked (m : BgMasks) (st0 st1 cost : Nat) :
    Nat → List Int → Nat → Nat → Option (Nat × Nat)
  | _, [], c0, c1 => some (c0, c1)
  | r, coeffHi :: rest, c0, c1 =>
    if coeffHi == 0 then
      bgAddBinSliceChecked m st0 st1 cost (r + 1) rest c0 c1
    else if bleInt coeffHi 0 then none
    else
      let cN := coeffHi.toNat
      let shift := r * cost
      let k0 := swMinCap 0 r cost
      let k1 := swMinCap 1 r cost
      let addEnd := min m.sz ((r + 2) * cost + 1)
      let old0 := if r % 2 == 1 then st1 else st0
      let old1 := if r % 2 == 1 then st0 else st1
      let f0 := if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost) else m.sz
      let e0 := if r % 2 == 1 then addEnd else 0
      let f1 := if r % 2 == 0 then swMinCap 1 (r - 1) cost else m.sz
      let e1 := if r % 2 == 0 then addEnd else 0
      match bgUpdRowChecked cN k0 shift f0 e0 m.sz m.om m.swm m.lm m.hm m.fm c0 old0 with
      | none => none
      | some n0 =>
        match bgUpdRowChecked cN k1 shift f1 e1 m.sz m.om m.swm m.lm m.hm m.fm c1 old1 with
        | none => none
        | some n1 => bgAddBinSliceChecked m st0 st1 cost (r + 1) rest n0 n1

theorem bgAddBinSliceChecked_append (m : BgMasks) (st0 st1 cost : Nat) :
    ∀ (l₁ l₂ : List Int) (r c0 c1 m0 m1 f0 f1 : Nat),
      bgAddBinSliceChecked m st0 st1 cost r l₁ c0 c1 = some (m0, m1) →
      bgAddBinSliceChecked m st0 st1 cost (r + l₁.length) l₂ m0 m1 = some (f0, f1) →
      bgAddBinSliceChecked m st0 st1 cost r (l₁ ++ l₂) c0 c1 = some (f0, f1) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ r c0 c1 m0 m1 f0 f1 h1 h2
    simp only [bgAddBinSliceChecked, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa [List.nil_append, List.length_nil, Nat.add_zero] using h2
  | cons coeffHi rest ih =>
    intro l₂ r c0 c1 m0 m1 f0 f1 h1 h2
    simp only [List.cons_append, List.length_cons] at h2 ⊢
    have hr : r + (rest.length + 1) = (r + 1) + rest.length := by lia
    rw [hr] at h2
    unfold bgAddBinSliceChecked at h1 ⊢
    by_cases h0 : (coeffHi == 0) = true
    · simp only [h0, ↓reduceIte] at h1 ⊢
      exact ih l₂ (r + 1) c0 c1 m0 m1 f0 f1 h1 h2
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hle : bleInt coeffHi 0 = true
      · simp [hle] at h1
      · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        cases hu0 : bgUpdRowChecked coeffHi.toNat (swMinCap 0 r cost) (r * cost)
            (if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost) else m.sz)
            (if r % 2 == 1 then min m.sz ((r + 2) * cost + 1) else 0)
            m.sz m.om m.swm m.lm m.hm m.fm c0 (if r % 2 == 1 then st1 else st0) with
        | none => rw [hu0] at h1; cases h1
        | some n0 =>
          rw [hu0] at h1; dsimp only at h1 ⊢
          cases hu1 : bgUpdRowChecked coeffHi.toNat (swMinCap 1 r cost) (r * cost)
              (if r % 2 == 0 then swMinCap 1 (r - 1) cost else m.sz)
              (if r % 2 == 0 then min m.sz ((r + 2) * cost + 1) else 0)
              m.sz m.om m.swm m.lm m.hm m.fm c1 (if r % 2 == 1 then st0 else st1) with
          | none => rw [hu1] at h1; cases h1
          | some n1 =>
            rw [hu1] at h1; dsimp only at h1 ⊢
            exact ih l₂ (r + 1) n0 n1 m0 m1 f0 f1 h1 h2

private def gapFoldStep (st0L st1L : List Int) (size cost : Nat)
    (acc : (List Int × List Int) × Nat) (coeffHi : Int) : (List Int × List Int) × Nat :=
  let c0 := acc.1.1
  let c1 := acc.1.2
  let r := acc.2
  if coeffHi == 0 then ((c0, c1), r + 1)
  else
    let shift := r * cost
    let k0 := swMinCap 0 r cost
    let k1 := swMinCap 1 r cost
    let addEnd := min size ((r + 2) * cost + 1)
    let old0 := if r % 2 == 1 then st1L else st0L
    let old1 := if r % 2 == 1 then st0L else st1L
    let f0 := if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost) else size
    let e0 := if r % 2 == 1 then addEnd else 0
    let f1 := if r % 2 == 0 then swMinCap 1 (r - 1) cost else size
    let e1 := if r % 2 == 0 then addEnd else 0
    ((swUpdGapRow28 coeffHi k0 shift f0 e0 c0 old0,
      swUpdGapRow28 coeffHi k1 shift f1 e1 c1 old1), r + 1)

theorem bgAddBinSliceChecked_eq {cap st0 st1 cost : Nat} {m : BgMasks} (hm : m = mkBgMasks cap)
    (hst0 : BgWF (cap + 1) st0) (hst1 : BgWF (cap + 1) st1) :
    ∀ (cs : List Int) (r c0 c1 o0 o1 : Nat),
      BgWF (cap + 1) c0 → BgWF (cap + 1) c1 →
      bgAddBinSliceChecked m st0 st1 cost r cs c0 c1 = some (o0, o1) →
      BgWF (cap + 1) o0 ∧ BgWF (cap + 1) o1 ∧
      (bgDecode (cap + 1) o0, bgDecode (cap + 1) o1) =
        (cs.foldl (gapFoldStep (bgDecode (cap + 1) st0) (bgDecode (cap + 1) st1) (cap + 1) cost)
          ((bgDecode (cap + 1) c0, bgDecode (cap + 1) c1), r)).1 := by
  intro cs
  induction cs with
  | nil =>
    intro r c0 c1 o0 o1 hc0 hc1 hrun
    simp only [bgAddBinSliceChecked, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨hc0, hc1, rfl⟩
  | cons coeffHi rest ih =>
    intro r c0 c1 o0 o1 hc0 hc1 hrun
    unfold bgAddBinSliceChecked at hrun
    simp only [List.foldl_cons]
    by_cases h0 : (coeffHi == 0) = true
    · simp only [h0, ↓reduceIte] at hrun
      have hstep : gapFoldStep (bgDecode (cap + 1) st0) (bgDecode (cap + 1) st1) (cap + 1) cost
          ((bgDecode (cap + 1) c0, bgDecode (cap + 1) c1), r) coeffHi =
          ((bgDecode (cap + 1) c0, bgDecode (cap + 1) c1), r + 1) := by
        unfold gapFoldStep; simp only [h0, ↓reduceIte]
      rw [hstep]
      exact ih (r + 1) c0 c1 o0 o1 hc0 hc1 hrun
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hle : bleInt coeffHi 0 = true
      · simp [hle] at hrun
      · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hrun
        have hpos : Int.ofNat coeffHi.toNat = coeffHi := by
          cases coeffHi with
          | ofNat n => rfl
          | negSucc n => simp [bleInt] at hle
        cases hu0 : bgUpdRowChecked coeffHi.toNat (swMinCap 0 r cost) (r * cost)
            (if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost) else m.sz)
            (if r % 2 == 1 then min m.sz ((r + 2) * cost + 1) else 0)
            m.sz m.om m.swm m.lm m.hm m.fm c0 (if r % 2 == 1 then st1 else st0) with
        | none => rw [hu0] at hrun; cases hrun
        | some n0 =>
          rw [hu0] at hrun
          cases hu1 : bgUpdRowChecked coeffHi.toNat (swMinCap 1 r cost) (r * cost)
              (if r % 2 == 0 then swMinCap 1 (r - 1) cost else m.sz)
              (if r % 2 == 0 then min m.sz ((r + 2) * cost + 1) else 0)
              m.sz m.om m.swm m.lm m.hm m.fm c1 (if r % 2 == 1 then st0 else st1) with
          | none => rw [hu1] at hrun; cases hrun
          | some n1 =>
            rw [hu1] at hrun
            have hsz : m.sz = cap + 1 := by rw [hm]; rfl
            have hom : m.om = bgRepMask 1 (cap + 1) := by rw [hm]; rfl
            have hswm : m.swm = bgRepMask BG_SW28M1 (cap + 1) := by rw [hm]; rfl
            have hlm : m.lm = bgRepMask BG_LMASK1 (cap + 1) := by rw [hm]; rfl
            have hhm : m.hm = bgRepMask BG_HMASK1 (cap + 1) := by rw [hm]; rfl
            have hfm : m.fm = (1 <<< (BG_W * (cap + 1))) - 1 := by rw [hm]; rfl
            rw [hsz, hom, hswm, hlm, hhm, hfm] at hu0 hu1
            have hold0_wf : BgWF (cap + 1) (if r % 2 == 1 then st1 else st0) := by split <;> assumption
            have hold1_wf : BgWF (cap + 1) (if r % 2 == 1 then st0 else st1) := by split <;> assumption
            have he0 := bgUpdRowChecked_eq hc0 hold0_wf hu0
            have he1 := bgUpdRowChecked_eq hc1 hold1_wf hu1
            have hrec := ih (r + 1) n0 n1 o0 o1 he0.1 he1.1 hrun
            have hstep : gapFoldStep (bgDecode (cap + 1) st0) (bgDecode (cap + 1) st1) (cap + 1) cost
                ((bgDecode (cap + 1) c0, bgDecode (cap + 1) c1), r) coeffHi =
                ((bgDecode (cap + 1) n0, bgDecode (cap + 1) n1), r + 1) := by
              unfold gapFoldStep; simp only [h0, Bool.false_eq_true, ↓reduceIte]
              rw [he0.2, he1.2, hpos]
              have hd0 : bgDecode (cap + 1) (if r % 2 == 1 then st1 else st0) =
                  if r % 2 == 1 then bgDecode (cap + 1) st1 else bgDecode (cap + 1) st0 := by split <;> rfl
              have hd1 : bgDecode (cap + 1) (if r % 2 == 1 then st0 else st1) =
                  if r % 2 == 1 then bgDecode (cap + 1) st0 else bgDecode (cap + 1) st1 := by split <;> rfl
              rw [hd0, hd1]
            rw [hstep]
            exact hrec

def bgAddBinChecked (m : BgMasks) (st0 st1 cost : Nat) (coeffs : List Int) (survLo28 : Int) :
    Option (Nat × Nat) :=
  if cost == 0 || m.sz == 0 || bleInt survLo28 0 then some (st0, st1)
  else
    match bgAddBinSliceChecked m st0 st1 cost 1 coeffs st0 st1 with
    | none => none
    | some (r0, r1) =>
      let sN := survLo28.toNat
      match bgDivSurvChecked r0 sN m.sz m.om m.dm m.hm with
      | none => none
      | some o0 =>
        match bgDivSurvChecked r1 sN m.sz m.om m.dm m.hm with
        | none => none
        | some o1 => some (o0, o1)

private theorem gapFold_eq_swAddGapBin28_fold (st0L st1L : List Int) (size cost : Nat) :
    ∀ (cs : List Int) (acc : (List Int × List Int) × Nat),
      cs.foldl (gapFoldStep st0L st1L size cost) acc =
      cs.foldl (fun ((c0, c1), r) coeffHi =>
        if coeffHi == 0 then ((c0, c1), r + 1)
        else
          let shift := r * cost
          let k0 := swMinCap 0 r cost
          let k1 := swMinCap 1 r cost
          let addEnd := min size ((r + 2) * cost + 1)
          let old0 := if r % 2 == 1 then st1L else st0L
          let old1 := if r % 2 == 1 then st0L else st1L
          let (f0, e0) :=
            if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) cost, addEnd)
            else (size, 0)
          let (f1, e1) :=
            if r % 2 == 0 then (swMinCap 1 (r - 1) cost, addEnd)
            else (size, 0)
          let n0 := swUpdGapRow28 coeffHi k0 shift f0 e0 c0 old0
          let n1 := swUpdGapRow28 coeffHi k1 shift f1 e1 c1 old1
          ((n0, n1), r + 1)) acc := by
  intro cs
  induction cs with
  | nil => intro acc; rfl
  | cons coeffHi rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have h1 : gapFoldStep st0L st1L size cost acc coeffHi =
        (if coeffHi == 0 then ((acc.1.1, acc.1.2), acc.2 + 1)
        else
          let shift := acc.2 * cost
          let k0 := swMinCap 0 acc.2 cost
          let k1 := swMinCap 1 acc.2 cost
          let addEnd := min size ((acc.2 + 2) * cost + 1)
          let old0 := if acc.2 % 2 == 1 then st1L else st0L
          let old1 := if acc.2 % 2 == 1 then st0L else st1L
          let (f0, e0) :=
            if acc.2 % 2 == 1 then (if acc.2 == 1 then 0 else swMinCap 0 (acc.2 - 1) cost, addEnd)
            else (size, 0)
          let (f1, e1) :=
            if acc.2 % 2 == 0 then (swMinCap 1 (acc.2 - 1) cost, addEnd)
            else (size, 0)
          let n0 := swUpdGapRow28 coeffHi k0 shift f0 e0 acc.1.1 old0
          let n1 := swUpdGapRow28 coeffHi k1 shift f1 e1 acc.1.2 old1
          ((n0, n1), acc.2 + 1)) := by
      unfold gapFoldStep
      by_cases h0 : (coeffHi == 0) = true
      · simp only [h0, ↓reduceIte]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        by_cases hp1 : (acc.2 % 2 == 1) = true <;> by_cases hp0 : (acc.2 % 2 == 0) = true <;>
          simp only [hp1, hp0, Bool.false_eq_true, ↓reduceIte]
    rw [h1]; exact ih _

theorem bgAddBinChecked_eq {cap st0 st1 cost : Nat} {coeffs : List Int} {survLo28 : Int}
    {o0 o1 : Nat} (hst0 : BgWF (cap + 1) st0) (hst1 : BgWF (cap + 1) st1)
    (hrun : bgAddBinChecked (mkBgMasks cap) st0 st1 cost coeffs survLo28 = some (o0, o1)) :
    BgWF (cap + 1) o0 ∧ BgWF (cap + 1) o1 ∧
    (bgDecode (cap + 1) o0, bgDecode (cap + 1) o1) =
      swAddGapBin28 (bgDecode (cap + 1) st0) (bgDecode (cap + 1) st1) cost coeffs survLo28 := by
  unfold bgAddBinChecked at hrun
  unfold swAddGapBin28
  dsimp only
  have hsz : (bgDecode (cap + 1) st0).length = cap + 1 := bgDecode_length _ _
  have hm_sz : (mkBgMasks cap).sz = cap + 1 := rfl
  rw [hm_sz] at hrun
  rw [hsz]
  by_cases hskip : (cost == 0 || cap + 1 == 0 || bleInt survLo28 0) = true
  · simp only [hskip, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun ⊢
    rcases hrun with ⟨rfl, rfl⟩; exact ⟨hst0, hst1, rfl, rfl⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    have hs_pos : Int.ofNat survLo28.toNat = survLo28 := by
      cases survLo28 with
      | ofNat n => rfl
      | negSucc n => simp [bleInt] at hskip
    cases hsl : bgAddBinSliceChecked (mkBgMasks cap) st0 st1 cost 1 coeffs st0 st1 with
    | none => rw [hsl] at hrun; cases hrun
    | some p =>
      rcases p with ⟨r0, r1⟩
      rw [hsl] at hrun; dsimp only at hrun
      have hsl_eq := bgAddBinSliceChecked_eq rfl hst0 hst1 coeffs 1 st0 st1 r0 r1 hst0 hst1 hsl
      cases hd0 : bgDivSurvChecked r0 survLo28.toNat (cap + 1) (mkBgMasks cap).om
          (mkBgMasks cap).dm (mkBgMasks cap).hm with
      | none => rw [hd0] at hrun; cases hrun
      | some q0 =>
        rw [hd0] at hrun; dsimp only at hrun
        cases hd1 : bgDivSurvChecked r1 survLo28.toNat (cap + 1) (mkBgMasks cap).om
            (mkBgMasks cap).dm (mkBgMasks cap).hm with
        | none => rw [hd1] at hrun; cases hrun
        | some q1 =>
          rw [hd1] at hrun; simp only [Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, rfl⟩
          have he0 := bgDivSurvChecked_eq hsl_eq.1 hd0
          have he1 := bgDivSurvChecked_eq hsl_eq.2.1 hd1
          refine ⟨he0.1, he1.1, ?_⟩
          rw [he0.2, he1.2, hs_pos]
          have hpair := hsl_eq.2.2
          rw [gapFold_eq_swAddGapBin28_fold, Prod.mk.injEq] at hpair
          rw [hpair.1, hpair.2]

/-- List-based mirror of `convolveElem28` (the upstream `Array` version is slow in the kernel). -/
def bgConvSumLoop (sL rL : List Int) (hi r : Nat) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | f + 1, k, acc =>
    if hi < k then acc
    else bgConvSumLoop sL rL hi r f (k + 1) (acc + mulHi28 (sL.getD k 0) (rL.getD (r - k) 0))

def bgConvolveElem28 (smallTail restTail : List Int) (rMax : Nat) : List Int :=
  if rMax == 0 then []
  else if smallTail.isEmpty then restTail.take rMax
  else if restTail.isEmpty then smallTail.take rMax
  else
    let maxR := min rMax (smallTail.length + restTail.length)
    (List.range maxR).map fun idx =>
      let r := idx + 1
      let lo := if r ≤ restTail.length then 0 else r - restTail.length
      let hi := min r smallTail.length
      bgConvSumLoop (SW28 :: smallTail) (SW28 :: restTail) hi r (hi + 1 - lo) lo 0

private theorem toArray_getD_eq (l : List Int) (k : Nat) : l.toArray.getD k 0 = l.getD k 0 := by
  unfold Array.getD
  split
  · rename_i h
    simp only [List.size_toArray] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · rename_i h
    simp only [List.size_toArray, Nat.not_lt] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private theorem bgConvSumLoop_eq (sL rL : List Int) (hi r : Nat) :
    ∀ f k acc, bgConvSumLoop sL rL hi r f k acc =
      convolveElem28.sumLoop sL.toArray rL.toArray r hi f k acc
  | 0, k, acc => by simp [bgConvSumLoop, convolveElem28.sumLoop]
  | f + 1, k, acc => by
    simp only [bgConvSumLoop, convolveElem28.sumLoop, toArray_getD_eq]
    split
    · rfl
    · exact bgConvSumLoop_eq sL rL hi r f (k + 1) _

theorem bgConvolveElem28_eq (smallTail restTail : List Int) (rMax : Nat) :
    bgConvolveElem28 smallTail restTail rMax = convolveElem28 smallTail restTail rMax := by
  unfold bgConvolveElem28 convolveElem28
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp only
        congr 1
        funext idx
        exact bgConvSumLoop_eq _ _ _ _ _ _ _

/-- Exact single-bin step with checked Barrett-SWAR `exactElemTail28` + `bgAddBinChecked`. -/
def bgGapBinStep (binOf : Nat → SwBin18) (cap : Nat) (m : BgMasks) (j st0 st1 : Nat) :
    Option (Nat × Nat) :=
  let b := binOf j
  let rMax := cap / j
  if rMax == 0 || (b.small.isEmpty && bleInt b.restMassHi28 0) then some (st0, st1)
  else
    match bgExactElemTail28Checked b.small rMax with
    | none => none
    | some sTail =>
      let rTail := swBinElemCoeffs28 b.restMassHi28 rMax
      let coeffs := bgConvolveElem28 sTail rTail rMax
      bgAddBinChecked m st0 st1 j coeffs b.survLo28

theorem bgGapBinStep_eq {binOf : Nat → SwBin18} {cap j st0 st1 o0 o1 : Nat}
    (h0 : BgWF (cap + 1) st0) (h1 : BgWF (cap + 1) st1)
    (hrun : bgGapBinStep binOf cap (mkBgMasks cap) j st0 st1 = some (o0, o1)) :
    BgWF (cap + 1) o0 ∧ BgWF (cap + 1) o1 ∧
    (bgDecode (cap + 1) o0, bgDecode (cap + 1) o1) =
      runSwGapDp28.loop binOf cap 1 j (bgDecode (cap + 1) st0) (bgDecode (cap + 1) st1) := by
  unfold bgGapBinStep at hrun
  simp only [runSwGapDp28.loop]
  by_cases hskip : (cap / j == 0 || ((binOf j).small.isEmpty && bleInt (binOf j).restMassHi28 0)) = true
  · simp only [hskip, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun ⊢
    rcases hrun with ⟨rfl, rfl⟩; exact ⟨h0, h1, rfl, rfl⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
    cases hs : bgExactElemTail28Checked (binOf j).small (cap / j) with
    | none => rw [hs] at hrun; cases hrun
    | some sTail =>
      rw [hs] at hrun; dsimp only at hrun
      have hs_eq := bgExactElemTail28Checked_eq hs
      rw [hs_eq, bgConvolveElem28_eq] at hrun
      exact bgAddBinChecked_eq h0 h1 hrun

theorem bgGapBinStep_of_slice {binOf : Nat → SwBin18} {cap j st0 st1 r0 r1 o0 o1 : Nat}
    {sTail : List Int}
    (hskip : (cap / j == 0 || ((binOf j).small.isEmpty && bleInt (binOf j).restMassHi28 0)) = false)
    (hs : bgExactElemTail28Checked (binOf j).small (cap / j) = some sTail)
    (hbin : (j == 0 || cap + 1 == 0 || bleInt (binOf j).survLo28 0) = false)
    (hsl : bgAddBinSliceChecked (mkBgMasks cap) st0 st1 j 1
      (bgConvolveElem28 sTail (swBinElemCoeffs28 (binOf j).restMassHi28 (cap / j)) (cap / j)) st0 st1 = some (r0, r1))
    (hd0 : bgDivSurvChecked r0 (binOf j).survLo28.toNat (cap + 1) (mkBgMasks cap).om (mkBgMasks cap).dm (mkBgMasks cap).hm = some o0)
    (hd1 : bgDivSurvChecked r1 (binOf j).survLo28.toNat (cap + 1) (mkBgMasks cap).om (mkBgMasks cap).dm (mkBgMasks cap).hm = some o1) :
    bgGapBinStep binOf cap (mkBgMasks cap) j st0 st1 = some (o0, o1) := by
  unfold bgGapBinStep
  simp only [hskip, Bool.false_eq_true, ↓reduceIte, hs]
  unfold bgAddBinChecked
  have hmsz : (mkBgMasks cap).sz = cap + 1 := rfl
  simp only [hmsz, hbin, Bool.false_eq_true, ↓reduceIte, hsl, hd0, hd1]

/-- Runs `f` bins starting at `j`, collecting the diagonal triples `(st0[3*j+1], st0[3*j+2], st0[3*j+3])`. -/
def bgGapDiagLoop (binOf : Nat → SwBin18) (cap : Nat) (m : BgMasks) :
    Nat → Nat → Nat → Nat → List Int → Option ((Nat × Nat) × List Int)
  | 0, _, st0, st1, acc => some ((st0, st1), acc.reverse)
  | f + 1, j, st0, st1, acc =>
    match bgGapBinStep binOf cap m j st0 st1 with
    | none => none
    | some (n0, n1) =>
      let v1 := Int.ofNat (bgLane n0 (3 * j + 1))
      let v2 := Int.ofNat (bgLane n0 (3 * j + 2))
      let v3 := Int.ofNat (bgLane n0 (3 * j + 3))
      bgGapDiagLoop binOf cap m f (j + 1) n0 n1 (v3 :: v2 :: v1 :: acc)

private theorem bgGapDiagLoop_acc (binOf : Nat → SwBin18) (cap : Nat) (m : BgMasks) :
    ∀ (f j st0 st1 : Nat) (acc : List Int),
      bgGapDiagLoop binOf cap m f j st0 st1 acc =
        (bgGapDiagLoop binOf cap m f j st0 st1 []).map fun p => (p.1, acc.reverse ++ p.2)
  | 0, _, st0, st1, acc => by simp [bgGapDiagLoop]
  | f + 1, j, st0, st1, acc => by
    unfold bgGapDiagLoop
    cases hs : bgGapBinStep binOf cap m j st0 st1 with
    | none => rfl
    | some p =>
      rcases p with ⟨n0, n1⟩
      dsimp only
      rw [bgGapDiagLoop_acc binOf cap m f (j + 1) n0 n1,
          bgGapDiagLoop_acc binOf cap m f (j + 1) n0 n1 [_, _, _]]
      cases bgGapDiagLoop binOf cap m f (j + 1) n0 n1 [] with
      | none => rfl
      | some r => simp [List.reverse_cons, List.append_assoc]

theorem bgGapDiagLoop_add (binOf : Nat → SwBin18) (cap : Nat) (m : BgMasks) :
    ∀ (a b j st0 st1 m0 m1 f0 f1 : Nat) (d1 d2 : List Int),
      bgGapDiagLoop binOf cap m a j st0 st1 [] = some ((m0, m1), d1) →
      bgGapDiagLoop binOf cap m b (j + a) m0 m1 [] = some ((f0, f1), d2) →
      bgGapDiagLoop binOf cap m (a + b) j st0 st1 [] = some ((f0, f1), d1 ++ d2)
  | 0, b, j, st0, st1, m0, m1, f0, f1, d1, d2, h1, h2 => by
    simp only [bgGapDiagLoop, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
    simpa [Nat.zero_add, Nat.add_zero] using h2
  | a + 1, b, j, st0, st1, m0, m1, f0, f1, d1, d2, h1, h2 => by
    rw [Nat.succ_add]
    unfold bgGapDiagLoop at h1 ⊢
    cases hs : bgGapBinStep binOf cap m j st0 st1 with
    | none => rw [hs] at h1; cases h1
    | some p =>
      rcases p with ⟨n0, n1⟩
      rw [hs] at h1; dsimp only at h1 ⊢
      rw [bgGapDiagLoop_acc] at h1 ⊢
      cases hmid : bgGapDiagLoop binOf cap m a (j + 1) n0 n1 [] with
      | none => rw [hmid] at h1; cases h1
      | some r =>
        rcases r with ⟨⟨r0, r1⟩, d1'⟩
        rw [hmid] at h1
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
        have hja : j + 1 + a = j + (a + 1) := by lia
        rw [← hja] at h2
        have hrec := bgGapDiagLoop_add binOf cap m a b (j + 1) n0 n1 r0 r1 f0 f1 d1' d2 hmid h2
        rw [hrec]
        simp

theorem bgGapDiagLoop_one {binOf : Nat → SwBin18} {cap j st0 st1 n0 n1 : Nat} {m : BgMasks}
    (hs : bgGapBinStep binOf cap m j st0 st1 = some (n0, n1)) :
    bgGapDiagLoop binOf cap m 1 j st0 st1 [] =
      some ((n0, n1),
        [Int.ofNat (bgLane n0 (3 * j + 1)),
         Int.ofNat (bgLane n0 (3 * j + 2)),
         Int.ofNat (bgLane n0 (3 * j + 3))]) := by
  simp [bgGapDiagLoop, hs]

private theorem list_getElem?_cons3 (a b c : Int) (l : List Int) (k : Nat) :
    (a :: b :: c :: l)[3 + k]? = l[k]? := by
  rw [Nat.add_comm 3 k]; rfl

private theorem list_getElem?_cons4 (a b c d : Int) (l : List Int) (k : Nat) :
    (a :: b :: c :: d :: l)[4 + k]? = l[k]? := by
  rw [Nat.add_comm 4 k]; rfl

theorem bgGapDiagLoop_sound (binOf : Nat → SwBin18) (cap : Nat) :
    ∀ (f j st0 st1 f0 f1 : Nat) (diag : List Int),
      1 ≤ j → BgWF (cap + 1) st0 → BgWF (cap + 1) st1 →
      bgGapDiagLoop binOf cap (mkBgMasks cap) f j st0 st1 [] = some ((f0, f1), diag) →
      diag.length = 3 * f ∧
      BgWF (cap + 1) f0 ∧ BgWF (cap + 1) f1 ∧
      (bgDecode (cap + 1) f0, bgDecode (cap + 1) f1) =
        runSwGapDp28.loop binOf cap f j (bgDecode (cap + 1) st0) (bgDecode (cap + 1) st1) ∧
      ∀ (t : Nat), t < f → ∀ (rem : Nat), rem < 3 → 3 * (j + t) + rem + 1 ≤ cap →
        (runSwGapDp28.loop binOf cap (t + 1) j (bgDecode (cap + 1) st0) (bgDecode (cap + 1) st1)).1[3 * (j + t) + rem + 1]? =
          diag[3 * t + rem]? := by
  intro f
  induction f with
  | zero =>
    intro j st0 st1 f0 f1 diag _ h0 h1 hrun
    simp only [bgGapDiagLoop, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, h0, h1, rfl, fun t ht => by cases ht⟩
  | succ f ih =>
    intro j st0 st1 f0 f1 diag hj1 h0 h1 hrun
    unfold bgGapDiagLoop at hrun
    cases hs : bgGapBinStep binOf cap (mkBgMasks cap) j st0 st1 with
    | none => rw [hs] at hrun; cases hrun
    | some p =>
      rcases p with ⟨n0, n1⟩
      rw [hs] at hrun; dsimp only at hrun
      have hst := bgGapBinStep_eq h0 h1 hs
      rw [bgGapDiagLoop_acc] at hrun
      cases htail : bgGapDiagLoop binOf cap (mkBgMasks cap) f (j + 1) n0 n1 [] with
      | none => rw [htail] at hrun; cases hrun
      | some r =>
        rcases r with ⟨⟨r0, r1⟩, diag'⟩
        rw [htail] at hrun
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨⟨rfl, rfl⟩, rfl⟩
        have hrec := ih (j + 1) n0 n1 r0 r1 diag' (by lia) hst.1 hst.2.1 htail
        refine ⟨by simp [hrec.1]; lia, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
        · have hadd := runSwGapDp28_loop_add binOf cap 1 f j (bgDecode (cap + 1) st0) (bgDecode (cap + 1) st1)
          rw [Nat.add_comm 1 f] at hadd
          rw [hadd, ← hst.2.2]
          exact hrec.2.2.2.1
        · intro t ht rem hrem hcap
          cases t with
          | zero =>
            rw [← hst.2.2]
            have hlt : 3 * j + rem + 1 < cap + 1 := by lia
            have hget : (bgDecode (cap + 1) n0)[3 * j + rem + 1]? = some (Int.ofNat (bgLane n0 (3 * j + rem + 1))) := by
              rw [List.getElem?_eq_getElem (by rw [bgDecode_length]; exact hlt), bgDecode_getElem _ _ _ hlt]
            simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append]
            rw [hget]
            match rem with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
            | _ + 3 => lia
          | succ t' =>
            have hadd := runSwGapDp28_loop_add binOf cap 1 (t' + 1) j (bgDecode (cap + 1) st0) (bgDecode (cap + 1) st1)
            rw [show 1 + (t' + 1) = (t' + 1) + 1 by lia] at hadd
            rw [hadd, ← hst.2.2]
            have hjt : j + (t' + 1) = (j + 1) + t' := by lia
            rw [hjt]
            have hsub := hrec.2.2.2.2 t' (by lia) rem hrem (by lia)
            rw [hsub]
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
            have hidx : 3 * (t' + 1) + rem = 3 + (3 * t' + rem) := by lia
            rw [hidx, list_getElem?_cons3]

/-- Master bridge: converts a single certified `bgGapDiagLoop` trajectory on `maxCap` into
    `runSwGapDp28 binOf ((cap - 1) / 3) cap = some (gapVec.getD cap 0)` for EVERY `1 ≤ cap ≤ maxCap`. -/
theorem bgGapDiag_to_runSwGapDp28 {binOf : Nat → SwBin18} {maxCap maxCut f0 f1 : Nat}
    {diag : List Int}
    (hcut_eq : maxCut = (maxCap - 1) / 3)
    (hrun : bgGapDiagLoop binOf maxCap (mkBgMasks maxCap) maxCut 1 0 0 [] = some ((f0, f1), diag)) :
    let gapVec : List Int := [0, 0, 0, 0] ++ diag
    ∀ cap, 1 ≤ cap → cap ≤ maxCap →
      runSwGapDp28 binOf ((cap - 1) / 3) cap = some (gapVec.getD cap 0) := by
  intro gapVec cap hcap1 hcap2
  have hinit0 : bgDecode (maxCap + 1) 0 = List.replicate (maxCap + 1) (0 : Int) := by
    apply List.ext_getElem (by rw [bgDecode_length, List.length_replicate])
    intro k hk1 hk2
    have hksz : k < maxCap + 1 := by rw [bgDecode_length] at hk1; exact hk1
    rw [bgDecode_getElem (maxCap + 1) 0 k hksz, List.getElem_replicate]
    simp [bgLane]
  by_cases hlt4 : cap < 4
  · have hcut0 : (cap - 1) / 3 = 0 := by lia
    rw [hcut0]
    have hgv : gapVec.getD cap 0 = 0 := by
      dsimp [gapVec]
      match cap with
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 0 => lia
      | _ + 4 => lia
    rw [hgv]
    unfold runSwGapDp28
    simp [runSwGapDp28.loop, show cap < cap + 1 by lia]
  · have hsound := bgGapDiagLoop_sound binOf maxCap maxCut 1 0 0 f0 f1 diag (Nat.le_refl 1)
      (bgWF_zero _) (bgWF_zero _) hrun
    let cut := (cap - 1) / 3
    have hcut_le : cut ≤ maxCut := by dsimp [cut]; rw [hcut_eq]; exact Nat.div_le_div_right (by lia)
    let t := cut - 1
    let rem := (cap - 1) % 3
    have ht_lt : t < maxCut := by dsimp [t, cut]; lia
    have hrem_lt : rem < 3 := Nat.mod_lt (cap - 1) (by decide)
    have hcap_eq : 3 * (1 + t) + rem + 1 = cap := by
      have hdm := Nat.div_add_mod (cap - 1) 3
      dsimp [t, rem, cut]; lia
    have ht1_eq : t + 1 = cut := by dsimp [t, cut]; lia
    have hloop := hsound.2.2.2.2 t ht_lt rem hrem_lt (by lia)
    rw [hinit0, ht1_eq, hcap_eq] at hloop
    have hidx_lt : 3 * t + rem < diag.length := by rw [hsound.1]; lia
    have hdiag_some : diag[3 * t + rem]? = some (gapVec.getD cap 0) := by
      rw [List.getElem?_eq_getElem hidx_lt]
      congr 1
      dsimp [gapVec]
      rw [List.getD_eq_getElem?_getD, show cap = 4 + (3 * t + rem) by
        have hdm := Nat.div_add_mod (cap - 1) 3; dsimp [t, rem, cut]; lia]
      rw [list_getElem?_cons4, List.getElem?_eq_getElem hidx_lt]
      rfl
    rw [hdiag_some] at hloop
    have h3cut : 3 * cut < cap := by
      have hdm := Nat.div_add_mod (cap - 1) 3; dsimp [cut]; lia
    exact runSwGapDp28_of_big hcap2 (Or.inr h3cut) rfl hloop

/-- Expands a vector of `n` lanes packed at `108` bits each into the `424`-bit Barrett-SWAR
    lane layout. Used only to write trajectory checkpoints compactly; no lemma depends on it. -/
def bgUnpack108 (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ((bgUnpack108 (x >>> BG_LBITS) n) <<< BG_W) ||| (x &&& BG_LMASK1)

/-- Concatenates 32-lane chunks (each packed at 108 bits per lane) into the 424-bit lane layout.
    Keeps checkpoint literals short so that parsing stays linear. -/
def bgUnpackL (l : List Nat) : Nat :=
  l.foldr (fun c acc => (acc <<< (BG_W * 32)) ||| bgUnpack108 c 32) 0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
