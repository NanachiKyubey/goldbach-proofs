import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadInterface
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadCheckAll

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of Folded Head-Seed Certificates (`SwHeadSound.lean`)

Connects the pure-`Init` SWAR GMP + 7×7 Kronecker kernel certificates in `SwHeadCheckAll.lean`
to the analytic contract `SwHeadSeedValid` in `SwHeadInterface.lean`, exporting:
- `swHeadSeed_16_47_T_valid` (`capMax = 290`)
- `swHeadSeed_8_47_T_valid`  (`capMax = 270`)
- `swHeadSeed_8_47_F_valid`  (`capMax = 286`)
- `swHeadSeed_8_19_F_valid`  (`capMax = 566`)
- `swHeadSeed_all_valid`     (unified theorem matching `SwAuditData.getSwHeadSeed`)
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.SwAuditData

/-! ## 1. Lane Extraction & Bitwise SWAR Algebra -/

private def lane (L u x : ℕ) : ℕ := (x / 2 ^ (L * u)) % 2 ^ L

private lemma lane_lt (L u x : ℕ) : lane L u x < 2 ^ L :=
  Nat.mod_lt _ (Nat.two_pow_pos L)

private lemma lane_zero (L x : ℕ) : lane L 0 x = x % 2 ^ L := by
  simp [lane]

private lemma lane_succ (L u x : ℕ) : lane L (u + 1) x = lane L u (x / 2 ^ L) := by
  simp only [lane, Nat.div_div_eq_div_mul]
  congr 2
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]

private lemma lane_eq_zero_of_lt {L u x N : ℕ} (hx : x < 2 ^ (L * N)) (hu : N ≤ u) :
    lane L u x = 0 := by
  unfold lane
  have h1 : 2 ^ (L * N) ≤ 2 ^ (L * u) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L hu)
  have hdiv : x / 2 ^ (L * u) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx h1)
  simp [hdiv]

private lemma lane_testBit (L u x r : ℕ) (hr : r < L) :
    (lane L u x).testBit r = x.testBit (L * u + r) := by
  unfold lane
  rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

private lemma testBit_eq_false_of_lt {x k j : ℕ} (hx : x < 2 ^ k) (h : k ≤ j) :
    x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))

private lemma nat_or_eq_add : ∀ {a b : ℕ}, a &&& b = 0 → a ||| b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha; simp
    · have ha_lt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hand_div : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have h1 : (a &&& b).testBit (i + 1) = false := by rw [h]; simp
        rw [Nat.testBit_and] at h1
        rw [Nat.testBit_and, show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_div_two_pow,
            Nat.testBit_div_two_pow]
        simpa [Nat.zero_testBit] using h1
      have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_div_two_pow, Nat.testBit_or,
            Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      have hmod_or : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_or,
            Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hi : i < 1 <;> simp [hi]
      have hbit0 : ¬(a % 2 = 1 ∧ b % 2 = 1) := by
        rintro ⟨h1, h2⟩
        have h0 : (a &&& b).testBit 0 = false := by rw [h]; simp
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        simp at h0
      have hmod_add : (a % 2) ||| (b % 2) = a % 2 + b % 2 := by
        have h1 := Nat.mod_lt a (by decide : 0 < 2)
        have h2 := Nat.mod_lt b (by decide : 0 < 2)
        have : (a % 2 = 0 ∨ a % 2 = 1) ∧ (b % 2 = 0 ∨ b % 2 = 1) := by lia
        rcases this with ⟨h1' | h1', h2' | h2'⟩
        · simp [h1', h2']
        · simp [h1', h2']
        · simp [h1', h2']
        · exact absurd ⟨h1', h2'⟩ hbit0
      have hih := ih (a / 2) ha_lt hand_div
      have hdm := Nat.div_add_mod (a ||| b) 2
      have hdma := Nat.div_add_mod a 2
      have hdmb := Nat.div_add_mod b 2
      rw [hdiv_or, hih, hmod_or, hmod_add] at hdm
      lia

private lemma add_two_pow_eq_or {u b : ℕ} (hub : u.testBit b = false) :
    u + 2 ^ b = u ||| 2 ^ b := by
  symm
  apply nat_or_eq_add
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hjb : b = j
  · subst hjb; simp [hub]
  · simp [hjb]

private lemma add_two_pow_lt {u b d : ℕ} (hbd : b < d) (hu : u < 2 ^ d) (hub : u.testBit b = false) :
    u + 2 ^ b < 2 ^ d := by
  rw [add_two_pow_eq_or hub]
  apply Nat.lt_pow_two_of_testBit; intro j hj
  rw [Nat.testBit_or, testBit_eq_false_of_lt hu hj, Nat.testBit_two_pow]
  simp [show b ≠ j by lia]

private lemma testBit_add_two_pow_flip (u b : ℕ) :
    (u + 2 ^ b).testBit b = !(u.testBit b) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.add_div_right _ (Nat.two_pow_pos b)]
  have hlt := Nat.mod_lt (u / 2 ^ b) (by decide : 0 < 2)
  have hcases : u / 2 ^ b % 2 = 0 ∨ u / 2 ^ b % 2 = 1 := by lia
  rcases hcases with h | h <;> simp [Nat.add_mod, h]

private lemma land_two_pow_sub_one (x L : ℕ) :
    x &&& ((1 <<< L) - 1) = x % 2 ^ L := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, Bool.and_comm]

private lemma lane_eq_swar (L u x : ℕ) :
    (x >>> (L * u)) &&& ((1 <<< L) - 1) = lane L u x := by
  rw [land_two_pow_sub_one, Nat.shiftRight_eq_div_pow]; rfl

private lemma testBit_add_mul_two_pow {a b k i : ℕ} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  have h1 : a + b * 2 ^ k = a ||| (b <<< k) := by
    rw [Nat.shiftLeft_eq]
    exact (nat_or_eq_add (by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hj : j < k
      · have : (b * 2 ^ k).testBit j = false := by
          rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          simp [show ¬(k ≤ j) by lia]
        simp [this]
      · simp [testBit_eq_false_of_lt ha (Nat.le_of_not_lt hj)])).symm
  rw [h1, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬(k ≤ i) := by lia
    simp [hi, hge]
  · have hge : k ≤ i := by lia
    simp [hi, hge, testBit_eq_false_of_lt ha hge]

private lemma repBits_spec (pat w : ℕ) (hpat : pat < 2 ^ w) :
    ∀ d : ℕ, repBits pat w d < 2 ^ (w * 2 ^ d) ∧
      ∀ j, (repBits pat w d).testBit j = if j < w * 2 ^ d then pat.testBit (j % w) else false
  | 0 => by
    refine ⟨by simpa [repBits] using hpat, fun j => ?_⟩
    simp only [repBits, Nat.pow_zero, Nat.mul_one]
    by_cases hj : j < w
    · simp [hj, Nat.mod_eq_of_lt hj]
    · simp [hj, testBit_eq_false_of_lt hpat (Nat.le_of_not_lt hj)]
  | d + 1 => by
    obtain ⟨hlt, htb⟩ := repBits_spec pat w hpat d
    have hshift : w <<< d = w * 2 ^ d := by rw [Nat.shiftLeft_eq]
    have hpow : w * 2 ^ (d + 1) = w * 2 ^ d + w * 2 ^ d := by rw [Nat.pow_succ]; ring
    have htest : ∀ j, (repBits pat w (d + 1)).testBit j =
        if j < w * 2 ^ (d + 1) then pat.testBit (j % w) else false := by
      intro j
      simp only [repBits, Nat.testBit_or, Nat.testBit_shiftLeft, hshift, htb]
      by_cases hj1 : j < w * 2 ^ d
      · have hj2 : j < w * 2 ^ (d + 1) := by lia
        have hnge : ¬(w * 2 ^ d ≤ j) := by lia
        simp [hj1, hj2, hnge]
      · have hge : w * 2 ^ d ≤ j := by lia
        by_cases hj2 : j < w * 2 ^ (d + 1)
        · have hsub : j - w * 2 ^ d < w * 2 ^ d := by lia
          have hmod : (j - w * 2 ^ d) % w = j % w := by
            have hadd : j = (j - w * 2 ^ d) + w * 2 ^ d := by lia
            conv_rhs => rw [hadd]
            rw [Nat.add_mul_mod_self_left]
          simp [hj1, hj2, hge, hsub, hmod]
        · have hnsub : ¬(j - w * 2 ^ d < w * 2 ^ d) := by lia
          simp [hj1, hj2, hge, hnsub]
    refine ⟨?_, htest⟩
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    rw [htest j]
    simp [show ¬(j < w * 2 ^ (d + 1)) by lia]

private lemma repBits_lane {pat w d u : ℕ} (hpat : pat < 2 ^ w) (hu : u < 2 ^ d) :
    lane w u (repBits pat w d) = pat := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < w
  · rw [lane_testBit w u _ r hr, (repBits_spec pat w hpat d).2]
    have hlt : w * u + r < w * 2 ^ d := by
      have h1 : w * u + r < w * (u + 1) := by rw [Nat.mul_add, Nat.mul_one]; lia
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left w hu)
    simp only [hlt, ↓reduceIte, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [testBit_eq_false_of_lt (lane_lt w u _) (Nat.le_of_not_lt hr),
        testBit_eq_false_of_lt hpat (Nat.le_of_not_lt hr)]

private lemma bitMask_testBit {L d b : ℕ} (hL : 0 < L) (hbd : b < d) (j : ℕ) :
    (bitMask L d b).testBit j =
      if j < L * 2 ^ d then (j / L).testBit b else false := by
  unfold bitMask
  have hhw : L <<< b = L * 2 ^ b := Nat.shiftLeft_eq L b
  have hperW : (L <<< b) <<< 1 = L * 2 ^ (b + 1) := by
    rw [Nat.shiftLeft_eq, hhw, Nat.pow_succ]; ring
  have hpat_lt : ((1 <<< (L <<< b)) - 1) <<< (L <<< b) < 2 ^ ((L <<< b) <<< 1) := by
    rw [hperW, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, hhw]
    have h1 : 2 ^ (L * 2 ^ b) - 1 < 2 ^ (L * 2 ^ b) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    calc (2 ^ (L * 2 ^ b) - 1) * 2 ^ (L * 2 ^ b)
        < 2 ^ (L * 2 ^ b) * 2 ^ (L * 2 ^ b) := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ = 2 ^ (L * 2 ^ (b + 1)) := by rw [← Nat.pow_add, Nat.pow_succ]; congr 1; ring
  have htot : ((L <<< b) <<< 1) * 2 ^ (d - b - 1) = L * 2 ^ d := by
    rw [hperW, Nat.mul_assoc, ← Nat.pow_add]
    congr 2; lia
  rw [(repBits_spec _ _ hpat_lt (d - b - 1)).2 j, htot]
  by_cases hj : j < L * 2 ^ d
  · simp only [hj, ↓reduceIte]
    rw [Nat.testBit_shiftLeft, hperW, hhw, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    have hq : j % (L * 2 ^ (b + 1)) < L * 2 ^ (b + 1) := Nat.mod_lt _ (by positivity)
    have hdiv_eq : (j / L).testBit b = decide (L * 2 ^ b ≤ j % (L * 2 ^ (b + 1))) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod j (L * 2 ^ (b + 1))
      have hsplit : j / (L * 2 ^ b) = 2 * (j / (L * 2 ^ (b + 1))) + (j % (L * 2 ^ (b + 1))) / (L * 2 ^ b) := by
        have hpow : L * 2 ^ (b + 1) = (L * 2 ^ b) * 2 := by rw [Nat.pow_succ]; ring
        have hpos : 0 < L * 2 ^ b := by positivity
        calc j / (L * 2 ^ b)
            = ((L * 2 ^ (b + 1)) * (j / (L * 2 ^ (b + 1))) + j % (L * 2 ^ (b + 1))) / (L * 2 ^ b) := by rw [hdm]
          _ = ((j % (L * 2 ^ (b + 1))) + (L * 2 ^ b) * (2 * (j / (L * 2 ^ (b + 1))))) / (L * 2 ^ b) := by
                congr 1; rw [hpow]; ring
          _ = (j % (L * 2 ^ (b + 1))) / (L * 2 ^ b) + 2 * (j / (L * 2 ^ (b + 1))) :=
                Nat.add_mul_div_left _ _ hpos
          _ = 2 * (j / (L * 2 ^ (b + 1))) + (j % (L * 2 ^ (b + 1))) / (L * 2 ^ b) := Nat.add_comm _ _
      rw [hsplit, Nat.mul_add_mod]
      have hsmall : (j % (L * 2 ^ (b + 1))) / (L * 2 ^ b) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc j % (L * 2 ^ (b + 1)) < L * 2 ^ (b + 1) := hq
          _ = 2 * (L * 2 ^ b) := by rw [Nat.pow_succ]; ring
      by_cases hge : L * 2 ^ b ≤ j % (L * 2 ^ (b + 1))
      · have h1 : (j % (L * 2 ^ (b + 1))) / (L * 2 ^ b) = 1 := by
          have : 1 ≤ (j % (L * 2 ^ (b + 1))) / (L * 2 ^ b) :=
            (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
          lia
        simp [hge, h1]
      · have h0 : (j % (L * 2 ^ (b + 1))) / (L * 2 ^ b) = 0 := Nat.div_eq_of_lt (by lia)
        simp [hge, h0]
    rw [hdiv_eq]
    by_cases hge : L * 2 ^ b ≤ j % (L * 2 ^ (b + 1))
    · have hsub : j % (L * 2 ^ (b + 1)) - L * 2 ^ b < L * 2 ^ b := by
        rw [Nat.pow_succ] at hq; lia
      simp [hge, hsub]
    · simp [hge]
  · simp [hj]

private lemma lane_add_no_carry (L : ℕ) :
    ∀ (N x y : ℕ), x < 2 ^ (L * N) → y < 2 ^ (L * N) →
      (∀ u < N, lane L u x + lane L u y < 2 ^ L) →
      x + y < 2 ^ (L * N) ∧ ∀ u < N, lane L u (x + y) = lane L u x + lane L u y
  | 0, x, y, hx, hy, _ => by
    simp only [Nat.mul_zero, Nat.pow_zero] at hx hy
    have hx0 : x = 0 := by lia
    have hy0 : y = 0 := by lia
    subst hx0; subst hy0
    exact ⟨by simp, fun u hu => by lia⟩
  | N + 1, x, y, hx, hy, hnc => by
    have hpow : 2 ^ (L * (N + 1)) = 2 ^ L * 2 ^ (L * N) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hx' : x / 2 ^ L < 2 ^ (L * N) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L), Nat.mul_comm, ← hpow]; exact hx
    have hy' : y / 2 ^ L < 2 ^ (L * N) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L), Nat.mul_comm, ← hpow]; exact hy
    have hnc' : ∀ u < N, lane L u (x / 2 ^ L) + lane L u (y / 2 ^ L) < 2 ^ L := fun u hu => by
      rw [← lane_succ, ← lane_succ]; exact hnc (u + 1) (by lia)
    obtain ⟨hlt', hln'⟩ := lane_add_no_carry L N (x / 2 ^ L) (y / 2 ^ L) hx' hy' hnc'
    have h0 : x % 2 ^ L + y % 2 ^ L < 2 ^ L := by
      simpa [lane_zero] using hnc 0 (Nat.zero_lt_succ N)
    have hsum : x + y = (x % 2 ^ L + y % 2 ^ L) + 2 ^ L * (x / 2 ^ L + y / 2 ^ L) := by
      have h1 := Nat.div_add_mod x (2 ^ L)
      have h2 := Nat.div_add_mod y (2 ^ L)
      lia
    have hmod : (x + y) % 2 ^ L = x % 2 ^ L + y % 2 ^ L := by
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (x + y) / 2 ^ L = x / 2 ^ L + y / 2 ^ L := by
      rw [hsum, Nat.add_mul_div_left _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt h0, Nat.zero_add]
    refine ⟨?_, ?_⟩
    · rw [hsum, hpow]
      have h1 : x / 2 ^ L + y / 2 ^ L + 1 ≤ 2 ^ (L * N) := hlt'
      have : 2 ^ L * (x / 2 ^ L + y / 2 ^ L) + 2 ^ L ≤ 2 ^ L * 2 ^ (L * N) := by
        calc 2 ^ L * (x / 2 ^ L + y / 2 ^ L) + 2 ^ L
            = 2 ^ L * (x / 2 ^ L + y / 2 ^ L + 1) := by ring
          _ ≤ 2 ^ L * 2 ^ (L * N) := Nat.mul_le_mul_left _ h1
      lia
    · intro u hu
      cases u with
      | zero => simp [lane_zero, hmod]
      | succ u' =>
        rw [lane_succ, lane_succ, lane_succ, hdiv]
        exact hln' u' (by lia)

private lemma lane_mobius_step {L d b x : ℕ} (hL : 0 < L) (hbd : b < d) (hx : x < 2 ^ (L * 2 ^ d))
    (hnc : ∀ u < 2 ^ d, u.testBit b = false → lane L u x + lane L (u + 2 ^ b) x < 2 ^ L) :
    let nxt := x + ((x &&& bitMask L d b) >>> (L <<< b))
    nxt < 2 ^ (L * 2 ^ d) ∧
    ∀ u < 2 ^ d, lane L u nxt =
      if u.testBit b then lane L u x else lane L u x + lane L (u + 2 ^ b) x := by
  intro nxt
  set y := (x &&& bitMask L d b) >>> (L <<< b)
  have hy_lt : y < 2 ^ (L * 2 ^ d) := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    simp only [y, Nat.testBit_shiftRight, Nat.testBit_and, bitMask_testBit hL hbd]
    have hge : ¬(L <<< b + j < L * 2 ^ d) := by lia
    simp [hge]
  have hy_lane : ∀ u < 2 ^ d, lane L u y = if u.testBit b then 0 else lane L (u + 2 ^ b) x := by
    intro u hu
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < L
    · rw [lane_testBit L u y r hr]
      simp only [y, Nat.testBit_shiftRight, Nat.testBit_and, Nat.shiftLeft_eq]
      have hidx : L * 2 ^ b + (L * u + r) = L * (u + 2 ^ b) + r := by ring
      rw [hidx, bitMask_testBit hL hbd]
      have hdivL : (L * (u + 2 ^ b) + r) / L = u + 2 ^ b := by
        rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hr, Nat.add_zero]
      have hflip := testBit_add_two_pow_flip u b
      cases hub : u.testBit b
      · have hu2 : u + 2 ^ b < 2 ^ d := add_two_pow_lt hbd hu hub
        have hltD : L * (u + 2 ^ b) + r < L * 2 ^ d := by
          have : L * (u + 2 ^ b) + r < L * (u + 2 ^ b + 1) := by rw [Nat.mul_add L (u + 2 ^ b) 1, Nat.mul_one]; lia
          exact lt_of_lt_of_le this (Nat.mul_le_mul_left L hu2)
        simp only [hltD, ↓reduceIte, hdivL, hflip, hub, Bool.not_false, Bool.and_true,
                   Bool.false_eq_true, lane_testBit L (u + 2 ^ b) x r hr]
      · by_cases hltD : L * (u + 2 ^ b) + r < L * 2 ^ d
        · simp [hltD, hdivL, hflip, hub]
        · simp [hltD]
    · rw [testBit_eq_false_of_lt (lane_lt L u y) (Nat.le_of_not_lt hr)]
      cases u.testBit b
      · simp [testBit_eq_false_of_lt (lane_lt L (u + 2 ^ b) x) (Nat.le_of_not_lt hr)]
      · simp
  have hnc_xy : ∀ u < 2 ^ d, lane L u x + lane L u y < 2 ^ L := by
    intro u hu
    rw [hy_lane u hu]
    cases hub : u.testBit b
    · simpa using hnc u hu hub
    · simpa using lane_lt L u x
  obtain ⟨hlt, hln⟩ := lane_add_no_carry L (2 ^ d) x y hx hy_lt hnc_xy
  refine ⟨hlt, fun u hu => ?_⟩
  rw [hln u hu, hy_lane u hu]
  cases u.testBit b <;> simp

/-- Clean recursive Möbius step list from `lo` up to `lo + cnt - 1` (run top-down: `lo+cnt-1, ..., lo`). -/
private def mobList (L d lo : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | cnt + 1 => (bitMask L d (lo + cnt), L <<< (lo + cnt)) :: mobList L d lo cnt

private lemma precompMasks_eq_mobList (L d : ℕ) :
    precompMasks L d = mobList L d 0 d := by
  unfold precompMasks
  suffices ∀ k, precompMasks.go L d k = mobList L d 0 k from this d
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp [precompMasks.go, mobList, ih]

private lemma precompMasksHi7_eq_mobList (L : ℕ) :
    precompMasksHi7 L = mobList L 14 7 7 := by
  unfold precompMasksHi7
  suffices ∀ k, precompMasksHi7.go L k = mobList L 14 7 k from this 7
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    simp only [precompMasksHi7.go, mobList, ih]
    rw [Nat.add_comm 7 k]

private lemma mobiusUpFast_mobList_lane (L d lo : ℕ) (hL : 0 < L) :
    ∀ (cnt : ℕ), lo + cnt ≤ d →
    ∀ (x : ℕ), x < 2 ^ (L * 2 ^ d) →
      (∀ u < 2 ^ d,
        (∑ c ∈ (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
          (∀ b < d, (b < lo ∨ lo + cnt ≤ b) → c.testBit b = u.testBit b) ∧
          (∀ b, lo ≤ b → b < lo + cnt → u.testBit b = true → c.testBit b = true)), lane L c x) < 2 ^ L) →
      mobiusUpFast (mobList L d lo cnt) x < 2 ^ (L * 2 ^ d) ∧
      ∀ u < 2 ^ d,
        lane L u (mobiusUpFast (mobList L d lo cnt) x) =
          ∑ c ∈ (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
            (∀ b < d, (b < lo ∨ lo + cnt ≤ b) → c.testBit b = u.testBit b) ∧
            (∀ b, lo ≤ b → b < lo + cnt → u.testBit b = true → c.testBit b = true)), lane L c x
  | 0, _, x, hx, _ => by
    refine ⟨hx, fun u hu => ?_⟩
    simp only [mobList, mobiusUpFast, Nat.add_zero]
    have hfilt : (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
        (∀ b < d, (b < lo ∨ lo ≤ b) → c.testBit b = u.testBit b) ∧
        (∀ b, lo ≤ b → b < lo → u.testBit b = true → c.testBit b = true)) = {u} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hc, h1, _⟩
        apply Nat.eq_of_testBit_eq
        intro b
        by_cases hbd : b < d
        · exact h1 b hbd (by lia)
        · rw [testBit_eq_false_of_lt hc (Nat.le_of_not_lt hbd),
              testBit_eq_false_of_lt hu (Nat.le_of_not_lt hbd)]
      · intro hcu; subst hcu
        exact ⟨hu, fun _ _ _ => rfl, fun _ h1 h2 _ => by lia⟩
    rw [hfilt, Finset.sum_singleton]
  | cnt + 1, hle, x, hx, hbound => by
    set b0 := lo + cnt
    have hb0 : b0 < d := by lia
    have hstep_nc : ∀ u < 2 ^ d, u.testBit b0 = false → lane L u x + lane L (u + 2 ^ b0) x < 2 ^ L := by
      intro u hu hub
      have hu2 : u + 2 ^ b0 < 2 ^ d := add_two_pow_lt hb0 hu hub
      have hsub : ({u, u + 2 ^ b0} : Finset ℕ) ⊆ (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
          (∀ b < d, (b < lo ∨ lo + (cnt + 1) ≤ b) → c.testBit b = u.testBit b) ∧
          (∀ b, lo ≤ b → b < lo + (cnt + 1) → u.testBit b = true → c.testBit b = true)) := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        simp only [Finset.mem_filter, Finset.mem_range]
        rcases hc with rfl | rfl
        · exact ⟨hu, fun _ _ _ => rfl, fun _ _ _ h => h⟩
        · have hadd : u + 2 ^ b0 = u ||| 2 ^ b0 := add_two_pow_eq_or hub
          refine ⟨hu2, fun b _ hbr => ?_, fun b _ _ h => ?_⟩
          · rw [hadd, Nat.testBit_or, Nat.testBit_two_pow]
            simp [show b0 ≠ b by lia]
          · rw [hadd, Nat.testBit_or, h]; simp
      have hne : u ≠ u + 2 ^ b0 := by have := Nat.two_pow_pos b0; lia
      have hle_sum : lane L u x + lane L (u + 2 ^ b0) x ≤
          ∑ c ∈ (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
            (∀ b < d, (b < lo ∨ lo + (cnt + 1) ≤ b) → c.testBit b = u.testBit b) ∧
            (∀ b, lo ≤ b → b < lo + (cnt + 1) → u.testBit b = true → c.testBit b = true)), lane L c x := by
        calc lane L u x + lane L (u + 2 ^ b0) x
            = ∑ c ∈ ({u, u + 2 ^ b0} : Finset ℕ), lane L c x := by rw [Finset.sum_pair hne]
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      exact lt_of_le_of_lt hle_sum (hbound u hu)
    obtain ⟨hnxt_lt, hnxt_ln⟩ := lane_mobius_step hL hb0 hx hstep_nc
    set nxt := x + ((x &&& bitMask L d b0) >>> (L <<< b0))
    have hsum_eq : ∀ u < 2 ^ d,
        (∑ c ∈ (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
            (∀ b < d, (b < lo ∨ lo + cnt ≤ b) → c.testBit b = u.testBit b) ∧
            (∀ b, lo ≤ b → b < lo + cnt → u.testBit b = true → c.testBit b = true)), lane L c nxt) =
        ∑ c ∈ (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
            (∀ b < d, (b < lo ∨ lo + (cnt + 1) ≤ b) → c.testBit b = u.testBit b) ∧
            (∀ b, lo ≤ b → b < lo + (cnt + 1) → u.testBit b = true → c.testBit b = true)), lane L c x := by
      intro u hu
      set S_cur := (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
        (∀ b < d, (b < lo ∨ lo + cnt ≤ b) → c.testBit b = u.testBit b) ∧
        (∀ b, lo ≤ b → b < lo + cnt → u.testBit b = true → c.testBit b = true))
      set S_big := (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
        (∀ b < d, (b < lo ∨ lo + (cnt + 1) ≤ b) → c.testBit b = u.testBit b) ∧
        (∀ b, lo ≤ b → b < lo + (cnt + 1) → u.testBit b = true → c.testBit b = true))
      cases hub : u.testBit b0
      · have h1 : ∀ c ∈ S_cur, lane L c nxt = lane L c x + lane L (c + 2 ^ b0) x := by
          intro c hc
          simp only [S_cur, Finset.mem_filter, Finset.mem_range] at hc
          rw [hnxt_ln c hc.1]
          have hcb : c.testBit b0 = false := by rw [hc.2.1 b0 hb0 (Or.inr (Nat.le_refl _)), hub]
          simp [hcb]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        have hpart0 : S_big.filter (fun (c : ℕ) => !c.testBit b0) = S_cur := by
          ext c; simp only [S_big, S_cur, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨⟨hc, h1, h2⟩, hcb⟩
            have hcb0 : c.testBit b0 = false := by simpa using hcb
            refine ⟨hc, fun b hbd hbr => ?_, fun b hb1 hb2 h => h2 b hb1 (by lia) h⟩
            by_cases hbeq : b = b0
            · subst hbeq; rw [hcb0, hub]
            · exact h1 b hbd (by lia)
          · rintro ⟨hc, h1, h2⟩
            have hcb0 : c.testBit b0 = false := by rw [h1 b0 hb0 (Or.inr (Nat.le_refl _)), hub]
            refine ⟨⟨hc, fun b hbd hbr => h1 b hbd (by lia), fun b hb1 hb2 h => ?_⟩, by simp [hcb0]⟩
            by_cases hbeq : b = b0
            · subst hbeq; simp [hub] at h
            · exact h2 b hb1 (by lia) h
        have hpart1 : S_big.filter (fun (c : ℕ) => c.testBit b0) = S_cur.image (· + 2 ^ b0) := by
          ext c; simp only [S_big, S_cur, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨⟨hc, h1, h2⟩, hcb⟩
            have hge : 2 ^ b0 ≤ c := by
              by_contra hlt
              have := Nat.testBit_lt_two_pow (show c < 2 ^ b0 by lia)
              rw [hcb] at this; simp at this
            have hsub_add : (c - 2 ^ b0) + 2 ^ b0 = c := Nat.sub_add_cancel hge
            have hcm_b0 : (c - 2 ^ b0).testBit b0 = false := by
              have hfl := testBit_add_two_pow_flip (c - 2 ^ b0) b0
              rw [hsub_add, hcb] at hfl
              cases h : (c - 2 ^ b0).testBit b0 <;> simp [h] at hfl ⊢
            have hor : c = (c - 2 ^ b0) ||| 2 ^ b0 := by
              conv_lhs => rw [← hsub_add]
              exact add_two_pow_eq_or hcm_b0
            have htb_ne : ∀ b, b ≠ b0 → c.testBit b = (c - 2 ^ b0).testBit b := fun b hne => by
              conv_lhs => rw [hor]
              rw [Nat.testBit_or, Nat.testBit_two_pow]; simp [Ne.symm hne]
            refine ⟨c - 2 ^ b0, ⟨by lia, fun b hbd hbr => ?_, fun b hb1 hb2 h => ?_⟩, hsub_add⟩
            · by_cases hbeq : b = b0
              · subst hbeq; rw [hcm_b0, hub]
              · rw [← htb_ne b hbeq]; exact h1 b hbd (by lia)
            · rw [← htb_ne b (by lia)]; exact h2 b hb1 (by lia) h
          · rintro ⟨a, ⟨ha, h1, h2⟩, rfl⟩
            have hab0 : a.testBit b0 = false := by rw [h1 b0 hb0 (Or.inr (Nat.le_refl _)), hub]
            have hor : a + 2 ^ b0 = a ||| 2 ^ b0 := add_two_pow_eq_or hab0
            have hlt_a2 : a + 2 ^ b0 < 2 ^ d := add_two_pow_lt hb0 ha hab0
            refine ⟨⟨hlt_a2, fun b hbd hbr => ?_, fun b hb1 hb2 h => ?_⟩, ?_⟩
            · rw [hor, Nat.testBit_or, Nat.testBit_two_pow]
              simp [show b0 ≠ b by lia, h1 b hbd (by lia)]
            · rw [hor, Nat.testBit_or, Nat.testBit_two_pow]
              by_cases hbeq : b0 = b
              · simp [hbeq]
              · simp [hbeq, h2 b hb1 (by lia) h]
            · rw [hor, Nat.testBit_or, Nat.testBit_two_pow]; simp
        have hsplit := (Finset.sum_filter_add_sum_filter_not S_big (fun (c : ℕ) => c.testBit b0 = true) (fun c => lane L c x)).symm
        have hnot : S_big.filter (fun (c : ℕ) => ¬(c.testBit b0 = true)) = S_big.filter (fun (c : ℕ) => !c.testBit b0) := by
          ext c; simp
        have hpos : S_big.filter (fun (c : ℕ) => c.testBit b0 = true) = S_big.filter (fun (c : ℕ) => c.testBit b0) := by
          ext c; simp
        rw [hsplit, hnot, hpos, hpart0, hpart1,
            Finset.sum_image (fun a _ b _ h => by lia), Nat.add_comm]
      · have hseq : S_big = S_cur := by
          ext c; simp only [S_big, S_cur, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hc, h1, h2⟩
            refine ⟨hc, fun b hbd hbr => ?_, fun b hb1 hb2 h => h2 b hb1 (by lia) h⟩
            by_cases hbeq : b = b0
            · subst hbeq; rw [h2 b0 (by lia) (by lia) hub, hub]
            · exact h1 b hbd (by lia)
          · rintro ⟨hc, h1, h2⟩
            refine ⟨hc, fun b hbd hbr => h1 b hbd (by lia), fun b hb1 hb2 h => ?_⟩
            by_cases hbeq : b = b0
            · subst hbeq; rw [h1 b0 hb0 (Or.inr (Nat.le_refl _)), hub]
            · exact h2 b hb1 (by lia) h
        rw [hseq]
        apply Finset.sum_congr rfl
        intro c hc
        simp only [S_cur, Finset.mem_filter, Finset.mem_range] at hc
        rw [hnxt_ln c hc.1]
        have hcb : c.testBit b0 = true := by rw [hc.2.1 b0 hb0 (Or.inr (Nat.le_refl _)), hub]
        simp [hcb]
    have hbound_nxt : ∀ u < 2 ^ d,
        (∑ c ∈ (Finset.range (2 ^ d)).filter (fun (c : ℕ) =>
          (∀ b < d, (b < lo ∨ lo + cnt ≤ b) → c.testBit b = u.testBit b) ∧
          (∀ b, lo ≤ b → b < lo + cnt → u.testBit b = true → c.testBit b = true)), lane L c nxt) < 2 ^ L := by
      intro u hu; rw [hsum_eq u hu]; exact hbound u hu
    obtain ⟨hres_lt, hres_ln⟩ := mobiusUpFast_mobList_lane L d lo hL cnt (by lia) nxt hnxt_lt hbound_nxt
    refine ⟨?_, fun u hu => ?_⟩
    · simpa [mobList, mobiusUpFast, nxt] using hres_lt
    · simp only [mobList, mobiusUpFast]
      rw [hres_ln u hu, hsum_eq u hu]

/-! ## 2. Exact `absDiffSWAR` Soundness -/

private lemma absDiffSWAR_spec (L : ℕ) (hL : 1 ≤ L) :
    ∀ (N pos neg gM pM : ℕ),
      pos < 2 ^ (L * N) → neg < 2 ^ (L * N) →
      gM < 2 ^ (L * N) → pM < 2 ^ (L * N) →
      (∀ u < N, lane L u pos < 2 ^ (L - 1)) →
      (∀ u < N, lane L u neg < 2 ^ (L - 1)) →
      (∀ u < N, lane L u gM = 2 ^ (L - 1)) →
      (∀ u < N, lane L u pM = 2 ^ (L - 1) - 1) →
      absDiffSWAR L gM pM pos neg < 2 ^ (L * N) ∧
      ∀ u < N, lane L u (absDiffSWAR L gM pM pos neg) =
        Int.natAbs ((lane L u pos : ℤ) - (lane L u neg : ℤ))
  | 0, pos, neg, gM, pM, hp, hn, hg, hpM, _, _, _, _ => by
    simp only [Nat.mul_zero, Nat.pow_zero] at hp hn hg hpM
    have h1 : pos = 0 := by lia
    have h2 : neg = 0 := by lia
    have h3 : gM = 0 := by lia
    have h4 : pM = 0 := by lia
    subst h1; subst h2; subst h3; subst h4
    exact ⟨by simp [absDiffSWAR], fun u hu => by lia⟩
  | N + 1, pos, neg, gM, pM, hp, hn, hg, hpM, hpl, hnl, hgl, hpMl => by
    set R := 2 ^ L
    set H := 2 ^ (L - 1)
    have hR : R = 2 * H := by
      have : L = (L - 1) + 1 := by lia
      conv_lhs => rw [show R = 2 ^ L from rfl, this, Nat.pow_succ]
      ring
    have hHpos : 0 < H := Nat.two_pow_pos (L - 1)
    have hRpos : 0 < R := Nat.two_pow_pos L
    have hpow : 2 ^ (L * (N + 1)) = R * 2 ^ (L * N) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hdiv_lt : ∀ x, x < 2 ^ (L * (N + 1)) → x / R < 2 ^ (L * N) := fun x hx => by
      rw [Nat.div_lt_iff_lt_mul hRpos, Nat.mul_comm, ← hpow]; exact hx
    have ha : pos % R < H := by simpa [lane_zero] using hpl 0 (Nat.zero_lt_succ N)
    have hb : neg % R < H := by simpa [lane_zero] using hnl 0 (Nat.zero_lt_succ N)
    have hg0 : gM % R = H := by simpa [lane_zero] using hgl 0 (Nat.zero_lt_succ N)
    have hp0 : pM % R = H - 1 := by simpa [lane_zero] using hpMl 0 (Nat.zero_lt_succ N)
    obtain ⟨ih_lt, ih_ln⟩ := absDiffSWAR_spec L hL N (pos / R) (neg / R) (gM / R) (pM / R)
      (hdiv_lt pos hp) (hdiv_lt neg hn) (hdiv_lt gM hg) (hdiv_lt pM hpM)
      (fun u hu => by rw [← lane_succ]; exact hpl (u + 1) (by lia))
      (fun u hu => by rw [← lane_succ]; exact hnl (u + 1) (by lia))
      (fun u hu => by rw [← lane_succ]; exact hgl (u + 1) (by lia))
      (fun u hu => by rw [← lane_succ]; exact hpMl (u + 1) (by lia))
    have hor_mod : ∀ x y, (x ||| y) % R = (x % R) ||| (y % R) := fun x y => by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or,
          Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < L <;> simp [hi]
    have hor_div : ∀ x y, (x ||| y) / R = (x / R) ||| (y / R) := fun x y => by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_or,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have hand_mod : ∀ x y, (x &&& y) % R = (x % R) &&& (y % R) := fun x y => by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_and,
          Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < L <;> simp [hi]
    have hand_div : ∀ x y, (x &&& y) / R = (x / R) &&& (y / R) := fun x y => by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_and,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have hxor_mod : ∀ x y, (x ^^^ y) % R = (x % R) ^^^ (y % R) := fun x y => by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
          Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < L <;> simp [hi]
    have hxor_div : ∀ x y, (x ^^^ y) / R = (x / R) ^^^ (y / R) := fun x y => by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
          Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have hle_or : ∀ M x y g, x < 2 ^ (L * M) → y < 2 ^ (L * M) → g < 2 ^ (L * M) →
        (∀ u < M, lane L u y < H) → (∀ u < M, lane L u g = H) → y ≤ x ||| g := by
      intro M; induction M with
      | zero =>
        intro x y g _ hy _ _ _
        simp only [Nat.mul_zero, Nat.pow_zero] at hy; lia
      | succ M ih =>
        intro x y g hx hy hg hyl hgl'
        have hpowM : 2 ^ (L * (M + 1)) = R * 2 ^ (L * M) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
        have hdiv : ∀ z, z < 2 ^ (L * (M + 1)) → z / R < 2 ^ (L * M) := fun z hz => by
          rw [Nat.div_lt_iff_lt_mul hRpos, Nat.mul_comm, ← hpowM]; exact hz
        have hih := ih (x / R) (y / R) (g / R) (hdiv x hx) (hdiv y hy) (hdiv g hg)
          (fun u hu => by rw [← lane_succ]; exact hyl (u + 1) (by lia))
          (fun u hu => by rw [← lane_succ]; exact hgl' (u + 1) (by lia))
        have hg0' : g % R = H := by simpa [lane_zero] using hgl' 0 (Nat.zero_lt_succ M)
        have hy0' : y % R < H := by simpa [lane_zero] using hyl 0 (Nat.zero_lt_succ M)
        have hbit : H ≤ (x ||| g) % R := by
          rw [hor_mod, hg0']
          have : (x % R ||| H).testBit (L - 1) = true := by rw [Nat.testBit_or, Nat.testBit_two_pow]; simp
          by_contra hlt
          have h0 := Nat.testBit_lt_two_pow (show (x % R ||| H) < 2 ^ (L - 1) by lia)
          rw [this] at h0; simp at h0
        have h1 := Nat.div_add_mod y R
        have h2 := Nat.div_add_mod (x ||| g) R
        rw [hor_div] at h2
        have hmul : R * (y / R) ≤ R * ((x / R) ||| (g / R)) := Nat.mul_le_mul_left R hih
        lia
    have hor_H : ∀ z < H, z ||| H = z + H := fun z hz =>
      (add_two_pow_eq_or (Nat.testBit_lt_two_pow hz)).symm
    have hsub_split : ∀ A B, B % R ≤ A % R → B / R ≤ A / R →
        (A - B) % R = A % R - B % R ∧ (A - B) / R = A / R - B / R := by
      intro A B hm hd
      have hA := Nat.div_add_mod A R
      have hB := Nat.div_add_mod B R
      have hdiff : A - B = (A % R - B % R) + R * (A / R - B / R) := by
        have : A = B + ((A % R - B % R) + R * (A / R - B / R)) := by
          have h1 : R * (B / R) + R * (A / R - B / R) = R * (A / R) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hd]
          lia
        lia
      have hlt : A % R - B % R < R := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt A hRpos)
      exact ⟨by rw [hdiff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt],
             by rw [hdiff, Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt hlt, Nat.zero_add]⟩
    set d1 := (pos ||| gM) - neg
    set d2 := (neg ||| gM) - pos
    have hd1_m : neg % R ≤ (pos ||| gM) % R := by rw [hor_mod, hg0, hor_H _ ha]; lia
    have hd1_d : neg / R ≤ (pos ||| gM) / R := by
      rw [hor_div]
      exact hle_or N (pos / R) (neg / R) (gM / R) (hdiv_lt pos hp) (hdiv_lt neg hn) (hdiv_lt gM hg)
        (fun u hu => by rw [← lane_succ]; exact hnl (u + 1) (by lia))
        (fun u hu => by rw [← lane_succ]; exact hgl (u + 1) (by lia))
    obtain ⟨hd1_mod, hd1_div⟩ := hsub_split (pos ||| gM) neg hd1_m hd1_d
    rw [hor_mod, hg0, hor_H _ ha] at hd1_mod
    rw [hor_div] at hd1_div
    have hd2_m : pos % R ≤ (neg ||| gM) % R := by rw [hor_mod, hg0, hor_H _ hb]; lia
    have hd2_d : pos / R ≤ (neg ||| gM) / R := by
      rw [hor_div]
      exact hle_or N (neg / R) (pos / R) (gM / R) (hdiv_lt neg hn) (hdiv_lt pos hp) (hdiv_lt gM hg)
        (fun u hu => by rw [← lane_succ]; exact hpl (u + 1) (by lia))
        (fun u hu => by rw [← lane_succ]; exact hgl (u + 1) (by lia))
    obtain ⟨hd2_mod, hd2_div⟩ := hsub_split (neg ||| gM) pos hd2_m hd2_d
    rw [hor_mod, hg0, hor_H _ hb] at hd2_mod
    rw [hor_div] at hd2_div
    set geBits := d1 &&& gM
    have hge_mod : geBits % R = if neg % R ≤ pos % R then H else 0 := by
      rw [hand_mod, hd1_mod, hg0]
      by_cases hle : neg % R ≤ pos % R
      · simp only [hle, ↓reduceIte]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        by_cases hi : L - 1 = i
        · subst hi
          have hbit : (pos % R + H - neg % R).testBit (L - 1) = true := by
            have hgeH : H ≤ pos % R + H - neg % R := by lia
            have hlt2H : pos % R + H - neg % R < 2 * H := by lia
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv1 : (pos % R + H - neg % R) / H = 1 := by
              have h1 : 1 ≤ (pos % R + H - neg % R) / H := (Nat.le_div_iff_mul_le hHpos).mpr (by simpa using hgeH)
              have h2 : (pos % R + H - neg % R) / H < 2 := (Nat.div_lt_iff_lt_mul hHpos).mpr (by lia)
              lia
            rw [show (2 ^ (L - 1) : ℕ) = H from rfl, hdiv1]; decide
          simp [hbit]
        · simp [hi]
      · simp only [hle, ↓reduceIte]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : L - 1 = i
        · subst hi
          have hltH : pos % R + H - neg % R < H := by lia
          simp [Nat.testBit_lt_two_pow hltH]
        · simp [hi]
    have hge_div : geBits / R = (d1 / R) &&& (gM / R) := hand_div d1 gM
    have hge_sh_mod : (geBits >>> (L - 1)) % R = if neg % R ≤ pos % R then 1 else 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.add_zero, show 0 < L by lia, decide_true, Bool.true_and]
        have h1 : geBits.testBit (L - 1) = (geBits % R).testBit (L - 1) := by
          rw [Nat.testBit_mod_two_pow]; simp [show L - 1 < L by lia]
        rw [h1, hge_mod]
        by_cases hle : neg % R ≤ pos % R
        · simp only [hle, ↓reduceIte, H, Nat.testBit_two_pow]; decide
        · simp [hle]
      · have h1tb : (1 : ℕ).testBit i = false := by
          rw [Bool.eq_false_iff]; simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hi0]
        by_cases hi : i < L
        · simp only [hi, decide_true, Bool.true_and]
          have hbit0 : gM.testBit (L - 1 + i) = false := by
            have hlt1 : i - 1 < L := by lia
            have h1 : gM.testBit (L - 1 + i) = (lane L 1 gM).testBit (i - 1) := by
              rw [lane_testBit L 1 gM (i - 1) hlt1]; congr 1; lia
            rw [h1]
            by_cases hN : 1 < N + 1
            · rw [hgl 1 hN, Nat.testBit_two_pow]; simp [show L - 1 ≠ i - 1 by lia]
            · rw [lane_eq_zero_of_lt hg (by lia)]; simp
          have hgb0 : geBits.testBit (L - 1 + i) = false := by
            simp [geBits, Nat.testBit_and, hbit0]
          rw [hgb0]
          by_cases hle : neg % R ≤ pos % R
          · simp only [hle, ↓reduceIte, h1tb]
          · simp only [hle, ↓reduceIte, Nat.zero_testBit]
        · simp only [hi, decide_false, Bool.false_and]
          by_cases hle : neg % R ≤ pos % R
          · simp only [hle, ↓reduceIte, h1tb]
          · simp only [hle, ↓reduceIte, Nat.zero_testBit]
    have hge_sh_div : (geBits >>> (L - 1)) / R = (geBits / R) >>> (L - 1) := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_comm]
    set geMask := geBits - (geBits >>> (L - 1))
    have hgm_m : (geBits >>> (L - 1)) % R ≤ geBits % R := by
      rw [hge_sh_mod, hge_mod]; split <;> lia
    have hgm_d : (geBits >>> (L - 1)) / R ≤ geBits / R := by
      rw [hge_sh_div, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    obtain ⟨hgm_mod, hgm_div⟩ := hsub_split geBits (geBits >>> (L - 1)) hgm_m hgm_d
    rw [hge_mod, hge_sh_mod] at hgm_mod
    rw [hge_sh_div, hge_div] at hgm_div
    set res := absDiffSWAR L gM pM pos neg
    have hres_div : res / R = absDiffSWAR L (gM / R) (pM / R) (pos / R) (neg / R) := by
      dsimp only [res, absDiffSWAR]
      rw [hor_div, hand_div, hand_div, hxor_div, hxor_div, hxor_div]
      change (((d1 / R) ^^^ (gM / R)) &&& (geMask / R)) ||| (((d2 / R) ^^^ (gM / R)) &&& ((pM / R) ^^^ (geMask / R))) = _
      rw [hd1_div, hd2_div, hgm_div, hd1_div]
    have hres_mod : res % R = Int.natAbs ((pos % R : ℤ) - (neg % R : ℤ)) := by
      dsimp only [res, absDiffSWAR]
      rw [hor_mod, hand_mod, hand_mod, hxor_mod, hxor_mod, hxor_mod]
      change (((d1 % R) ^^^ (gM % R)) &&& (geMask % R)) ||| (((d2 % R) ^^^ (gM % R)) &&& ((pM % R) ^^^ (geMask % R))) = _
      rw [hd1_mod, hd2_mod, hg0, hp0, hgm_mod]
      have hxor_H : ∀ z < H, (z + H) ^^^ H = z := fun z hz => by
        rw [← hor_H z hz]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hi : L - 1 = i
        · subst hi; simp [Nat.testBit_lt_two_pow hz]
        · simp [hi]
      have hand_H1 : ∀ z < H, z &&& (H - 1) = z := fun z hz => by
        have := land_two_pow_sub_one z (L - 1)
        rw [Nat.shiftLeft_eq, Nat.one_mul] at this
        rw [this, Nat.mod_eq_of_lt hz]
      have hxor_self : (H - 1) ^^^ (H - 1) = 0 := Nat.xor_self _
      by_cases hle : neg % R ≤ pos % R
      · simp only [hle, ↓reduceIte, hxor_self, Nat.and_zero, Nat.or_zero]
        have hdiff : pos % R + H - neg % R = (pos % R - neg % R) + H := by lia
        rw [hdiff, hxor_H _ (by lia), hand_H1 _ (by lia)]
        have hcast : ((pos % R : ℤ) - (neg % R : ℤ)) = ((pos % R - neg % R : ℕ) : ℤ) := by lia
        rw [hcast, Int.natAbs_natCast]
      · simp only [hle, ↓reduceIte, Nat.sub_zero, Nat.and_zero, Nat.zero_or, Nat.xor_zero]
        have hdiff : neg % R + H - pos % R = (neg % R - pos % R) + H := by lia
        rw [hdiff, hxor_H _ (by lia), hand_H1 _ (by lia)]
        have hcast : ((pos % R : ℤ) - (neg % R : ℤ)) = -((neg % R - pos % R : ℕ) : ℤ) := by lia
        rw [hcast, Int.natAbs_neg, Int.natAbs_natCast]
    refine ⟨?_, ?_⟩
    · have hdm := Nat.div_add_mod res R
      rw [hpow, ← hdm, hres_div]
      have hlt_m : res % R < R := Nat.mod_lt res hRpos
      have : R * absDiffSWAR L (gM / R) (pM / R) (pos / R) (neg / R) + R ≤ R * 2 ^ (L * N) := by
        calc R * absDiffSWAR L (gM / R) (pM / R) (pos / R) (neg / R) + R
            = R * (absDiffSWAR L (gM / R) (pM / R) (pos / R) (neg / R) + 1) := by ring
          _ ≤ R * 2 ^ (L * N) := Nat.mul_le_mul_left R ih_lt
      lia
    · intro u hu
      cases u with
      | zero => rw [lane_zero, lane_zero, lane_zero]; exact hres_mod
      | succ u' =>
        rw [lane_succ, lane_succ, lane_succ, hres_div]
        exact ih_ln u' (by lia)

/-! ## 3. Exact Kronecker `dotSWAR` & Tensor Product Soundness -/

private lemma radix_decomp (L : ℕ) :
    ∀ (N x : ℕ), x < 2 ^ (L * N) →
      x = ∑ u ∈ Finset.range N, lane L u x * (2 ^ L) ^ u
  | 0, x, hx => by
    simp only [Nat.mul_zero, Nat.pow_zero] at hx; simp [show x = 0 by lia]
  | N + 1, x, hx => by
    have hpow : 2 ^ (L * (N + 1)) = 2 ^ L * 2 ^ (L * N) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have hx' : x / 2 ^ L < 2 ^ (L * N) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L), Nat.mul_comm, ← hpow]; exact hx
    have ih := radix_decomp L N (x / 2 ^ L) hx'
    rw [Finset.sum_range_succ']
    simp only [Nat.pow_zero, Nat.mul_one, lane_zero]
    have hshift : (∑ k ∈ Finset.range N, lane L (k + 1) x * (2 ^ L) ^ (k + 1)) =
        2 ^ L * (x / 2 ^ L) := by
      rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _; rw [lane_succ, Nat.pow_succ]; ring
    rw [hshift]
    exact (Nat.div_add_mod x (2 ^ L)).symm

private lemma sum_radix_lt {R : ℕ} (hR : 0 < R) :
    ∀ (k : ℕ) (f : ℕ → ℕ), (∀ s < k, f s < R) →
      (∑ s ∈ Finset.range k, f s * R ^ s) < R ^ k
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    rw [Finset.sum_range_succ, Nat.pow_succ]
    have h1 := sum_radix_lt hR k f (fun s hs => hf s (by lia))
    have h2 : f k + 1 ≤ R := hf k (by lia)
    calc (∑ s ∈ Finset.range k, f s * R ^ s) + f k * R ^ k
        < R ^ k + f k * R ^ k := Nat.add_lt_add_right h1 _
      _ = (f k + 1) * R ^ k := by ring
      _ ≤ R * R ^ k := Nat.mul_le_mul_right _ h2
      _ = R ^ k * R := Nat.mul_comm _ _

private lemma lane_radix_sum (L : ℕ) :
    ∀ (M : ℕ) (g : ℕ → ℕ) (k : ℕ), k < M → (∀ s < M, g s < 2 ^ L) →
      lane L k (∑ s ∈ Finset.range M, g s * (2 ^ L) ^ s) = g k
  | 0, _, _, hk, _ => by lia
  | M + 1, g, k, hk, hg => by
    have hRpos : 0 < 2 ^ L := Nat.two_pow_pos L
    rw [Finset.sum_range_succ']
    have hs : (∑ s ∈ Finset.range M, g (s + 1) * (2 ^ L) ^ (s + 1)) =
        2 ^ L * (∑ s ∈ Finset.range M, g (s + 1) * (2 ^ L) ^ s) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; rw [Nat.pow_succ]; ring
    rw [hs, Nat.pow_zero, Nat.mul_one]
    cases k with
    | zero =>
      rw [lane_zero, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0 (Nat.zero_lt_succ M))]
    | succ k' =>
      rw [lane_succ, Nat.add_comm, Nat.add_mul_div_left _ _ hRpos,
          Nat.div_eq_of_lt (hg 0 (Nat.zero_lt_succ M)), Nat.zero_add]
      exact lane_radix_sum L M (fun s => g (s + 1)) k' (by lia) (fun s hs => hg (s + 1) (by lia))

private lemma dotSWAR_eq_sum {L N a wRev : ℕ} (hN : 1 ≤ N)
    (ha : a < 2 ^ (L * N)) (hw : wRev < 2 ^ (L * N))
    (hslice : ∀ s < N, (∑ u ∈ Finset.range N,
      if u ≤ s then lane L u a * lane L (s - u) wRev else 0) < 2 ^ L) :
    dotSWAR (L * (N - 1)) ((1 <<< L) - 1) a wRev =
      ∑ u ∈ Finset.range N, lane L u a * lane L (N - 1 - u) wRev := by
  set R := 2 ^ L
  have hRpos : 0 < R := Nat.two_pow_pos L
  have hdot : dotSWAR (L * (N - 1)) ((1 <<< L) - 1) a wRev = ((a * wRev) / R ^ (N - 1)) % R := by
    unfold dotSWAR
    rw [land_two_pow_sub_one, Nat.shiftRight_eq_div_pow, ← Nat.pow_mul]
  rw [hdot]
  have ha_eq := radix_decomp L N a ha
  have hw_eq := radix_decomp L N wRev hw
  set P := (Finset.range N) ×ˢ (Finset.range N)
  have hmul : a * wRev = ∑ p ∈ P, (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2) := by
    conv_lhs => rw [ha_eq, hw_eq]
    rw [Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    rw [Nat.pow_add]; ring
  set C : ℕ → ℕ := fun s => ∑ u ∈ Finset.range N, if u ≤ s then lane L u a * lane L (s - u) wRev else 0
  have hfiber : ∀ s < N,
      (∑ p ∈ P.filter (fun p => p.1 + p.2 = s), (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2)) =
      C s * R ^ s := by
    intro s hs
    have hcongr : (∑ p ∈ P.filter (fun p => p.1 + p.2 = s), (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2)) =
        (∑ p ∈ P.filter (fun p => p.1 + p.2 = s), lane L p.1 a * lane L p.2 wRev) * R ^ s := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr]; congr 1
    symm
    rw [show C s = ∑ u ∈ (Finset.range N).filter (fun u => u ≤ s), lane L u a * lane L (s - u) wRev by
      simp [C, Finset.sum_filter]]
    refine Finset.sum_bij (fun u _ => (u, s - u)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hu.1, by lia⟩, by lia⟩
    · intro u1 _ u2 _ h; exact congrArg Prod.fst h
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1.1, by lia⟩,
        Prod.ext rfl (by lia)⟩
    · intro u _; rfl
  set Plo := P.filter (fun p => p.1 + p.2 < N - 1)
  set Pmid := P.filter (fun p => p.1 + p.2 = N - 1)
  set Phi := P.filter (fun p => N ≤ p.1 + p.2)
  have hpart : P = Plo ∪ Pmid ∪ Phi := by
    ext p; simp only [Plo, Pmid, Phi, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; by_cases h1 : p.1 + p.2 < N - 1
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : p.1 + p.2 = N - 1
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        · exact Or.inr ⟨hp, by lia⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint Plo Pmid := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by lia)
  have hd2 : Disjoint (Plo ∪ Pmid) Phi := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by lia),
           Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by lia)⟩
  rw [hmul, hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hlo_eq : (∑ p ∈ Plo, (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2)) =
      ∑ s ∈ Finset.range (N - 1), C s * R ^ s := by
    have hfb := Finset.sum_fiberwise_of_maps_to (s := Plo) (t := Finset.range (N - 1))
      (g := fun (p : ℕ × ℕ) => p.1 + p.2)
      (f := fun (p : ℕ × ℕ) => (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2))
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    rw [← hfb]
    apply Finset.sum_congr rfl
    intro s hs
    have hsN : s < N := by have := Finset.mem_range.mp hs; lia
    have hf : Plo.filter (fun p => p.1 + p.2 = s) = P.filter (fun p => p.1 + p.2 = s) := by
      ext p; simp only [Plo, Finset.mem_filter]; constructor
      · rintro ⟨⟨hp, _⟩, heq⟩; exact ⟨hp, heq⟩
      · rintro ⟨hp, heq⟩; exact ⟨⟨hp, by have := Finset.mem_range.mp hs; lia⟩, heq⟩
    rw [hf, hfiber s hsN]
  have hlo_lt : (∑ p ∈ Plo, (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2)) < R ^ (N - 1) := by
    rw [hlo_eq]; exact sum_radix_lt hRpos (N - 1) C (fun s hs => hslice s (by lia))
  have hmid_eq : (∑ p ∈ Pmid, (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2)) =
      C (N - 1) * R ^ (N - 1) := hfiber (N - 1) (by lia)
  set Q := ∑ p ∈ Phi, (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2 - N)
  have hhi_eq : (∑ p ∈ Phi, (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2)) =
      R ^ (N - 1) * (R * Q) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    have hge : N ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
    have hpow : R ^ (p.1 + p.2) = R ^ (N - 1) * (R * R ^ (p.1 + p.2 - N)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; lia
    rw [hpow]; ring
  rw [hmid_eq, hhi_eq]
  set Lo := ∑ p ∈ Plo, (lane L p.1 a * lane L p.2 wRev) * R ^ (p.1 + p.2)
  have hrearr : Lo + C (N - 1) * R ^ (N - 1) + R ^ (N - 1) * (R * Q) =
      Lo + R ^ (N - 1) * (C (N - 1) + R * Q) := by ring
  rw [hrearr, Nat.add_mul_div_left _ _ (Nat.pow_pos hRpos), Nat.div_eq_of_lt hlo_lt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hslice (N - 1) (by lia))]
  apply Finset.sum_congr rfl; intro u hu
  have hule : u ≤ N - 1 := by have := Finset.mem_range.mp hu; lia
  simp [hule]

private lemma tensorProd_lane {L N1 N2 A B : ℕ}
    (hA : A < 2 ^ (L * N1)) (hB : B < 2 ^ ((L * N1) * N2))
    (hprod : ∀ i < N1, ∀ j < N2, lane L i A * lane (L * N1) j B < 2 ^ L) :
    A * B < 2 ^ (L * (N1 * N2)) ∧
    ∀ i < N1, ∀ j < N2, lane L (N1 * j + i) (A * B) = lane L i A * lane (L * N1) j B := by
  set R := 2 ^ L
  have hRpos : 0 < R := Nat.two_pow_pos L
  have hA_eq := radix_decomp L N1 A hA
  have hB_eq := radix_decomp (L * N1) N2 B hB
  set f : ℕ → ℕ := fun k => lane L (k % N1) A * lane (L * N1) (k / N1) B
  have hAB : A * B = ∑ k ∈ Finset.range (N1 * N2), f k * R ^ k := by
    by_cases hN1 : N1 = 0
    · subst hN1; simp only [Nat.mul_zero, Nat.pow_zero] at hA; simp [show A = 0 by lia]
    have hN1pos : 0 < N1 := Nat.pos_of_ne_zero hN1
    conv_lhs => rw [hA_eq, hB_eq]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => N1 * p.1 + p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_range]
      have : N1 * p.1 + p.2 < N1 * (p.1 + 1) := by rw [Nat.mul_add, Nat.mul_one]; lia
      exact lt_of_lt_of_le this (Nat.mul_le_mul_left N1 hp.1)
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
      have hq : p1.1 = p2.1 := by
        have h1 : (N1 * p1.1 + p1.2) / N1 = p1.1 := by
          rw [Nat.mul_add_div hN1pos, Nat.div_eq_of_lt hp1.2, Nat.add_zero]
        have h2 : (N1 * p2.1 + p2.2) / N1 = p2.1 := by
          rw [Nat.mul_add_div hN1pos, Nat.div_eq_of_lt hp2.2, Nat.add_zero]
        rw [← h1, ← h2, heq]
      have hr : p1.2 = p2.2 := by rw [hq] at heq; lia
      exact Prod.ext hq hr
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(k / N1, k % N1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt k hN1pos)⟩,
        Nat.div_add_mod k N1⟩
      rw [Nat.div_lt_iff_lt_mul hN1pos, Nat.mul_comm]; exact hk
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have hm : (N1 * p.1 + p.2) % N1 = p.2 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
      have hd : (N1 * p.1 + p.2) / N1 = p.1 := by rw [Nat.mul_add_div hN1pos, Nat.div_eq_of_lt hp.2, Nat.add_zero]
      simp only [f, hm, hd]
      have hpow : (2 ^ (L * N1)) ^ p.1 = R ^ (N1 * p.1) := by
        simp only [R, ← Nat.pow_mul]; congr 1; ring
      rw [hpow, Nat.pow_add]; ring
  have hf_lt : ∀ k < N1 * N2, f k < R := by
    intro k hk
    have hN1 : 0 < N1 := Nat.pos_of_ne_zero (fun h => by subst h; simp at hk)
    exact hprod (k % N1) (Nat.mod_lt k hN1) (k / N1) (by rw [Nat.div_lt_iff_lt_mul hN1, Nat.mul_comm]; exact hk)
  refine ⟨?_, ?_⟩
  · rw [hAB, Nat.pow_mul]; exact sum_radix_lt hRpos (N1 * N2) f hf_lt
  · intro i hi j hj
    have hpos : 0 < N1 := by lia
    set idx := N1 * j + i
    have hidx : idx < N1 * N2 := by
      have : N1 * j + i < N1 * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]; lia
      exact lt_of_lt_of_le this (Nat.mul_le_mul_left N1 hj)
    rw [hAB, lane_radix_sum L (N1 * N2) f idx hidx hf_lt]
    simp only [f, idx]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.add_zero]

/-! ## 4. Prime Block Sets, Totients, Weights & Rosser Recursion -/

private def maskToSet (blk : List (ℕ × ℕ)) (u : ℕ) : Finset ℕ :=
  ((List.range blk.length).filter (fun i => u.testBit i)).map (fun i => (blk.getD i (0, 0)).1) |>.toFinset

private def blkPrimes (blk : List (ℕ × ℕ)) : Finset ℕ :=
  (blk.map Prod.fst).toFinset

private lemma mem_maskToSet_iff {blk : List (ℕ × ℕ)} (u p : ℕ) :
    p ∈ maskToSet blk u ↔ ∃ i < blk.length, u.testBit i = true ∧ (blk.getD i (0, 0)).1 = p := by
  simp [maskToSet, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, htb⟩, hp⟩; exact ⟨i, hi, htb, hp⟩
  · rintro ⟨i, hi, htb, hp⟩; exact ⟨i, ⟨hi, htb⟩, hp⟩

private lemma maskToSet_subset_blkPrimes (blk : List (ℕ × ℕ)) (u : ℕ) :
    maskToSet blk u ⊆ blkPrimes blk := by
  intro p hp
  simp only [maskToSet, blkPrimes, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range] at hp ⊢
  rcases hp with ⟨i, ⟨hi, _⟩, rfl⟩
  refine ⟨blk.getD i (0, 0), ?_, rfl⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma maskToSet_zero (blk : List (ℕ × ℕ)) : maskToSet blk 0 = ∅ := by
  ext p; simp [maskToSet]

private lemma blk_getD_eq_map {blk : List (ℕ × ℕ)} {k : ℕ} (hk : k < blk.length) :
    (blk.map Prod.fst)[k]'(by simp [hk]) = (blk.getD k (0, 0)).1 := by
  rw [List.getElem_map, List.getD_eq_getElem _ _ hk]

private lemma maskToSet_inj {blk : List (ℕ × ℕ)} (hnodup : (blk.map Prod.fst).Nodup)
    {u1 u2 : ℕ} (h1 : u1 < 2 ^ blk.length) (h2 : u2 < 2 ^ blk.length)
    (heq : maskToSet blk u1 = maskToSet blk u2) : u1 = u2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < blk.length
  · have hiff : u1.testBit i = true ↔ u2.testBit i = true := by
      have hmem : ∀ u, (blk.getD i (0, 0)).1 ∈ maskToSet blk u ↔ u.testBit i = true := by
        intro u
        rw [mem_maskToSet_iff]
        constructor
        · rintro ⟨j, hj, htb, hp⟩
          have heq' : (blk.map Prod.fst)[j]'(by simp [hj]) = (blk.map Prod.fst)[i]'(by simp [hi]) := by
            rw [blk_getD_eq_map hj, blk_getD_eq_map hi, hp]
          have hij : j = i := (List.Nodup.getElem_inj_iff hnodup).mp heq'
          rwa [← hij]
        · intro htb; exact ⟨i, hi, htb, rfl⟩
      rw [← hmem u1, ← hmem u2, heq]
    cases hu1 : u1.testBit i <;> cases hu2 : u2.testBit i <;> simp_all
  · rw [testBit_eq_false_of_lt h1 (Nat.le_of_not_lt hi),
        testBit_eq_false_of_lt h2 (Nat.le_of_not_lt hi)]

private lemma maskToSet_surj {blk : List (ℕ × ℕ)} (_hnodup : (blk.map Prod.fst).Nodup)
    {D : Finset ℕ} (hD : D ⊆ blkPrimes blk) :
    ∃ u < 2 ^ blk.length, maskToSet blk u = D := by
  set u := ∑ i ∈ (Finset.range blk.length).filter (fun i => (blk.getD i (0, 0)).1 ∈ D), 2 ^ i
  have hu_tb : ∀ i, u.testBit i = decide (i < blk.length ∧ (blk.getD i (0, 0)).1 ∈ D) := by
    have hgen : ∀ (S : Finset ℕ) (i : ℕ), (∑ j ∈ S, 2 ^ j).testBit i = decide (i ∈ S) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro i; simp
      | insert a s ha ih =>
        intro i
        rw [Finset.sum_insert ha]
        have hdisj : 2 ^ a &&& (∑ j ∈ s, 2 ^ j) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, Nat.testBit_two_pow, ih, Nat.zero_testBit]
          by_cases hka : a = k
          · subst hka; simp [ha]
          · simp [hka]
        rw [(nat_or_eq_add hdisj).symm, Nat.testBit_or, Nat.testBit_two_pow, ih]
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia, Ne.symm hia]
    intro i; rw [hgen]; simp
  have hu_lt : u < 2 ^ blk.length := by
    apply Nat.lt_pow_two_of_testBit; intro i hi
    rw [hu_tb i]; simp [show ¬(i < blk.length) by lia]
  refine ⟨u, hu_lt, ?_⟩
  ext p
  rw [mem_maskToSet_iff]
  constructor
  · rintro ⟨i, hi, htb, rfl⟩
    rw [hu_tb i] at htb; simp at htb; exact htb.2
  · intro hp
    have hpB := hD hp
    simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hpB
    rcases hpB with ⟨⟨q, cost⟩, hmem, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    refine ⟨i, hi, ?_, ?_⟩
    · rw [hu_tb i, List.getD_eq_getElem _ _ hi, hget]; simp [hi, hp]
    · rw [List.getD_eq_getElem _ _ hi, hget]

private lemma maskToSet_subset_iff {blk : List (ℕ × ℕ)} (hnodup : (blk.map Prod.fst).Nodup)
    {u c : ℕ} (_hu : u < 2 ^ blk.length) (_hc : c < 2 ^ blk.length) :
    maskToSet blk u ⊆ maskToSet blk c ↔ ∀ b < blk.length, u.testBit b = true → c.testBit b = true := by
  have hmem : ∀ i < blk.length, ∀ w, (blk.getD i (0, 0)).1 ∈ maskToSet blk w ↔ w.testBit i = true := by
    intro i hi w
    rw [mem_maskToSet_iff]
    constructor
    · rintro ⟨j, hj, htb, hp⟩
      have heq' : (blk.map Prod.fst)[j]'(by simp [hj]) = (blk.map Prod.fst)[i]'(by simp [hi]) := by
        rw [blk_getD_eq_map hj, blk_getD_eq_map hi, hp]
      have hij : j = i := (List.Nodup.getElem_inj_iff hnodup).mp heq'
      rwa [← hij]
    · intro htb; exact ⟨i, hi, htb, rfl⟩
  constructor
  · intro hsub b hb hub
    exact (hmem b hb c).mp (hsub ((hmem b hb u).mpr hub))
  · intro hbits p hp
    rw [mem_maskToSet_iff] at hp ⊢
    rcases hp with ⟨i, hi, hub, rfl⟩
    exact ⟨i, hi, hbits i hi hub, rfl⟩

private lemma getD_append_left {α : Type} (l1 l2 : List α) {i : ℕ} (hi : i < l1.length) (d : α) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; lia), List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]

private lemma getD_append_right {α : Type} (l1 l2 : List α) {i : ℕ} (hge : l1.length ≤ i) (hi : i - l1.length < l2.length) (d : α) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  rw [List.getD_eq_getElem _ _ (by simp; lia), List.getD_eq_getElem _ _ hi, List.getElem_append_right hge]

private lemma maskToSet_concat (blk : List (ℕ × ℕ)) (q cost : ℕ) (u : ℕ) (hu : u < 2 ^ (blk.length + 1)) :
    maskToSet (blk ++ [(q, cost)]) u =
      if u < 2 ^ blk.length then maskToSet blk u
      else insert q (maskToSet blk (u - 2 ^ blk.length)) := by
  have hlen : (blk ++ [(q, cost)]).length = blk.length + 1 := by simp
  by_cases hlt : u < 2 ^ blk.length
  · simp only [hlt, ↓reduceIte]
    ext p
    simp only [maskToSet, hlen, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, htb⟩, rfl⟩
      have hi' : i < blk.length := by
        by_contra hge
        have : u.testBit i = false := testBit_eq_false_of_lt hlt (Nat.le_of_not_lt hge)
        simp [this] at htb
      refine ⟨i, ⟨hi', htb⟩, ?_⟩
      rw [getD_append_left blk [(q, cost)] hi']
    · rintro ⟨i, ⟨hi, htb⟩, rfl⟩
      refine ⟨i, ⟨by lia, htb⟩, ?_⟩
      rw [getD_append_left blk [(q, cost)] hi]
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ^ blk.length ≤ u := by lia
    set u' := u - 2 ^ blk.length
    have hu' : u' < 2 ^ blk.length := by rw [Nat.pow_succ] at hu; lia
    have hu_eq : u = u' + 2 ^ blk.length := (Nat.sub_add_cancel hge).symm
    have htb_u : ∀ i, u.testBit i = if i < blk.length then u'.testBit i else decide (i = blk.length) := by
      intro i
      have h1 := testBit_add_mul_two_pow (a := u') (b := 1) (k := blk.length) (i := i) hu'
      rw [Nat.one_mul, ← hu_eq] at h1
      rw [h1]
      by_cases hi : i < blk.length
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        by_cases heq : i = blk.length
        · subst heq; simp
        · have hne0 : i - blk.length ≠ 0 := by lia
          have h1tb : (1 : ℕ).testBit (i - blk.length) = false := by
            rw [Bool.eq_false_iff]; simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hne0]
          simp [heq, h1tb]
    ext p
    simp only [maskToSet, hlen, Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, htb⟩, rfl⟩
      rw [htb_u i] at htb
      by_cases hi' : i < blk.length
      · right
        simp only [hi', ↓reduceIte] at htb
        refine ⟨i, ⟨hi', htb⟩, ?_⟩
        rw [getD_append_left blk [(q, cost)] hi']
      · left
        have heq : i = blk.length := by lia
        subst heq
        rw [getD_append_right blk [(q, cost)] (Nat.le_refl _) (by simp)]
        simp
    · rintro (hpq | ⟨i, ⟨hi, htb⟩, rfl⟩)
      · subst hpq
        refine ⟨blk.length, ⟨by lia, ?_⟩, ?_⟩
        · rw [htb_u]; simp
        · rw [getD_append_right blk [(p, cost)] (Nat.le_refl _) (by simp)]; simp
      · refine ⟨i, ⟨by lia, ?_⟩, ?_⟩
        · rw [htb_u]; simp [hi, htb]
        · rw [getD_append_left blk [(q, cost)] hi]

private lemma maskToSet_split (blkLo blkHi : List (ℕ × ℕ)) (uLo uHi : ℕ)
    (huLo : uLo < 2 ^ blkLo.length) (_huHi : uHi < 2 ^ blkHi.length) :
    maskToSet (blkLo ++ blkHi) (2 ^ blkLo.length * uHi + uLo) =
      maskToSet blkLo uLo ∪ maskToSet blkHi uHi := by
  set u := 2 ^ blkLo.length * uHi + uLo
  have htb : ∀ i, u.testBit i = if i < blkLo.length then uLo.testBit i else uHi.testBit (i - blkLo.length) := by
    intro i
    have h1 := testBit_add_mul_two_pow (a := uLo) (b := uHi) (k := blkLo.length) (i := i) huLo
    simpa [u, Nat.add_comm, Nat.mul_comm] using h1
  ext p
  simp only [maskToSet, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
             List.length_append]
  constructor
  · rintro ⟨i, ⟨hi, ht⟩, rfl⟩
    rw [htb i] at ht
    by_cases hiL : i < blkLo.length
    · left
      simp only [hiL, ↓reduceIte] at ht
      refine ⟨i, ⟨hiL, ht⟩, ?_⟩
      rw [getD_append_left blkLo blkHi hiL]
    · right
      simp only [hiL, ↓reduceIte] at ht
      refine ⟨i - blkLo.length, ⟨by lia, ht⟩, ?_⟩
      rw [getD_append_right blkLo blkHi (by lia) (by lia)]
  · rintro (⟨i, ⟨hi, ht⟩, rfl⟩ | ⟨j, ⟨hj, ht⟩, rfl⟩)
    · refine ⟨i, ⟨by lia, ?_⟩, ?_⟩
      · rw [htb i]; simp [hi, ht]
      · rw [getD_append_left blkLo blkHi hi]
    · refine ⟨blkLo.length + j, ⟨by lia, ?_⟩, ?_⟩
      · rw [htb]; simp [ht]
      · rw [getD_append_right blkLo blkHi (by lia) (by lia), Nat.add_sub_cancel_left]

private lemma totient_prod_primes {D : Finset ℕ} (hP : ∀ ℓ ∈ D, Nat.Prime ℓ) :
    Nat.totient (∏ ℓ ∈ D, ℓ) = ∏ ℓ ∈ D, (ℓ - 1) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haP : Nat.Prime a := hP a (Finset.mem_insert_self a s)
    have hsP : ∀ ℓ ∈ s, Nat.Prime ℓ := fun ℓ hℓ => hP ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime a (∏ ℓ ∈ s, ℓ) :=
      Nat.Coprime.prod_right fun ℓ hℓ =>
        (Nat.coprime_primes haP (hsP ℓ hℓ)).mpr (fun heq => ha (heq ▸ hℓ))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
        Nat.totient_prime haP, ih hsP]

private lemma headDegOf_insert {blk : List (ℕ × ℕ)} (hnodup : (blk.map Prod.fst).Nodup)
    {p cost : ℕ} (hmem : (p, cost) ∈ blk) {U : Finset ℕ} (hp : p ∉ U) :
    headDegOf blk (insert p U) = (cost : ℝ) + headDegOf blk U := by
  unfold headDegOf
  rw [Finset.sum_insert hp]
  congr 1
  unfold headCostOf
  have hlook : blk.lookup p = some cost := by
    clear hp U
    induction blk with
    | nil => simp at hmem
    | cons hd tl ih =>
      rcases hd with ⟨q, c⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      simp only [List.lookup]
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq; simp
      · have hne : (p == q) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h; subst h; exact hnodup.1 ⟨(p, cost), htl, rfl⟩
        rw [hne]; exact ih hnodup.2 htl
  simp [hlook]

/-! ## 5. Weight Inequality (`checkHalfWeight_sound`) & Packing (`packHalfRev_lane`) -/

private lemma effInterpWeight_eq_closed (prim : Bool) (σ : ℝ) {U : Finset ℕ}
    (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) :
    let d : ℕ := ∏ ℓ ∈ U, ℓ
    let phi : ℕ := ∏ ℓ ∈ U, (ℓ - 1)
    let cnt : ℕ := ∏ ℓ ∈ U, (ℓ - 2)
    let sp : ℕ := ∏ ℓ ∈ U, (2 * ℓ - 3)
    effInterpWeight prim σ U =
      if !prim then (phi : ℝ) / (d : ℝ) ^ σ
      else (cnt : ℝ) ^ (1 - σ) * (sp : ℝ) ^ σ / (d : ℝ) ^ σ := by
  intro d phi cnt sp
  have hphi_cast : (phi : ℝ) = ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := by
    simp only [phi, Nat.cast_prod]
    apply Finset.prod_congr rfl; intro ℓ hℓ
    have h1 : 1 ≤ ℓ := by have := hU ℓ hℓ; lia
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hd_cast : (d : ℝ) = ∏ ℓ ∈ U, (ℓ : ℝ) := by simp [d]
  have hcnt_cast : (cnt : ℝ) = ∏ ℓ ∈ U, ((ℓ : ℝ) - 2) := by
    simp only [cnt, Nat.cast_prod]
    apply Finset.prod_congr rfl; intro ℓ hℓ
    have h2 : 2 ≤ ℓ := by have := hU ℓ hℓ; lia
    rw [Nat.cast_sub h2]; norm_num
  have hsp_cast : (sp : ℝ) = ∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) := by
    simp only [sp, Nat.cast_prod]
    apply Finset.prod_congr rfl; intro ℓ hℓ
    have h3 : 3 ≤ 2 * ℓ := by have := hU ℓ hℓ; lia
    rw [Nat.cast_sub h3]; push_cast; ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun ℓ hℓ => by have := hU ℓ hℓ; lia)
  have hphi_pos : (0 : ℝ) < (phi : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun ℓ hℓ => by have := hU ℓ hℓ; lia)
  have hcnt_nn : (0 : ℝ) ≤ (cnt : ℝ) := Nat.cast_nonneg _
  have hsp_nn : (0 : ℝ) ≤ (sp : ℝ) := Nat.cast_nonneg _
  cases prim with
  | false =>
    simp only [effInterpWeight, effDiagFactor, effSpaceFactor, Bool.false_eq_true, ↓reduceIte,
               Bool.not_false, Real.one_rpow, mul_one, ← hphi_cast, ← hd_cast]
    rw [Real.div_rpow zero_le_one (le_of_lt hd_pos), Real.one_rpow, mul_one_div]
  | true =>
    simp only [effInterpWeight, effDiagFactor, effSpaceFactor, ↓reduceIte, Bool.not_true,
               Bool.false_eq_true, primDiagFactor, primSpaceFactor, ← hphi_cast]
    have hdiag : (∏ ℓ ∈ U, ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)) = (cnt : ℝ) / (phi : ℝ) := by
      rw [Finset.prod_div_distrib, ← hcnt_cast, ← hphi_cast]
    have hspace : (∏ ℓ ∈ U, (2 * (ℓ : ℝ) - 3) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) =
        (sp : ℝ) / ((d : ℝ) * (phi : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← hsp_cast, ← hd_cast, ← hphi_cast]
    rw [hdiag, hspace, Real.div_rpow hcnt_nn (le_of_lt hphi_pos),
        Real.div_rpow hsp_nn (le_of_lt (mul_pos hd_pos hphi_pos)),
        Real.mul_rpow (le_of_lt hd_pos) (le_of_lt hphi_pos)]
    have hphi_ne : (phi : ℝ) ≠ 0 := ne_of_gt hphi_pos
    have hphi_pow : (phi : ℝ) ^ (1 - σ) * (phi : ℝ) ^ σ = (phi : ℝ) := by
      rw [← Real.rpow_add hphi_pos]; simp
    have hd_pow_ne : (d : ℝ) ^ σ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hd_pos σ)
    have hp1_ne : (phi : ℝ) ^ (1 - σ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hphi_pos _)
    have hp2_ne : (phi : ℝ) ^ σ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hphi_pos _)
    field_simp [hphi_ne, hd_pow_ne, hp1_ne, hp2_ne]
    calc (phi : ℝ) * (cnt : ℝ) ^ (1 - σ) * (sp : ℝ) ^ σ
        = ((phi : ℝ) ^ (1 - σ) * (phi : ℝ) ^ σ) * ((cnt : ℝ) ^ (1 - σ) * (sp : ℝ) ^ σ) := by
            rw [hphi_pow]; ring
      _ = _ := by ring

private lemma effInterpWeight_union (prim : Bool) (σ : ℝ) {U1 U2 : Finset ℕ}
    (hdisj : Disjoint U1 U2) (h1 : ∀ ℓ ∈ U1, 3 ≤ ℓ) (h2 : ∀ ℓ ∈ U2, 3 ≤ ℓ) :
    effInterpWeight prim σ (U1 ∪ U2) = effInterpWeight prim σ U1 * effInterpWeight prim σ U2 := by
  have h12 : ∀ ℓ ∈ U1 ∪ U2, 3 ≤ ℓ := fun ℓ hℓ => by
    rcases Finset.mem_union.mp hℓ with h | h
    · exact h1 ℓ h
    · exact h2 ℓ h
  rw [effInterpWeight_eq_closed prim σ h12, effInterpWeight_eq_closed prim σ h1,
      effInterpWeight_eq_closed prim σ h2]
  simp only [Finset.prod_union hdisj, Nat.cast_mul]
  cases prim with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

private lemma checkHalfWeight_sound (prim : Bool) (sn : ℕ) (hsn : sn ≤ 4) {U : Finset ℕ}
    (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) {w : ℕ}
    (hchk : checkHalfWeight prim sn (∏ ℓ ∈ U, ℓ) (∏ ℓ ∈ U, (ℓ - 1))
      (∏ ℓ ∈ U, (ℓ - 2)) (∏ ℓ ∈ U, (2 * ℓ - 3)) w = true) :
    effInterpWeight prim ((sn : ℝ) / 4) U ≤ (w : ℝ) / (S_HALF : ℝ) := by
  set d : ℕ := ∏ ℓ ∈ U, ℓ
  set phi : ℕ := ∏ ℓ ∈ U, (ℓ - 1)
  set cnt : ℕ := ∏ ℓ ∈ U, (ℓ - 2)
  set sp : ℕ := ∏ ℓ ∈ U, (2 * ℓ - 3)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun ℓ hℓ => by have := hU ℓ hℓ; lia)
  have hS_pos : (0 : ℝ) < (S_HALF : ℝ) := by norm_num [S_HALF]
  rw [effInterpWeight_eq_closed prim ((sn : ℝ) / 4) hU]
  have hsq : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun {a b} ha hb h => by
    nlinarith only [ha, hb, h]
  have hq4 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 4 ≤ b ^ 4 → a ≤ b := fun {a b} ha hb h => by
    have h2 : (a ^ 2) ^ 2 ≤ (b ^ 2) ^ 2 := by linarith only [h]
    exact hsq ha hb (hsq (sq_nonneg a) (sq_nonneg b) h2)
  have hrpow_pow4 : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((1 : ℝ) / 4)) ^ 4 = x := fun hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hrpow_pow4_3 : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((3 : ℝ) / 4)) ^ 4 = x ^ 3 := fun hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num [Real.rpow_natCast]
  have hrpow_pow2 : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((1 : ℝ) / 2)) ^ 2 = x := fun hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  cases prim with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hle_sn : sn = 0 ∨ sn = 1 ∨ sn = 2 ∨ sn = 3 ∨ sn = 4 := by lia
    rcases hle_sn with rfl | rfl | rfl | rfl | rfl
    · simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, beq_self_eq_true] at hchk
      have hnat : S_HALF * phi ≤ w := Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) * (phi : ℝ) ≤ (w : ℝ) := by exact_mod_cast hnat
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero, div_one]
      rw [le_div_iff₀ hS_pos]; linarith only [hr]
    · simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true] at hchk
      have hnat : (S_HALF * phi * (S_HALF * phi)) * (S_HALF * phi * (S_HALF * phi)) ≤ (w * w) * (w * w) * d :=
        Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) ^ 4 * (phi : ℝ) ^ 4 ≤ (w : ℝ) ^ 4 * (d : ℝ) := by
        have h' : ((S_HALF * phi * (S_HALF * phi)) * (S_HALF * phi * (S_HALF * phi)) : ℝ) ≤
            ((w * w) * (w * w) * d : ℝ) := by exact_mod_cast hnat
        linarith only [h']
      simp only [Nat.cast_one]
      apply hq4 (div_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hd_pos _)))
                (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos))
      rw [div_pow, div_pow, hrpow_pow4 (le_of_lt hd_pos), div_le_div_iff₀ hd_pos (pow_pos hS_pos 4)]
      linarith only [hr]
    · simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true] at hchk
      have hnat : (S_HALF * phi) * (S_HALF * phi) ≤ w * w * d := Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) ^ 2 * (phi : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 * (d : ℝ) := by
        have h' : ((S_HALF * phi) * (S_HALF * phi) : ℝ) ≤ (w * w * d : ℝ) := by exact_mod_cast hnat
        linarith only [h']
      have hhalf : ((2 : ℕ) : ℝ) / 4 = (1 : ℝ) / 2 := by norm_num
      rw [hhalf]
      apply hsq (div_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hd_pos _)))
                (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos))
      rw [div_pow, div_pow, hrpow_pow2 (le_of_lt hd_pos), div_le_div_iff₀ hd_pos (pow_pos hS_pos 2)]
      linarith only [hr]
    · simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true] at hchk
      have hnat : (S_HALF * phi * (S_HALF * phi)) * (S_HALF * phi * (S_HALF * phi)) ≤
          (w * w) * (w * w) * (d * d * d) := Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) ^ 4 * (phi : ℝ) ^ 4 ≤ (w : ℝ) ^ 4 * (d : ℝ) ^ 3 := by
        have h' : ((S_HALF * phi * (S_HALF * phi)) * (S_HALF * phi * (S_HALF * phi)) : ℝ) ≤
            ((w * w) * (w * w) * (d * d * d) : ℝ) := by exact_mod_cast hnat
        linarith only [h']
      have h34 : ((3 : ℕ) : ℝ) / 4 = (3 : ℝ) / 4 := by norm_num
      rw [h34]
      apply hq4 (div_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hd_pos _)))
                (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos))
      rw [div_pow, div_pow, hrpow_pow4_3 (le_of_lt hd_pos), div_le_div_iff₀ (pow_pos hd_pos 3) (pow_pos hS_pos 4)]
      linarith only [hr]
    · simp only [checkHalfWeight, Bool.not_false, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true] at hchk
      have hnat : S_HALF * phi ≤ w * d := Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) * (phi : ℝ) ≤ (w : ℝ) * (d : ℝ) := by exact_mod_cast hnat
      have h1 : ((4 : ℕ) : ℝ) / 4 = 1 := by norm_num
      rw [h1, Real.rpow_one, div_le_div_iff₀ hd_pos hS_pos]; linarith only [hr]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcnt_nn : (0 : ℝ) ≤ (cnt : ℝ) := Nat.cast_nonneg _
    have hsp_nn : (0 : ℝ) ≤ (sp : ℝ) := Nat.cast_nonneg _
    have hle_sn : sn = 0 ∨ sn = 1 ∨ sn = 2 ∨ sn = 3 ∨ sn = 4 := by lia
    rcases hle_sn with rfl | rfl | rfl | rfl | rfl
    · simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hchk
      have hnat : S_HALF * cnt ≤ w := Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) * (cnt : ℝ) ≤ (w : ℝ) := by exact_mod_cast hnat
      simp only [Nat.cast_zero, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, div_one]
      rw [le_div_iff₀ hS_pos]; linarith only [hr]
    · simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq] at hchk
      have hnat : S_HALF * S_HALF * (S_HALF * S_HALF) * cnt * cnt * cnt * sp ≤ w * w * (w * w) * d :=
        Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) ^ 4 * ((cnt : ℝ) ^ 3 * (sp : ℝ)) ≤ (w : ℝ) ^ 4 * (d : ℝ) := by
        have h' : ((S_HALF * S_HALF * (S_HALF * S_HALF) * cnt * cnt * cnt * sp : ℕ) : ℝ) ≤
            ((w * w * (w * w) * d : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at h'; linarith only [h']
      have h14 : ((1 : ℕ) : ℝ) / 4 = (1 : ℝ) / 4 := by norm_num
      have h34 : 1 - (1 : ℝ) / 4 = (3 : ℝ) / 4 := by norm_num
      rw [h14, h34]
      apply hq4 (div_nonneg (mul_nonneg (Real.rpow_nonneg hcnt_nn _) (Real.rpow_nonneg hsp_nn _))
                  (le_of_lt (Real.rpow_pos_of_pos hd_pos _)))
                (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos))
      rw [div_pow, div_pow, mul_pow, hrpow_pow4_3 hcnt_nn, hrpow_pow4 hsp_nn,
          hrpow_pow4 (le_of_lt hd_pos), div_le_div_iff₀ hd_pos (pow_pos hS_pos 4)]
      linarith only [hr]
    · simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq] at hchk
      have hnat : S_HALF * S_HALF * cnt * sp ≤ w * w * d := Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) ^ 2 * ((cnt : ℝ) * (sp : ℝ)) ≤ (w : ℝ) ^ 2 * (d : ℝ) := by
        have h' : ((S_HALF * S_HALF * cnt * sp : ℕ) : ℝ) ≤ ((w * w * d : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at h'; linarith only [h']
      have hhalf : ((2 : ℕ) : ℝ) / 4 = (1 : ℝ) / 2 := by norm_num
      have hsub : 1 - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by norm_num
      rw [hhalf, hsub]
      apply hsq (div_nonneg (mul_nonneg (Real.rpow_nonneg hcnt_nn _) (Real.rpow_nonneg hsp_nn _))
                  (le_of_lt (Real.rpow_pos_of_pos hd_pos _)))
                (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos))
      rw [div_pow, div_pow, mul_pow, hrpow_pow2 hcnt_nn, hrpow_pow2 hsp_nn,
          hrpow_pow2 (le_of_lt hd_pos), div_le_div_iff₀ hd_pos (pow_pos hS_pos 2)]
      linarith only [hr]
    · simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq] at hchk
      have hnat : S_HALF * S_HALF * (S_HALF * S_HALF) * cnt * sp * sp * sp ≤ w * w * (w * w) * (d * d * d) :=
        Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) ^ 4 * ((cnt : ℝ) * (sp : ℝ) ^ 3) ≤ (w : ℝ) ^ 4 * (d : ℝ) ^ 3 := by
        have h' : ((S_HALF * S_HALF * (S_HALF * S_HALF) * cnt * sp * sp * sp : ℕ) : ℝ) ≤
            ((w * w * (w * w) * (d * d * d) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at h'; linarith only [h']
      have h34 : ((3 : ℕ) : ℝ) / 4 = (3 : ℝ) / 4 := by norm_num
      have h14 : 1 - (3 : ℝ) / 4 = (1 : ℝ) / 4 := by norm_num
      rw [h34, h14]
      apply hq4 (div_nonneg (mul_nonneg (Real.rpow_nonneg hcnt_nn _) (Real.rpow_nonneg hsp_nn _))
                  (le_of_lt (Real.rpow_pos_of_pos hd_pos _)))
                (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos))
      rw [div_pow, div_pow, mul_pow, hrpow_pow4 hcnt_nn, hrpow_pow4_3 hsp_nn,
          hrpow_pow4_3 (le_of_lt hd_pos), div_le_div_iff₀ (pow_pos hd_pos 3) (pow_pos hS_pos 4)]
      linarith only [hr]
    · simp only [checkHalfWeight, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq] at hchk
      have hnat : S_HALF * sp ≤ w * d := Nat.le_of_ble_eq_true hchk
      have hr : (S_HALF : ℝ) * (sp : ℝ) ≤ (w : ℝ) * (d : ℝ) := by exact_mod_cast hnat
      have h1 : ((4 : ℕ) : ℝ) / 4 = 1 := by norm_num
      rw [h1, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.rpow_one, div_le_div_iff₀ hd_pos hS_pos]
      linarith only [hr]

private def maskDeg (blk : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  ((List.range blk.length).filter (fun i => u.testBit i)).foldl (fun a i => a + (blk.getD i (0, 0)).2) 0

private lemma maskDeg_concat (blk : List (ℕ × ℕ)) (q cost u : ℕ) (hu : u < 2 ^ (blk.length + 1)) :
    maskDeg (blk ++ [(q, cost)]) u =
      if u < 2 ^ blk.length then maskDeg blk u
      else maskDeg blk (u - 2 ^ blk.length) + cost := by
  unfold maskDeg
  simp only [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
             List.filter_cons, List.filter_nil, List.foldl_append]
  have hpref : ∀ (l : List ℕ), (∀ i ∈ l, i < blk.length) →
      l.foldl (fun a i => a + ((blk ++ [(q, cost)]).getD i (0, 0)).2) 0 =
      l.foldl (fun a i => a + (blk.getD i (0, 0)).2) 0 := by
    intro l hl
    suffices ∀ init, l.foldl (fun a i => a + ((blk ++ [(q, cost)]).getD i (0, 0)).2) init =
        l.foldl (fun a i => a + (blk.getD i (0, 0)).2) init from this 0
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro init
      have hx : x < blk.length := hl x List.mem_cons_self
      simp only [List.foldl_cons, getD_append_left blk [(q, cost)] hx]
      exact ih (fun i hi => hl i (List.mem_cons_of_mem x hi)) _
  by_cases hlt : u < 2 ^ blk.length
  · simp only [hlt, ↓reduceIte]
    have htb : u.testBit blk.length = false := Nat.testBit_lt_two_pow hlt
    simp only [htb, Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
    exact hpref _ (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ^ blk.length ≤ u := by lia
    set u' := u - 2 ^ blk.length
    have hu' : u' < 2 ^ blk.length := by rw [Nat.pow_succ] at hu; lia
    have hu_eq : u = u' + 2 ^ blk.length := (Nat.sub_add_cancel hge).symm
    have htb_i : ∀ i < blk.length, u.testBit i = u'.testBit i := by
      intro i hi
      have h1 := testBit_add_mul_two_pow (a := u') (b := 1) (k := blk.length) (i := i) hu'
      rw [Nat.one_mul, ← hu_eq] at h1; simpa [hi] using h1
    have htb_top : u.testBit blk.length = true := by
      have h1 := testBit_add_mul_two_pow (a := u') (b := 1) (k := blk.length) (i := blk.length) hu'
      rw [Nat.one_mul, ← hu_eq] at h1; simp at h1; exact h1
    have hfilt_eq : (List.range blk.length).filter (fun i => u.testBit i) =
        (List.range blk.length).filter (fun i => u'.testBit i) := by
      apply List.filter_congr; intro i hi; exact htb_i i (List.mem_range.mp hi)
    simp only [htb_top, ↓reduceIte, List.foldl_cons, List.foldl_nil, hfilt_eq]
    rw [hpref _ (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1),
        getD_append_right blk [(q, cost)] (Nat.le_refl _) (by simp)]
    simp

private lemma maskDeg_eq_headDegOf (blk : List (ℕ × ℕ)) (hnodup : (blk.map Prod.fst).Nodup)
    (u : ℕ) (hu : u < 2 ^ blk.length) :
    (maskDeg blk u : ℝ) = headDegOf blk (maskToSet blk u) := by
  induction blk using List.reverseRecOn generalizing u with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hu
    have hu0 : u = 0 := by lia
    subst hu0; simp [maskDeg, maskToSet, headDegOf]
  | append_singleton blk hd ih =>
    rcases hd with ⟨q, cost⟩
    simp only [List.length_append, List.length_singleton] at hu
    rw [maskDeg_concat blk q cost u hu, maskToSet_concat blk q cost u hu]
    have hnd_sub : (blk.map Prod.fst).Nodup := by
      simp only [List.map_append, List.map_singleton, List.nodup_append] at hnodup
      exact hnodup.1
    have hq_not_blk : q ∉ blkPrimes blk := by
      simp only [List.map_append, List.map_singleton, List.nodup_append, List.mem_singleton] at hnodup
      intro hmem
      simp only [blkPrimes, List.mem_toFinset] at hmem
      exact hnodup.2.2 q hmem q rfl rfl
    have hcost_eq : ∀ p ∈ blkPrimes blk, headCostOf (blk ++ [(q, cost)]) p = headCostOf blk p := by
      intro p hp
      unfold headCostOf
      have hlook : (blk ++ [(q, cost)]).lookup p = blk.lookup p := by
        simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hp
        rcases hp with ⟨⟨p', c'⟩, hmem, rfl⟩
        clear ih hnodup hq_not_blk hnd_sub hu u
        induction blk with
        | nil => simp at hmem
        | cons x xs ihx =>
          rcases x with ⟨r, rc⟩
          simp only [List.cons_append, List.lookup]
          rcases List.mem_cons.mp hmem with hEq | hxs
          · cases hEq; simp
          · cases (p' == r)
            · exact ihx hxs
            · rfl
      rw [hlook]
    have hdeg_ext : ∀ U ⊆ blkPrimes blk, headDegOf (blk ++ [(q, cost)]) U = headDegOf blk U := by
      intro U hU; unfold headDegOf
      apply Finset.sum_congr rfl; intro p hp; rw [hcost_eq p (hU hp)]
    by_cases hlt : u < 2 ^ blk.length
    · simp only [hlt, ↓reduceIte]
      rw [hdeg_ext _ (maskToSet_subset_blkPrimes blk u)]
      exact ih hnd_sub u hlt
    · simp only [hlt, ↓reduceIte]
      have hu' : u - 2 ^ blk.length < 2 ^ blk.length := by rw [Nat.pow_succ] at hu; lia
      have hq_not_U : q ∉ maskToSet blk (u - 2 ^ blk.length) :=
        fun h => hq_not_blk (maskToSet_subset_blkPrimes blk _ h)
      rw [headDegOf_insert hnodup (List.mem_append_right blk (List.mem_singleton_self (q, cost))) hq_not_U,
          hdeg_ext _ (maskToSet_subset_blkPrimes blk _), Nat.cast_add, ih hnd_sub _ hu', add_comm]

private lemma list_getD_drop {α : Type} (l : List α) (a b : ℕ) (d : α) :
    (l.drop a).getD b d = l.getD (a + b) d := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [List.drop_succ_cons, ih]
      have h : a + 1 + b = (a + b) + 1 := by lia
      rw [h]; rfl

private lemma checkHalfWeightListGo_spec (prim : Bool) (sn maxW : ℕ) :
    ∀ (blk : List (ℕ × ℕ)) (_hnodup : (blk.map Prod.fst).Nodup)
      (d0 phi0 cnt0 sp0 : ℕ) (ws : List ℕ),
      let r := checkHalfWeightListGo prim sn maxW blk.reverse d0 phi0 cnt0 sp0 ws
      r.1 = true →
      ws.length ≥ 2 ^ blk.length ∧
      r.2 = ws.drop (2 ^ blk.length) ∧
      ∀ u < 2 ^ blk.length,
        let w := ws.getD u 0
        checkHalfWeight prim sn
          (d0 * ∏ ℓ ∈ maskToSet blk u, ℓ)
          (phi0 * ∏ ℓ ∈ maskToSet blk u, (ℓ - 1))
          (cnt0 * ∏ ℓ ∈ maskToSet blk u, (ℓ - 2))
          (sp0 * ∏ ℓ ∈ maskToSet blk u, (2 * ℓ - 3)) w = true ∧
        w ≤ maxW := by
  intro blk
  induction blk using List.reverseRecOn with
  | nil =>
    intro _ d0 phi0 cnt0 sp0 ws
    dsimp only
    intro h
    rw [List.reverse_nil] at h
    cases ws with
    | nil => simp [checkHalfWeightListGo] at h
    | cons w rest =>
      simp only [checkHalfWeightListGo, Bool.and_eq_true] at h
      refine ⟨by simp, rfl, fun u hu => ?_⟩
      have hu0 : u = 0 := by simp at hu; lia
      subst hu0
      simpa [maskToSet_zero] using ⟨h.1, Nat.le_of_ble_eq_true h.2⟩
  | append_singleton blk hd ih =>
    rcases hd with ⟨q, cost⟩
    intro hnodup d0 phi0 cnt0 sp0 ws
    dsimp only
    intro h
    have hnd_sub : (blk.map Prod.fst).Nodup := by
      simp only [List.map_append, List.map_singleton, List.nodup_append] at hnodup
      exact hnodup.1
    have hq_not_blk : q ∉ blkPrimes blk := by
      simp only [List.map_append, List.map_singleton, List.nodup_append, List.mem_singleton] at hnodup
      intro hmem; simp only [blkPrimes, List.mem_toFinset] at hmem
      exact hnodup.2.2 q hmem q rfl rfl
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
               checkHalfWeightListGo] at h
    set r0 := checkHalfWeightListGo prim sn maxW blk.reverse d0 phi0 cnt0 sp0 ws
    cases hr0 : r0.1
    · rw [hr0] at h; simp at h
    · rw [hr0] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hlen0, hdrop0, hspec0⟩ := ih hnd_sub d0 phi0 cnt0 sp0 ws hr0
      obtain ⟨hlen1, hdrop1, hspec1⟩ := ih hnd_sub (d0 * q) (phi0 * (q - 1)) (cnt0 * (q - 2)) (sp0 * (2 * q - 3)) r0.2 h
      have hlen_tot : ws.length ≥ 2 ^ (blk ++ [(q, cost)]).length := by
        simp only [List.length_append, List.length_singleton, Nat.pow_succ]
        rw [hdrop0, List.length_drop] at hlen1; lia
      have hdrop_tot : (checkHalfWeightListGo prim sn maxW (blk ++ [(q, cost)]).reverse d0 phi0 cnt0 sp0 ws).2 =
          ws.drop (2 ^ (blk ++ [(q, cost)]).length) := by
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                   checkHalfWeightListGo, show checkHalfWeightListGo prim sn maxW blk.reverse d0 phi0 cnt0 sp0 ws = r0 from rfl,
                   hr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   List.length_append, List.length_singleton, Nat.pow_succ]
        rw [hdrop1, hdrop0, List.drop_drop]; congr 1; ring
      refine ⟨hlen_tot, hdrop_tot, fun u hu => ?_⟩
      simp only [List.length_append, List.length_singleton] at hu
      rw [maskToSet_concat blk q cost u hu]
      by_cases hlt : u < 2 ^ blk.length
      · simp only [hlt, ↓reduceIte]; exact hspec0 u hlt
      · simp only [hlt, ↓reduceIte]
        have hu' : u - 2 ^ blk.length < 2 ^ blk.length := by rw [Nat.pow_succ] at hu; lia
        have hget : r0.2.getD (u - 2 ^ blk.length) 0 = ws.getD u 0 := by
          rw [hdrop0, list_getD_drop, Nat.add_sub_of_le (by lia)]
        have hq_not_U : q ∉ maskToSet blk (u - 2 ^ blk.length) :=
          fun hmem => hq_not_blk (maskToSet_subset_blkPrimes blk _ hmem)
        have h1 := hspec1 (u - 2 ^ blk.length) hu'
        rw [hget] at h1
        rw [Finset.prod_insert hq_not_U, Finset.prod_insert hq_not_U,
            Finset.prod_insert hq_not_U, Finset.prod_insert hq_not_U]
        simpa [Nat.mul_assoc, Nat.mul_left_comm] using h1

private lemma checkHalfWeightList_spec {prim : Bool} {sn maxW : ℕ}
    {blk : List (ℕ × ℕ)} (hnodup : (blk.map Prod.fst).Nodup) {ws : List ℕ}
    (h : checkHalfWeightList prim sn maxW blk ws = true) :
    ws.length = 2 ^ blk.length ∧
    ∀ u < 2 ^ blk.length,
      checkHalfWeight prim sn
        (∏ ℓ ∈ maskToSet blk u, ℓ)
        (∏ ℓ ∈ maskToSet blk u, (ℓ - 1))
        (∏ ℓ ∈ maskToSet blk u, (ℓ - 2))
        (∏ ℓ ∈ maskToSet blk u, (2 * ℓ - 3)) (ws.getD u 0) = true ∧
      ws.getD u 0 ≤ maxW := by
  unfold checkHalfWeightList at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hlen, hdrop, hspec⟩ := checkHalfWeightListGo_spec prim sn maxW blk hnodup 1 1 1 1 ws h.1
  have hlen_eq : ws.length = 2 ^ blk.length := by
    have hempty : ws.drop (2 ^ blk.length) = [] := by rw [← hdrop]; exact h.2
    have hle : ws.length ≤ 2 ^ blk.length := List.drop_eq_nil_iff.mp hempty
    lia
  refine ⟨hlen_eq, fun u hu => ?_⟩
  simpa using hspec u hu

private lemma combine_two_halves {stride d a b : ℕ}
    (ha : a < 2 ^ (stride * 2 ^ d)) (hb : b < 2 ^ (stride * 2 ^ d)) :
    a + (b <<< (stride * 2 ^ d)) < 2 ^ (stride * 2 ^ (d + 1)) ∧
    ∀ j < 2 ^ (d + 1), lane stride j (a + (b <<< (stride * 2 ^ d))) =
      if j < 2 ^ d then lane stride j a else lane stride (j - 2 ^ d) b := by
  rw [Nat.shiftLeft_eq]
  have hpow : 2 ^ (stride * 2 ^ (d + 1)) = 2 ^ (stride * 2 ^ d) * 2 ^ (stride * 2 ^ d) := by
    rw [← Nat.pow_add, Nat.pow_succ]; congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [hpow]
    have h1 : b + 1 ≤ 2 ^ (stride * 2 ^ d) := hb
    calc a + b * 2 ^ (stride * 2 ^ d)
        < 2 ^ (stride * 2 ^ d) + b * 2 ^ (stride * 2 ^ d) := Nat.add_lt_add_right ha _
      _ = (b + 1) * 2 ^ (stride * 2 ^ d) := by ring
      _ ≤ 2 ^ (stride * 2 ^ d) * 2 ^ (stride * 2 ^ d) := Nat.mul_le_mul_right _ h1
  · intro j hj
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < stride
    · rw [lane_testBit stride j _ r hr, testBit_add_mul_two_pow ha]
      by_cases hjd : j < 2 ^ d
      · have hltB : stride * j + r < stride * 2 ^ d := by
          have : stride * j + r < stride * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]; lia
          exact lt_of_lt_of_le this (Nat.mul_le_mul_left stride hjd)
        simp only [hltB, hjd, ↓reduceIte, lane_testBit stride j a r hr]
      · have hge_sj : stride * 2 ^ d ≤ stride * j := Nat.mul_le_mul_left stride (by lia)
        have hgeB : stride * 2 ^ d ≤ stride * j + r := by lia
        simp only [show ¬(stride * j + r < stride * 2 ^ d) by lia, hjd, ↓reduceIte,
                   lane_testBit stride (j - 2 ^ d) b r hr]
        congr 1; rw [Nat.mul_sub]; lia
    · rw [testBit_eq_false_of_lt (lane_lt stride j _) (Nat.le_of_not_lt hr)]
      split <;> exact (testBit_eq_false_of_lt (lane_lt stride _ _) (Nat.le_of_not_lt hr)).symm

private lemma packHalfRevGo_spec (baseStride : ℕ) :
    ∀ (blk : List (ℕ × ℕ)) (dg0 : ℕ) (ws : List ℕ),
      ws.length ≥ 2 ^ blk.length →
      (∀ u < 2 ^ blk.length, ws.getD u 0 < 2 ^ baseStride ∧
        ws.getD u 0 * (dg0 + maskDeg blk u) < 2 ^ baseStride) →
      let r := packHalfRevGo blk.reverse (baseStride <<< (blk.length - 1)) dg0 ws
      r.2.2 = ws.drop (2 ^ blk.length) ∧
      r.1 < 2 ^ (baseStride * 2 ^ blk.length) ∧
      r.2.1 < 2 ^ (baseStride * 2 ^ blk.length) ∧
      (∀ j < 2 ^ blk.length,
        lane baseStride j r.1 = ws.getD ((2 ^ blk.length - 1) - j) 0 ∧
        lane baseStride j r.2.1 = ws.getD ((2 ^ blk.length - 1) - j) 0 * (dg0 + maskDeg blk ((2 ^ blk.length - 1) - j))) := by
  intro blk
  induction blk using List.reverseRecOn with
  | nil =>
    intro dg0 ws hlen hlt
    cases ws with
    | nil => simp at hlen
    | cons w rest =>
      simp only [List.reverse_nil, List.length_nil, Nat.pow_zero, Nat.mul_one, packHalfRevGo]
      have h0 := hlt 0 (by decide)
      simp only [List.getD_cons_zero, maskDeg, List.length_nil, List.range_zero, List.filter_nil,
                 List.foldl_nil, Nat.add_zero] at h0
      refine ⟨rfl, h0.1, h0.2, fun j hj => ?_⟩
      have hj0 : j = 0 := by lia
      subst hj0
      simp [lane_zero, Nat.mod_eq_of_lt h0.1, Nat.mod_eq_of_lt h0.2, maskDeg]
  | append_singleton blk hd ih =>
    rcases hd with ⟨q, cost⟩
    intro dg0 ws hlen hlt
    cases blk with
    | nil =>
      simp only [List.nil_append, List.length_singleton, List.reverse_singleton,
                 Nat.sub_self, Nat.shiftLeft_zero, Nat.pow_one] at hlen hlt ⊢
      cases ws with
      | nil => simp at hlen
      | cons w0 ws1 =>
        cases ws1 with
        | nil => simp at hlen
        | cons w1 rest =>
          simp only [packHalfRevGo, List.drop_succ_cons, List.drop_zero]
          have h0 := hlt 0 (by decide)
          have h1 := hlt 1 (by decide)
          have hm0 : maskDeg [(q, cost)] 0 = 0 := by
            simp [maskDeg]
          have hm1 : maskDeg [(q, cost)] 1 = cost := by
            have ht : (1 : ℕ).testBit 0 = true := by decide
            simp [maskDeg, ht]
          simp only [List.getD_cons_zero, List.getD_cons_succ, hm0, hm1, Nat.add_zero] at h0 h1
          have hcomb1 := combine_two_halves (stride := baseStride) (d := 0) (by simpa using h1.1) (by simpa using h0.1)
          have hcomb2 := combine_two_halves (stride := baseStride) (d := 0) (by simpa using h1.2) (by simpa using h0.2)
          simp only [Nat.pow_zero, Nat.mul_one] at hcomb1 hcomb2
          refine ⟨trivial, hcomb1.1, hcomb2.1, fun j hj => ?_⟩
          have hjc : j = 0 ∨ j = 1 := by lia
          rcases hjc with rfl | rfl
          · have ha := hcomb1.2 0 (by decide); have hb := hcomb2.2 0 (by decide)
            simp only [Nat.lt_one_iff, ↓reduceIte, lane_zero, Nat.mod_eq_of_lt h1.1,
                       Nat.mod_eq_of_lt h1.2] at ha hb
            simpa [hm1, lane_zero] using And.intro ha hb
          · have ha := hcomb1.2 1 (by decide); have hb := hcomb2.2 1 (by decide)
            simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, lane_zero,
                       Nat.mod_eq_of_lt h0.1, Nat.mod_eq_of_lt h0.2] at ha hb
            simpa [hm0, lane_zero] using And.intro ha hb
    | cons b0 brest =>
      set blk' := b0 :: brest
      set d := blk'.length
      have hd_pos : 0 < d := Nat.succ_pos _
      have hlen_app : (blk' ++ [(q, cost)]).length = d + 1 := by simp [d]
      have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; ring
      have hstride_top : baseStride <<< (d + 1 - 1) = baseStride * 2 ^ d := by
        rw [Nat.add_sub_cancel, Nat.shiftLeft_eq]
      have hsh_eq : (baseStride <<< (d + 1 - 1)) / 2 = baseStride <<< (d - 1) := by
        rw [hstride_top]
        have h1 : d = (d - 1) + 1 := by lia
        conv_lhs => rw [h1, Nat.pow_succ]
        rw [← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide), Nat.shiftLeft_eq]
      simp only [hlen_app, List.reverse_append, List.reverse_singleton, List.singleton_append,
                 packHalfRevGo, hsh_eq]
      have hlen0 : ws.length ≥ 2 ^ d := by rw [hlen_app, hpow2] at hlen; lia
      have hlt0 : ∀ u < 2 ^ d, ws.getD u 0 < 2 ^ baseStride ∧
          ws.getD u 0 * (dg0 + maskDeg blk' u) < 2 ^ baseStride := fun u hu => by
        have h := hlt u (by rw [hlen_app, hpow2]; lia)
        rw [maskDeg_concat blk' q cost u (by rw [hpow2]; lia)] at h
        simpa [d, hu] using h
      obtain ⟨hd0_eq, hr0_1, hr0_2, hr0_ln⟩ := ih dg0 ws hlen0 hlt0
      set r0 := packHalfRevGo blk'.reverse (baseStride <<< (d - 1)) dg0 ws
      have hlen1 : r0.2.2.length ≥ 2 ^ d := by
        rw [hd0_eq, List.length_drop]; rw [hlen_app, hpow2] at hlen; lia
      have hlt1 : ∀ u < 2 ^ d, r0.2.2.getD u 0 < 2 ^ baseStride ∧
          r0.2.2.getD u 0 * (dg0 + cost + maskDeg blk' u) < 2 ^ baseStride := fun u hu => by
        have h := hlt (2 ^ d + u) (by rw [hlen_app, hpow2]; lia)
        rw [maskDeg_concat blk' q cost (2 ^ d + u) (by rw [hpow2]; lia)] at h
        dsimp only [d] at h ⊢
        simp only [show ¬(2 ^ blk'.length + u < 2 ^ blk'.length) by lia, ↓reduceIte, Nat.add_sub_cancel_left] at h
        rw [hd0_eq, list_getD_drop]
        exact ⟨h.1, by simpa [Nat.add_assoc, Nat.add_comm cost] using h.2⟩
      obtain ⟨hd1_eq, hr1_1, hr1_2, hr1_ln⟩ := ih (dg0 + cost) r0.2.2 hlen1 hlt1
      set r1 := packHalfRevGo blk'.reverse (baseStride <<< (d - 1)) (dg0 + cost) r0.2.2
      have hcomb1 := combine_two_halves hr1_1 hr0_1
      have hcomb2 := combine_two_halves hr1_2 hr0_2
      rw [hstride_top]
      refine ⟨?_, hcomb1.1, hcomb2.1, fun j hj => ?_⟩
      · rw [hd1_eq, hd0_eq, List.drop_drop, hpow2]
      · rw [hcomb1.2 j hj, hcomb2.2 j hj]
        set u := (2 ^ (d + 1) - 1) - j
        have hu_lt : u < 2 ^ (d + 1) := by have := Nat.two_pow_pos (d + 1); lia
        rw [maskDeg_concat blk' q cost u hu_lt]
        by_cases hjd : j < 2 ^ d
        · have hnu : ¬(u < 2 ^ blk'.length) := by dsimp only [d] at *; lia
          simp only [hjd, hnu, ↓reduceIte]
          have hu_sub : u - 2 ^ blk'.length = (2 ^ d - 1) - j := by dsimp only [d] at *; lia
          have hget : r0.2.2.getD ((2 ^ d - 1) - j) 0 = ws.getD u 0 := by
            rw [hd0_eq, list_getD_drop]; congr 1; lia
          have hln := hr1_ln j hjd
          rw [hget, ← hu_sub] at hln
          exact ⟨hln.1, by simpa [Nat.add_assoc, Nat.add_comm cost] using hln.2⟩
        · have hu_sm : u < 2 ^ blk'.length := by dsimp only [d] at *; lia
          simp only [hjd, hu_sm, ↓reduceIte]
          have hj' : j - 2 ^ d < 2 ^ d := by lia
          have hu_eq : (2 ^ d - 1) - (j - 2 ^ d) = u := by lia
          have hln := hr0_ln (j - 2 ^ d) hj'
          rwa [hu_eq] at hln

private lemma packHalfRev_lane {baseStride : ℕ} {blk : List (ℕ × ℕ)} {ws : List ℕ}
    (hlen : ws.length = 2 ^ blk.length)
    (hlt : ∀ u < 2 ^ blk.length, ws.getD u 0 < 2 ^ baseStride ∧
      ws.getD u 0 * maskDeg blk u < 2 ^ baseStride) :
    (packHalfRev baseStride blk ws).1 < 2 ^ (baseStride * 2 ^ blk.length) ∧
    (packHalfRev baseStride blk ws).2 < 2 ^ (baseStride * 2 ^ blk.length) ∧
    ∀ j < 2 ^ blk.length,
      lane baseStride j (packHalfRev baseStride blk ws).1 = ws.getD ((2 ^ blk.length - 1) - j) 0 ∧
      lane baseStride j (packHalfRev baseStride blk ws).2 =
        ws.getD ((2 ^ blk.length - 1) - j) 0 * maskDeg blk ((2 ^ blk.length - 1) - j) := by
  have h := packHalfRevGo_spec baseStride blk 0 ws (by lia) (by simpa using hlt)
  exact ⟨h.2.1, h.2.2.1, fun j hj => by simpa [packHalfRev] using h.2.2.2 j hj⟩

/-! ## 6. Direct Rosser SWAR Builder & 7×7 Assembly Soundness -/

private lemma denomOf_eq_prod (blk : List (ℕ × ℕ)) (hnodup : (blk.map Prod.fst).Nodup) :
    denomOf blk = ∏ ℓ ∈ blkPrimes blk, (ℓ - 1) := by
  unfold denomOf
  suffices ∀ init, blk.foldl (fun acc (q, _) => acc * (q - 1)) init =
      init * ∏ ℓ ∈ blkPrimes blk, (ℓ - 1) by simpa using this 1
  induction blk with
  | nil => intro init; simp [blkPrimes]
  | cons hd tl ih =>
    rcases hd with ⟨q, cost⟩
    intro init
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hq_not : q ∉ blkPrimes tl := by
      simp only [blkPrimes, List.mem_toFinset]; exact hnodup.1
    have hpr : blkPrimes ((q, cost) :: tl) = insert q (blkPrimes tl) := by
      ext x; simp [blkPrimes]
    rw [List.foldl_cons, ih hnodup.2, hpr, Finset.prod_insert hq_not, Nat.mul_assoc]

private lemma buildRawDirect_spec (L denom : ℕ) (hdenom_lt : denom < 2 ^ L) :
    ∀ (blk : List (ℕ × ℕ)) (_hnodup : (blk.map Prod.fst).Nodup)
      (_hP : ∀ x ∈ blk, Nat.Prime x.1)
      (side : Bool) (cap ph : ℕ) (isPos : Bool)
      (_hph_pos : 0 < ph) (_hdvd : ph * (∏ ℓ ∈ blkPrimes blk, (ℓ - 1)) ∣ denom),
      let pos := buildRawDirect denom true blk.reverse (L <<< (blk.length - 1)) side cap ph isPos
      let neg := buildRawDirect denom false blk.reverse (L <<< (blk.length - 1)) side cap ph isPos
      pos < 2 ^ (L * 2 ^ blk.length) ∧
      neg < 2 ^ (L * 2 ^ blk.length) ∧
      (∀ u < 2 ^ blk.length, lane L u pos ≤ denom ∧ lane L u neg ≤ denom) ∧
      (∀ u < 2 ^ blk.length,
        ((lane L u pos : ℝ) - (lane L u neg : ℝ)) =
          (if isPos then (1 : ℝ) else -1) * ((denom / ph : ℕ) : ℝ) *
          (rosserSubsetWeight side cap blk.reverse (maskToSet blk u) /
            (Nat.totient (∏ ℓ ∈ maskToSet blk u, ℓ) : ℝ))) := by
  intro blk
  induction blk using List.reverseRecOn with
  | nil =>
    intro _ _ side cap ph isPos _ _
    simp only [List.reverse_nil, List.length_nil, Nat.pow_zero, Nat.mul_one, buildRawDirect]
    have hq_le : denom / ph ≤ denom := Nat.div_le_self denom ph
    have hq_lt : denom / ph < 2 ^ L := lt_of_le_of_lt hq_le hdenom_lt
    cases isPos with
    | true =>
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨hq_lt, Nat.two_pow_pos L, fun u hu => ?_, fun u hu => ?_⟩
      · have hu0 : u = 0 := by lia
        subst hu0; simp [lane_zero, Nat.mod_eq_of_lt hq_lt, hq_le]
      · have hu0 : u = 0 := by lia
        subst hu0
        simp [lane_zero, Nat.mod_eq_of_lt hq_lt, maskToSet_zero, rosserSubsetWeight]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      refine ⟨Nat.two_pow_pos L, hq_lt, fun u hu => ?_, fun u hu => ?_⟩
      · have hu0 : u = 0 := by lia
        subst hu0; simp [lane_zero, Nat.mod_eq_of_lt hq_lt, hq_le]
      · have hu0 : u = 0 := by lia
        subst hu0
        simp [lane_zero, Nat.mod_eq_of_lt hq_lt, maskToSet_zero, rosserSubsetWeight]
  | append_singleton blk hd ih =>
    rcases hd with ⟨q, cost⟩
    intro hnodup hP side cap ph isPos hph_pos hdvd
    set d := blk.length
    have hnd_sub : (blk.map Prod.fst).Nodup := by
      simp only [List.map_append, List.map_singleton, List.nodup_append] at hnodup; exact hnodup.1
    have hP_sub : ∀ x ∈ blk, Nat.Prime x.1 := fun x hx => hP x (List.mem_append_left _ hx)
    have hqP : Nat.Prime q := hP (q, cost) (by simp)
    have hq_not : q ∉ blkPrimes blk := by
      simp only [List.map_append, List.map_singleton, List.nodup_append, List.mem_singleton] at hnodup
      intro hm; simp only [blkPrimes, List.mem_toFinset] at hm
      exact hnodup.2.2 q hm q rfl rfl
    have hpr_app : blkPrimes (blk ++ [(q, cost)]) = insert q (blkPrimes blk) := by
      ext x; simp [blkPrimes]
    rw [hpr_app, Finset.prod_insert hq_not] at hdvd
    have hdvd0 : ph * ∏ ℓ ∈ blkPrimes blk, (ℓ - 1) ∣ denom :=
      dvd_trans ⟨q - 1, by ring⟩ hdvd
    have hdvd1 : ph * (q - 1) * ∏ ℓ ∈ blkPrimes blk, (ℓ - 1) ∣ denom := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm] using hdvd
    have hq1_pos : 0 < q - 1 := by have := hqP.two_le; lia
    have hdiv_step : ((denom / (ph * (q - 1)) : ℕ) : ℝ) = ((denom / ph : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ) := by
      have hdvd_phq : ph * (q - 1) ∣ denom := dvd_trans ⟨∏ ℓ ∈ blkPrimes blk, (ℓ - 1), rfl⟩ hdvd1
      have hmul_eq : (denom / (ph * (q - 1))) * (q - 1) = denom / ph := by
        have h1 : denom / (ph * (q - 1)) * (ph * (q - 1)) = denom := Nat.div_mul_cancel hdvd_phq
        have h2 : (denom / ph) * ph = denom := Nat.div_mul_cancel (dvd_trans ⟨q - 1, rfl⟩ hdvd_phq)
        have h3 : (denom / (ph * (q - 1)) * (q - 1)) * ph = (denom / ph) * ph := by
          calc (denom / (ph * (q - 1)) * (q - 1)) * ph
              = denom / (ph * (q - 1)) * (ph * (q - 1)) := by ring
            _ = denom := h1
            _ = (denom / ph) * ph := h2.symm
        exact Nat.eq_of_mul_eq_mul_right hph_pos h3
      have hqR : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q - 1 ≠ 0 by lia)
      rw [eq_div_iff hqR]
      exact_mod_cast hmul_eq
    have hlen_app : (blk ++ [(q, cost)]).length = d + 1 := by simp [d]
    have htop : L <<< (d + 1 - 1) = L * 2 ^ d := by rw [Nat.add_sub_cancel, Nat.shiftLeft_eq]
    have hunfold : ∀ wantPos,
        buildRawDirect denom wantPos (blk ++ [(q, cost)]).reverse (L <<< ((blk ++ [(q, cost)]).length - 1)) side cap ph isPos =
        let v0 := buildRawDirect denom wantPos blk.reverse (L <<< (d - 1)) side cap ph isPos
        let v1 := if (if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap) then
            buildRawDirect denom wantPos blk.reverse (L <<< (d - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos)
          else 0
        v0 + (v1 <<< (L * 2 ^ d)) := by
      intro wantPos
      simp only [hlen_app, List.reverse_append, List.reverse_singleton, List.singleton_append,
                 buildRawDirect, htop]
      cases hblk : blk with
      | nil =>
        have hd0 : d = 0 := by simp [d, hblk]
        rw [hd0]
        cases (if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap) <;>
          simp [buildRawDirect]
      | cons b0 brest =>
        have hd_pos : 0 < d := by simp [d, hblk]
        have hhalf : (L * 2 ^ d) / 2 = L <<< (d - 1) := by
          have h1 : d = (d - 1) + 1 := by lia
          conv_lhs => rw [h1, Nat.pow_succ]
          rw [← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide), Nat.shiftLeft_eq]
        rw [hhalf, ← hblk]
        cases (if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap) <;> simp
    rw [hunfold true, hunfold false]
    obtain ⟨hp0, hn0, hle0, hln0⟩ := ih hnd_sub hP_sub side cap ph isPos hph_pos hdvd0
    obtain ⟨hp1, hn1, hle1, hln1⟩ := ih hnd_sub hP_sub (!side) (cap - cost) (ph * (q - 1)) (!isPos) (Nat.mul_pos hph_pos hq1_pos) hdvd1
    set canTake := if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap
    have hcanTake_iff : canTake = true ↔ (if !side then cost ≤ cap ∧ 3 * cost < cap else cost ≤ cap) := by
      cases side <;> simp [canTake, Bool.and_eq_true, Nat.blt_eq]
    have hv1p_lt : (if canTake = true then buildRawDirect denom true blk.reverse (L <<< (d - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos) else 0) < 2 ^ (L * 2 ^ d) := by
      cases canTake
      · simp
      · simpa using hp1
    have hv1n_lt : (if canTake = true then buildRawDirect denom false blk.reverse (L <<< (d - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos) else 0) < 2 ^ (L * 2 ^ d) := by
      cases canTake
      · simp
      · simpa using hn1
    have hcomb_p := combine_two_halves (stride := L) (d := d) hp0 hv1p_lt
    have hcomb_n := combine_two_halves (stride := L) (d := d) hn0 hv1n_lt
    refine ⟨by simpa [hlen_app] using hcomb_p.1, by simpa [hlen_app] using hcomb_n.1, ?_, ?_⟩
    · intro u hu
      rw [hlen_app] at hu
      rw [hcomb_p.2 u hu, hcomb_n.2 u hu]
      by_cases hud : u < 2 ^ d
      · simp only [hud, ↓reduceIte]; exact hle0 u hud
      · simp only [hud, ↓reduceIte]
        have hu' : u - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hu; lia
        cases canTake
        · simp [lane]
        · exact hle1 (u - 2 ^ d) hu'
    · intro u hu
      rw [hlen_app] at hu
      rw [hcomb_p.2 u hu, hcomb_n.2 u hu, maskToSet_concat blk q cost u hu,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
      by_cases hud : u < 2 ^ d
      · have hud' : u < 2 ^ blk.length := hud
        simp only [hud, hud', ↓reduceIte]
        have hq_not_u : q ∉ maskToSet blk u := fun hm => hq_not (maskToSet_subset_blkPrimes blk u hm)
        rw [hln0 u hud]
        cases side <;> simp [rosserSubsetWeight, hq_not_u]
      · have hud' : ¬(u < 2 ^ blk.length) := hud
        simp only [hud, hud', ↓reduceIte]
        have hu' : u - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hu; lia
        have hq_not_u : q ∉ maskToSet blk (u - 2 ^ d) := fun hm => hq_not (maskToSet_subset_blkPrimes blk _ hm)
        have herase : (insert q (maskToSet blk (u - 2 ^ d))).erase q = maskToSet blk (u - 2 ^ d) :=
          Finset.erase_insert hq_not_u
        have htot_ins : (Nat.totient (∏ ℓ ∈ insert q (maskToSet blk (u - 2 ^ d)), ℓ) : ℝ) =
            ((q - 1 : ℕ) : ℝ) * (Nat.totient (∏ ℓ ∈ maskToSet blk (u - 2 ^ d), ℓ) : ℝ) := by
          have hP_ins : ∀ ℓ ∈ insert q (maskToSet blk (u - 2 ^ d)), Nat.Prime ℓ := fun ℓ hℓ => by
            rcases Finset.mem_insert.mp hℓ with rfl | hm
            · exact hqP
            · have hm' := maskToSet_subset_blkPrimes blk _ hm
              simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm'
              rcases hm' with ⟨x, hx, rfl⟩; exact hP_sub x hx
          have hP_u : ∀ ℓ ∈ maskToSet blk (u - 2 ^ d), Nat.Prime ℓ :=
            fun ℓ hℓ => hP_ins ℓ (Finset.mem_insert_of_mem hℓ)
          rw [totient_prod_primes hP_ins, totient_prod_primes hP_u, Finset.prod_insert hq_not_u, Nat.cast_mul]
        cases hct : canTake
        · have hnot : ¬(if !side then cost ≤ cap ∧ 3 * cost < cap else cost ≤ cap) := by
            rw [← hcanTake_iff, hct]; decide
          simp only [Bool.false_eq_true, ↓reduceIte, lane, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, sub_self]
          cases side with
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hnot
            simp [rosserSubsetWeight, hnot]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot
            simp [rosserSubsetWeight, hnot]
        · have hok : if !side then cost ≤ cap ∧ 3 * cost < cap else cost ≤ cap :=
            hcanTake_iff.mp hct
          simp only [↓reduceIte]
          change ((lane L (u - 2 ^ d) (buildRawDirect denom true blk.reverse (L <<< (d - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos)) : ℝ) -
            (lane L (u - 2 ^ d) (buildRawDirect denom false blk.reverse (L <<< (d - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos)) : ℝ)) = _
          rw [hln1 (u - 2 ^ d) hu', hdiv_step, htot_ins]
          have hneg : (if (!isPos) = true then (1 : ℝ) else -1) = -(if isPos = true then (1 : ℝ) else -1) := by
            cases isPos <;> norm_num
          rw [hneg]
          dsimp only [d] at herase ⊢
          cases side with
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hok ⊢
            simp only [rosserSubsetWeight, Finset.mem_insert_self, ↓reduceIte, hok, herase, and_self]
            ring
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            simp only [rosserSubsetWeight, Finset.mem_insert_self, ↓reduceIte, hok, herase]
            ring

private def bitSub7 (u c : ℕ) : Bool := (u &&& c) == u

private lemma bitSub7_iff {u c : ℕ} (hu : u < 2 ^ 7) :
    bitSub7 u c = true ↔ ∀ b < 7, u.testBit b = true → c.testBit b = true := by
  simp only [bitSub7, beq_iff_eq]
  constructor
  · intro h b _ hub
    have := congrArg (fun x => x.testBit b) h
    rw [Nat.testBit_and, hub, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_and]
    by_cases hb : b < 7
    · cases hub : u.testBit b
      · simp
      · simp [h b hb hub]
    · rw [testBit_eq_false_of_lt hu (Nat.le_of_not_lt hb)]; simp

private lemma mobius7_spec {L denom7 : ℕ} (hL : 0 < L) (hbound : 2 ^ 7 * denom7 < 2 ^ L)
    {blk7 : List (ℕ × ℕ)} (hlen : blk7.length = 7) (hnodup : (blk7.map Prod.fst).Nodup)
    (hP : ∀ x ∈ blk7, Nat.Prime x.1) (hdenom : denom7 = ∏ ℓ ∈ blkPrimes blk7, (ℓ - 1))
    (side : Bool) (cap : ℕ) :
    let pos := mobiusUpFast (precompMasks L 7) (buildRawDirect denom7 true blk7.reverse (L <<< 6) side cap 1 true)
    let neg := mobiusUpFast (precompMasks L 7) (buildRawDirect denom7 false blk7.reverse (L <<< 6) side cap 1 true)
    pos < 2 ^ (L * 2 ^ 7) ∧ neg < 2 ^ (L * 2 ^ 7) ∧
    (∀ u < 2 ^ 7, lane L u pos ≤ 2 ^ 7 * denom7 ∧ lane L u neg ≤ 2 ^ 7 * denom7) ∧
    (∀ u < 2 ^ 7,
      ((lane L u pos : ℝ) - (lane L u neg : ℝ)) =
        (denom7 : ℝ) * ∑ c ∈ (Finset.range (2 ^ 7)).filter (fun (c : ℕ) => bitSub7 u c = true),
          rosserSubsetWeight side cap blk7.reverse (maskToSet blk7 c) /
            (Nat.totient (∏ ℓ ∈ maskToSet blk7 c, ℓ) : ℝ)) := by
  have hd_lt : denom7 < 2 ^ L := by
    calc denom7 = 1 * denom7 := (Nat.one_mul denom7).symm
      _ ≤ 2 ^ 7 * denom7 := Nat.mul_le_mul_right denom7 (by decide)
      _ < 2 ^ L := hbound
  have hraw := buildRawDirect_spec L denom7 hd_lt blk7 hnodup hP side cap 1 true (by decide) (by rw [Nat.one_mul, ← hdenom])
  rw [hlen] at hraw
  obtain ⟨hp_lt, hn_lt, hle, hdiff⟩ := hraw
  set rp := buildRawDirect denom7 true blk7.reverse (L <<< 6) side cap 1 true
  set rn := buildRawDirect denom7 false blk7.reverse (L <<< 6) side cap 1 true
  have hnc_p : ∀ u < 2 ^ 7,
      (∑ c ∈ (Finset.range (2 ^ 7)).filter (fun (c : ℕ) =>
        (∀ b < 7, (b < 0 ∨ 0 + 7 ≤ b) → c.testBit b = u.testBit b) ∧
        (∀ b, 0 ≤ b → b < 0 + 7 → u.testBit b = true → c.testBit b = true)), lane L c rp) < 2 ^ L := by
    intro u _
    calc _ ≤ ∑ c ∈ Finset.range (2 ^ 7), denom7 :=
            le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
              (Finset.sum_le_sum (fun c hc => (hle c (Finset.mem_range.mp hc)).1))
      _ = 2 ^ 7 * denom7 := by simp
      _ < 2 ^ L := hbound
  have hnc_n : ∀ u < 2 ^ 7,
      (∑ c ∈ (Finset.range (2 ^ 7)).filter (fun (c : ℕ) =>
        (∀ b < 7, (b < 0 ∨ 0 + 7 ≤ b) → c.testBit b = u.testBit b) ∧
        (∀ b, 0 ≤ b → b < 0 + 7 → u.testBit b = true → c.testBit b = true)), lane L c rn) < 2 ^ L := by
    intro u _
    calc _ ≤ ∑ c ∈ Finset.range (2 ^ 7), denom7 :=
            le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
              (Finset.sum_le_sum (fun c hc => (hle c (Finset.mem_range.mp hc)).2))
      _ = 2 ^ 7 * denom7 := by simp
      _ < 2 ^ L := hbound
  rw [precompMasks_eq_mobList]
  obtain ⟨hmp_lt, hmp_ln⟩ := mobiusUpFast_mobList_lane L 7 0 hL 7 (by decide) rp hp_lt hnc_p
  obtain ⟨hmn_lt, hmn_ln⟩ := mobiusUpFast_mobList_lane L 7 0 hL 7 (by decide) rn hn_lt hnc_n
  have hfilt_eq : ∀ (u : ℕ), u < 2 ^ 7 → (Finset.range (2 ^ 7)).filter (fun (c : ℕ) =>
      (∀ b < 7, (b < 0 ∨ 0 + 7 ≤ b) → c.testBit b = u.testBit b) ∧
      (∀ b, 0 ≤ b → b < 0 + 7 → u.testBit b = true → c.testBit b = true)) =
      (Finset.range (2 ^ 7)).filter (fun (c : ℕ) => bitSub7 u c = true) := by
    intro u hu; ext c; simp only [Finset.mem_filter, Finset.mem_range, bitSub7_iff hu]
    constructor
    · rintro ⟨hc, _, h2⟩; exact ⟨hc, fun b hb hu => h2 b (Nat.zero_le b) (by lia) hu⟩
    · rintro ⟨hc, h⟩; exact ⟨hc, fun b hb hbr => by lia, fun b _ hb hu => h b (by lia) hu⟩
  refine ⟨hmp_lt, hmn_lt, fun u hu => ?_, fun u hu => ?_⟩
  · rw [hmp_ln u hu, hmn_ln u hu]
    constructor
    · calc _ ≤ ∑ c ∈ Finset.range (2 ^ 7), denom7 :=
              le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
                (Finset.sum_le_sum (fun c hc => (hle c (Finset.mem_range.mp hc)).1))
        _ = 2 ^ 7 * denom7 := by simp
    · calc _ ≤ ∑ c ∈ Finset.range (2 ^ 7), denom7 :=
              le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
                (Finset.sum_le_sum (fun c hc => (hle c (Finset.mem_range.mp hc)).2))
        _ = 2 ^ 7 * denom7 := by simp
  · rw [hmp_ln u hu, hmn_ln u hu, hfilt_eq u hu, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    simpa using hdiff c hc.1

private lemma assemble14FromHi_spec
    {blkLo : List (ℕ × ℕ)} (hlenLo : blkLo.length = 7) (hndLo : (blkLo.map Prod.fst).Nodup)
    (hPLo : ∀ x ∈ blkLo, Nat.Prime x.1)
    {denomLo denomHi : ℕ}
    (hdenomHi_pos : 0 < denomHi)
    (hdenomLo : denomLo = ∏ ℓ ∈ blkPrimes blkLo, (ℓ - 1))
    (hbound : 2 ^ 7 * (denomHi * denomLo) < 2 ^ L14)
    {capMax : ℕ}
    {getMobLo : Bool → Bool → ℕ → ℕ}
    (hget : ∀ side wantPos c, c ≤ capMax →
      getMobLo side wantPos c =
        mobiusUpFast masksLo7_14 (buildRawDirect denomLo wantPos blkLo.reverse (L14 <<< 6) side c 1 true)) :
    ∀ (blkHi : List (ℕ × ℕ)) (_hnd : ((blkLo ++ blkHi).map Prod.fst).Nodup)
      (_hPHi : ∀ x ∈ blkHi, Nat.Prime x.1)
      (side : Bool) (cap ph : ℕ) (isPos : Bool)
      (_hcap : cap ≤ capMax) (_hph_pos : 0 < ph)
      (_hdvd : ph * (∏ ℓ ∈ blkPrimes blkHi, (ℓ - 1)) ∣ denomHi),
      let dH := blkHi.length
      let pos := assemble14FromHi denomHi true getMobLo blkHi.reverse (L14 <<< (7 + dH - 1)) side cap ph isPos
      let neg := assemble14FromHi denomHi false getMobLo blkHi.reverse (L14 <<< (7 + dH - 1)) side cap ph isPos
      pos < 2 ^ (L14 * 2 ^ (7 + dH)) ∧
      neg < 2 ^ (L14 * 2 ^ (7 + dH)) ∧
      (∀ u < 2 ^ (7 + dH), lane L14 u pos ≤ 2 ^ 7 * (denomHi * denomLo) ∧
                           lane L14 u neg ≤ 2 ^ 7 * (denomHi * denomLo)) ∧
      (∀ uLo < 2 ^ 7, ∀ uHi < 2 ^ dH,
        let u := 128 * uHi + uLo
        ((lane L14 u pos : ℝ) - (lane L14 u neg : ℝ)) =
          (if isPos then (1 : ℝ) else -1) * (((denomHi / ph) * denomLo : ℕ) : ℝ) *
          (∑ cLo ∈ (Finset.range (2 ^ 7)).filter (fun c => bitSub7 uLo c = true),
            rosserSubsetWeight side cap (blkLo ++ blkHi).reverse (maskToSet blkLo cLo ∪ maskToSet blkHi uHi) /
              (Nat.totient (∏ ℓ ∈ maskToSet blkLo cLo ∪ maskToSet blkHi uHi, ℓ) : ℝ))) := by
  intro blkHi
  induction blkHi using List.reverseRecOn with
  | nil =>
    intro _ _ side cap ph isPos hcap _ _
    have hmob := mobius7_spec (L := L14) (denom7 := denomLo) (by decide)
      (by
        calc 2 ^ 7 * denomLo ≤ 2 ^ 7 * (denomHi * denomLo) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hdenomHi_pos)
          _ < 2 ^ L14 := hbound)
      hlenLo hndLo hPLo hdenomLo side cap
    obtain ⟨hmp_lt, hmn_lt, hle, hdiff⟩ := hmob
    simp only [List.reverse_nil, List.length_nil, Nat.add_zero, List.append_nil, assemble14FromHi]
    have hmul_lane : ∀ (fac x : ℕ), fac ≤ denomHi → x < 2 ^ (L14 * 2 ^ 7) →
        (∀ u < 2 ^ 7, lane L14 u x ≤ 2 ^ 7 * denomLo) →
        fac * x < 2 ^ (L14 * 2 ^ 7) ∧ ∀ u < 2 ^ 7, lane L14 u (fac * x) = fac * lane L14 u x := by
      intro fac x hfac hx hxl
      set R := 2 ^ L14
      have hRpos : 0 < R := Nat.two_pow_pos L14
      have hx_eq := radix_decomp L14 (2 ^ 7) x hx
      have hfx : fac * x = ∑ u ∈ Finset.range (2 ^ 7), (fac * lane L14 u x) * R ^ u := by
        conv_lhs => rw [hx_eq]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      have hterm_lt : ∀ u < 2 ^ 7, fac * lane L14 u x < R := fun u hu => by
        calc fac * lane L14 u x ≤ denomHi * (2 ^ 7 * denomLo) := Nat.mul_le_mul hfac (hxl u hu)
          _ = 2 ^ 7 * (denomHi * denomLo) := by ring
          _ < R := hbound
      refine ⟨?_, ?_⟩
      · rw [hfx, Nat.pow_mul]; exact sum_radix_lt hRpos (2 ^ 7) (fun u => fac * lane L14 u x) hterm_lt
      · intro u hu
        rw [hfx]
        exact lane_radix_sum L14 (2 ^ 7) (fun s => fac * lane L14 s x) u hu hterm_lt
    have hfac_le : denomHi / ph ≤ denomHi := Nat.div_le_self _ _
    have hml : masksLo7_14 = precompMasks L14 7 := rfl
    rw [hget side (isPos == true) cap hcap, hget side (isPos == false) cap hcap, hml]
    cases isPos with
    | true =>
      have htf : (true == false) = false := rfl
      simp only [beq_self_eq_true, htf, ↓reduceIte]
      obtain ⟨hp_m, hp_l⟩ := hmul_lane (denomHi / ph) _ hfac_le hmp_lt (fun u hu => (hle u hu).1)
      obtain ⟨hn_m, hn_l⟩ := hmul_lane (denomHi / ph) _ hfac_le hmn_lt (fun u hu => (hle u hu).2)
      refine ⟨hp_m, hn_m, fun u hu => ⟨?_, ?_⟩, fun uLo huLo uHi huHi => ?_⟩
      · rw [hp_l u hu]; calc (denomHi / ph) * lane L14 u _ ≤ denomHi * (2 ^ 7 * denomLo) := Nat.mul_le_mul hfac_le (hle u hu).1
          _ = 2 ^ 7 * (denomHi * denomLo) := by ring
      · rw [hn_l u hu]; calc (denomHi / ph) * lane L14 u _ ≤ denomHi * (2 ^ 7 * denomLo) := Nat.mul_le_mul hfac_le (hle u hu).2
          _ = 2 ^ 7 * (denomHi * denomLo) := by ring
      · have hu0 : uHi = 0 := by simp at huHi; lia
        subst hu0
        simp only [Nat.mul_zero, Nat.zero_add, maskToSet_zero, Finset.union_empty]
        rw [hp_l uLo huLo, hn_l uLo huLo, Nat.cast_mul, Nat.cast_mul, ← mul_sub, hdiff uLo huLo]
        push_cast; ring
    | false =>
      have hft : (false == true) = false := rfl
      simp only [Bool.false_eq_true, beq_self_eq_true, hft, ↓reduceIte]
      obtain ⟨hp_m, hp_l⟩ := hmul_lane (denomHi / ph) _ hfac_le hmn_lt (fun u hu => (hle u hu).2)
      obtain ⟨hn_m, hn_l⟩ := hmul_lane (denomHi / ph) _ hfac_le hmp_lt (fun u hu => (hle u hu).1)
      refine ⟨hp_m, hn_m, fun u hu => ⟨?_, ?_⟩, fun uLo huLo uHi huHi => ?_⟩
      · rw [hp_l u hu]; calc (denomHi / ph) * lane L14 u _ ≤ denomHi * (2 ^ 7 * denomLo) := Nat.mul_le_mul hfac_le (hle u hu).2
          _ = 2 ^ 7 * (denomHi * denomLo) := by ring
      · rw [hn_l u hu]; calc (denomHi / ph) * lane L14 u _ ≤ denomHi * (2 ^ 7 * denomLo) := Nat.mul_le_mul hfac_le (hle u hu).1
          _ = 2 ^ 7 * (denomHi * denomLo) := by ring
      · have hu0 : uHi = 0 := by simp at huHi; lia
        subst hu0
        simp only [Nat.mul_zero, Nat.zero_add, maskToSet_zero, Finset.union_empty]
        rw [hp_l uLo huLo, hn_l uLo huLo, Nat.cast_mul, Nat.cast_mul, ← mul_sub]
        have hsub := hdiff uLo huLo
        have hneg : ((lane L14 uLo (mobiusUpFast (precompMasks L14 7) (buildRawDirect denomLo false blkLo.reverse (L14 <<< 6) side cap 1 true)) : ℝ) -
            (lane L14 uLo (mobiusUpFast (precompMasks L14 7) (buildRawDirect denomLo true blkLo.reverse (L14 <<< 6) side cap 1 true)) : ℝ)) =
            -((lane L14 uLo (mobiusUpFast (precompMasks L14 7) (buildRawDirect denomLo true blkLo.reverse (L14 <<< 6) side cap 1 true)) : ℝ) -
              (lane L14 uLo (mobiusUpFast (precompMasks L14 7) (buildRawDirect denomLo false blkLo.reverse (L14 <<< 6) side cap 1 true)) : ℝ)) := by ring
        rw [hneg, hsub]; push_cast; ring
  | append_singleton blkHi hd ih =>
    rcases hd with ⟨q, cost⟩
    intro hnd hPHi side cap ph isPos hcap hph_pos hdvd
    set dH := blkHi.length
    have hnd_sub : ((blkLo ++ blkHi).map Prod.fst).Nodup := by
      rw [← List.append_assoc, List.map_append, List.map_singleton, List.nodup_append] at hnd
      exact hnd.1
    have hq_not_all : q ∉ blkPrimes (blkLo ++ blkHi) := by
      rw [← List.append_assoc, List.map_append, List.map_singleton, List.nodup_append] at hnd
      intro hm; simp only [blkPrimes, List.mem_toFinset] at hm
      exact hnd.2.2 q hm q (List.mem_singleton_self q) rfl
    have hPHi_sub : ∀ x ∈ blkHi, Nat.Prime x.1 := fun x hx => hPHi x (List.mem_append_left _ hx)
    have hqP : Nat.Prime q := hPHi (q, cost) (by simp)
    have hq_not_Hi : q ∉ blkPrimes blkHi := fun hm => hq_not_all (by
      simp only [blkPrimes, List.mem_toFinset, List.map_append, List.mem_append] at hm ⊢; exact Or.inr hm)
    have hpr_app : blkPrimes (blkHi ++ [(q, cost)]) = insert q (blkPrimes blkHi) := by
      ext x; simp [blkPrimes]
    rw [hpr_app, Finset.prod_insert hq_not_Hi] at hdvd
    have hdvd0 : ph * ∏ ℓ ∈ blkPrimes blkHi, (ℓ - 1) ∣ denomHi := dvd_trans ⟨q - 1, by ring⟩ hdvd
    have hdvd1 : ph * (q - 1) * ∏ ℓ ∈ blkPrimes blkHi, (ℓ - 1) ∣ denomHi := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm] using hdvd
    have hq1_pos : 0 < q - 1 := by have := hqP.two_le; lia
    have hdiv_step : (((denomHi / (ph * (q - 1))) * denomLo : ℕ) : ℝ) =
        (((denomHi / ph) * denomLo : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ) := by
      have hdvd_phq : ph * (q - 1) ∣ denomHi := dvd_trans ⟨∏ ℓ ∈ blkPrimes blkHi, (ℓ - 1), rfl⟩ hdvd1
      have hmul_eq : (denomHi / (ph * (q - 1))) * (q - 1) = denomHi / ph := by
        have h1 : denomHi / (ph * (q - 1)) * (ph * (q - 1)) = denomHi := Nat.div_mul_cancel hdvd_phq
        have h2 : (denomHi / ph) * ph = denomHi := Nat.div_mul_cancel (dvd_trans ⟨q - 1, rfl⟩ hdvd_phq)
        have h3 : (denomHi / (ph * (q - 1)) * (q - 1)) * ph = (denomHi / ph) * ph := by
          calc (denomHi / (ph * (q - 1)) * (q - 1)) * ph
              = denomHi / (ph * (q - 1)) * (ph * (q - 1)) := by ring
            _ = denomHi := h1
            _ = (denomHi / ph) * ph := h2.symm
        exact Nat.eq_of_mul_eq_mul_right hph_pos h3
      have hqR : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q - 1 ≠ 0 by lia)
      rw [eq_div_iff hqR]
      have hnat : (denomHi / (ph * (q - 1))) * denomLo * (q - 1) = (denomHi / ph) * denomLo := by
        calc (denomHi / (ph * (q - 1))) * denomLo * (q - 1)
            = (denomHi / (ph * (q - 1)) * (q - 1)) * denomLo := by ring
          _ = (denomHi / ph) * denomLo := by rw [hmul_eq]
      exact_mod_cast hnat
    have hlen_app : (blkHi ++ [(q, cost)]).length = dH + 1 := by simp [dH]
    have htop : L14 <<< (7 + (dH + 1) - 1) = L14 * 2 ^ (7 + dH) := by
      have : 7 + (dH + 1) - 1 = 7 + dH := by lia
      rw [this, Nat.shiftLeft_eq]
    have hhalf : (L14 * 2 ^ (7 + dH)) / 2 = L14 <<< (7 + dH - 1) := by
      have h1 : 7 + dH = (7 + dH - 1) + 1 := by lia
      conv_lhs => rw [h1, Nat.pow_succ]
      rw [← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide), Nat.shiftLeft_eq]
    set canTake := if !side then Nat.ble cost cap && Nat.blt (3 * cost) cap else Nat.ble cost cap
    have hcanTake_iff : canTake = true ↔ (if !side then cost ≤ cap ∧ 3 * cost < cap else cost ≤ cap) := by
      cases side <;> simp [canTake, Bool.and_eq_true, Nat.blt_eq]
    obtain ⟨hp0, hn0, hle0, hln0⟩ := ih hnd_sub hPHi_sub side cap ph isPos hcap hph_pos hdvd0
    obtain ⟨hp1, hn1, hle1, hln1⟩ := ih hnd_sub hPHi_sub (!side) (cap - cost) (ph * (q - 1)) (!isPos) (by lia) (Nat.mul_pos hph_pos hq1_pos) hdvd1
    have hunf : ∀ wantPos,
        assemble14FromHi denomHi wantPos getMobLo (blkHi ++ [(q, cost)]).reverse (L14 <<< (7 + (dH + 1) - 1)) side cap ph isPos =
        assemble14FromHi denomHi wantPos getMobLo blkHi.reverse (L14 <<< (7 + dH - 1)) side cap ph isPos +
        ((if canTake = true then assemble14FromHi denomHi wantPos getMobLo blkHi.reverse (L14 <<< (7 + dH - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos) else 0) <<< (L14 * 2 ^ (7 + dH))) := by
      intro wantPos
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
                 assemble14FromHi, htop, hhalf]
      change (if canTake = true then _ else _) = _
      cases canTake <;> simp
    simp only [hlen_app]
    rw [hunf true, hunf false]
    have hv1p_lt : (if canTake = true then assemble14FromHi denomHi true getMobLo blkHi.reverse (L14 <<< (7 + dH - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos) else 0) < 2 ^ (L14 * 2 ^ (7 + dH)) := by
      cases canTake
      · simp
      · simpa using hp1
    have hv1n_lt : (if canTake = true then assemble14FromHi denomHi false getMobLo blkHi.reverse (L14 <<< (7 + dH - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos) else 0) < 2 ^ (L14 * 2 ^ (7 + dH)) := by
      cases canTake
      · simp
      · simpa using hn1
    have hcomb_p := combine_two_halves (stride := L14) (d := 7 + dH) hp0 hv1p_lt
    have hcomb_n := combine_two_halves (stride := L14) (d := 7 + dH) hn0 hv1n_lt
    have hpow_eq : 7 + (dH + 1) = (7 + dH) + 1 := by lia
    rw [hpow_eq]
    refine ⟨hcomb_p.1, hcomb_n.1, ?_, ?_⟩
    · intro u hu
      rw [hcomb_p.2 u hu, hcomb_n.2 u hu]
      by_cases hud : u < 2 ^ (7 + dH)
      · simp only [hud, ↓reduceIte]; exact hle0 u hud
      · simp only [hud, ↓reduceIte]
        have hu' : u - 2 ^ (7 + dH) < 2 ^ (7 + dH) := by rw [Nat.pow_succ] at hu; lia
        cases canTake
        · simp [lane]
        · exact hle1 (u - 2 ^ (7 + dH)) hu'
    · intro uLo huLo uHi huHi
      set u := 128 * uHi + uLo
      have hu_lt : u < 2 ^ ((7 + dH) + 1) := by
        have h1 : 2 ^ ((7 + dH) + 1) = 128 * 2 ^ (dH + 1) := by
          rw [show (7 + dH) + 1 = 7 + (dH + 1) by lia, Nat.pow_add]
        rw [h1]
        have : 128 * uHi + uLo < 128 * (uHi + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left huLo _
        exact lt_of_lt_of_le this (Nat.mul_le_mul_left 128 huHi)
      rw [hcomb_p.2 u hu_lt, hcomb_n.2 u hu_lt, maskToSet_concat blkHi q cost uHi huHi]
      have hrev_app : (blkLo ++ (blkHi ++ [(q, cost)])).reverse = (q, cost) :: (blkLo ++ blkHi).reverse := by
        rw [← List.append_assoc, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hrev_app]
      have hpow7d : 2 ^ (7 + dH) = 128 * 2 ^ dH := by rw [Nat.pow_add]
      by_cases huH : uHi < 2 ^ dH
      · have hud : u < 2 ^ (7 + dH) := by
          rw [hpow7d]
          have : 128 * uHi + uLo < 128 * (uHi + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left huLo _
          exact lt_of_lt_of_le this (Nat.mul_le_mul_left 128 huH)
        have huH' : uHi < 2 ^ blkHi.length := huH
        simp only [hud, huH', ↓reduceIte]
        rw [hln0 uLo huLo uHi huH]
        congr 1; apply Finset.sum_congr rfl; intro cLo _
        have hq_not_U : q ∉ maskToSet blkLo cLo ∪ maskToSet blkHi uHi := by
          intro hm; apply hq_not_all
          simp only [Finset.mem_union] at hm
          simp only [blkPrimes, List.mem_toFinset, List.map_append, List.mem_append]
          rcases hm with h1 | h2
          · exact Or.inl (by simpa [blkPrimes] using maskToSet_subset_blkPrimes blkLo cLo h1)
          · exact Or.inr (by simpa [blkPrimes] using maskToSet_subset_blkPrimes blkHi uHi h2)
        cases side <;> simp [rosserSubsetWeight, hq_not_U]
      · have hnud : ¬(u < 2 ^ (7 + dH)) := by
          rw [hpow7d]
          have : 128 * 2 ^ dH ≤ 128 * uHi := Nat.mul_le_mul_left 128 (by lia)
          lia
        have huH_n : ¬(uHi < 2 ^ blkHi.length) := huH
        simp only [hnud, huH_n, ↓reduceIte]
        have huH' : uHi - 2 ^ dH < 2 ^ dH := by rw [Nat.pow_succ] at huHi; lia
        have hu_sub : u - 2 ^ (7 + dH) = 128 * (uHi - 2 ^ dH) + uLo := by
          have hge : 128 * 2 ^ dH ≤ 128 * uHi := Nat.mul_le_mul_left 128 (Nat.le_of_not_lt huH)
          dsimp only [u]
          rw [hpow7d, Nat.mul_sub, Nat.sub_add_comm hge]
        rw [hu_sub]
        cases hct : canTake
        · have hnot : ¬(if !side then cost ≤ cap ∧ 3 * cost < cap else cost ≤ cap) := by
            rw [← hcanTake_iff, hct]; decide
          simp only [Bool.false_eq_true, ↓reduceIte, lane, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, sub_self]
          symm
          have hzero : ∀ cLo, rosserSubsetWeight side cap ((q, cost) :: (blkLo ++ blkHi).reverse)
              (maskToSet blkLo cLo ∪ insert q (maskToSet blkHi (uHi - 2 ^ blkHi.length))) = 0 := by
            intro cLo
            cases side with
            | false => simp only [Bool.not_false, ↓reduceIte] at hnot; simp [rosserSubsetWeight, hnot]
            | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot; simp [rosserSubsetWeight, hnot]
          simp only [hzero, zero_div, Finset.sum_const_zero, mul_zero]
        · have hok : if !side then cost ≤ cap ∧ 3 * cost < cap else cost ≤ cap := hcanTake_iff.mp hct
          simp only [↓reduceIte]
          change ((lane L14 (128 * (uHi - 2 ^ dH) + uLo) (assemble14FromHi denomHi true getMobLo blkHi.reverse (L14 <<< (7 + dH - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos)) : ℝ) -
            (lane L14 (128 * (uHi - 2 ^ dH) + uLo) (assemble14FromHi denomHi false getMobLo blkHi.reverse (L14 <<< (7 + dH - 1)) (!side) (cap - cost) (ph * (q - 1)) (!isPos)) : ℝ)) = _
          rw [hln1 uLo huLo (uHi - 2 ^ dH) huH', hdiv_step]
          have hneg : (if (!isPos) = true then (1 : ℝ) else -1) = -(if isPos = true then (1 : ℝ) else -1) := by
            cases isPos <;> norm_num
          rw [hneg, ← mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
          have hmul_neg : -(if isPos = true then (1 : ℝ) else -1) * (((denomHi / ph) * denomLo : ℕ) : ℝ) *
              (∑ cLo ∈ (Finset.range (2 ^ 7)).filter (fun c => bitSub7 uLo c = true),
                rosserSubsetWeight (!side) (cap - cost) (blkLo ++ blkHi).reverse
                  (maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ dH)) /
                  (Nat.totient (∏ ℓ ∈ maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ dH), ℓ) : ℝ) / ((q - 1 : ℕ) : ℝ)) =
              (if isPos = true then (1 : ℝ) else -1) * (((denomHi / ph) * denomLo : ℕ) : ℝ) *
              (∑ cLo ∈ (Finset.range (2 ^ 7)).filter (fun c => bitSub7 uLo c = true),
                (-rosserSubsetWeight (!side) (cap - cost) (blkLo ++ blkHi).reverse
                  (maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ dH))) /
                  (((q - 1 : ℕ) : ℝ) * (Nat.totient (∏ ℓ ∈ maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ dH), ℓ) : ℝ))) := by
            rw [neg_mul, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
            exact congrArg _ (Finset.sum_congr rfl (fun cLo _ => by ring))
          rw [hmul_neg]
          refine congrArg _ (Finset.sum_congr rfl (fun cLo _ => ?_))
          have hq_not_U : q ∉ maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ dH) := by
            intro hm; apply hq_not_all
            simp only [Finset.mem_union] at hm
            simp only [blkPrimes, List.mem_toFinset, List.map_append, List.mem_append]
            rcases hm with h1 | h2
            · exact Or.inl (by simpa [blkPrimes] using maskToSet_subset_blkPrimes blkLo cLo h1)
            · exact Or.inr (by simpa [blkPrimes] using maskToSet_subset_blkPrimes blkHi _ h2)
          have hset_eq : maskToSet blkLo cLo ∪ insert q (maskToSet blkHi (uHi - 2 ^ dH)) =
              insert q (maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ dH)) := by
            ext x; simp [Finset.mem_union, Finset.mem_insert]
          dsimp only [dH] at hq_not_U hset_eq ⊢
          rw [hset_eq]
          have herase : (insert q (maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ blkHi.length))).erase q =
              maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ blkHi.length) := Finset.erase_insert hq_not_U
          have hP_U : ∀ ℓ ∈ maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ blkHi.length), Nat.Prime ℓ := by
            intro ℓ hℓ
            rcases Finset.mem_union.mp hℓ with h1 | h2
            · have hm := maskToSet_subset_blkPrimes blkLo cLo h1
              simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
              rcases hm with ⟨x, hx, rfl⟩; exact hPLo x hx
            · have hm := maskToSet_subset_blkPrimes blkHi _ h2
              simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
              rcases hm with ⟨x, hx, rfl⟩; exact hPHi_sub x hx
          have hP_ins : ∀ ℓ ∈ insert q (maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ blkHi.length)), Nat.Prime ℓ := by
            intro ℓ hℓ; rcases Finset.mem_insert.mp hℓ with rfl | hm; exact hqP; exact hP_U ℓ hm
          have htot_ins : (Nat.totient (∏ ℓ ∈ insert q (maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ blkHi.length)), ℓ) : ℝ) =
              ((q - 1 : ℕ) : ℝ) * (Nat.totient (∏ ℓ ∈ maskToSet blkLo cLo ∪ maskToSet blkHi (uHi - 2 ^ blkHi.length), ℓ) : ℝ) := by
            rw [totient_prod_primes hP_ins, totient_prod_primes hP_U, Finset.prod_insert hq_not_U, Nat.cast_mul]
          rw [htot_ins]
          cases side with
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hok ⊢
            simp only [rosserSubsetWeight, Finset.mem_insert_self, ↓reduceIte, hok, herase, and_self]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            simp only [rosserSubsetWeight, Finset.mem_insert_self, ↓reduceIte, hok, herase]

/-! ## 7. `evalAbs14`, `evalAbs7`, `checkNatLeSwSci`, `checkPrincLo`, and Tail Constancy -/

private lemma checkNatLeSwSci_sound {x : ℝ} {num denomS : ℕ} {ref : SwSci18}
    (_hx_nn : 0 ≤ x) (hd_pos : 0 < denomS)
    (hx_le : x * (denomS : ℝ) ≤ (num : ℝ))
    (hchk : checkNatLeSwSci num denomS ref = true) :
    SwSci18.MemUpper x ref := by
  unfold checkNatLeSwSci at hchk
  have hdR : (0 : ℝ) < (denomS : ℝ) := Nat.cast_pos.mpr hd_pos
  by_cases hnum : num = 0
  · subst hnum
    simp only [beq_self_eq_true, ↓reduceIte] at hchk
    have hm : 0 ≤ ref.mant := by rw [bleInt_eq] at hchk; exact of_decide_eq_true hchk
    rw [Nat.cast_zero] at hx_le
    have hx0 : x ≤ 0 := by nlinarith only [hx_le, hdR]
    refine ⟨hm, le_trans hx0 ?_⟩
    exact mul_nonneg (by exact_mod_cast hm) (zpow_nonneg (by norm_num) _)
  · have hbeq : (num == 0) = false := beq_false_of_ne hnum
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hm0 : ref.mant ≤ 0
    · have hb : bleInt ref.mant 0 = true := by rw [bleInt_eq]; exact decide_eq_true hm0
      rw [hb] at hchk; simp at hchk
    · have hb : bleInt ref.mant 0 = false := by rw [bleInt_eq]; exact decide_eq_false hm0
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hchk
      have hm_nn : 0 ≤ ref.mant := by lia
      have hcast_m : (ref.mant.toNat : ℝ) = (ref.mant : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hm_nn
      refine ⟨hm_nn, ?_⟩
      unfold SwSci18.val
      by_cases he : 0 ≤ ref.exp10
      · have hbe : bleInt 0 ref.exp10 = true := by rw [bleInt_eq]; exact decide_eq_true he
        simp only [hbe, ↓reduceIte] at hchk
        have hnat : num ≤ ref.mant.toNat * (10 ^ ref.exp10.toNat) * denomS := Nat.le_of_ble_eq_true hchk
        have hR : (num : ℝ) ≤ (ref.mant : ℝ) * (10 : ℝ) ^ ref.exp10 * (denomS : ℝ) := by
          have h1 : (num : ℝ) ≤ (ref.mant.toNat : ℝ) * (10 : ℝ) ^ ref.exp10.toNat * (denomS : ℝ) := by
            exact_mod_cast hnat
          rw [hcast_m, ← zpow_natCast (10 : ℝ) ref.exp10.toNat, Int.toNat_of_nonneg he] at h1
          exact h1
        have hmul : x * (denomS : ℝ) ≤ (ref.mant : ℝ) * (10 : ℝ) ^ ref.exp10 * (denomS : ℝ) :=
          le_trans hx_le hR
        exact le_of_mul_le_mul_right hmul hdR
      · have hbe : bleInt 0 ref.exp10 = false := by rw [bleInt_eq]; exact decide_eq_false he
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hchk
        have hnat : num * (10 ^ (-ref.exp10).toNat) ≤ ref.mant.toNat * denomS := Nat.le_of_ble_eq_true hchk
        have hne_nn : 0 ≤ -ref.exp10 := by lia
        have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ (-ref.exp10).toNat := by positivity
        have hR : (num : ℝ) * (10 : ℝ) ^ (-ref.exp10).toNat ≤ (ref.mant : ℝ) * (denomS : ℝ) := by
          have h1 : (num : ℝ) * (10 : ℝ) ^ (-ref.exp10).toNat ≤ (ref.mant.toNat : ℝ) * (denomS : ℝ) := by
            exact_mod_cast hnat
          rwa [hcast_m] at h1
        have hexp_inv : (10 : ℝ) ^ ref.exp10 = ((10 : ℝ) ^ (-ref.exp10).toNat)⁻¹ := by
          rw [← zpow_natCast (10 : ℝ) (-ref.exp10).toNat, Int.toNat_of_nonneg hne_nn, zpow_neg, inv_inv]
        rw [hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
        have h1 : x * (10 : ℝ) ^ (-ref.exp10).toNat * (denomS : ℝ) ≤ (ref.mant : ℝ) * (denomS : ℝ) := by
          calc x * (10 : ℝ) ^ (-ref.exp10).toNat * (denomS : ℝ)
              = (x * (denomS : ℝ)) * (10 : ℝ) ^ (-ref.exp10).toNat := by ring
            _ ≤ (num : ℝ) * (10 : ℝ) ^ (-ref.exp10).toNat := mul_le_mul_of_nonneg_right hx_le (le_of_lt hpow_pos)
            _ ≤ (ref.mant : ℝ) * (denomS : ℝ) := hR
        exact le_of_mul_le_mul_right h1 hdR

private lemma checkPrincLo_sound {val : ℝ} {denom sg0 : ℕ} {p0 : ℤ}
    (hd_pos : 0 < denom) (hsg : (sg0 : ℝ) = (denom : ℝ) * |val|)
    (hchk : checkPrincLo denom sg0 p0 = true) :
    0 ≤ p0 ∧ (p0 : ℝ) / (SW18 : ℝ) ≤ |val| := by
  unfold checkPrincLo at hchk
  simp only [Bool.and_eq_true] at hchk
  have hp_nn : 0 ≤ p0 := by rw [bleInt_eq] at hchk; exact of_decide_eq_true hchk.1
  have hnat : p0.toNat * denom ≤ sg0 * 1000000000000000000 := Nat.le_of_ble_eq_true hchk.2
  have hR : (p0 : ℝ) * (denom : ℝ) ≤ (sg0 : ℝ) * (SW18 : ℝ) := by
    have h1 : (p0.toNat : ℝ) * (denom : ℝ) ≤ (sg0 : ℝ) * (1000000000000000000 : ℝ) := by exact_mod_cast hnat
    have hcast : (p0.toNat : ℝ) = (p0 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp_nn
    have hsw : (SW18 : ℝ) = (1000000000000000000 : ℝ) := by norm_num [SW18]
    rw [hcast, ← hsw] at h1; exact h1
  rw [hsg] at hR
  have hdR : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hd_pos
  have hswR : (0 : ℝ) < (SW18 : ℝ) := by norm_num [SW18]
  refine ⟨hp_nn, ?_⟩
  rw [div_le_iff₀ hswR]
  have : (p0 : ℝ) * (denom : ℝ) ≤ |val| * (SW18 : ℝ) * (denom : ℝ) := by linarith only [hR]
  exact le_of_mul_le_mul_right this hdR

/-- Maximum Rosser threshold of a descending prime block: above this capacity, `rosserSubsetWeight` is constant! -/
private def maxRosserCap : Bool → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | false, (_, cost) :: rest =>
    max (maxRosserCap false rest) (max (3 * cost + 1) (cost + maxRosserCap true rest))
  | true, (_, cost) :: rest =>
    max (maxRosserCap true rest) (cost + maxRosserCap false rest)

private lemma rosserSubsetWeight_const_of_ge :
    ∀ (blkRev : List (ℕ × ℕ)) (side : Bool) (k1 k2 : ℕ) (D : Finset ℕ),
      maxRosserCap side blkRev ≤ k1 → maxRosserCap side blkRev ≤ k2 →
      rosserSubsetWeight side k1 blkRev D = rosserSubsetWeight side k2 blkRev D
  | [], _, _, _, _, _, _ => by simp [rosserSubsetWeight]
  | (p, cost) :: rest, false, k1, k2, D, h1, h2 => by
    simp only [maxRosserCap] at h1 h2
    simp only [rosserSubsetWeight]
    by_cases hp : p ∈ D
    · have hc1 : cost ≤ k1 ∧ 3 * cost < k1 := by lia
      have hc2 : cost ≤ k2 ∧ 3 * cost < k2 := by lia
      simp only [hp, ↓reduceIte, hc1, hc2]
      rw [rosserSubsetWeight_const_of_ge rest true (k1 - cost) (k2 - cost) (D.erase p) (by lia) (by lia)]
    · simp only [hp, ↓reduceIte]
      exact rosserSubsetWeight_const_of_ge rest false k1 k2 D (by lia) (by lia)
  | (p, cost) :: rest, true, k1, k2, D, h1, h2 => by
    simp only [maxRosserCap] at h1 h2
    simp only [rosserSubsetWeight]
    by_cases hp : p ∈ D
    · have hc1 : cost ≤ k1 := by lia
      have hc2 : cost ≤ k2 := by lia
      simp only [hp, ↓reduceIte, hc1, hc2]
      rw [rosserSubsetWeight_const_of_ge rest false (k1 - cost) (k2 - cost) (D.erase p) (by lia) (by lia)]
    · simp only [hp, ↓reduceIte]
      exact rosserSubsetWeight_const_of_ge rest true k1 k2 D (by lia) (by lia)

private lemma headRowAt_of_ge {rows : List (SwSci18 × SwSci18)} {k : ℕ}
    (hne : rows ≠ []) (hge : rows.length - 1 ≤ k) :
    headRowAt rows k = headRowAt rows (rows.length - 1) := by
  unfold headRowAt
  have hpos : 0 < rows.length := List.length_pos_of_ne_nil hne
  by_cases heq : k = rows.length - 1
  · rw [heq]
  · have hgt : rows.length ≤ k := by lia
    have h1 : rows.getD k (rows.getLastD (SwSci18.one, SwSci18.zero)) =
        rows.getLastD (SwSci18.one, SwSci18.zero) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt]
    have h2 : rows.getD (rows.length - 1) (rows.getLastD (SwSci18.one, SwSci18.zero)) =
        rows.getLastD (SwSci18.one, SwSci18.zero) := by
      have hgen : ∀ (l : List (SwSci18 × SwSci18)) (d : SwSci18 × SwSci18), l ≠ [] →
          l.getD (l.length - 1) (l.getLastD d) = l.getLastD d := by
        intro l d
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons x xs ih =>
          cases xs with
          | nil => intro _; simp
          | cons y ys =>
            intro _
            simpa using ih (List.cons_ne_nil y ys)
      exact hgen rows (SwSci18.one, SwSci18.zero) hne
    rw [h1, h2]

/-! ## 8. Master Soundness Bridges for 14-Prime and 7-Prime Configurations -/

private lemma evalAbs14_sound
    {si fp : ℕ} {blk : List (ℕ × ℕ)} (hblk : headBlockFor si fp = blk)
    (hlen : blk.length = 14) (hnd : (blk.map Prod.fst).Nodup)
    (hP : ∀ x ∈ blk, Nat.Prime x.1)
    {denom denomLo denomHi : ℕ}
    (hdenom : denom = denomOf blk) (hdenomLo : denomLo = denomOf (blk.take 7))
    (hdenomHi : denomHi = denomOf (blk.drop 7))
    (hdenom_lt : 2 ^ 14 * denom < 2 ^ (L14 - 1))
    {capMax : ℕ} {getMobLo : Bool → Bool → ℕ → ℕ}
    (hget : ∀ side wantPos c, c ≤ capMax →
      getMobLo side wantPos c =
        mobiusUpFast masksLo7_14 (buildRawDirect denomLo wantPos (blk.take 7).reverse (L14 <<< 6) side c 1 true))
    (side : Bool) (k : ℕ) (hk : k ≤ capMax) :
    let ab := evalAbs14 denomHi getMobLo (blk.drop 7).reverse side k
    let E_h := blkPrimes blk
    ab < 2 ^ (L14 * 2 ^ 14) ∧
    (∀ u < 2 ^ 14, lane L14 u ab ≤ 2 ^ 14 * denom) ∧
    (∀ u < 2 ^ 14,
      (lane L14 u ab : ℝ) =
        (denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) E_h (maskToSet blk u)|) := by
  set blkLo := blk.take 7
  set blkHi := blk.drop 7
  have hsplit : blk = blkLo ++ blkHi := (List.take_append_drop 7 blk).symm
  have hlenLo : blkLo.length = 7 := by simp [blkLo, hlen]
  have hlenHi : blkHi.length = 7 := by simp [blkHi, hlen]
  have hnd_split : ((blkLo ++ blkHi).map Prod.fst).Nodup := by rwa [← hsplit]
  have hndLo : (blkLo.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append] at hnd_split; exact hnd_split.1
  have hndHi : (blkHi.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append] at hnd_split; exact hnd_split.2.1
  have hPLo : ∀ x ∈ blkLo, Nat.Prime x.1 := fun x hx => hP x (by rw [hsplit]; exact List.mem_append_left _ hx)
  have hPHi : ∀ x ∈ blkHi, Nat.Prime x.1 := fun x hx => hP x (by rw [hsplit]; exact List.mem_append_right _ hx)
  have hdenomLo_eq : denomLo = ∏ ℓ ∈ blkPrimes blkLo, (ℓ - 1) := by rw [hdenomLo, denomOf_eq_prod _ hndLo]
  have hdenomHi_eq : denomHi = ∏ ℓ ∈ blkPrimes blkHi, (ℓ - 1) := by rw [hdenomHi, denomOf_eq_prod _ hndHi]
  have hdenom_mul : denom = denomHi * denomLo := by
    have hdisj : Disjoint (blkPrimes blkLo) (blkPrimes blkHi) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [List.map_append, List.nodup_append] at hnd_split
      simp only [blkPrimes, List.mem_toFinset] at hp1 hp2
      exact hnd_split.2.2 p hp1 p hp2 rfl
    have hunion : blkPrimes blk = blkPrimes blkLo ∪ blkPrimes blkHi := by
      ext p; simp only [blkPrimes, Finset.mem_union, List.mem_toFinset]
      conv_lhs => rw [hsplit]
      simp [List.map_append]
    rw [hdenom, denomOf_eq_prod _ hnd, hunion, Finset.prod_union hdisj, ← hdenomLo_eq, ← hdenomHi_eq, Nat.mul_comm]
  have hbound7 : 2 ^ 7 * (denomHi * denomLo) < 2 ^ L14 := by
    rw [← hdenom_mul]
    have h1 : 2 ^ 7 * denom ≤ 2 ^ 14 * denom := Nat.mul_le_mul_right denom (by decide)
    have h2 : 2 ^ (L14 - 1) < 2 ^ L14 := Nat.pow_lt_pow_right (by decide) (by decide)
    lia
  have hdenomHi_pos : 0 < denomHi := by
    rw [hdenomHi_eq]
    apply Finset.prod_pos; intro ℓ hℓ
    simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hℓ
    rcases hℓ with ⟨x, hx, rfl⟩
    have := (hPHi x hx).two_le; lia
  have hass := assemble14FromHi_spec hlenLo hndLo hPLo hdenomHi_pos hdenomLo_eq hbound7 hget blkHi hnd_split hPHi
    side k 1 true hk (by decide) (by rw [Nat.one_mul, ← hdenomHi_eq])
  rw [hlenHi] at hass
  dsimp only at hass
  rw [show (7 + 7 : ℕ) = 14 from rfl] at hass
  obtain ⟨hp_lt, hn_lt, hle, hdiff⟩ := hass
  set posLo := assemble14FromHi denomHi true getMobLo blkHi.reverse (L14 <<< 13) side k 1 true
  set negLo := assemble14FromHi denomHi false getMobLo blkHi.reverse (L14 <<< 13) side k 1 true
  -- Apply `mobiusUpFast masksHi7_14` (= `mobList L14 14 7 7`)!
  have hnc_hi : ∀ x, x < 2 ^ (L14 * 2 ^ 14) → (∀ u < 2 ^ 14, lane L14 u x ≤ 2 ^ 7 * (denomHi * denomLo)) →
      ∀ u < 2 ^ 14,
        (∑ c ∈ (Finset.range (2 ^ 14)).filter (fun c =>
          (∀ b < 14, (b < 7 ∨ 7 + 7 ≤ b) → c.testBit b = u.testBit b) ∧
          (∀ b, 7 ≤ b → b < 7 + 7 → u.testBit b = true → c.testBit b = true)), lane L14 c x) < 2 ^ L14 := by
    intro x _ hxl u hu
    -- Only at most 2^7 elements have the same low 7 bits as `u`!
    set S := (Finset.range (2 ^ 14)).filter (fun c =>
      (∀ b < 14, (b < 7 ∨ 7 + 7 ≤ b) → c.testBit b = u.testBit b) ∧
      (∀ b, 7 ≤ b → b < 7 + 7 → u.testBit b = true → c.testBit b = true))
    have hcard : S.card ≤ 2 ^ 7 := by
      have hsub : S ⊆ (Finset.range (2 ^ 7)).image (fun cHi => 128 * cHi + u % 128) := by
        intro c hc
        simp only [S, Finset.mem_filter, Finset.mem_range] at hc
        rw [Finset.mem_image]
        refine ⟨c / 128, Finset.mem_range.mpr (by rw [Nat.div_lt_iff_lt_mul (by decide)]; lia), ?_⟩
        have hmod : c % 128 = u % 128 := by
          apply Nat.eq_of_testBit_eq; intro b
          rw [show (128 : ℕ) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hb : b < 7
          · simp [hb, hc.2.1 b (by lia) (Or.inl hb)]
          · simp [hb]
        rw [← hmod]; exact Nat.div_add_mod c 128
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    calc ∑ c ∈ S, lane L14 c x
        ≤ ∑ _ ∈ S, (2 ^ 7 * (denomHi * denomLo)) :=
          Finset.sum_le_sum (fun c hc => hxl c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1))
      _ = S.card * (2 ^ 7 * (denomHi * denomLo)) := by simp
      _ ≤ 2 ^ 7 * (2 ^ 7 * (denomHi * denomLo)) := Nat.mul_le_mul_right _ hcard
      _ = 2 ^ 14 * denom := by rw [hdenom_mul]; ring
      _ < 2 ^ L14 := lt_trans hdenom_lt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hmh_p := mobiusUpFast_mobList_lane L14 14 7 (by decide) 7 (by decide) posLo hp_lt
    (hnc_hi posLo hp_lt (fun u hu => (hle u hu).1))
  have hmh_n := mobiusUpFast_mobList_lane L14 14 7 (by decide) 7 (by decide) negLo hn_lt
    (hnc_hi negLo hn_lt (fun u hu => (hle u hu).2))
  have hmasks_eq : masksHi7_14 = mobList L14 14 7 7 := precompMasksHi7_eq_mobList L14
  set mp := mobiusUpFast masksHi7_14 posLo
  set mn := mobiusUpFast masksHi7_14 negLo
  rw [← hmasks_eq] at hmh_p hmh_n
  -- Prove each lane of `mp` and `mn` is `≤ 2^14 * denom < 2^(L14 - 1)`!
  have hle_m : ∀ u < 2 ^ 14, lane L14 u mp ≤ 2 ^ 14 * denom ∧ lane L14 u mn ≤ 2 ^ 14 * denom := by
    intro u hu
    rw [hmh_p.2 u hu, hmh_n.2 u hu]
    set S := (Finset.range (2 ^ 14)).filter (fun c =>
      (∀ b < 14, (b < 7 ∨ 7 + 7 ≤ b) → c.testBit b = u.testBit b) ∧
      (∀ b, 7 ≤ b → b < 7 + 7 → u.testBit b = true → c.testBit b = true))
    have hcard : S.card ≤ 2 ^ 7 := by
      have hsub : S ⊆ (Finset.range (2 ^ 7)).image (fun cHi => 128 * cHi + u % 128) := by
        intro c hc
        simp only [S, Finset.mem_filter, Finset.mem_range] at hc
        rw [Finset.mem_image]
        refine ⟨c / 128, Finset.mem_range.mpr (by rw [Nat.div_lt_iff_lt_mul (by decide)]; lia), ?_⟩
        have hmod : c % 128 = u % 128 := by
          apply Nat.eq_of_testBit_eq; intro b
          rw [show (128 : ℕ) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hb : b < 7
          · simp [hb, hc.2.1 b (by lia) (Or.inl hb)]
          · simp [hb]
        rw [← hmod]; exact Nat.div_add_mod c 128
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    constructor
    · calc _ ≤ ∑ _ ∈ S, (2 ^ 7 * (denomHi * denomLo)) :=
              Finset.sum_le_sum (fun c hc => (hle c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)).1)
        _ = S.card * (2 ^ 7 * (denomHi * denomLo)) := by simp
        _ ≤ 2 ^ 7 * (2 ^ 7 * (denomHi * denomLo)) := Nat.mul_le_mul_right _ hcard
        _ = 2 ^ 14 * denom := by rw [hdenom_mul]; ring
    · calc _ ≤ ∑ _ ∈ S, (2 ^ 7 * (denomHi * denomLo)) :=
              Finset.sum_le_sum (fun c hc => (hle c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)).2)
        _ = S.card * (2 ^ 7 * (denomHi * denomLo)) := by simp
        _ ≤ 2 ^ 7 * (2 ^ 7 * (denomHi * denomLo)) := Nat.mul_le_mul_right _ hcard
        _ = 2 ^ 14 * denom := by rw [hdenom_mul]; ring
  -- Apply `absDiffSWAR_spec`!
  have hg_lt : (1 <<< (L14 - 1)) < 2 ^ L14 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have hp_lt' : ((1 <<< (L14 - 1)) - 1) < 2 ^ L14 := lt_of_le_of_lt (Nat.sub_le _ _) hg_lt
  have hab := absDiffSWAR_spec L14 (by decide) (2 ^ 14) mp mn g14 p14 hmh_p.1 hmh_n.1
    (repBits_spec _ _ hg_lt 14).1 (repBits_spec _ _ hp_lt' 14).1
    (fun u hu => lt_of_le_of_lt (hle_m u hu).1 hdenom_lt)
    (fun u hu => lt_of_le_of_lt (hle_m u hu).2 hdenom_lt)
    (fun u hu => (repBits_lane hg_lt hu).trans (by rw [Nat.shiftLeft_eq, Nat.one_mul]))
    (fun u hu => (repBits_lane hp_lt' hu).trans (by rw [Nat.shiftLeft_eq, Nat.one_mul]))
  refine ⟨hab.1, fun u hu => ?_, fun u hu => ?_⟩
  · unfold evalAbs14; rw [hab.2 u hu]
    have h1 := (hle_m u hu).1; have h2 := (hle_m u hu).2; lia
  · unfold evalAbs14; rw [hab.2 u hu]
    have hnatAbs : ((Int.natAbs ((lane L14 u mp : ℤ) - (lane L14 u mn : ℤ)) : ℕ) : ℝ) =
        |(lane L14 u mp : ℝ) - (lane L14 u mn : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
    rw [hnatAbs]
    -- Show `(lane L14 u mp : ℝ) - (lane L14 u mn : ℝ) = denom * upperConductorCoeff ...`
    have hdiff_full : (lane L14 u mp : ℝ) - (lane L14 u mn : ℝ) =
        (denom : ℝ) * upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u) := by
      dsimp only [mp, mn]
      rw [hmh_p.2 u hu, hmh_n.2 u hu, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      set uLo := u % 128
      set uHi := u / 128
      have huLo : uLo < 2 ^ 7 := Nat.mod_lt u (by decide)
      have huHi : uHi < 2 ^ 7 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; lia
      have hu_eq : u = 128 * uHi + uLo := (Nat.div_add_mod u 128).symm
      -- Biject the `hi`-filter with `(range 128).filter (bitSub7 uHi)` via `cHi ↦ 128 * cHi + uLo`!
      set S_hi := (Finset.range (2 ^ 7)).filter (fun cHi => bitSub7 uHi cHi = true)
      set S_lo := (Finset.range (2 ^ 7)).filter (fun cLo => bitSub7 uLo cLo = true)
      have hbij1 : (∑ c ∈ (Finset.range (2 ^ 14)).filter (fun c =>
            (∀ b < 14, (b < 7 ∨ 7 + 7 ≤ b) → c.testBit b = u.testBit b) ∧
            (∀ b, 7 ≤ b → b < 7 + 7 → u.testBit b = true → c.testBit b = true)),
            ((lane L14 c posLo : ℝ) - (lane L14 c negLo : ℝ))) =
          ∑ cHi ∈ S_hi, ((lane L14 (128 * cHi + uLo) posLo : ℝ) - (lane L14 (128 * cHi + uLo) negLo : ℝ)) := by
        symm
        refine Finset.sum_bij (fun cHi _ => 128 * cHi + uLo) ?_ ?_ ?_ ?_
        · intro cHi hcHi
          simp only [S_hi, Finset.mem_filter, Finset.mem_range, bitSub7_iff huHi] at hcHi
          simp only [Finset.mem_filter, Finset.mem_range]
          have hlt : 128 * cHi + uLo < 2 ^ 14 := by lia
          have htb : ∀ b, (128 * cHi + uLo).testBit b = if b < 7 then uLo.testBit b else cHi.testBit (b - 7) := by
            intro b; have h := testBit_add_mul_two_pow (a := uLo) (b := cHi) (k := 7) (i := b) huLo
            simpa [Nat.add_comm, Nat.mul_comm] using h
          have htbu : ∀ b, u.testBit b = if b < 7 then uLo.testBit b else uHi.testBit (b - 7) := by
            intro b; rw [hu_eq]; have h := testBit_add_mul_two_pow (a := uLo) (b := uHi) (k := 7) (i := b) huLo
            simpa [Nat.add_comm, Nat.mul_comm] using h
          refine ⟨hlt, fun b hb hbr => ?_, fun b hb1 hb2 hub => ?_⟩
          · rw [htb b, htbu b]; have hb7 : b < 7 := by lia
            simp [hb7]
          · rw [htb b]; rw [htbu b] at hub
            have hnb : ¬(b < 7) := by lia
            simp only [hnb, ↓reduceIte] at hub ⊢
            exact hcHi.2 (b - 7) (by lia) hub
        · intro a _ b _ h; lia
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_range] at hc
          have hmod : c % 128 = uLo := by
            apply Nat.eq_of_testBit_eq; intro b
            dsimp only [uLo]
            rw [show (128 : ℕ) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
            by_cases hb : b < 7
            · simp [hb, hc.2.1 b (by lia) (Or.inl hb)]
            · simp [hb]
          refine ⟨c / 128, ?_, by rw [← hmod]; exact Nat.div_add_mod c 128⟩
          simp only [S_hi, Finset.mem_filter, Finset.mem_range, bitSub7_iff huHi]
          refine ⟨by rw [Nat.div_lt_iff_lt_mul (by decide)]; lia, fun b hb hub => ?_⟩
          have htb_c : (c / 128).testBit b = c.testBit (b + 7) := by
            rw [show (128 : ℕ) = 2 ^ 7 by decide, Nat.testBit_div_two_pow]
          have htb_u : uHi.testBit b = u.testBit (b + 7) := by
            rw [show uHi = u / 2 ^ 7 from rfl, Nat.testBit_div_two_pow]
          rw [htb_c]; rw [htb_u] at hub
          exact hc.2.2 (b + 7) (by lia) (by lia) hub
        · intro _ _; rfl
      rw [hbij1]
      have hinner : ∀ cHi ∈ S_hi,
          ((lane L14 (128 * cHi + uLo) posLo : ℝ) - (lane L14 (128 * cHi + uLo) negLo : ℝ)) =
          (denom : ℝ) * ∑ cLo ∈ S_lo,
            headRosserCoeff si fp side k (maskToSet blk (128 * cHi + cLo)) := by
        intro cHi hcHi
        have hcHi_lt : cHi < 2 ^ 7 := (Finset.mem_range.mp (Finset.mem_filter.mp hcHi).1)
        have h1 := hdiff uLo huLo cHi hcHi_lt
        simp only [↓reduceIte, one_mul, Nat.div_one, ← hdenom_mul] at h1
        dsimp only [posLo, negLo]
        rw [h1]
        refine congrArg _ (Finset.sum_congr rfl (fun cLo hcLo => ?_))
        have hcLo_lt : cLo < 2 ^ 7 := Finset.mem_range.mp (Finset.mem_filter.mp hcLo).1
        have hms : maskToSet blk (128 * cHi + cLo) = maskToSet blkLo cLo ∪ maskToSet blkHi cHi := by
          conv_lhs => rw [hsplit]
          have := maskToSet_split blkLo blkHi cLo cHi (by rwa [hlenLo]) (by rwa [hlenHi])
          simpa [hlenLo] using this
        simp only [headRosserCoeff, hblk, hms, ← hsplit]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      refine congrArg _ ?_
      -- Now match `∑ cHi ∈ S_hi, ∑ cLo ∈ S_lo, f (maskToSet blk (128 * cHi + cLo))` with `upperConductorCoeff`!
      unfold upperConductorCoeff
      rw [← Finset.sum_filter, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => maskToSet blk (128 * p.1 + p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S_hi, S_lo, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
                   bitSub7_iff huHi, bitSub7_iff huLo] at hp
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨maskToSet_subset_blkPrimes blk _, ?_⟩
        rw [maskToSet_subset_iff hnd (by rw [hlen]; exact hu) (by rw [hlen]; lia)]
        intro b hb hub
        rw [hlen] at hb
        have htbc : (128 * p.1 + p.2).testBit b = if b < 7 then p.2.testBit b else p.1.testBit (b - 7) := by
          have h := testBit_add_mul_two_pow (a := p.2) (b := p.1) (k := 7) (i := b) hp.2.1
          simpa [Nat.add_comm, Nat.mul_comm] using h
        have htbu : u.testBit b = if b < 7 then uLo.testBit b else uHi.testBit (b - 7) := by
          rw [hu_eq]; have h := testBit_add_mul_two_pow (a := uLo) (b := uHi) (k := 7) (i := b) huLo
          simpa [Nat.add_comm, Nat.mul_comm] using h
        rw [htbc]; rw [htbu] at hub
        by_cases hb7 : b < 7
        · simp only [hb7, ↓reduceIte] at hub ⊢; exact hp.2.2 b hb7 hub
        · simp only [hb7, ↓reduceIte] at hub ⊢; exact hp.1.2 (b - 7) (by lia) hub
      · intro p1 hp1 p2 hp2 heq
        simp only [S_hi, S_lo, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp1 hp2
        have hidx := maskToSet_inj hnd (by rw [hlen]; lia) (by rw [hlen]; lia) heq
        exact Prod.ext (by lia) (by lia)
      · intro D hD
        simp only [Finset.mem_filter, Finset.mem_powerset] at hD
        obtain ⟨c, hc, rfl⟩ := maskToSet_surj hnd hD.1
        rw [hlen] at hc
        have hsub_bits := (maskToSet_subset_iff hnd (by rw [hlen]; exact hu) (by rw [hlen]; exact hc)).mp hD.2
        refine ⟨(c / 128, c % 128), ?_, by rw [Nat.div_add_mod]⟩
        simp only [S_hi, S_lo, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
                   bitSub7_iff huHi, bitSub7_iff huLo]
        refine ⟨⟨by rw [Nat.div_lt_iff_lt_mul (by decide)]; lia, fun b hb hub => ?_⟩,
                ⟨Nat.mod_lt c (by decide), fun b hb hub => ?_⟩⟩
        · rw [show (128 : ℕ) = 2 ^ 7 by decide, Nat.testBit_div_two_pow]
          have hub' : u.testBit (b + 7) = true := by
            have : uHi.testBit b = u.testBit (b + 7) := by
              rw [show uHi = u / 2 ^ 7 from rfl, Nat.testBit_div_two_pow]
            rwa [← this]
          exact hsub_bits (b + 7) (by rw [hlen]; lia) hub'
        · rw [show (128 : ℕ) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
          have hub' : u.testBit b = true := by
            have : uLo.testBit b = u.testBit b := by
              dsimp only [uLo]
              rw [show (128 : ℕ) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
            rwa [← this]
          exact hsub_bits b (by rw [hlen]; lia) hub'
      · intro _ _; rfl
    rw [hdiff_full, abs_mul, abs_of_nonneg (Nat.cast_nonneg denom)]

private lemma evalAbs7_sound
    {si fp : ℕ} {blk : List (ℕ × ℕ)} (hblk : headBlockFor si fp = blk)
    (hlen : blk.length = 7) (hnd : (blk.map Prod.fst).Nodup)
    (hP : ∀ x ∈ blk, Nat.Prime x.1)
    {denom : ℕ} (hdenom : denom = denomOf blk)
    (hdenom_lt : 2 ^ 7 * denom < 2 ^ (L7 - 1))
    (side : Bool) (k : ℕ) :
    let ab := evalAbs7 denom blk.reverse side k
    let E_h := blkPrimes blk
    ab < 2 ^ (L7 * 2 ^ 7) ∧
    (∀ u < 2 ^ 7, lane L7 u ab ≤ 2 ^ 7 * denom) ∧
    (∀ u < 2 ^ 7,
      (lane L7 u ab : ℝ) =
        (denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) E_h (maskToSet blk u)|) := by
  have hdenom_eq : denom = ∏ ℓ ∈ blkPrimes blk, (ℓ - 1) := by rw [hdenom, denomOf_eq_prod _ hnd]
  have hmob := mobius7_spec (L := L7) (denom7 := denom) (by decide)
    (lt_trans hdenom_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
    hlen hnd hP hdenom_eq side k
  obtain ⟨hmp_lt, hmn_lt, hle, hdiff⟩ := hmob
  have hm7 : masks7 = precompMasks L7 7 := rfl
  rw [← hm7] at hmp_lt hmn_lt hle hdiff
  set mp := mobiusUpFast masks7 (buildRawDirect denom true blk.reverse (L7 <<< 6) side k 1 true)
  set mn := mobiusUpFast masks7 (buildRawDirect denom false blk.reverse (L7 <<< 6) side k 1 true)
  have hg_lt : (1 <<< (L7 - 1)) < 2 ^ L7 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have hp_lt' : ((1 <<< (L7 - 1)) - 1) < 2 ^ L7 := lt_of_le_of_lt (Nat.sub_le _ _) hg_lt
  have hab := absDiffSWAR_spec L7 (by decide) (2 ^ 7) mp mn g7 p7 hmp_lt hmn_lt
    (repBits_spec _ _ hg_lt 7).1 (repBits_spec _ _ hp_lt' 7).1
    (fun u hu => lt_of_le_of_lt (hle u hu).1 hdenom_lt)
    (fun u hu => lt_of_le_of_lt (hle u hu).2 hdenom_lt)
    (fun u hu => by simpa [g7, Nat.shiftLeft_eq] using repBits_lane hg_lt hu)
    (fun u hu => by simpa [p7, Nat.shiftLeft_eq] using repBits_lane hp_lt' hu)
  refine ⟨hab.1, fun u hu => ?_, fun u hu => ?_⟩
  · unfold evalAbs7; rw [hab.2 u hu]; dsimp only [mp, mn]; have h1 := (hle u hu).1; have h2 := (hle u hu).2; lia
  · unfold evalAbs7; rw [hab.2 u hu]
    have hnatAbs : ((Int.natAbs ((lane L7 u mp : ℤ) - (lane L7 u mn : ℤ)) : ℕ) : ℝ) =
        |(lane L7 u mp : ℝ) - (lane L7 u mn : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
    rw [hnatAbs]
    dsimp only [mp, mn]
    rw [hdiff u hu, abs_mul, abs_of_nonneg (Nat.cast_nonneg denom)]
    congr 2
    unfold upperConductorCoeff
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ => maskToSet blk c) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_range, bitSub7_iff hu] at hc
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨maskToSet_subset_blkPrimes blk c, ?_⟩
      rw [maskToSet_subset_iff hnd (by rw [hlen]; exact hu) (by rw [hlen]; exact hc.1)]
      intro b hb; rw [hlen] at hb; exact hc.2 b hb
    · intro c1 hc1 c2 hc2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hc1 hc2
      exact maskToSet_inj hnd (by rw [hlen]; exact hc1.1) (by rw [hlen]; exact hc2.1) heq
    · intro D hD
      simp only [Finset.mem_filter, Finset.mem_powerset] at hD
      obtain ⟨c, hc, rfl⟩ := maskToSet_surj hnd hD.1
      rw [hlen] at hc
      have hsub := (maskToSet_subset_iff hnd (by rw [hlen]; exact hu) (by rw [hlen]; exact hc)).mp hD.2
      refine ⟨c, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range, bitSub7_iff hu]
      exact ⟨hc, fun b hb => hsub b (by rw [hlen]; exact hb)⟩
    · intro c _; simp [headRosserCoeff, hblk]

private lemma list_lookup_append_of_mem {α β : Type} [BEq α] [LawfulBEq α]
    (l1 l2 : List (α × β)) {k : α} {v : β} (h : (k, v) ∈ l1) :
    (l1 ++ l2).lookup k = l1.lookup k := by
  induction l1 with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨r, rc⟩
    simp only [List.cons_append, List.lookup]
    rcases List.mem_cons.mp h with heq | htl
    · rcases heq with ⟨rfl, rfl⟩; simp
    · cases (k == r) <;> [exact ih htl; rfl]

private lemma list_lookup_append_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    (l1 l2 : List (α × β)) {k : α} (h : k ∉ l1.map Prod.fst) :
    (l1 ++ l2).lookup k = l2.lookup k := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, rc⟩
    simp only [List.cons_append, List.lookup]
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (k == r) = false := beq_false_of_ne h.1
    rw [hne]; exact ih h.2

private lemma list_getD_le_of_all {l : List ℕ} {B : ℕ} (h : l.all (· ≤ B) = true) (u : ℕ) :
    l.getD u 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : l[u]? with
  | none => exact Nat.zero_le B
  | some v => exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_of_getElem? hget))

private lemma dot14_memUpper
    {si fp : ℕ} {prim : Bool} {sn : ℕ} (hsn : sn ≤ 4)
    {blk : List (ℕ × ℕ)} (_hblk : headBlockFor si fp = blk)
    (hlen : blk.length = 14) (hnd : (blk.map Prod.fst).Nodup)
    (_hP : ∀ x ∈ blk, Nat.Prime x.1) (hge3 : ∀ x ∈ blk, 3 ≤ x.1)
    (hmaxDeg : ∀ u < 2 ^ 7, maskDeg (blk.take 7) u ≤ 500 ∧ maskDeg (blk.drop 7) u ≤ 500)
    {denom denomS : ℕ} (hdenom_pos : 0 < denom) (hdenomS : denomS = denom * S_HALF * S_HALF)
    (hdenom_lt : 2 ^ 14 * denom < 2 ^ 71)
    {wLo wHi : List ℕ}
    (hwLo : checkHalfWeightList prim sn MAX_HALF_W (blk.take 7) wLo = true)
    (hwHi : checkHalfWeightList prim sn MAX_HALF_W (blk.drop 7) wHi = true)
    (hwLo_b : wLo.all (· ≤ 2 ^ 94) = true)
    (hwHi_b : wHi.all (· ≤ 2 ^ 109) = true)
    {side : Bool} {k ab : ℕ}
    (hab_lt : ab < 2 ^ (L14 * 2 ^ 14))
    (hab_le : ∀ u < 2 ^ 14, lane L14 u ab ≤ 2 ^ 14 * denom)
    (hab_eq : ∀ u < 2 ^ 14,
      (lane L14 u ab : ℝ) =
        (denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|)
    {ref : SwSci18 × SwSci18}
    (hchk1 : checkNatLeSwSci (dotSWAR sh14 lm14 ab (buildFull14FromLists L14 blk wLo wHi).1) denomS ref.1 = true)
    (hchk2 : checkNatLeSwSci (dotSWAR sh14 lm14 ab (buildFull14FromLists L14 blk wLo wHi).2) denomS ref.2 = true) :
    SwSci18.MemUpper
      (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
        (effInterpWeight prim ((sn : ℝ) / 4)) (blkPrimes blk)) ref.1 ∧
    SwSci18.MemUpper
      (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
        (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) (blkPrimes blk)) ref.2 := by
  set blkLo := blk.take 7
  set blkHi := blk.drop 7
  have hsplit : blk = blkLo ++ blkHi := (List.take_append_drop 7 blk).symm
  have hlenLo : blkLo.length = 7 := by simp [blkLo, hlen]
  have hlenHi : blkHi.length = 7 := by simp [blkHi, hlen]
  have hnd_split : ((blkLo ++ blkHi).map Prod.fst).Nodup := by rwa [← hsplit]
  have hndLo : (blkLo.map Prod.fst).Nodup := by rw [List.map_append, List.nodup_append] at hnd_split; exact hnd_split.1
  have hndHi : (blkHi.map Prod.fst).Nodup := by rw [List.map_append, List.nodup_append] at hnd_split; exact hnd_split.2.1
  obtain ⟨hwLo_len, hwLo_spec⟩ := checkHalfWeightList_spec hndLo hwLo
  obtain ⟨hwHi_len, hwHi_spec⟩ := checkHalfWeightList_spec hndHi hwHi
  have h500 : 500 < 2 ^ 9 := by decide
  have h1000 : 1000 < 2 ^ 10 := by decide
  have hlo_lt : ∀ u < 2 ^ blkLo.length,
      wLo.getD u 0 < 2 ^ L14 ∧ wLo.getD u 0 * maskDeg blkLo u < 2 ^ L14 := fun u hu => by
    rw [hlenLo] at hu
    have hw : wLo.getD u 0 ≤ 2 ^ 94 := list_getD_le_of_all hwLo_b u
    have hdg := (hmaxDeg u hu).1
    have h2 : 2 ^ 94 < 2 ^ L14 := Nat.pow_lt_pow_right (by decide) (by decide)
    have h1 : 2 ^ 94 * 500 < 2 ^ L14 := by
      calc 2 ^ 94 * 500 < 2 ^ 94 * 2 ^ 9 := Nat.mul_lt_mul_of_pos_left h500 (Nat.two_pow_pos _)
        _ = 2 ^ (94 + 9) := (Nat.pow_add 2 94 9).symm
        _ < 2 ^ L14 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact ⟨lt_of_le_of_lt hw h2, lt_of_le_of_lt (Nat.mul_le_mul hw hdg) h1⟩
  have hhi_lt : ∀ u < 2 ^ blkHi.length,
      wHi.getD u 0 < 2 ^ (L14 * 128) ∧ wHi.getD u 0 * maskDeg blkHi u < 2 ^ (L14 * 128) := fun u hu => by
    rw [hlenHi] at hu
    have hw : wHi.getD u 0 ≤ 2 ^ 109 := list_getD_le_of_all hwHi_b u
    have hdg := (hmaxDeg u hu).2
    have h2 : 2 ^ 109 < 2 ^ L14 := Nat.pow_lt_pow_right (by decide) (by decide)
    have h1 : 2 ^ 109 * 500 < 2 ^ L14 := by
      calc 2 ^ 109 * 500 < 2 ^ 109 * 2 ^ 9 := Nat.mul_lt_mul_of_pos_left h500 (Nat.two_pow_pos _)
        _ = 2 ^ (109 + 9) := (Nat.pow_add 2 109 9).symm
        _ < 2 ^ L14 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hpow : 2 ^ L14 ≤ 2 ^ (L14 * 128) := Nat.pow_le_pow_right (by decide) (by decide)
    exact ⟨lt_of_le_of_lt hw (lt_of_lt_of_le h2 hpow),
           lt_of_le_of_lt (Nat.mul_le_mul hw hdg) (lt_of_lt_of_le h1 hpow)⟩
  obtain ⟨hpLo1, hpLo2, hpLo_ln⟩ := packHalfRev_lane hwLo_len hlo_lt
  obtain ⟨hpHi1, hpHi2, hpHi_ln⟩ := packHalfRev_lane hwHi_len hhi_lt
  rw [hlenLo] at hpLo1 hpLo2 hpLo_ln
  rw [hlenHi] at hpHi1 hpHi2 hpHi_ln
  set lo := packHalfRev L14 blkLo wLo
  set hi := packHalfRev (L14 * 128) blkHi wHi
  -- Tight tensor product bounds: `lo_i ≤ 2^94`, `hi_j ≤ 2^109`, `dg ≤ 500`, so every lane `< 2^213` and full dot `< 2^298 < 2^304`!
  have hmaxProd : ∀ i < 128, ∀ j < 128,
      lane L14 i lo.1 * lane (L14 * 128) j hi.1 ≤ 2 ^ 94 * 2 ^ 109 ∧
      lane L14 i lo.2 * lane (L14 * 128) j hi.1 ≤ 2 ^ 94 * 2 ^ 109 * 500 ∧
      lane L14 i lo.1 * lane (L14 * 128) j hi.2 ≤ 2 ^ 94 * 2 ^ 109 * 500 := by
    intro i hi' j hj'
    have hli := hpLo_ln i hi'; have hhj := hpHi_ln j hj'
    set uLo := (2 ^ 7 - 1) - i; set uHi := (2 ^ 7 - 1) - j
    have huLo : uLo < 2 ^ 7 := by lia
    have huHi : uHi < 2 ^ 7 := by lia
    have h1 : wLo.getD uLo 0 ≤ 2 ^ 94 := list_getD_le_of_all hwLo_b uLo
    have h2 : wHi.getD uHi 0 ≤ 2 ^ 109 := list_getD_le_of_all hwHi_b uHi
    have hd1 := (hmaxDeg uLo huLo).1
    have hd2 := (hmaxDeg uHi huHi).2
    rw [hli.1, hli.2, hhj.1, hhj.2]
    refine ⟨Nat.mul_le_mul h1 h2, ?_, ?_⟩
    · calc wLo.getD uLo 0 * maskDeg blkLo uLo * wHi.getD uHi 0
          = wLo.getD uLo 0 * wHi.getD uHi 0 * maskDeg blkLo uLo := by ring
        _ ≤ 2 ^ 94 * 2 ^ 109 * 500 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hd1
    · calc wLo.getD uLo 0 * (wHi.getD uHi 0 * maskDeg blkHi uHi)
          = wLo.getD uLo 0 * wHi.getD uHi 0 * maskDeg blkHi uHi := by ring
        _ ≤ 2 ^ 94 * 2 ^ 109 * 500 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hd2
  have hM2_lt : 2 ^ 94 * 2 ^ 109 * 1000 < 2 ^ L14 := by
    calc 2 ^ 94 * 2 ^ 109 * 1000 < 2 ^ 94 * 2 ^ 109 * 2 ^ 10 :=
          Nat.mul_lt_mul_of_pos_left h1000 (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
      _ = 2 ^ (94 + 109 + 10) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ < 2 ^ L14 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hM2_0 : 2 ^ 94 * 2 ^ 109 < 2 ^ L14 := by
    rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have hM2_5 : 2 ^ 94 * 2 ^ 109 * 500 < 2 ^ L14 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by decide : 500 ≤ 1000)) hM2_lt
  have h27 : (2 ^ 7 : ℕ) = 128 := by decide
  rw [h27] at hpLo1 hpLo2 hpHi1 hpHi2
  obtain ⟨ht1_lt, ht1_ln⟩ := tensorProd_lane (L := L14) (N1 := 128) (N2 := 128) hpLo1 hpHi1
    (fun i hi' j hj' => lt_of_le_of_lt (hmaxProd i hi' j hj').1 hM2_0)
  obtain ⟨ht2a_lt, ht2a_ln⟩ := tensorProd_lane (L := L14) (N1 := 128) (N2 := 128) hpLo2 hpHi1
    (fun i hi' j hj' => lt_of_le_of_lt (hmaxProd i hi' j hj').2.1 hM2_5)
  obtain ⟨ht2b_lt, ht2b_ln⟩ := tensorProd_lane (L := L14) (N1 := 128) (N2 := 128) hpLo1 hpHi2
    (fun i hi' j hj' => lt_of_le_of_lt (hmaxProd i hi' j hj').2.2 hM2_5)
  obtain ⟨ht2_lt, ht2_ln⟩ := lane_add_no_carry L14 (128 * 128) (lo.2 * hi.1) (lo.1 * hi.2) ht2a_lt ht2b_lt (by
    intro idx hidx
    have hq : idx / 128 < 128 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; lia
    have hr : idx % 128 < 128 := Nat.mod_lt idx (by decide)
    have hidx_eq : 128 * (idx / 128) + idx % 128 = idx := Nat.div_add_mod idx 128
    rw [← hidx_eq, ht2a_ln _ hr _ hq, ht2b_ln _ hr _ hq]
    have hp := hmaxProd _ hr _ hq
    calc _ ≤ 2 ^ 94 * 2 ^ 109 * 500 + 2 ^ 94 * 2 ^ 109 * 500 := Nat.add_le_add hp.2.1 hp.2.2
      _ = 2 ^ 94 * 2 ^ 109 * 1000 := by ring
      _ < 2 ^ L14 := hM2_lt)
  -- Check Kronecker slice bound `< 2^L14` for BOTH `lo.1 * hi.1` and `lo.2 * hi.1 + lo.1 * hi.2`!
  have hW_bound : ∀ v < 2 ^ 14,
      lane L14 v (lo.1 * hi.1) ≤ 2 ^ 94 * 2 ^ 109 * 1000 ∧
      lane L14 v (lo.2 * hi.1 + lo.1 * hi.2) ≤ 2 ^ 94 * 2 ^ 109 * 1000 := by
    intro v hv
    have hq : v / 128 < 128 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; lia
    have hr : v % 128 < 128 := Nat.mod_lt v (by decide)
    have hv_eq : 128 * (v / 128) + v % 128 = v := Nat.div_add_mod v 128
    rw [← hv_eq, ht1_ln _ hr _ hq, ht2_ln _ (by lia), ht2a_ln _ hr _ hq, ht2b_ln _ hr _ hq]
    have hp := hmaxProd _ hr _ hq
    exact ⟨le_trans hp.1 (Nat.le_mul_of_pos_right _ (by decide : 0 < 1000)),
           by calc _ ≤ 2 ^ 94 * 2 ^ 109 * 500 + 2 ^ 94 * 2 ^ 109 * 500 := Nat.add_le_add hp.2.1 hp.2.2
                 _ = 2 ^ 94 * 2 ^ 109 * 1000 := by ring⟩
  have hslice_gen : ∀ W, (∀ v < 2 ^ 14, lane L14 v W ≤ 2 ^ 94 * 2 ^ 109 * 1000) →
      ∀ s < 2 ^ 14, (∑ u ∈ Finset.range (2 ^ 14),
        if u ≤ s then lane L14 u ab * lane L14 (s - u) W else 0) < 2 ^ L14 := by
    intro W hW s hs
    have htot : 2 ^ 14 * (2 ^ 71 * (2 ^ 94 * 2 ^ 109 * 1000)) < 2 ^ L14 := by
      have ha : 2 ^ 14 * 2 ^ 71 * 1000 < 2 ^ 100 := by decide
      have hb : 2 ^ 94 * 2 ^ 109 < 2 ^ 204 := by decide
      calc 2 ^ 14 * (2 ^ 71 * (2 ^ 94 * 2 ^ 109 * 1000))
          = (2 ^ 14 * 2 ^ 71 * 1000) * (2 ^ 94 * 2 ^ 109) := by ring
        _ < 2 ^ 100 * 2 ^ 204 := Nat.mul_lt_mul_of_lt_of_lt ha hb
        _ = 2 ^ L14 := by rw [← Nat.pow_add]; congr 1
    calc ∑ u ∈ Finset.range (2 ^ 14), (if u ≤ s then lane L14 u ab * lane L14 (s - u) W else 0)
        ≤ ∑ _ ∈ Finset.range (2 ^ 14), (2 ^ 71 * (2 ^ 94 * 2 ^ 109 * 1000)) := by
          apply Finset.sum_le_sum; intro u hu
          have hu' := Finset.mem_range.mp hu
          split
          · exact Nat.mul_le_mul (le_of_lt (lt_of_le_of_lt (hab_le u hu') hdenom_lt)) (hW (s - u) (by lia))
          · exact Nat.zero_le _
      _ = 2 ^ 14 * (2 ^ 71 * (2 ^ 94 * 2 ^ 109 * 1000)) := by simp
      _ < 2 ^ L14 := htot
  have h14 : (128 * 128 : ℕ) = 2 ^ 14 := by decide
  rw [h14] at ht1_lt ht2_lt
  have hdot1 := dotSWAR_eq_sum (L := L14) (N := 2 ^ 14) (by decide) hab_lt ht1_lt
    (hslice_gen _ (fun v hv => (hW_bound v hv).1))
  have hdot2 := dotSWAR_eq_sum (L := L14) (N := 2 ^ 14) (by decide) hab_lt ht2_lt
    (hslice_gen _ (fun v hv => (hW_bound v hv).2))
  -- Now prove the real inequality `fullConductorSum * denomS ≤ dotSWAR` for BOTH mass and deg!
  have hS_pos : (0 : ℝ) < (S_HALF : ℝ) := by norm_num [S_HALF]
  have hdS_pos : 0 < denomS := by rw [hdenomS]; exact Nat.mul_pos (Nat.mul_pos hdenom_pos (by decide)) (by decide)
  have hlane_weight : ∀ u < 2 ^ 14,
      let U := maskToSet blk u
      let j := 2 ^ 14 - 1 - u
      effInterpWeight prim ((sn : ℝ) / 4) U * ((S_HALF : ℝ) * (S_HALF : ℝ)) ≤
        (lane L14 j (lo.1 * hi.1) : ℝ) ∧
      effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U * ((S_HALF : ℝ) * (S_HALF : ℝ)) ≤
        (lane L14 j (lo.2 * hi.1 + lo.1 * hi.2) : ℝ) := by
    intro u hu
    set uLo := u % 128; set uHi := u / 128
    have huLo : uLo < 128 := Nat.mod_lt u (by decide)
    have huHi : uHi < 128 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; lia
    set jLo := 127 - uLo; set jHi := 127 - uHi
    have hjLo : jLo < 128 := by lia
    have hjHi : jHi < 128 := by lia
    have hj_eq : 2 ^ 14 - 1 - u = 128 * jHi + jLo := by
      have := Nat.div_add_mod u 128; lia
    have hU_split : maskToSet blk u = maskToSet blkLo uLo ∪ maskToSet blkHi uHi := by
      conv_lhs => rw [hsplit, ← Nat.div_add_mod u 128]
      have := maskToSet_split blkLo blkHi uLo uHi (by rwa [hlenLo]) (by rwa [hlenHi])
      simpa [hlenLo] using this
    have hdisjU : Disjoint (maskToSet blkLo uLo) (maskToSet blkHi uHi) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rw [List.map_append, List.nodup_append] at hnd_split
      have h1 := maskToSet_subset_blkPrimes blkLo uLo hp1
      have h2 := maskToSet_subset_blkPrimes blkHi uHi hp2
      simp only [blkPrimes, List.mem_toFinset] at h1 h2
      exact hnd_split.2.2 p h1 p h2 rfl
    have hge3Lo : ∀ ℓ ∈ maskToSet blkLo uLo, 3 ≤ ℓ := fun ℓ hℓ => by
      have hm := maskToSet_subset_blkPrimes blkLo uLo hℓ
      simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩; exact hge3 x (by rw [hsplit]; exact List.mem_append_left _ hx)
    have hge3Hi : ∀ ℓ ∈ maskToSet blkHi uHi, 3 ≤ ℓ := fun ℓ hℓ => by
      have hm := maskToSet_subset_blkPrimes blkHi uHi hℓ
      simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩; exact hge3 x (by rw [hsplit]; exact List.mem_append_right _ hx)
    have hwL := checkHalfWeight_sound prim sn hsn hge3Lo (hwLo_spec uLo (by rwa [hlenLo])).1
    have hwH := checkHalfWeight_sound prim sn hsn hge3Hi (hwHi_spec uHi (by rwa [hlenHi])).1
    have hnnL : 0 ≤ effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blkLo uLo) := by
      rw [effInterpWeight_eq_closed prim _ hge3Lo]
      cases prim <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hnnH : 0 ≤ effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blkHi uHi) := by
      rw [effInterpWeight_eq_closed prim _ hge3Hi]
      cases prim <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hprod_le : effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) * ((S_HALF : ℝ) * (S_HALF : ℝ)) ≤
        (wLo.getD uLo 0 : ℝ) * (wHi.getD uHi 0 : ℝ) := by
      rw [hU_split, effInterpWeight_union prim _ hdisjU hge3Lo hge3Hi]
      have h1 : effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blkLo uLo) * (S_HALF : ℝ) ≤ (wLo.getD uLo 0 : ℝ) :=
        (le_div_iff₀ hS_pos).mp hwL
      have h2 : effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blkHi uHi) * (S_HALF : ℝ) ≤ (wHi.getD uHi 0 : ℝ) :=
        (le_div_iff₀ hS_pos).mp hwH
      calc effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blkLo uLo) *
              effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blkHi uHi) * ((S_HALF : ℝ) * (S_HALF : ℝ))
          = (effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blkLo uLo) * (S_HALF : ℝ)) *
            (effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blkHi uHi) * (S_HALF : ℝ)) := by ring
        _ ≤ (wLo.getD uLo 0 : ℝ) * (wHi.getD uHi 0 : ℝ) :=
            mul_le_mul h1 h2 (mul_nonneg hnnH (le_of_lt hS_pos)) (Nat.cast_nonneg _)
    have hli := hpLo_ln jLo hjLo; have hhj := hpHi_ln jHi hjHi
    have huLo_rev : (2 ^ 7 - 1) - jLo = uLo := by lia
    have huHi_rev : (2 ^ 7 - 1) - jHi = uHi := by lia
    rw [huLo_rev] at hli; rw [huHi_rev] at hhj
    have hl1 : lane L14 (2 ^ 14 - 1 - u) (lo.1 * hi.1) = wLo.getD uLo 0 * wHi.getD uHi 0 := by
      rw [hj_eq, ht1_ln jLo hjLo jHi hjHi, hli.1, hhj.1]
    have hl2 : lane L14 (2 ^ 14 - 1 - u) (lo.2 * hi.1 + lo.1 * hi.2) =
        wLo.getD uLo 0 * wHi.getD uHi 0 * (maskDeg blkLo uLo + maskDeg blkHi uHi) := by
      rw [hj_eq, ht2_ln _ (by lia), ht2a_ln jLo hjLo jHi hjHi, ht2b_ln jLo hjLo jHi hjHi,
          hli.1, hli.2, hhj.1, hhj.2]
      ring
    have hdeg_eq : headDegOf blk (maskToSet blk u) = (maskDeg blkLo uLo : ℝ) + (maskDeg blkHi uHi : ℝ) := by
      rw [hU_split]
      unfold headDegOf
      rw [Finset.sum_union hdisjU]
      have hcostLo : ∀ p ∈ blkPrimes blkLo, headCostOf blk p = headCostOf blkLo p := fun p hp => by
        unfold headCostOf; rw [hsplit]
        simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hp
        rcases hp with ⟨⟨p', c'⟩, hmem, rfl⟩
        rw [list_lookup_append_of_mem blkLo blkHi hmem]
      have hcostHi : ∀ p ∈ blkPrimes blkHi, headCostOf blk p = headCostOf blkHi p := fun p hp => by
        unfold headCostOf; rw [hsplit]
        have hnotLo : p ∉ blkLo.map Prod.fst := by
          rw [List.map_append, List.nodup_append] at hnd_split
          simp only [blkPrimes, List.mem_toFinset] at hp
          intro hL; exact hnd_split.2.2 p hL p hp rfl
        rw [list_lookup_append_of_not_mem blkLo blkHi hnotLo]
      have h1 : (∑ p ∈ maskToSet blkLo uLo, (headCostOf blk p : ℝ)) = headDegOf blkLo (maskToSet blkLo uLo) := by
        unfold headDegOf; apply Finset.sum_congr rfl; intro p hp
        rw [hcostLo p (maskToSet_subset_blkPrimes blkLo uLo hp)]
      have h2 : (∑ p ∈ maskToSet blkHi uHi, (headCostOf blk p : ℝ)) = headDegOf blkHi (maskToSet blkHi uHi) := by
        unfold headDegOf; apply Finset.sum_congr rfl; intro p hp
        rw [hcostHi p (maskToSet_subset_blkPrimes blkHi uHi hp)]
      rw [h1, h2, ← maskDeg_eq_headDegOf blkLo hndLo uLo (by rwa [hlenLo]),
          ← maskDeg_eq_headDegOf blkHi hndHi uHi (by rwa [hlenHi])]
    refine ⟨by rw [hl1, Nat.cast_mul]; exact hprod_le, ?_⟩
    rw [hl2, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, hdeg_eq]
    have hdg_nn : (0 : ℝ) ≤ (maskDeg blkLo uLo : ℝ) + (maskDeg blkHi uHi : ℝ) := by positivity
    calc effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) *
            ((maskDeg blkLo uLo : ℝ) + (maskDeg blkHi uHi : ℝ)) * ((S_HALF : ℝ) * (S_HALF : ℝ))
        = (effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) * ((S_HALF : ℝ) * (S_HALF : ℝ))) *
          ((maskDeg blkLo uLo : ℝ) + (maskDeg blkHi uHi : ℝ)) := by ring
      _ ≤ (wLo.getD uLo 0 : ℝ) * (wHi.getD uHi 0 : ℝ) *
          ((maskDeg blkLo uLo : ℝ) + (maskDeg blkHi uHi : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod_le hdg_nn
  -- Finally connect `fullConductorSum` to `Finset.range (2 ^ 14)` sum via `maskToSet blk` bijection!
  have hsum_bij : ∀ (wfn : Finset ℕ → ℝ),
      fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk)) wfn (blkPrimes blk) =
      ∑ u ∈ Finset.range (2 ^ 14),
        wfn (maskToSet blk u) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)| := by
    intro wfn; unfold fullConductorSum; symm
    refine Finset.sum_bij (fun u _ => maskToSet blk u) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_powerset.mpr (maskToSet_subset_blkPrimes blk u)
    · intro u1 h1 u2 h2 heq; exact maskToSet_inj hnd (by rw [hlen]; exact Finset.mem_range.mp h1) (by rw [hlen]; exact Finset.mem_range.mp h2) heq
    · intro U hU; obtain ⟨u, hu, rfl⟩ := maskToSet_surj hnd (Finset.mem_powerset.mp hU)
      exact ⟨u, Finset.mem_range.mpr (by rwa [← hlen]), rfl⟩
    · intro _ _; rfl
  have hnn_f1 : 0 ≤ fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
      (effInterpWeight prim ((sn : ℝ) / 4)) (blkPrimes blk) := by
    rw [hsum_bij]; apply Finset.sum_nonneg; intro u hu
    have hge3U : ∀ ℓ ∈ maskToSet blk u, 3 ≤ ℓ := fun ℓ hℓ => by
      have hm := maskToSet_subset_blkPrimes blk u hℓ
      simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩; exact hge3 x hx
    rw [effInterpWeight_eq_closed prim _ hge3U]
    cases prim <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> positivity
  have hnn_f2 : 0 ≤ fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
      (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) (blkPrimes blk) := by
    rw [hsum_bij]; apply Finset.sum_nonneg; intro u hu
    have hge3U : ∀ ℓ ∈ maskToSet blk u, 3 ≤ ℓ := fun ℓ hℓ => by
      have hm := maskToSet_subset_blkPrimes blk u hℓ
      simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩; exact hge3 x hx
    have hdg_nn : 0 ≤ headDegOf blk (maskToSet blk u) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    rw [effInterpWeight_eq_closed prim _ hge3U]
    cases prim <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> positivity
  have hle1 : fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
      (effInterpWeight prim ((sn : ℝ) / 4)) (blkPrimes blk) * (denomS : ℝ) ≤
      (dotSWAR sh14 lm14 ab (buildFull14FromLists L14 blk wLo wHi).1 : ℝ) := by
    change _ ≤ (dotSWAR sh14 lm14 ab (lo.1 * hi.1) : ℝ)
    rw [show sh14 = L14 * (2 ^ 14 - 1) from rfl, show lm14 = (1 <<< L14) - 1 from rfl, hdot1,
        hsum_bij, Finset.sum_mul, Nat.cast_sum]
    apply Finset.sum_le_sum; intro u hu
    have hu' := Finset.mem_range.mp hu
    rw [hdenomS, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hab_eq u hu']
    have hw := (hlane_weight u hu').1
    calc effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) *
            |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)| *
            ((denom : ℝ) * (S_HALF : ℝ) * (S_HALF : ℝ))
        = ((denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|) *
          (effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) * ((S_HALF : ℝ) * (S_HALF : ℝ))) := by ring
      _ ≤ ((denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|) *
          (lane L14 (2 ^ 14 - 1 - u) (lo.1 * hi.1) : ℝ) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  have hle2 : fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
      (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) (blkPrimes blk) * (denomS : ℝ) ≤
      (dotSWAR sh14 lm14 ab (buildFull14FromLists L14 blk wLo wHi).2 : ℝ) := by
    change _ ≤ (dotSWAR sh14 lm14 ab (lo.2 * hi.1 + lo.1 * hi.2) : ℝ)
    rw [show sh14 = L14 * (2 ^ 14 - 1) from rfl, show lm14 = (1 <<< L14) - 1 from rfl, hdot2,
        hsum_bij, Finset.sum_mul, Nat.cast_sum]
    apply Finset.sum_le_sum; intro u hu
    have hu' := Finset.mem_range.mp hu
    rw [hdenomS, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hab_eq u hu']
    have hw := (hlane_weight u hu').2
    calc effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) * headDegOf blk (maskToSet blk u) *
            |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)| *
            ((denom : ℝ) * (S_HALF : ℝ) * (S_HALF : ℝ))
        = ((denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|) *
          (effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) * headDegOf blk (maskToSet blk u) * ((S_HALF : ℝ) * (S_HALF : ℝ))) := by ring
      _ ≤ ((denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|) *
          (lane L14 (2 ^ 14 - 1 - u) (lo.2 * hi.1 + lo.1 * hi.2) : ℝ) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  exact ⟨checkNatLeSwSci_sound hnn_f1 hdS_pos hle1 hchk1,
         checkNatLeSwSci_sound hnn_f2 hdS_pos hle2 hchk2⟩

/-- General 7-prime single-`(sn, side, k)` soundness bridge (for `8_19_F`)! -/
private lemma dot7_memUpper
    {si fp : ℕ} {prim : Bool} {sn : ℕ} (hsn : sn ≤ 4)
    {blk : List (ℕ × ℕ)} (_hblk : headBlockFor si fp = blk)
    (hlen : blk.length = 7) (hnd : (blk.map Prod.fst).Nodup)
    (_hP : ∀ x ∈ blk, Nat.Prime x.1) (hge3 : ∀ x ∈ blk, 3 ≤ x.1)
    (hmaxDeg : ∀ u < 2 ^ 7, maskDeg blk u ≤ 200)
    {denom denomS : ℕ} (hdenom_pos : 0 < denom) (hdenomS : denomS = denom * S_HALF)
    (hdenom_lt : 2 ^ 7 * denom < 2 ^ 30)
    {ws : List ℕ}
    (hws : checkHalfWeightList prim sn MAX_HALF_W blk ws = true)
    {side : Bool} {k ab : ℕ}
    (hab_lt : ab < 2 ^ (L7 * 2 ^ 7))
    (hab_le : ∀ u < 2 ^ 7, lane L7 u ab ≤ 2 ^ 7 * denom)
    (hab_eq : ∀ u < 2 ^ 7,
      (lane L7 u ab : ℝ) =
        (denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|)
    {ref : SwSci18 × SwSci18}
    (hchk1 : checkNatLeSwSci (dotSWAR sh7 lm7 ab (packHalfRev L7 blk ws).1) denomS ref.1 = true)
    (hchk2 : checkNatLeSwSci (dotSWAR sh7 lm7 ab (packHalfRev L7 blk ws).2) denomS ref.2 = true) :
    SwSci18.MemUpper
      (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
        (effInterpWeight prim ((sn : ℝ) / 4)) (blkPrimes blk)) ref.1 ∧
    SwSci18.MemUpper
      (fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
        (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) (blkPrimes blk)) ref.2 := by
  obtain ⟨hws_len, hws_spec⟩ := checkHalfWeightList_spec hnd hws
  have hlt : ∀ u < 2 ^ blk.length,
      ws.getD u 0 < 2 ^ L7 ∧ ws.getD u 0 * maskDeg blk u < 2 ^ L7 := fun u hu => by
    rw [hlen] at hu
    have hw := (hws_spec u (by rwa [hlen])).2
    have hdg := hmaxDeg u hu
    have h1 : MAX_HALF_W * 200 < 2 ^ L7 := by decide
    have h2 : MAX_HALF_W < 2 ^ L7 := by decide
    exact ⟨lt_of_le_of_lt hw h2, lt_of_le_of_lt (Nat.mul_le_mul hw hdg) h1⟩
  obtain ⟨hp1, hp2, hp_ln⟩ := packHalfRev_lane hws_len hlt
  rw [hlen] at hp1 hp2 hp_ln
  set pk := packHalfRev L7 blk ws
  have hslice_gen : ∀ W, (∀ v < 2 ^ 7, lane L7 v W ≤ MAX_HALF_W * 200) →
      ∀ s < 2 ^ 7, (∑ u ∈ Finset.range (2 ^ 7),
        if u ≤ s then lane L7 u ab * lane L7 (s - u) W else 0) < 2 ^ L7 := by
    intro W hW s hs
    have htot : 2 ^ 7 * (2 ^ 30 * (MAX_HALF_W * 200)) < 2 ^ L7 := by decide
    calc ∑ u ∈ Finset.range (2 ^ 7), (if u ≤ s then lane L7 u ab * lane L7 (s - u) W else 0)
        ≤ ∑ _ ∈ Finset.range (2 ^ 7), (2 ^ 30 * (MAX_HALF_W * 200)) := by
          apply Finset.sum_le_sum; intro u hu
          have hu' := Finset.mem_range.mp hu
          split
          · exact Nat.mul_le_mul (le_of_lt (lt_of_le_of_lt (hab_le u hu') hdenom_lt)) (hW (s - u) (by lia))
          · exact Nat.zero_le _
      _ = 2 ^ 7 * (2 ^ 30 * (MAX_HALF_W * 200)) := by simp
      _ < 2 ^ L7 := htot
  have hdot1 := dotSWAR_eq_sum (L := L7) (N := 2 ^ 7) (by decide) hab_lt hp1
    (hslice_gen pk.1 (fun v hv => by
      rw [(hp_ln v hv).1]
      have hw := (hws_spec (2 ^ 7 - 1 - v) (by rw [hlen]; lia)).2
      exact le_trans hw (Nat.le_mul_of_pos_right _ (by decide))))
  have hdot2 := dotSWAR_eq_sum (L := L7) (N := 2 ^ 7) (by decide) hab_lt hp2
    (hslice_gen pk.2 (fun v hv => by
      rw [(hp_ln v hv).2]
      exact Nat.mul_le_mul (hws_spec (2 ^ 7 - 1 - v) (by rw [hlen]; lia)).2 (hmaxDeg _ (by lia))))
  have hS_pos : (0 : ℝ) < (S_HALF : ℝ) := by norm_num [S_HALF]
  have hdS_pos : 0 < denomS := by rw [hdenomS]; exact Nat.mul_pos hdenom_pos (by decide)
  have hsum_bij : ∀ (wfn : Finset ℕ → ℝ),
      fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk)) wfn (blkPrimes blk) =
      ∑ u ∈ Finset.range (2 ^ 7),
        wfn (maskToSet blk u) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)| := by
    intro wfn; unfold fullConductorSum; symm
    refine Finset.sum_bij (fun u _ => maskToSet blk u) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_powerset.mpr (maskToSet_subset_blkPrimes blk u)
    · intro u1 h1 u2 h2 heq; exact maskToSet_inj hnd (by rw [hlen]; exact Finset.mem_range.mp h1) (by rw [hlen]; exact Finset.mem_range.mp h2) heq
    · intro U hU; obtain ⟨u, hu, rfl⟩ := maskToSet_surj hnd (Finset.mem_powerset.mp hU)
      exact ⟨u, Finset.mem_range.mpr (by rwa [← hlen]), rfl⟩
    · intro _ _; rfl
  have hnn_f1 : 0 ≤ fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
      (effInterpWeight prim ((sn : ℝ) / 4)) (blkPrimes blk) := by
    rw [hsum_bij]; apply Finset.sum_nonneg; intro u _
    have hge3U : ∀ ℓ ∈ maskToSet blk u, 3 ≤ ℓ := fun ℓ hℓ => by
      have hm := maskToSet_subset_blkPrimes blk u hℓ
      simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩; exact hge3 x hx
    rw [effInterpWeight_eq_closed prim _ hge3U]
    cases prim <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> positivity
  have hnn_f2 : 0 ≤ fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
      (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) (blkPrimes blk) := by
    rw [hsum_bij]; apply Finset.sum_nonneg; intro u _
    have hge3U : ∀ ℓ ∈ maskToSet blk u, 3 ≤ ℓ := fun ℓ hℓ => by
      have hm := maskToSet_subset_blkPrimes blk u hℓ
      simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩; exact hge3 x hx
    have hdg_nn : 0 ≤ headDegOf blk (maskToSet blk u) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    rw [effInterpWeight_eq_closed prim _ hge3U]
    cases prim <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> positivity
  have hle1 : fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
      (effInterpWeight prim ((sn : ℝ) / 4)) (blkPrimes blk) * (denomS : ℝ) ≤
      (dotSWAR sh7 lm7 ab pk.1 : ℝ) := by
    rw [show sh7 = L7 * (2 ^ 7 - 1) from rfl, show lm7 = (1 <<< L7) - 1 from rfl, hdot1,
        hsum_bij, Finset.sum_mul, Nat.cast_sum]
    apply Finset.sum_le_sum; intro u hu
    have hu' := Finset.mem_range.mp hu
    have hge3U : ∀ ℓ ∈ maskToSet blk u, 3 ≤ ℓ := fun ℓ hℓ => by
      have hm := maskToSet_subset_blkPrimes blk u hℓ
      simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩; exact hge3 x hx
    have hw := (le_div_iff₀ hS_pos).mp (checkHalfWeight_sound prim sn hsn hge3U (hws_spec u (by rwa [hlen])).1)
    have hrev : 2 ^ 7 - 1 - (2 ^ 7 - 1 - u) = u := by lia
    have hln := (hp_ln (2 ^ 7 - 1 - u) (by lia)).1
    rw [hrev] at hln
    rw [hdenomS, Nat.cast_mul, Nat.cast_mul, hab_eq u hu', hln]
    calc effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) *
            |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)| *
            ((denom : ℝ) * (S_HALF : ℝ))
        = ((denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|) *
          (effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) * (S_HALF : ℝ)) := by ring
      _ ≤ ((denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|) *
          (ws.getD u 0 : ℝ) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  have hle2 : fullConductorSum (upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk))
      (fun U => effInterpWeight prim ((sn : ℝ) / 4) U * headDegOf blk U) (blkPrimes blk) * (denomS : ℝ) ≤
      (dotSWAR sh7 lm7 ab pk.2 : ℝ) := by
    rw [show sh7 = L7 * (2 ^ 7 - 1) from rfl, show lm7 = (1 <<< L7) - 1 from rfl, hdot2,
        hsum_bij, Finset.sum_mul, Nat.cast_sum]
    apply Finset.sum_le_sum; intro u hu
    have hu' := Finset.mem_range.mp hu
    have hge3U : ∀ ℓ ∈ maskToSet blk u, 3 ≤ ℓ := fun ℓ hℓ => by
      have hm := maskToSet_subset_blkPrimes blk u hℓ
      simp only [blkPrimes, List.mem_toFinset, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩; exact hge3 x hx
    have hw := (le_div_iff₀ hS_pos).mp (checkHalfWeight_sound prim sn hsn hge3U (hws_spec u (by rwa [hlen])).1)
    have hrev : 2 ^ 7 - 1 - (2 ^ 7 - 1 - u) = u := by lia
    have hln := (hp_ln (2 ^ 7 - 1 - u) (by lia)).2
    rw [hrev] at hln
    rw [hdenomS, Nat.cast_mul, Nat.cast_mul, hab_eq u hu', hln, Nat.cast_mul,
        ← maskDeg_eq_headDegOf blk hnd u (by rwa [hlen])]
    calc effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) * (maskDeg blk u : ℝ) *
            |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)| *
            ((denom : ℝ) * (S_HALF : ℝ))
        = ((denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|) *
          ((effInterpWeight prim ((sn : ℝ) / 4) (maskToSet blk u) * (S_HALF : ℝ)) * (maskDeg blk u : ℝ)) := by ring
      _ ≤ ((denom : ℝ) * |upperConductorCoeff (headRosserCoeff si fp side k) (blkPrimes blk) (maskToSet blk u)|) *
          ((ws.getD u 0 : ℝ) * (maskDeg blk u : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  exact ⟨checkNatLeSwSci_sound hnn_f1 hdS_pos hle1 hchk1,
         checkNatLeSwSci_sound hnn_f2 hdS_pos hle2 hchk2⟩

/-! ## 9. Block Structural Facts (Decided Once) & Exported Theorems -/

private lemma blk_deg_le_sum (blk : List (ℕ × ℕ)) (u : ℕ) :
    maskDeg blk u ≤ blk.foldl (fun a x => a + x.2) 0 := by
  have hfold_add : ∀ (l : List (ℕ × ℕ)) (a : ℕ), l.foldl (fun x y => x + y.2) a = a + l.foldl (fun x y => x + y.2) 0 := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ih (a + x.2), ih x.2]; lia
  induction blk using List.reverseRecOn generalizing u with
  | nil => simp [maskDeg]
  | append_singleton blk hd ih =>
    rcases hd with ⟨q, cost⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hu : u < 2 ^ (blk.length + 1)
    · rw [maskDeg_concat blk q cost u hu]
      split
      · exact le_trans (ih u) (Nat.le_add_right _ _)
      · exact Nat.add_le_add_right (ih _) cost
    · -- Only ever called for `u < 2^7`, wait: for general `u`, `maskDeg` only inspects bits `< blk.length + 1`!
      have hmod : maskDeg (blk ++ [(q, cost)]) u = maskDeg (blk ++ [(q, cost)]) (u % 2 ^ (blk.length + 1)) := by
        unfold maskDeg; congr 1
        apply List.filter_congr; intro i hi
        simp only [List.length_append, List.length_singleton, List.mem_range] at hi
        rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
      rw [hmod, maskDeg_concat blk q cost _ (Nat.mod_lt u (Nat.two_pow_pos _))]
      split
      · exact le_trans (ih _) (Nat.le_add_right _ _)
      · exact Nat.add_le_add_right (ih _) cost

private lemma wPrimT_bounds :
    (wPrimTLo_0.all (· ≤ 2 ^ 94) = true ∧ wPrimTHi_0.all (· ≤ 2 ^ 109) = true) ∧
    (wPrimTLo_1.all (· ≤ 2 ^ 94) = true ∧ wPrimTHi_1.all (· ≤ 2 ^ 109) = true) ∧
    (wPrimTLo_2.all (· ≤ 2 ^ 94) = true ∧ wPrimTHi_2.all (· ≤ 2 ^ 109) = true) ∧
    (wPrimTLo_3.all (· ≤ 2 ^ 94) = true ∧ wPrimTHi_3.all (· ≤ 2 ^ 109) = true) ∧
    (wPrimTLo_4.all (· ≤ 2 ^ 94) = true ∧ wPrimTHi_4.all (· ≤ 2 ^ 109) = true) := by
  decide +kernel

private lemma wPrimF_bounds :
    (wPrimFLo_0.all (· ≤ 2 ^ 94) = true ∧ wPrimFHi_0.all (· ≤ 2 ^ 109) = true) ∧
    (wPrimFLo_1.all (· ≤ 2 ^ 94) = true ∧ wPrimFHi_1.all (· ≤ 2 ^ 109) = true) ∧
    (wPrimFLo_2.all (· ≤ 2 ^ 94) = true ∧ wPrimFHi_2.all (· ≤ 2 ^ 109) = true) ∧
    (wPrimFLo_3.all (· ≤ 2 ^ 94) = true ∧ wPrimFHi_3.all (· ≤ 2 ^ 109) = true) ∧
    (wPrimFLo_4.all (· ≤ 2 ^ 94) = true ∧ wPrimFHi_4.all (· ≤ 2 ^ 109) = true) := by
  decide +kernel

private lemma blk16_facts :
    headBlockFor 16 47 = blk16_47 ∧ blk16_47.length = 14 ∧ (blk16_47.map Prod.fst).Nodup ∧
    (∀ x ∈ blk16_47, Nat.Prime x.1) ∧ (∀ x ∈ blk16_47, 3 ≤ x.1) ∧
    (∀ u < 2 ^ 7, maskDeg (blk16_47.take 7) u ≤ 500 ∧ maskDeg (blk16_47.drop 7) u ≤ 500) ∧
    0 < denom16 ∧ 2 ^ 14 * denom16 < 2 ^ 71 ∧ 2 ^ 14 * denom16 < 2 ^ (L14 - 1) := by
  have hd71 : 2 ^ 14 * denom16 < 2 ^ 71 := by decide
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, by decide, hd71,
          lt_trans hd71 (Nat.pow_lt_pow_right (by decide) (by decide))⟩
  · intro x hx
    simp only [blk16_47, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro u _
    exact ⟨le_trans (blk_deg_le_sum (blk16_47.take 7) u) (by decide),
           le_trans (blk_deg_le_sum (blk16_47.drop 7) u) (by decide)⟩

private lemma blk8_facts :
    headBlockFor 8 47 = blk8_47 ∧ blk8_47.length = 14 ∧ (blk8_47.map Prod.fst).Nodup ∧
    (∀ x ∈ blk8_47, Nat.Prime x.1) ∧ (∀ x ∈ blk8_47, 3 ≤ x.1) ∧
    (∀ u < 2 ^ 7, maskDeg (blk8_47.take 7) u ≤ 500 ∧ maskDeg (blk8_47.drop 7) u ≤ 500) ∧
    0 < denom8 ∧ 2 ^ 14 * denom8 < 2 ^ 71 ∧ 2 ^ 14 * denom8 < 2 ^ (L14 - 1) := by
  have hd71 : 2 ^ 14 * denom8 < 2 ^ 71 := by decide
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, by decide, hd71,
          lt_trans hd71 (Nat.pow_lt_pow_right (by decide) (by decide))⟩
  · intro x hx
    simp only [blk8_47, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro u _
    exact ⟨le_trans (blk_deg_le_sum (blk8_47.take 7) u) (by decide),
           le_trans (blk_deg_le_sum (blk8_47.drop 7) u) (by decide)⟩

private lemma blk19_facts :
    headBlockFor 8 19 = blk8_19 ∧ blk8_19.length = 7 ∧ (blk8_19.map Prod.fst).Nodup ∧
    (∀ x ∈ blk8_19, Nat.Prime x.1) ∧ (∀ x ∈ blk8_19, 3 ≤ x.1) ∧
    (∀ u < 2 ^ 7, maskDeg blk8_19 u ≤ 200) ∧
    0 < denom19 ∧ 2 ^ 7 * denom19 < 2 ^ 30 ∧ 2 ^ 7 * denom19 < 2 ^ (L7 - 1) ∧
    maxRosserCap false blk8_19.reverse = 145 ∧ maxRosserCap true blk8_19.reverse = 144 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro x hx
    simp only [blk8_19, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro u _
    exact le_trans (blk_deg_le_sum blk8_19 u) (by decide)

/-- Canonical rows0 accessor matching `SwAuditData.getSwHeadSeed`. -/
def swHeadRows0 (si fp : ℕ) (prim : Bool) (sn : ℕ) : List (SwSci18 × SwSci18) :=
  match SwAuditData.getSwHeadSeed si fp prim sn 0 with
  | some sd => sd.rows0
  | none => []

/-- Canonical rows1 accessor matching `SwAuditData.getSwHeadSeed`. -/
def swHeadRows1 (si fp : ℕ) (prim : Bool) (sn : ℕ) : List (SwSci18 × SwSci18) :=
  match SwAuditData.getSwHeadSeed si fp prim sn 0 with
  | some sd => sd.rows1
  | none => []

/-- Canonical `princLo` accessor matching `SwAuditData.getSwHeadSeed`. -/
def swHeadPrincLo (si fp : ℕ) (prim : Bool) (sn cap : ℕ) : ℤ :=
  match SwAuditData.getSwHeadSeed si fp prim sn cap with
  | some sd => sd.princLo
  | none => 0

/-- Exact certified capacity upper bound for each of the 4 folded-head configurations. -/
def swHeadCapMax (si fp : ℕ) (prim : Bool) : ℕ :=
  if si == 16 && fp == 47 && prim then 290
  else if si == 8 && fp == 47 && prim then 270
  else if si == 8 && fp == 47 && !prim then 286
  else if si == 8 && fp == 19 && !prim then 566
  else 0

/-- Monotonicity of `SwHeadSeedValid` in `capMax`. -/
theorem SwHeadSeedValid.mono {si fp : ℕ} {prim : Bool} {sn capMax₁ capMax₂ : ℕ}
    {rows0 rows1 : List (SwSci18 × SwSci18)} {princLoOf : ℕ → ℤ}
    (hle : capMax₁ ≤ capMax₂)
    (h : SwHeadSeedValid si fp prim sn capMax₂ rows0 rows1 princLoOf) :
    SwHeadSeedValid si fp prim sn capMax₁ rows0 rows1 princLoOf where
  rows0_ne := h.rows0_ne
  rows1_ne := h.rows1_ne
  upper_mass_ge := fun k hk => h.upper_mass_ge k (le_trans hk hle)
  upper_deg_ge := fun k hk => h.upper_deg_ge k (le_trans hk hle)
  lower_mass_ge := fun k hk => h.lower_mass_ge k (le_trans hk hle)
  lower_deg_ge := fun k hk => h.lower_deg_ge k (le_trans hk hle)
  princLo_nn := fun k hk => h.princLo_nn k (le_trans hk hle)
  princLo_le := fun k hk => h.princLo_le k (le_trans hk hle)

private lemma array_getD_eq_toList_getD {α : Type} (a : Array α) (i : ℕ) (d : α) :
    a.getD i d = a.toList.getD i d := by
  rcases a with ⟨l⟩
  unfold Array.getD
  by_cases h : i < l.length
  · simp [h]
  · simp [h, List.getD_eq_getElem?_getD]

private lemma checkCap5_extract {sh lm denomS ab : ℕ} {pw : PackedW5}
    {r0 r1 r2 r3 r4 : SwSci18 × SwSci18}
    (h : checkCap5 sh lm denomS ab pw r0 r1 r2 r3 r4 = true) :
    (checkNatLeSwSci (dotSWAR sh lm ab pw.w0.1) denomS r0.1 = true ∧
     checkNatLeSwSci (dotSWAR sh lm ab pw.w0.2) denomS r0.2 = true) ∧
    (checkNatLeSwSci (dotSWAR sh lm ab pw.w1.1) denomS r1.1 = true ∧
     checkNatLeSwSci (dotSWAR sh lm ab pw.w1.2) denomS r1.2 = true) ∧
    (checkNatLeSwSci (dotSWAR sh lm ab pw.w2.1) denomS r2.1 = true ∧
     checkNatLeSwSci (dotSWAR sh lm ab pw.w2.2) denomS r2.2 = true) ∧
    (checkNatLeSwSci (dotSWAR sh lm ab pw.w3.1) denomS r3.1 = true ∧
     checkNatLeSwSci (dotSWAR sh lm ab pw.w3.2) denomS r3.2 = true) ∧
    (checkNatLeSwSci (dotSWAR sh lm ab pw.w4.1) denomS r4.1 = true ∧
     checkNatLeSwSci (dotSWAR sh lm ab pw.w4.2) denomS r4.2 = true) := by
  unfold checkCap5 at h
  simp only [Bool.and_eq_true] at h
  exact ⟨⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2⟩,
         ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩,
         ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩,
         ⟨h.1.1.1.2, h.1.1.2⟩,
         ⟨h.1.2, h.2⟩⟩

private lemma weights14_extract {prim : Bool} {blk : List (ℕ × ℕ)} {wL0 wH0 wL1 wH1 wL2 wH2 wL3 wH3 wL4 wH4 : List ℕ}
    (h : checkHalfWeightList prim 0 MAX_HALF_W (blk.take 7) wL0 &&
         checkHalfWeightList prim 0 MAX_HALF_W (blk.drop 7) wH0 &&
         checkHalfWeightList prim 1 MAX_HALF_W (blk.take 7) wL1 &&
         checkHalfWeightList prim 1 MAX_HALF_W (blk.drop 7) wH1 &&
         checkHalfWeightList prim 2 MAX_HALF_W (blk.take 7) wL2 &&
         checkHalfWeightList prim 2 MAX_HALF_W (blk.drop 7) wH2 &&
         checkHalfWeightList prim 3 MAX_HALF_W (blk.take 7) wL3 &&
         checkHalfWeightList prim 3 MAX_HALF_W (blk.drop 7) wH3 &&
         checkHalfWeightList prim 4 MAX_HALF_W (blk.take 7) wL4 &&
         checkHalfWeightList prim 4 MAX_HALF_W (blk.drop 7) wH4 = true) :
    (checkHalfWeightList prim 0 MAX_HALF_W (blk.take 7) wL0 = true ∧ checkHalfWeightList prim 0 MAX_HALF_W (blk.drop 7) wH0 = true) ∧
    (checkHalfWeightList prim 1 MAX_HALF_W (blk.take 7) wL1 = true ∧ checkHalfWeightList prim 1 MAX_HALF_W (blk.drop 7) wH1 = true) ∧
    (checkHalfWeightList prim 2 MAX_HALF_W (blk.take 7) wL2 = true ∧ checkHalfWeightList prim 2 MAX_HALF_W (blk.drop 7) wH2 = true) ∧
    (checkHalfWeightList prim 3 MAX_HALF_W (blk.take 7) wL3 = true ∧ checkHalfWeightList prim 3 MAX_HALF_W (blk.drop 7) wH3 = true) ∧
    (checkHalfWeightList prim 4 MAX_HALF_W (blk.take 7) wL4 = true ∧ checkHalfWeightList prim 4 MAX_HALF_W (blk.drop 7) wH4 = true) := by
  simp only [Bool.and_eq_true] at h
  exact ⟨⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2⟩,
         ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩,
         ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩,
         ⟨h.1.1.1.2, h.1.1.2⟩,
         ⟨h.1.2, h.2⟩⟩

/-- **Soundness of `(si=16, fp=47, prim=true)` folded head seed (`capMax = 290`, `sn ∈ 0..4`).** -/
theorem swHeadSeed_16_47_T_valid (sn : ℕ) (hsn : sn ≤ 4) :
    SwHeadSeedValid 16 47 true sn 290
      (swHeadRows0 16 47 true sn) (swHeadRows1 16 47 true sn) (swHeadPrincLo 16 47 true sn) := by
  obtain ⟨hblk, hlen, hnd, hP, hge3, hmaxDeg, hdPos, hd71, hdL14⟩ := blk16_facts
  have hwAll := weights14_extract weights_16_47_T_ok
  have hwB := wPrimT_bounds
  have hprEq := hd_16_47_T_pr_eq
  have hL := hd_16_47_T_lengths
  have hget : ∀ side wantPos c, c ≤ 290 →
      getMobLo16 side wantPos c =
        mobiusUpFast masksLo7_14 (buildRawDirect denom16Lo wantPos (blk16_47.take 7).reverse (L14 <<< 6) side c 1 true) :=
    fun side wantPos c hc => getMobLo16_eq side wantPos c (by lia)
  have hne : ∀ {α : Type} {l : List α} {n : ℕ}, l.length = n → 0 < n → l ≠ [] := fun hl hn hnil => by
    subst hnil; simp at hl; lia
  have hpr_simp : ∀ (pr : Array ℤ) (k : ℕ), pr = hd_16_47_T_0_pr → k ≤ 290 →
      pr.getD (min k (pr.size - 1)) 0 = hd_16_47_T_0_pr.toList.getD k 0 := by
    intro pr k heq hk; subst heq
    have hsz : hd_16_47_T_0_pr.size = 688 := hL.2.2.2.2.2.2.2.2.2.2
    rw [hsz, min_eq_left (by lia), array_getD_eq_toList_getD]
  have hab0 : ∀ k ≤ 290,
      let ab := evalAbs14 denom16Hi getMobLo16 blk16HiRev false k
      ab < 2 ^ (L14 * 2 ^ 14) ∧ (∀ u < 2 ^ 14, lane L14 u ab ≤ 2 ^ 14 * denom16) ∧
      (∀ u < 2 ^ 14, (lane L14 u ab : ℝ) = (denom16 : ℝ) *
        |upperConductorCoeff (headRosserCoeff 16 47 false k) (blkPrimes blk16_47) (maskToSet blk16_47 u)|) :=
    fun k hk => evalAbs14_sound hblk hlen hnd hP rfl rfl rfl hdL14 hget false k hk
  have hab1 : ∀ k ≤ 290,
      let ab := evalAbs14 denom16Hi getMobLo16 blk16HiRev true k
      ab < 2 ^ (L14 * 2 ^ 14) ∧ (∀ u < 2 ^ 14, lane L14 u ab ≤ 2 ^ 14 * denom16) ∧
      (∀ u < 2 ^ 14, (lane L14 u ab : ℝ) = (denom16 : ℝ) *
        |upperConductorCoeff (headRosserCoeff 16 47 true k) (blkPrimes blk16_47) (maskToSet blk16_47 u)|) :=
    fun k hk => evalAbs14_sound hblk hlen hnd hP rfl rfl rfl hdL14 hget true k hk
  have hpr_ok : ∀ k ≤ 290,
      0 ≤ hd_16_47_T_0_pr.toList.getD k 0 ∧
      (hd_16_47_T_0_pr.toList.getD k 0 : ℝ) / (SW18 : ℝ) ≤
        |upperConductorCoeff (headRosserCoeff 16 47 false k) (blkPrimes blk16_47) ∅| := by
    intro k hk
    have hc := check_16_47_T_s0_all k hk
    simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
    obtain ⟨_, _, heq⟩ := hab0 k hk
    have hsg0 : ((evalAbs14 denom16Hi getMobLo16 blk16HiRev false k &&& lm14 : ℕ) : ℝ) =
        (denom16 : ℝ) * |upperConductorCoeff (headRosserCoeff 16 47 false k) (blkPrimes blk16_47) ∅| := by
      have h0 := heq 0 (by decide)
      rw [maskToSet_zero] at h0
      have hlm : evalAbs14 denom16Hi getMobLo16 blk16HiRev false k &&& lm14 =
          lane L14 0 (evalAbs14 denom16Hi getMobLo16 blk16HiRev false k) := by
        simpa [lm14] using lane_eq_swar L14 0 (evalAbs14 denom16Hi getMobLo16 blk16HiRev false k)
      rw [hlm]; exact h0
    exact checkPrincLo_sound hdPos hsg0 hc.1
  have hsn_cases : sn = 0 ∨ sn = 1 ∨ sn = 2 ∨ sn = 3 ∨ sn = 4 := by lia
  rcases hsn_cases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨hne hL.1 (by decide), hne hL.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_0, hpr_simp _ k rfl hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_0, hpr_simp _ k rfl hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.1 (by decide), hne hL.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_1, hpr_simp _ k hprEq.1 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_1, hpr_simp _ k hprEq.1 hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_2, hpr_simp _ k hprEq.2.1 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_2, hpr_simp _ k hprEq.2.1 hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_3, hpr_simp _ k hprEq.2.2.1 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_3, hpr_simp _ k hprEq.2.2.1 hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.2.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_16_47_T_s0_all k hk; simp only [step16T, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_16_47_T_s1_all k hk; simp only [step16T, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_4, hpr_simp _ k hprEq.2.2.2 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_16_47_T_4, hpr_simp _ k hprEq.2.2.2 hk, hblk, blkPrimes] using (hpr_ok k hk).2

/-- **Soundness of `(si=8, fp=47, prim=true)` folded head seed (`capMax = 270`, `sn ∈ 0..4`).** -/
theorem swHeadSeed_8_47_T_valid (sn : ℕ) (hsn : sn ≤ 4) :
    SwHeadSeedValid 8 47 true sn 270
      (swHeadRows0 8 47 true sn) (swHeadRows1 8 47 true sn) (swHeadPrincLo 8 47 true sn) := by
  obtain ⟨hblk, hlen, hnd, hP, hge3, hmaxDeg, hdPos, hd71, hdL14⟩ := blk8_facts
  have hwAll := weights14_extract weights_8_47_T_ok
  have hwB := wPrimT_bounds
  have hprEq := hd_8_47_pr_eq
  have hL := hd_8_47_T_lengths
  have hget : ∀ side wantPos c, c ≤ 270 →
      getMobLo8 side wantPos c =
        mobiusUpFast masksLo7_14 (buildRawDirect denom8Lo wantPos (blk8_47.take 7).reverse (L14 <<< 6) side c 1 true) :=
    fun side wantPos c hc => getMobLo8_eq side wantPos c (by lia)
  have hne : ∀ {α : Type} {l : List α} {n : ℕ}, l.length = n → 0 < n → l ≠ [] := fun hl hn hnil => by
    subst hnil; simp at hl; lia
  have hpr_simp : ∀ (pr : Array ℤ) (k : ℕ), pr = hd_8_47_T_0_pr → k ≤ 270 →
      pr.getD (min k (pr.size - 1)) 0 = hd_8_47_T_0_pr.toList.getD k 0 := by
    intro pr k heq hk; subst heq
    have hsz : hd_8_47_T_0_pr.size = 347 := hL.2.2.2.2.2.2.2.2.2.2
    rw [hsz, min_eq_left (by lia), array_getD_eq_toList_getD]
  have hab0 : ∀ k ≤ 270,
      let ab := evalAbs14 denom8Hi getMobLo8 blk8HiRev false k
      ab < 2 ^ (L14 * 2 ^ 14) ∧ (∀ u < 2 ^ 14, lane L14 u ab ≤ 2 ^ 14 * denom8) ∧
      (∀ u < 2 ^ 14, (lane L14 u ab : ℝ) = (denom8 : ℝ) *
        |upperConductorCoeff (headRosserCoeff 8 47 false k) (blkPrimes blk8_47) (maskToSet blk8_47 u)|) :=
    fun k hk => evalAbs14_sound hblk hlen hnd hP rfl rfl rfl hdL14 hget false k hk
  have hab1 : ∀ k ≤ 270,
      let ab := evalAbs14 denom8Hi getMobLo8 blk8HiRev true k
      ab < 2 ^ (L14 * 2 ^ 14) ∧ (∀ u < 2 ^ 14, lane L14 u ab ≤ 2 ^ 14 * denom8) ∧
      (∀ u < 2 ^ 14, (lane L14 u ab : ℝ) = (denom8 : ℝ) *
        |upperConductorCoeff (headRosserCoeff 8 47 true k) (blkPrimes blk8_47) (maskToSet blk8_47 u)|) :=
    fun k hk => evalAbs14_sound hblk hlen hnd hP rfl rfl rfl hdL14 hget true k hk
  have hpr_ok : ∀ k ≤ 270,
      0 ≤ hd_8_47_T_0_pr.toList.getD k 0 ∧
      (hd_8_47_T_0_pr.toList.getD k 0 : ℝ) / (SW18 : ℝ) ≤
        |upperConductorCoeff (headRosserCoeff 8 47 false k) (blkPrimes blk8_47) ∅| := by
    intro k hk
    have hc := check_8_47_T_s0_all k hk
    simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
    obtain ⟨_, _, heq⟩ := hab0 k hk
    have hsg0 : ((evalAbs14 denom8Hi getMobLo8 blk8HiRev false k &&& lm14 : ℕ) : ℝ) =
        (denom8 : ℝ) * |upperConductorCoeff (headRosserCoeff 8 47 false k) (blkPrimes blk8_47) ∅| := by
      have h0 := heq 0 (by decide)
      rw [maskToSet_zero] at h0
      have hlm : evalAbs14 denom8Hi getMobLo8 blk8HiRev false k &&& lm14 =
          lane L14 0 (evalAbs14 denom8Hi getMobLo8 blk8HiRev false k) := by
        simpa [lm14] using lane_eq_swar L14 0 (evalAbs14 denom8Hi getMobLo8 blk8HiRev false k)
      rw [hlm]; exact h0
    exact checkPrincLo_sound hdPos hsg0 hc.1
  have hsn_cases : sn = 0 ∨ sn = 1 ∨ sn = 2 ∨ sn = 3 ∨ sn = 4 := by lia
  rcases hsn_cases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨hne hL.1 (by decide), hne hL.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_0, hpr_simp _ k rfl hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_0, hpr_simp _ k rfl hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.1 (by decide), hne hL.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_1, hpr_simp _ k hprEq.1 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_1, hpr_simp _ k hprEq.1 hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_2, hpr_simp _ k hprEq.2.1 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_2, hpr_simp _ k hprEq.2.1 hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_3, hpr_simp _ k hprEq.2.2.1 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_3, hpr_simp _ k hprEq.2.2.1 hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.2.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_T_s0_all k hk; simp only [checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_T_s1_all k hk; simp only [checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_4, hpr_simp _ k hprEq.2.2.2.1 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_T_4, hpr_simp _ k hprEq.2.2.2.1 hk, hblk, blkPrimes] using (hpr_ok k hk).2

/-- **Soundness of `(si=8, fp=47, prim=false)` folded head seed (`capMax = 286`, `sn ∈ 0..4`).** -/
theorem swHeadSeed_8_47_F_valid (sn : ℕ) (hsn : sn ≤ 4) :
    SwHeadSeedValid 8 47 false sn 286
      (swHeadRows0 8 47 false sn) (swHeadRows1 8 47 false sn) (swHeadPrincLo 8 47 false sn) := by
  obtain ⟨hblk, hlen, hnd, hP, hge3, hmaxDeg, hdPos, hd71, hdL14⟩ := blk8_facts
  have hwAll := weights14_extract weights_8_47_F_ok
  have hwB := wPrimF_bounds
  have hprEq := hd_8_47_pr_eq
  have hL := hd_8_47_F_lengths
  have hget : ∀ side wantPos c, c ≤ 286 →
      getMobLo8 side wantPos c =
        mobiusUpFast masksLo7_14 (buildRawDirect denom8Lo wantPos (blk8_47.take 7).reverse (L14 <<< 6) side c 1 true) :=
    fun side wantPos c hc => getMobLo8_eq side wantPos c (by lia)
  have hne : ∀ {α : Type} {l : List α} {n : ℕ}, l.length = n → 0 < n → l ≠ [] := fun hl hn hnil => by
    subst hnil; simp at hl; lia
  have hpr_simp : ∀ (pr : Array ℤ) (k : ℕ), pr = hd_8_47_F_0_pr → k ≤ 286 →
      pr.getD (min k (pr.size - 1)) 0 = hd_8_47_F_0_pr.toList.getD k 0 := by
    intro pr k heq hk; subst heq
    have hsz : hd_8_47_F_0_pr.size = 347 := hL.2.2.2.2.2.2.2.2.2.2
    rw [hsz, min_eq_left (by lia), array_getD_eq_toList_getD]
  have hab0 : ∀ k ≤ 286,
      let ab := evalAbs14 denom8Hi getMobLo8 blk8HiRev false k
      ab < 2 ^ (L14 * 2 ^ 14) ∧ (∀ u < 2 ^ 14, lane L14 u ab ≤ 2 ^ 14 * denom8) ∧
      (∀ u < 2 ^ 14, (lane L14 u ab : ℝ) = (denom8 : ℝ) *
        |upperConductorCoeff (headRosserCoeff 8 47 false k) (blkPrimes blk8_47) (maskToSet blk8_47 u)|) :=
    fun k hk => evalAbs14_sound hblk hlen hnd hP rfl rfl rfl hdL14 hget false k hk
  have hab1 : ∀ k ≤ 286,
      let ab := evalAbs14 denom8Hi getMobLo8 blk8HiRev true k
      ab < 2 ^ (L14 * 2 ^ 14) ∧ (∀ u < 2 ^ 14, lane L14 u ab ≤ 2 ^ 14 * denom8) ∧
      (∀ u < 2 ^ 14, (lane L14 u ab : ℝ) = (denom8 : ℝ) *
        |upperConductorCoeff (headRosserCoeff 8 47 true k) (blkPrimes blk8_47) (maskToSet blk8_47 u)|) :=
    fun k hk => evalAbs14_sound hblk hlen hnd hP rfl rfl rfl hdL14 hget true k hk
  have hpr_ok : ∀ k ≤ 286,
      0 ≤ hd_8_47_F_0_pr.toList.getD k 0 ∧
      (hd_8_47_F_0_pr.toList.getD k 0 : ℝ) / (SW18 : ℝ) ≤
        |upperConductorCoeff (headRosserCoeff 8 47 false k) (blkPrimes blk8_47) ∅| := by
    intro k hk
    have hc := check_8_47_F_s0_all k hk
    simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
    obtain ⟨_, _, heq⟩ := hab0 k hk
    have hsg0 : ((evalAbs14 denom8Hi getMobLo8 blk8HiRev false k &&& lm14 : ℕ) : ℝ) =
        (denom8 : ℝ) * |upperConductorCoeff (headRosserCoeff 8 47 false k) (blkPrimes blk8_47) ∅| := by
      have h0 := heq 0 (by decide)
      rw [maskToSet_zero] at h0
      have hlm : evalAbs14 denom8Hi getMobLo8 blk8HiRev false k &&& lm14 =
          lane L14 0 (evalAbs14 denom8Hi getMobLo8 blk8HiRev false k) := by
        simpa [lm14] using lane_eq_swar L14 0 (evalAbs14 denom8Hi getMobLo8 blk8HiRev false k)
      rw [hlm]; exact h0
    exact checkPrincLo_sound hdPos hsg0 hc.1
  have hprF1 : hd_8_47_F_1_pr = hd_8_47_F_0_pr := by rw [hprEq.2.2.2.2.2.1, hprEq.2.2.2.2.1]
  have hprF2 : hd_8_47_F_2_pr = hd_8_47_F_0_pr := by rw [hprEq.2.2.2.2.2.2.1, hprEq.2.2.2.2.1]
  have hprF3 : hd_8_47_F_3_pr = hd_8_47_F_0_pr := by rw [hprEq.2.2.2.2.2.2.2.1, hprEq.2.2.2.2.1]
  have hprF4 : hd_8_47_F_4_pr = hd_8_47_F_0_pr := by rw [hprEq.2.2.2.2.2.2.2.2, hprEq.2.2.2.2.1]
  have hsn_cases : sn = 0 ∨ sn = 1 ∨ sn = 2 ∨ sn = 3 ∨ sn = 4 := by lia
  rcases hsn_cases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨hne hL.1 (by decide), hne hL.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.1.1 hwAll.1.2 hwB.1.1 hwB.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_0, hpr_simp _ k rfl hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_0, hpr_simp _ k rfl hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.1 (by decide), hne hL.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.1.1 hwAll.2.1.2 hwB.2.1.1 hwB.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_1, hpr_simp _ k hprF1 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_1, hpr_simp _ k hprF1 hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.1.1 hwAll.2.2.1.2 hwB.2.2.1.1 hwB.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_2, hpr_simp _ k hprF2 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_2, hpr_simp _ k hprF2 hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.1
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.1.1 hwAll.2.2.2.1.2 hwB.2.2.2.1.1 hwB.2.2.2.1.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_3, hpr_simp _ k hprF3 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_3, hpr_simp _ k hprF3 hk, hblk, blkPrimes] using (hpr_ok k hk).2
  · refine ⟨hne hL.2.2.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab0 k hk
      have hc := check_8_47_F_s0_all k hk; simp only [step8F, checkOne14, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).1
    · intro k hk; obtain ⟨h1, h2, h3⟩ := hab1 k hk
      have hc := check_8_47_F_s1_all k hk; simp only [step8F, checkOne14, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.2
      exact (dot14_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd71 hwAll.2.2.2.2.1 hwAll.2.2.2.2.2 hwB.2.2.2.2.1 hwB.2.2.2.2.2 h1 h2 h3 he.1 he.2).2
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_4, hpr_simp _ k hprF4 hk] using (hpr_ok k hk).1
    · intro k hk; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_47_F_4, hpr_simp _ k hprF4 hk, hblk, blkPrimes] using (hpr_ok k hk).2

/-- **Soundness of `(si=8, fp=19, prim=false)` folded head seed (`capMax = 566`, `sn ∈ 0..4`).**
    Uses exact tail constancy of `rosserSubsetWeight` for `k ≥ 145` (`side = false`) and `k ≥ 144` (`side = true`). -/
theorem swHeadSeed_8_19_F_valid (sn : ℕ) (hsn : sn ≤ 4) :
    SwHeadSeedValid 8 19 false sn 566
      (swHeadRows0 8 19 false sn) (swHeadRows1 8 19 false sn) (swHeadPrincLo 8 19 false sn) := by
  obtain ⟨hblk, hlen, hnd, hP, hge3, hmaxDeg, hdPos, hd30, hdL7, hmax0, hmax1⟩ := blk19_facts
  have hwAll : checkHalfWeightList false 0 MAX_HALF_W blk8_19 wPrimFLo_0 = true ∧
      checkHalfWeightList false 1 MAX_HALF_W blk8_19 wPrimFLo_1 = true ∧
      checkHalfWeightList false 2 MAX_HALF_W blk8_19 wPrimFLo_2 = true ∧
      checkHalfWeightList false 3 MAX_HALF_W blk8_19 wPrimFLo_3 = true ∧
      checkHalfWeightList false 4 MAX_HALF_W blk8_19 wPrimFLo_4 = true := by
    have h := weights_8_19_F_ok; simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hprEq := hd_8_19_F_pr_eq
  have hL := hd_8_19_F_lengths
  have hne : ∀ {α : Type} {l : List α} {n : ℕ}, l.length = n → 0 < n → l ≠ [] := fun hl hn hnil => by
    subst hnil; simp at hl; lia
  -- Clamp capacity `k` to `min k 145` (for `side = false`) and `min k 144` (for `side = true`)!
  have hcoeff0 : ∀ k, headRosserCoeff 8 19 false k = headRosserCoeff 8 19 false (min k 145) := fun k => by
    funext D; unfold headRosserCoeff; rw [hblk]
    by_cases hk : k ≤ 145
    · rw [min_eq_left hk]
    · rw [min_eq_right (by lia), rosserSubsetWeight_const_of_ge blk8_19.reverse false k 145 D (by lia) (by lia)]
  have hcoeff1 : ∀ k, headRosserCoeff 8 19 true k = headRosserCoeff 8 19 true (min k 144) := fun k => by
    funext D; unfold headRosserCoeff; rw [hblk]
    by_cases hk : k ≤ 144
    · rw [min_eq_left hk]
    · rw [min_eq_right (by lia), rosserSubsetWeight_const_of_ge blk8_19.reverse true k 144 D (by lia) (by lia)]
  have hrow0_clamp : ∀ {rows : List (SwSci18 × SwSci18)} (hrl : rows.length = 146) (k : ℕ),
      headRowAt rows k = headRowAt rows (min k 145) := fun {rows} hrl k => by
    by_cases hk : k ≤ 145
    · rw [min_eq_left hk]
    · rw [min_eq_right (by lia)]
      have hne' : rows ≠ [] := hne hrl (by decide)
      have := headRowAt_of_ge hne' (k := k) (by lia)
      simpa [hrl] using this
  have hrow1_clamp : ∀ {rows : List (SwSci18 × SwSci18)} (hrl : rows.length = 145) (k : ℕ),
      headRowAt rows k = headRowAt rows (min k 144) := fun {rows} hrl k => by
    by_cases hk : k ≤ 144
    · rw [min_eq_left hk]
    · rw [min_eq_right (by lia)]
      have hne' : rows ≠ [] := hne hrl (by decide)
      have := headRowAt_of_ge hne' (k := k) (by lia)
      simpa [hrl] using this
  have hpr_clamp : ∀ (pr : Array ℤ) (k : ℕ), pr = hd_8_19_F_0_pr →
      pr.getD (min k (pr.size - 1)) 0 = hd_8_19_F_0_pr.toList.getD (min k 145) 0 := by
    intro pr k heq; subst heq
    have hsz : hd_8_19_F_0_pr.size = 146 := hL.2.2.2.2.2.2.2.2.2.2
    rw [hsz, array_getD_eq_toList_getD]
  have hab0 : ∀ k,
      let ab := evalAbs7 denom19 blk19Rev false k
      ab < 2 ^ (L7 * 2 ^ 7) ∧ (∀ u < 2 ^ 7, lane L7 u ab ≤ 2 ^ 7 * denom19) ∧
      (∀ u < 2 ^ 7, (lane L7 u ab : ℝ) = (denom19 : ℝ) *
        |upperConductorCoeff (headRosserCoeff 8 19 false k) (blkPrimes blk8_19) (maskToSet blk8_19 u)|) :=
    fun k => evalAbs7_sound hblk hlen hnd hP rfl hdL7 false k
  have hab1 : ∀ k,
      let ab := evalAbs7 denom19 blk19Rev true k
      ab < 2 ^ (L7 * 2 ^ 7) ∧ (∀ u < 2 ^ 7, lane L7 u ab ≤ 2 ^ 7 * denom19) ∧
      (∀ u < 2 ^ 7, (lane L7 u ab : ℝ) = (denom19 : ℝ) *
        |upperConductorCoeff (headRosserCoeff 8 19 true k) (blkPrimes blk8_19) (maskToSet blk8_19 u)|) :=
    fun k => evalAbs7_sound hblk hlen hnd hP rfl hdL7 true k
  have hpr_ok : ∀ k,
      0 ≤ hd_8_19_F_0_pr.toList.getD (min k 145) 0 ∧
      (hd_8_19_F_0_pr.toList.getD (min k 145) 0 : ℝ) / (SW18 : ℝ) ≤
        |upperConductorCoeff (headRosserCoeff 8 19 false k) (blkPrimes blk8_19) ∅| := by
    intro k
    rw [hcoeff0 k]
    set k' := min k 145
    have hk' : k' ≤ 145 := min_le_right k 145
    have hc := check_8_19_F_s0_all k' hk'
    simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
    obtain ⟨_, _, heq⟩ := hab0 k'
    have hsg0 : ((evalAbs7 denom19 blk19Rev false k' &&& lm7 : ℕ) : ℝ) =
        (denom19 : ℝ) * |upperConductorCoeff (headRosserCoeff 8 19 false k') (blkPrimes blk8_19) ∅| := by
      have h0 := heq 0 (by decide)
      rw [maskToSet_zero] at h0
      have hlm : evalAbs7 denom19 blk19Rev false k' &&& lm7 =
          lane L7 0 (evalAbs7 denom19 blk19Rev false k') := by
        simpa [lm7] using lane_eq_swar L7 0 (evalAbs7 denom19 blk19Rev false k')
      rw [hlm]; exact h0
    exact checkPrincLo_sound hdPos hsg0 hc.1
  have hsn_cases : sn = 0 ∨ sn = 1 ∨ sn = 2 ∨ sn = 3 ∨ sn = 4 := by lia
  rcases hsn_cases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨hne hL.1 (by decide), hne hL.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _; rw [show swHeadRows0 8 19 false 0 = hd_8_19_F_0_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.1 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows0 8 19 false 0 = hd_8_19_F_0_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.1 h1 h2 h3 he.1 he.2).2
    · intro k _; rw [show swHeadRows1 8 19 false 0 = hd_8_19_F_0_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.1 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows1 8 19 false 0 = hd_8_19_F_0_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.1 h1 h2 h3 he.1 he.2).2
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_0, hpr_clamp _ k rfl] using (hpr_ok k).1
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_0, hpr_clamp _ k rfl, hblk, blkPrimes] using (hpr_ok k).2
  · refine ⟨hne hL.2.1 (by decide), hne hL.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _; rw [show swHeadRows0 8 19 false 1 = hd_8_19_F_1_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.2.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.1 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows0 8 19 false 1 = hd_8_19_F_1_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.2.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.1 h1 h2 h3 he.1 he.2).2
    · intro k _; rw [show swHeadRows1 8 19 false 1 = hd_8_19_F_1_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.1 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows1 8 19 false 1 = hd_8_19_F_1_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.1 h1 h2 h3 he.1 he.2).2
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_1, hpr_clamp _ k hprEq.1] using (hpr_ok k).1
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_1, hpr_clamp _ k hprEq.1, hblk, blkPrimes] using (hpr_ok k).2
  · refine ⟨hne hL.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _; rw [show swHeadRows0 8 19 false 2 = hd_8_19_F_2_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.2.2.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.1 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows0 8 19 false 2 = hd_8_19_F_2_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.2.2.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.1 h1 h2 h3 he.1 he.2).2
    · intro k _; rw [show swHeadRows1 8 19 false 2 = hd_8_19_F_2_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.1 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows1 8 19 false 2 = hd_8_19_F_2_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.1 h1 h2 h3 he.1 he.2).2
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_2, hpr_clamp _ k hprEq.2.1] using (hpr_ok k).1
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_2, hpr_clamp _ k hprEq.2.1, hblk, blkPrimes] using (hpr_ok k).2
  · refine ⟨hne hL.2.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _; rw [show swHeadRows0 8 19 false 3 = hd_8_19_F_3_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.2.2.2.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.2.1 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows0 8 19 false 3 = hd_8_19_F_3_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.2.2.2.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.2.1 h1 h2 h3 he.1 he.2).2
    · intro k _; rw [show swHeadRows1 8 19 false 3 = hd_8_19_F_3_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.2.1 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows1 8 19 false 3 = hd_8_19_F_3_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.1
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.2.1 h1 h2 h3 he.1 he.2).2
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_3, hpr_clamp _ k hprEq.2.2.1] using (hpr_ok k).1
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_3, hpr_clamp _ k hprEq.2.2.1, hblk, blkPrimes] using (hpr_ok k).2
  · refine ⟨hne hL.2.2.2.2.1 (by decide), hne hL.2.2.2.2.2.2.2.2.2.1 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _; rw [show swHeadRows0 8 19 false 4 = hd_8_19_F_4_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.2.2.2.2.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.2
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.2.2 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows0 8 19 false 4 = hd_8_19_F_4_r0.toList from rfl, hcoeff0 k, hrow0_clamp hL.2.2.2.2.1 k]; set k' := min k 145
      obtain ⟨h1, h2, h3⟩ := hab0 k'
      have hc := check_8_19_F_s0_all k' (min_le_right _ _); simp only [step19F, checkOne7, ↓reduceIte, Bool.and_eq_true] at hc
      have he := (checkCap5_extract hc.2).2.2.2.2
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.2.2 h1 h2 h3 he.1 he.2).2
    · intro k _; rw [show swHeadRows1 8 19 false 4 = hd_8_19_F_4_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.2
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.2.2 h1 h2 h3 he.1 he.2).1
    · intro k _; rw [show swHeadRows1 8 19 false 4 = hd_8_19_F_4_r1.toList from rfl, hcoeff1 k, hrow1_clamp hL.2.2.2.2.2.2.2.2.2.1 k]; set k' := min k 144
      obtain ⟨h1, h2, h3⟩ := hab1 k'
      have hc := check_8_19_F_s1_all k' (min_le_right _ _); simp only [step19F, checkOne7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hc
      have he := (checkCap5_extract hc).2.2.2.2
      exact (dot7_memUpper (by decide) hblk hlen hnd hP hge3 hmaxDeg hdPos rfl hd30 hwAll.2.2.2.2 h1 h2 h3 he.1 he.2).2
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_4, hpr_clamp _ k hprEq.2.2.2] using (hpr_ok k).1
    · intro k _; simpa [swHeadPrincLo, getSwHeadSeed, seed_8_19_F_4, hpr_clamp _ k hprEq.2.2.2, hblk, blkPrimes] using (hpr_ok k).2

/-- **Unified Folded Head-Seed Soundness Theorem (`swHeadSeed_all_valid`)**:
    For every `(si, fp, prim, sn, cap)` where `SwAuditData.getSwHeadSeed si fp prim sn cap = some sd`,
    certifies `sd.headBins = headBinsFor si fp`, `sd.princLo = swHeadPrincLo si fp prim sn cap`,
    and `SwHeadSeedValid si fp prim sn (swHeadCapMax si fp prim) sd.rows0 sd.rows1 (swHeadPrincLo si fp prim sn)`. -/
theorem swHeadSeed_all_valid (si fp : ℕ) (prim : Bool) (sn cap : ℕ) (sd : SwHeadSeed)
    (hsd : SwAuditData.getSwHeadSeed si fp prim sn cap = some sd) :
    sd.headBins = headBinsFor si fp ∧
    sd.princLo = swHeadPrincLo si fp prim sn cap ∧
    SwHeadSeedValid si fp prim sn (swHeadCapMax si fp prim) sd.rows0 sd.rows1
      (swHeadPrincLo si fp prim sn) := by
  have hpr : sd.princLo = swHeadPrincLo si fp prim sn cap := by
    simp [swHeadPrincLo, hsd]
  unfold SwAuditData.getSwHeadSeed at hsd
  split at hsd
  · simp at hsd
  · split at hsd
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_16_47_T_valid 0 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_16_47_T_valid 1 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_16_47_T_valid 2 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_16_47_T_valid 3 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_16_47_T_valid 4 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_T_valid 0 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_T_valid 1 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_T_valid 2 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_T_valid 3 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_T_valid 4 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_F_valid 0 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_F_valid 1 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_F_valid 2 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_F_valid 3 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_47_F_valid 4 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_19_F_valid 0 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_19_F_valid 1 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_19_F_valid 2 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_19_F_valid 3 (by decide)⟩
    · cases hsd; exact ⟨rfl, hpr, swHeadSeed_8_19_F_valid 4 (by decide)⟩
    · simp at hsd

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
