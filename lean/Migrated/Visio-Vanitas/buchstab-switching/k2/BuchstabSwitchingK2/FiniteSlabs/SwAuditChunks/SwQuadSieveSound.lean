import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveAll
import BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of Quadratic SWAR Prime-Mass Sieve (`SwAuditChunks/SwQuadSieveSound.lean`)

Proves `quadMassHi28Table_valid`: for every `1/16`-bin `j ∈ [225, 304]`,
```
∑ p ∈ swBinPrimes 16 j, (1 : ℝ) / ((p : ℝ) - 1) ≤ (quadMassHi28Table j : ℝ) / (SW28 : ℝ)
```
directly from `PrimeBitmaskSieve.segPrimeMask_spec`, `PrimeBitmaskSieve.eps16_eq_floor_exp`,
and `SwQuadSieveAll.quadMassHi28Table_eq`!
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

/-! ## 1. `bitSqCount` & `swar64` Exact Correctness -/

def bitSqCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => bitSqCount n x + if x.testBit n then n * n else 0

private lemma bitCount_eq_sum (n x : ℕ) :
    bitCount n x = ∑ i ∈ Finset.range n, if x.testBit i then 1 else 0 := rfl

private lemma bitWeightedCount_eq_sum (n x : ℕ) :
    bitWeightedCount n x = ∑ i ∈ Finset.range n, if x.testBit i then i else 0 := rfl

private lemma bitSqCount_eq_sum (n x : ℕ) :
    bitSqCount n x = ∑ i ∈ Finset.range n, if x.testBit i then i * i else 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [bitSqCount, Finset.sum_range_succ, ih]

private lemma bitCount_le (n x : ℕ) : bitCount n x ≤ n := by
  rw [bitCount_eq_sum]
  calc ∑ i ∈ Finset.range n, (if x.testBit i then 1 else 0)
      ≤ ∑ _i ∈ Finset.range n, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> lia
    _ = n := by simp

private lemma bitWeightedCount_le (n x : ℕ) : bitWeightedCount n x ≤ n * (n - 1) / 2 := by
  have h : 2 * bitWeightedCount n x ≤ n * (n - 1) := by
    induction n with
    | zero => simp [bitWeightedCount]
    | succ k ih =>
      rw [bitWeightedCount_eq_sum, Finset.sum_range_succ, ← bitWeightedCount_eq_sum]
      have hk : k * (k - 1) + 2 * k = (k + 1) * k := by
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      split_ifs <;> lia
  lia

private lemma bitSqCount_le_sum (n x : ℕ) :
    bitSqCount n x ≤ ∑ i ∈ Finset.range n, i * i := by
  rw [bitSqCount_eq_sum]
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> lia

private lemma bitCount_split (a b x : ℕ) :
    bitCount (a + b) x = bitCount a x + bitCount b (x >>> a) := by
  rw [bitCount_eq_sum, bitCount_eq_sum, bitCount_eq_sum, Finset.sum_range_add]
  congr 1; refine Finset.sum_congr rfl fun i _ => by rw [Nat.testBit_shiftRight]

private lemma bitWeightedCount_split (a b x : ℕ) :
    bitWeightedCount (a + b) x =
      bitWeightedCount a x + bitWeightedCount b (x >>> a) + a * bitCount b (x >>> a) := by
  rw [bitWeightedCount_eq_sum, bitWeightedCount_eq_sum, bitWeightedCount_eq_sum,
      bitCount_eq_sum, Finset.sum_range_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_shiftRight]; split_ifs <;> ring

private lemma bitSqCount_split (a b x : ℕ) :
    bitSqCount (a + b) x =
      bitSqCount a x + bitSqCount b (x >>> a) + 2 * a * bitWeightedCount b (x >>> a) +
        a * a * bitCount b (x >>> a) := by
  rw [bitSqCount_eq_sum, bitSqCount_eq_sum, bitSqCount_eq_sum,
      bitWeightedCount_eq_sum, bitCount_eq_sum, Finset.sum_range_add,
      Finset.mul_sum, Finset.mul_sum, add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_shiftRight]; split_ifs <;> ring

/-- Generic lane-mask extractor: `lane w n j = (n >>> (j * w)) % 2 ^ w`. -/
private def lane (w n j : ℕ) : ℕ := (n >>> (j * w)) % 2 ^ w

private lemma lane_add_noCarry {w a b : ℕ}
    (h : ∀ j, lane w a j + lane w b j < 2 ^ w) :
    ∀ j, lane w (a + b) j = lane w a j + lane w b j := by
  -- Prove by strong induction on `j`: no carry out of any `w`-bit lane!
  have hcarry : ∀ k, (a + b) / 2 ^ (k * w) = a / 2 ^ (k * w) + b / 2 ^ (k * w) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hpow : 2 ^ ((m + 1) * w) = 2 ^ (m * w) * 2 ^ w := by rw [Nat.succ_mul, pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
      set qA := a / 2 ^ (m * w)
      set qB := b / 2 ^ (m * w)
      have hm : qA % 2 ^ w + qB % 2 ^ w < 2 ^ w := by
        simpa [lane, Nat.shiftRight_eq_div_pow, qA, qB] using h m
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
      have h1 := Nat.div_add_mod qA (2 ^ w)
      have h2 := Nat.div_add_mod qB (2 ^ w)
      have hsum : qA + qB = 2 ^ w * (qA / 2 ^ w + qB / 2 ^ w) + (qA % 2 ^ w + qB % 2 ^ w) := by linarith
      rw [hsum, Nat.mul_add_div hpos, Nat.div_eq_of_lt hm, add_zero]
  intro j
  simp only [lane, Nat.shiftRight_eq_div_pow, hcarry j]
  have hj : a / 2 ^ (j * w) % 2 ^ w + b / 2 ^ (j * w) % 2 ^ w < 2 ^ w := by
    simpa [lane, Nat.shiftRight_eq_div_pow] using h j
  rw [Nat.add_mod, Nat.mod_eq_of_lt hj]

private lemma lane_and_mask {w n m j : ℕ}
    (hm : ∀ k < w, m.testBit (j * w + k) = true) :
    lane w (n &&& m) j = lane w n j := by
  simp only [lane, Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow]
  by_cases hkw : k < w
  · simp only [hkw, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.testBit_and]
    rw [Nat.add_comm k (j * w), hm k hkw, Bool.and_true]
  · simp [hkw]

private lemma lane_and_mask_zero {w n m j : ℕ}
    (hm : ∀ k < w, m.testBit (j * w + k) = false) :
    lane w (n &&& m) j = 0 := by
  simp only [lane, Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hkw : k < w
  · simp only [hkw, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.testBit_and]
    rw [Nat.add_comm k (j * w), hm k hkw, Bool.and_false]
  · simp [hkw]

private lemma lane_shiftRight {w n d j : ℕ} :
    lane w (n >>> (d * w)) j = lane w n (j + d) := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; ring

private lemma lane_double_eq {w n j : ℕ} :
    lane (2 * w) n j = lane w n (2 * j) + 2 ^ w * lane w n (2 * j + 1) := by
  simp only [lane, Nat.shiftRight_eq_div_pow]
  have h1 : (2 * j) * w = j * (2 * w) := by ring
  have h2 : (2 * j + 1) * w = j * (2 * w) + w := by ring
  rw [h1, h2, pow_add, ← Nat.div_div_eq_div_mul]
  set q := n / 2 ^ (j * (2 * w))
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
  rw [hpow, Nat.mod_mul, mul_comm (2 ^ w)]

private lemma lane_shiftLeft_small {w n s j : ℕ}
    (hs : s ≤ w) (hbound : ∀ k, lane w n k < 2 ^ (w - s)) :
    lane w (n <<< s) j = lane w n j * 2 ^ s := by
  have hmul : n <<< s = n * 2 ^ s := Nat.shiftLeft_eq n s
  rw [hmul]
  have hlt : ∀ k, lane w n k * 2 ^ s < 2 ^ w := fun k => by
    have h1 := hbound k
    calc lane w n k * 2 ^ s < 2 ^ (w - s) * 2 ^ s := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos s)
      _ = 2 ^ (w - s + s) := (pow_add 2 (w - s) s).symm
      _ = 2 ^ w := by rw [Nat.sub_add_cancel hs]
  -- Prove `(n * 2^s) / 2^(j*w) = (n / 2^(j*w)) * 2^s` since `s ≤ w`? Wait: only true if `n % 2^(j*w)` doesn't carry into bit `j*w`!
  -- Actually `lane w (n * 2^s) j` only depends on `j*w`-th lane when `n`'s lower bits `< 2^(j*w - s)`!
  -- Specifically, for ANY `k`, bit `k*w + (w - s) .. k*w + w - 1` of `n` are ALL ZERO because `lane w n k < 2^(w - s)`!
  simp only [lane, Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_mod_two_pow]
  by_cases hbw : b < w
  · simp only [hbw, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow]
    by_cases hbs : s ≤ b
    · have hle : s ≤ b + j * w := by lia
      simp only [hle, hbs, decide_true, Bool.true_and]
      have heq : b + j * w - s = (b - s) + j * w := by lia
      rw [heq, Nat.testBit_mod_two_pow]
      simp only [show b - s < w by lia, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    · simp only [hbs, decide_false, Bool.false_and]
      by_cases hj : j = 0
      · subst hj; simp only [zero_mul, add_zero, hbs, decide_false, Bool.false_and]
      · have hle : s ≤ b + j * w := by
          have : w ≤ j * w := Nat.le_mul_of_pos_left w (by lia)
          lia
        simp only [hle, decide_true, Bool.true_and]
        have heq : b + j * w - s = (w + b - s) + (j - 1) * w := by
          have : j * w = (j - 1) * w + w := by cases j with | zero => lia | succ m => simp [Nat.succ_mul]
          lia
        rw [heq]
        have hlt_prev := hbound (j - 1)
        have hbit_zero : (lane w n (j - 1)).testBit (w + b - s) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_prev (Nat.pow_le_pow_right (by norm_num) (by lia)))
        simpa [lane, Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
          show w + b - s < w by lia, Nat.testBit_div_two_pow] using hbit_zero
  · simp only [hbw, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa [lane, Nat.shiftRight_eq_div_pow] using hlt j) (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hbw)))

private def LaneInv (w x c s q : ℕ) : Prop :=
  (∀ j, j * w < 64 →
    lane w c j = bitCount w (x >>> (j * w)) ∧
    lane w s j = bitWeightedCount w (x >>> (j * w)) ∧
    lane w q j = bitSqCount w (x >>> (j * w))) ∧
  (∀ j, 64 ≤ j * w → lane w c j = 0 ∧ lane w s j = 0 ∧ lane w q j = 0)

private lemma laneInv_mask_alt {w m x c s q : ℕ} (hw : 0 < w) (hdiv : (2 * w) ∣ 64)
    (hinv : LaneInv w x c s q)
    (hm_ev : ∀ j, j * (2 * w) < 64 → ∀ k < w, m.testBit ((2 * j) * w + k) = true)
    (hm_od : ∀ j, ∀ k < w, m.testBit ((2 * j + 1) * w + k) = false)
    (hm_hi : ∀ j, 64 ≤ j * (2 * w) → ∀ k < w, m.testBit ((2 * j) * w + k) = false) :
    (∀ j, lane (2 * w) (c &&& m) j = if j * (2 * w) < 64 then bitCount w (x >>> (j * (2 * w))) else 0) ∧
    (∀ j, lane (2 * w) ((c >>> w) &&& m) j = if j * (2 * w) < 64 then bitCount w (x >>> (j * (2 * w) + w)) else 0) ∧
    (∀ j, lane (2 * w) (s &&& m) j = if j * (2 * w) < 64 then bitWeightedCount w (x >>> (j * (2 * w))) else 0) ∧
    (∀ j, lane (2 * w) ((s >>> w) &&& m) j = if j * (2 * w) < 64 then bitWeightedCount w (x >>> (j * (2 * w) + w)) else 0) ∧
    (∀ j, lane (2 * w) (q &&& m) j = if j * (2 * w) < 64 then bitSqCount w (x >>> (j * (2 * w))) else 0) ∧
    (∀ j, lane (2 * w) ((q >>> w) &&& m) j = if j * (2 * w) < 64 then bitSqCount w (x >>> (j * (2 * w) + w)) else 0) := by
  have hsh : ∀ u j, lane w (u >>> w) (2 * j) = lane w u (2 * j + 1) := fun u j => by
    have := lane_shiftRight (w := w) (n := u) (d := 1) (j := 2 * j)
    simpa [one_mul] using this
  have hstep : ∀ u (f : ℕ → ℕ),
      (∀ i, i * w < 64 → lane w u i = f (x >>> (i * w))) →
      (∀ i, 64 ≤ i * w → lane w u i = 0) →
      (∀ j, lane (2 * w) (u &&& m) j = if j * (2 * w) < 64 then f (x >>> (j * (2 * w))) else 0) ∧
      (∀ j, lane (2 * w) ((u >>> w) &&& m) j = if j * (2 * w) < 64 then f (x >>> (j * (2 * w) + w)) else 0) := by
    intro u f hlo hhi
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [lane_double_eq, lane_and_mask_zero (hm_od j), mul_zero, add_zero]
      by_cases hj : j * (2 * w) < 64
      · simp only [hj, ↓reduceIte, lane_and_mask (hm_ev j hj)]
        have hlt : (2 * j) * w < 64 := by linarith
        rw [hlo (2 * j) hlt, show (2 * j) * w = j * (2 * w) by ring]
      · simp only [hj, ↓reduceIte, lane_and_mask_zero (hm_hi j (by lia))]
    · rw [lane_double_eq, lane_and_mask_zero (hm_od j), mul_zero, add_zero]
      by_cases hj : j * (2 * w) < 64
      · simp only [hj, ↓reduceIte, lane_and_mask (hm_ev j hj), hsh]
        have hlt : (2 * j + 1) * w < 64 := by
          obtain ⟨q, hq⟩ := hdiv
          have : j < q := by nlinarith
          have : j + 1 ≤ q := this
          have : (j + 1) * (2 * w) ≤ 64 := by nlinarith
          linarith
        rw [hlo (2 * j + 1) hlt, show (2 * j + 1) * w = j * (2 * w) + w by ring]
      · simp only [hj, ↓reduceIte, lane_and_mask_zero (hm_hi j (by lia))]
  have hc := hstep c (bitCount w) (fun i h => (hinv.1 i h).1) (fun i h => (hinv.2 i h).1)
  have hs := hstep s (bitWeightedCount w) (fun i h => (hinv.1 i h).2.1) (fun i h => (hinv.2 i h).2.1)
  have hq := hstep q (bitSqCount w) (fun i h => (hinv.1 i h).2.2) (fun i h => (hinv.2 i h).2.2)
  exact ⟨hc.1, hc.2, hs.1, hs.2, hq.1, hq.2⟩

private lemma laneInv_step {w sw1 sw2 sw3 m x c s q : ℕ}
    (hw : 0 < w) (hdiv : (2 * w) ∣ 64)
    (hsw1 : 2 ^ sw1 = w) (hsw2 : 2 ^ sw2 = 2 * w) (hsw3 : 2 ^ sw3 = w * w)
    (hs1 : sw1 ≤ 2 * w) (hs2 : sw2 ≤ 2 * w) (hs3 : sw3 ≤ 2 * w)
    (hcapC : 2 * w < 2 ^ (2 * w))
    (hcapS1 : w < 2 ^ (2 * w - sw1))
    (hcapS2 : 2 * w * (2 * w - 1) / 2 < 2 ^ (2 * w))
    (hcapQ1 : w * (w - 1) / 2 < 2 ^ (2 * w - sw2))
    (hcapQ2 : w < 2 ^ (2 * w - sw3))
    (hcapQ3 : ∑ i ∈ Finset.range (2 * w), i * i < 2 ^ (2 * w))
    (hinv : LaneInv w x c s q)
    (hm_ev : ∀ j, j * (2 * w) < 64 → ∀ k < w, m.testBit ((2 * j) * w + k) = true)
    (hm_od : ∀ j, ∀ k < w, m.testBit ((2 * j + 1) * w + k) = false)
    (hm_hi : ∀ j, 64 ≤ j * (2 * w) → ∀ k < w, m.testBit ((2 * j) * w + k) = false) :
    let cl := c &&& m; let ch := (c >>> w) &&& m
    let sl := s &&& m; let sh := (s >>> w) &&& m
    let ql := q &&& m; let qh := (q >>> w) &&& m
    LaneInv (2 * w) x
      (cl + ch)
      (sl + sh + (ch <<< sw1))
      (ql + qh + (sh <<< sw2) + (ch <<< sw3)) := by
  dsimp only
  obtain ⟨hcl, hch, hsl, hsh, hql, hqh⟩ := laneInv_mask_alt hw hdiv hinv hm_ev hm_od hm_hi
  have h2w_pos : 0 < 2 ^ (2 * w) := Nat.two_pow_pos (2 * w)
  have hc_lt : ∀ j, lane (2 * w) (c &&& m) j + lane (2 * w) ((c >>> w) &&& m) j < 2 ^ (2 * w) := fun j => by
    rw [hcl j, hch j]
    split_ifs
    · have h1 := bitCount_le w (x >>> (j * (2 * w)))
      have h2 := bitCount_le w (x >>> (j * (2 * w) + w))
      lia
    · lia
  have hch_sh1 : ∀ j, lane (2 * w) (((c >>> w) &&& m) <<< sw1) j = lane (2 * w) ((c >>> w) &&& m) j * w := fun j => by
    rw [lane_shiftLeft_small hs1 (fun k => by
      rw [hch k]; split_ifs
      · exact lt_of_le_of_lt (bitCount_le w _) hcapS1
      · exact Nat.two_pow_pos _), hsw1]
  have hsh_sh2 : ∀ j, lane (2 * w) (((s >>> w) &&& m) <<< sw2) j = lane (2 * w) ((s >>> w) &&& m) j * (2 * w) := fun j => by
    rw [lane_shiftLeft_small hs2 (fun k => by
      rw [hsh k]; split_ifs
      · exact lt_of_le_of_lt (bitWeightedCount_le w _) hcapQ1
      · exact Nat.two_pow_pos _), hsw2]
  have hch_sh3 : ∀ j, lane (2 * w) (((c >>> w) &&& m) <<< sw3) j = lane (2 * w) ((c >>> w) &&& m) j * (w * w) := fun j => by
    rw [lane_shiftLeft_small hs3 (fun k => by
      rw [hch k]; split_ifs
      · exact lt_of_le_of_lt (bitCount_le w _) hcapQ2
      · exact Nat.two_pow_pos _), hsw3]
  have hslh_lt : ∀ j, lane (2 * w) (s &&& m) j + lane (2 * w) ((s >>> w) &&& m) j < 2 ^ (2 * w) := fun j => by
    rw [hsl j, hsh j]
    split_ifs
    · have hsp := bitWeightedCount_split w w (x >>> (j * (2 * w)))
      rw [← Nat.shiftRight_add] at hsp
      have hle := bitWeightedCount_le (w + w) (x >>> (j * (2 * w)))
      rw [← two_mul] at hle
      lia
    · lia
  have hs_lt : ∀ j, lane (2 * w) ((s &&& m) + ((s >>> w) &&& m)) j +
      lane (2 * w) (((c >>> w) &&& m) <<< sw1) j < 2 ^ (2 * w) := fun j => by
    rw [lane_add_noCarry hslh_lt j, hch_sh1 j, hsl j, hsh j, hch j]
    split_ifs
    · have hsp := bitWeightedCount_split w w (x >>> (j * (2 * w)))
      rw [← Nat.shiftRight_add] at hsp
      have hle := bitWeightedCount_le (w + w) (x >>> (j * (2 * w)))
      rw [← two_mul] at hle
      have : bitWeightedCount w (x >>> (j * (2 * w))) + bitWeightedCount w (x >>> (j * (2 * w) + w)) +
          bitCount w (x >>> (j * (2 * w) + w)) * w = bitWeightedCount (w + w) (x >>> (j * (2 * w))) := by
        rw [hsp]; ring
      lia
    · lia
  have hqlh_lt : ∀ j, lane (2 * w) (q &&& m) j + lane (2 * w) ((q >>> w) &&& m) j < 2 ^ (2 * w) := fun j => by
    rw [hql j, hqh j]
    split_ifs
    · have hsp := bitSqCount_split w w (x >>> (j * (2 * w)))
      rw [← Nat.shiftRight_add] at hsp
      have hle := bitSqCount_le_sum (w + w) (x >>> (j * (2 * w)))
      rw [← two_mul] at hle
      lia
    · lia
  have hq2_lt : ∀ j, lane (2 * w) ((q &&& m) + ((q >>> w) &&& m)) j +
      lane (2 * w) (((s >>> w) &&& m) <<< sw2) j < 2 ^ (2 * w) := fun j => by
    rw [lane_add_noCarry hqlh_lt j, hsh_sh2 j, hql j, hqh j, hsh j]
    split_ifs
    · have hsp := bitSqCount_split w w (x >>> (j * (2 * w)))
      rw [← Nat.shiftRight_add] at hsp
      have hle := bitSqCount_le_sum (w + w) (x >>> (j * (2 * w)))
      rw [← two_mul] at hle
      have : bitSqCount w (x >>> (j * (2 * w))) + bitSqCount w (x >>> (j * (2 * w) + w)) +
          bitWeightedCount w (x >>> (j * (2 * w) + w)) * (2 * w) ≤ bitSqCount (w + w) (x >>> (j * (2 * w))) := by
        rw [hsp]; nlinarith
      lia
    · lia
  have hq3_lt : ∀ j, lane (2 * w) ((q &&& m) + ((q >>> w) &&& m) + (((s >>> w) &&& m) <<< sw2)) j +
      lane (2 * w) (((c >>> w) &&& m) <<< sw3) j < 2 ^ (2 * w) := fun j => by
    rw [lane_add_noCarry hq2_lt j, lane_add_noCarry hqlh_lt j, hsh_sh2 j, hch_sh3 j, hql j, hqh j, hsh j, hch j]
    split_ifs
    · have hsp := bitSqCount_split w w (x >>> (j * (2 * w)))
      rw [← Nat.shiftRight_add] at hsp
      have hle := bitSqCount_le_sum (w + w) (x >>> (j * (2 * w)))
      rw [← two_mul] at hle
      have : bitSqCount w (x >>> (j * (2 * w))) + bitSqCount w (x >>> (j * (2 * w) + w)) +
          bitWeightedCount w (x >>> (j * (2 * w) + w)) * (2 * w) +
          bitCount w (x >>> (j * (2 * w) + w)) * (w * w) = bitSqCount (w + w) (x >>> (j * (2 * w))) := by
        rw [hsp]; ring
      lia
    · lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [lane_add_noCarry hc_lt j, lane_add_noCarry hs_lt j, lane_add_noCarry hslh_lt j,
        lane_add_noCarry hq3_lt j, lane_add_noCarry hq2_lt j, lane_add_noCarry hqlh_lt j,
        hch_sh1 j, hsh_sh2 j, hch_sh3 j, hcl j, hch j, hsl j, hsh j, hql j, hqh j]
    simp only [hj, ↓reduceIte]
    have hbc := bitCount_split w w (x >>> (j * (2 * w)))
    have hbw := bitWeightedCount_split w w (x >>> (j * (2 * w)))
    have hbq := bitSqCount_split w w (x >>> (j * (2 * w)))
    rw [← Nat.shiftRight_add] at hbc hbw hbq
    have h2w : 2 * w = w + w := two_mul w
    exact ⟨by rw [show bitCount (2 * w) (x >>> (j * (2 * w))) = bitCount (w + w) (x >>> (j * (2 * w))) by rw [h2w], hbc],
      by rw [show bitWeightedCount (2 * w) (x >>> (j * (2 * w))) = bitWeightedCount (w + w) (x >>> (j * (2 * w))) by rw [h2w], hbw]; ring,
      by rw [show bitSqCount (2 * w) (x >>> (j * (2 * w))) = bitSqCount (w + w) (x >>> (j * (2 * w))) by rw [h2w], hbq]; ring⟩
  · have hnj : ¬ j * (2 * w) < 64 := by lia
    rw [lane_add_noCarry hc_lt j, lane_add_noCarry hs_lt j, lane_add_noCarry hslh_lt j,
        lane_add_noCarry hq3_lt j, lane_add_noCarry hq2_lt j, lane_add_noCarry hqlh_lt j,
        hch_sh1 j, hsh_sh2 j, hch_sh3 j, hcl j, hch j, hsl j, hsh j, hql j, hqh j]
    simp [hnj]

private def checkMaskBits (w m : ℕ) : Bool :=
  (List.range 64).all fun b =>
    m.testBit b == (((b / w) % 2) == 0)

private lemma mask_bits_of_check {w m : ℕ} (hw : 0 < w) (hdiv : 2 * w ∣ 64) (hlt : m < 2 ^ 64)
    (hchk : checkMaskBits w m = true) :
    (∀ j, j * (2 * w) < 64 → ∀ k < w, m.testBit ((2 * j) * w + k) = true) ∧
    (∀ j, ∀ k < w, m.testBit ((2 * j + 1) * w + k) = false) ∧
    (∀ j, 64 ≤ j * (2 * w) → ∀ k < w, m.testBit ((2 * j) * w + k) = false) := by
  have hall : ∀ b < 64, m.testBit b = (((b / w) % 2) == 0) := fun b hb => by
    have h := List.all_eq_true.mp hchk b (List.mem_range.mpr hb)
    exact beq_iff_eq.mp h
  refine ⟨fun j hj k hk => ?_, fun j k hk => ?_, fun j hj k _ => ?_⟩
  · have hb : (2 * j) * w + k < 64 := by
      obtain ⟨q, hq⟩ := hdiv
      have hjq : j < q := by nlinarith
      nlinarith
    rw [hall _ hb, show (2 * j) * w + k = w * (2 * j) + k by ring, Nat.mul_add_div hw, Nat.div_eq_of_lt hk, add_zero]
    simp
  · by_cases hb : (2 * j + 1) * w + k < 64
    · rw [hall _ hb, show (2 * j + 1) * w + k = w * (2 * j + 1) + k by ring, Nat.mul_add_div hw, Nat.div_eq_of_lt hk, add_zero]
      have : (2 * j + 1) % 2 = 1 := by lia
      simp [this]
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by lia)))
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by lia)))

private lemma laneInv_level1 (x : ℕ) :
    let m1 := 0x5555555555555555
    LaneInv 2 x ((x &&& m1) + ((x >>> 1) &&& m1)) ((x >>> 1) &&& m1) ((x >>> 1) &&& m1) := by
  dsimp only
  set m1 : ℕ := 0x5555555555555555
  have hm := mask_bits_of_check (w := 1) (m := m1) (by norm_num) (by norm_num) (by norm_num [m1]) (by decide +kernel)
  have hx0 : ∀ j, lane 2 (x &&& m1) j = if j * 2 < 64 then (if x.testBit (2 * j) then 1 else 0) else 0 := fun j => by
    rw [show (2 : ℕ) = 2 * 1 by rfl, lane_double_eq, lane_and_mask_zero (hm.2.1 j), mul_zero, add_zero]
    by_cases hj : j * 2 < 64
    · simp only [hj, ↓reduceIte, lane_and_mask (hm.1 j (by lia))]
      simp only [lane, Nat.shiftRight_eq_div_pow, mul_one, pow_one]
      have hb := Nat.testBit_div_two_pow (x := x) (n := 2 * j) (i := 0)
      rw [zero_add, Nat.testBit_zero] at hb
      rw [← hb]; lia
    · simp only [hj, ↓reduceIte, lane_and_mask_zero (hm.2.2 j (by lia))]
  have hx1 : ∀ j, lane 2 ((x >>> 1) &&& m1) j = if j * 2 < 64 then (if x.testBit (2 * j + 1) then 1 else 0) else 0 := fun j => by
    rw [show (2 : ℕ) = 2 * 1 by rfl, lane_double_eq, lane_and_mask_zero (hm.2.1 j), mul_zero, add_zero]
    by_cases hj : j * 2 < 64
    · simp only [hj, ↓reduceIte, lane_and_mask (hm.1 j (by lia))]
      simp only [lane, Nat.shiftRight_eq_div_pow, mul_one, pow_one]
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have hb := Nat.testBit_div_two_pow (x := x) (n := 2 * j + 1) (i := 0)
      rw [zero_add, Nat.testBit_zero] at hb
      rw [← hb]; lia
    · simp only [hj, ↓reduceIte, lane_and_mask_zero (hm.2.2 j (by lia))]
  have hnc : ∀ j, lane 2 (x &&& m1) j + lane 2 ((x >>> 1) &&& m1) j < 2 ^ 2 := fun j => by
    rw [hx0 j, hx1 j]; split_ifs <;> lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [lane_add_noCarry hnc j, hx0 j, hx1 j]
    simp only [hj, ↓reduceIte]
    simp only [bitCount, bitWeightedCount, bitSqCount, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.testBit_shiftRight, Nat.add_zero, Nat.mul_comm j 2, zero_mul, one_mul]
    exact ⟨trivial, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
  · have hnj : ¬ j * 2 < 64 := by lia
    rw [lane_add_noCarry hnc j, hx0 j, hx1 j]
    simp [hnj]

theorem swar64_eq (x : ℕ) :
    swar64 x = (bitCount 64 x, bitWeightedCount 64 x, bitSqCount 64 x) := by
  unfold swar64
  dsimp only
  have hL1 := laneInv_level1 x
  have hm2 := mask_bits_of_check (w := 2) (m := 0x3333333333333333) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hL2 := laneInv_step (w := 2) (sw1 := 1) (sw2 := 2) (sw3 := 2) (m := 0x3333333333333333)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL1 hm2.1 hm2.2.1 hm2.2.2
  have hm4 := mask_bits_of_check (w := 4) (m := 0x0f0f0f0f0f0f0f0f) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hL3 := laneInv_step (w := 4) (sw1 := 2) (sw2 := 3) (sw3 := 4) (m := 0x0f0f0f0f0f0f0f0f)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL2 hm4.1 hm4.2.1 hm4.2.2
  have hm8 := mask_bits_of_check (w := 8) (m := 0x00ff00ff00ff00ff) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hL4 := laneInv_step (w := 8) (sw1 := 3) (sw2 := 4) (sw3 := 6) (m := 0x00ff00ff00ff00ff)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL3 hm8.1 hm8.2.1 hm8.2.2
  have hm16 := mask_bits_of_check (w := 16) (m := 0x0000ffff0000ffff) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hL5 := laneInv_step (w := 16) (sw1 := 4) (sw2 := 5) (sw3 := 8) (m := 0x0000ffff0000ffff)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL4 hm16.1 hm16.2.1 hm16.2.2
  -- Final 32-bit merge (j=0 and j=1 of `hL5`):
  have h0 := hL5.1 0 (by decide)
  have h1 := hL5.1 1 (by decide)
  have hhi : ∀ u, (∀ j, 64 ≤ j * 32 → lane 32 u j = 0) →
      (u &&& 0xffffffff) = lane 32 u 0 ∧ (u >>> 32) = lane 32 u 1 := fun u hu => by
    have hlt64 : u < 2 ^ 64 := by
      by_contra hge
      push Not at hge
      have hpos : 0 < u / 2 ^ 64 := Nat.div_pos hge (by norm_num)
      -- find lowest nonzero 32-bit lane ≥ 2
      have hex : ∃ j ≥ 2, lane 32 u j ≠ 0 := by
        have hrec : ∀ n, 0 < n → ∃ k, (n / 2 ^ (k * 32)) % 2 ^ 32 ≠ 0 := fun n hn => by
          induction n using Nat.strongRecOn with
          | ind n ih =>
            by_cases hm : n % 2 ^ 32 ≠ 0
            · exact ⟨0, by simpa using hm⟩
            · push Not at hm
              have hq : 0 < n / 2 ^ 32 := by
                have := Nat.div_add_mod n (2 ^ 32); lia
              have hqlt : n / 2 ^ 32 < n := Nat.div_lt_self hn (by norm_num)
              obtain ⟨k, hk⟩ := ih (n / 2 ^ 32) hqlt hq
              refine ⟨k + 1, ?_⟩
              rw [show (k + 1) * 32 = 32 + k * 32 by ring, pow_add, ← Nat.div_div_eq_div_mul]
              exact hk
        obtain ⟨k, hk⟩ := hrec (u / 2 ^ 64) hpos
        refine ⟨k + 2, by lia, ?_⟩
        simp only [lane, Nat.shiftRight_eq_div_pow]
        rw [show (k + 2) * 32 = 64 + k * 32 by ring, pow_add, ← Nat.div_div_eq_div_mul]
        exact hk
      obtain ⟨j, hj2, hne⟩ := hex
      exact hne (hu j (by lia))
    have hand : u &&& 0xffffffff = u % 2 ^ 32 := by
      rw [show (0xffffffff : ℕ) = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    have hshr : u >>> 32 = (u >>> 32) % 2 ^ 32 := by
      symm; apply Nat.mod_eq_of_lt
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by simpa [show 2 ^ 32 * 2 ^ 32 = 2 ^ 64 by norm_num] using hlt64)
    exact ⟨by simpa [lane] using hand, by simpa [lane] using hshr⟩
  obtain ⟨hc0, hc1⟩ := hhi _ (fun j hj => (hL5.2 j hj).1)
  obtain ⟨hs0, hs1⟩ := hhi _ (fun j hj => (hL5.2 j hj).2.1)
  obtain ⟨hq0, hq1⟩ := hhi _ (fun j hj => (hL5.2 j hj).2.2)
  rw [hc0, hc1, hs0, hs1, hq0, hq1, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2]
  have hbc := bitCount_split 32 32 x
  have hbw := bitWeightedCount_split 32 32 x
  have hbq := bitSqCount_split 32 32 x
  simp only [Nat.shiftLeft_eq, zero_mul, Nat.shiftRight_zero, one_mul]
  rw [show (64 : ℕ) = 32 + 32 by decide, hbc, hbw, hbq]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-! ## 2. `swarWords64`, `swarChunk`, Quadratic Taylor Bound & `quadMassHi28Table_valid` -/

private lemma swarWords64_eq :
    ∀ (n w off c s q : ℕ),
      swarWords64 n w off c s q =
        (c + bitCount (64 * n) w,
         s + bitWeightedCount (64 * n) w + off * bitCount (64 * n) w,
         q + bitSqCount (64 * n) w + 2 * off * bitWeightedCount (64 * n) w + off * off * bitCount (64 * n) w)
  | 0, w, off, c, s, q => by simp [swarWords64, bitCount, bitWeightedCount, bitSqCount]
  | n + 1, w, off, c, s, q => by
    unfold swarWords64
    by_cases hw0 : w = 0
    · subst hw0
      have h0 : ∀ m, bitCount m 0 = 0 ∧ bitWeightedCount m 0 = 0 ∧ bitSqCount m 0 = 0 := fun m => by
        induction m with
        | zero => simp [bitCount, bitWeightedCount, bitSqCount]
        | succ k ih => simp [bitCount, bitWeightedCount, bitSqCount, ih]
      have hz := h0 (64 * (n + 1))
      simp [hz.1, hz.2.1, hz.2.2]
    · have hw_ne : (w == 0) = false := by simp [hw0]
      simp only [hw_ne, Bool.false_eq_true, ↓reduceIte]
      have hlo_eq : w &&& MASK64 = w % 2 ^ 64 := by
        rw [show MASK64 = 2 ^ 64 - 1 by norm_num [MASK64], Nat.and_two_pow_sub_one_eq_mod]
      have hbit_lo : ∀ k < 64, (w &&& MASK64).testBit k = w.testBit k := fun k hk => by
        rw [hlo_eq, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
      have hbc_lo : bitCount 64 (w &&& MASK64) = bitCount 64 w := by
        rw [bitCount_eq_sum, bitCount_eq_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [hbit_lo k (Finset.mem_range.mp hk)]
      have hbw_lo : bitWeightedCount 64 (w &&& MASK64) = bitWeightedCount 64 w := by
        rw [bitWeightedCount_eq_sum, bitWeightedCount_eq_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [hbit_lo k (Finset.mem_range.mp hk)]
      have hbq_lo : bitSqCount 64 (w &&& MASK64) = bitSqCount 64 w := by
        rw [bitSqCount_eq_sum, bitSqCount_eq_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [hbit_lo k (Finset.mem_range.mp hk)]
      have hsplit_c := bitCount_split 64 (64 * n) w
      have hsplit_w := bitWeightedCount_split 64 (64 * n) w
      have hsplit_q := bitSqCount_split 64 (64 * n) w
      have h64 : 64 * (n + 1) = 64 + 64 * n := by ring
      rw [h64, hsplit_c, hsplit_w, hsplit_q]
      by_cases hlo0 : (w &&& MASK64) = 0
      · have hlo_t : ((w &&& MASK64) == 0) = true := beq_iff_eq.mpr hlo0
        simp only [hlo_t, ↓reduceIte]
        have hz0 : bitCount 64 w = 0 ∧ bitWeightedCount 64 w = 0 ∧ bitSqCount 64 w = 0 := by
          rw [← hbc_lo, ← hbw_lo, ← hbq_lo, hlo0]
          have h0 : ∀ m, bitCount m 0 = 0 ∧ bitWeightedCount m 0 = 0 ∧ bitSqCount m 0 = 0 := fun m => by
            induction m with
            | zero => simp [bitCount, bitWeightedCount, bitSqCount]
            | succ k ih => simp [bitCount, bitWeightedCount, bitSqCount, ih]
          exact h0 64
        rw [swarWords64_eq n (w >>> 64) (off + 64) c s q, hz0.1, hz0.2.1, hz0.2.2]
        refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
      · have hlo_f : ((w &&& MASK64) == 0) = false := by simp [hlo0]
        simp only [hlo_f, Bool.false_eq_true, ↓reduceIte, swar64_eq, hbc_lo, hbw_lo, hbq_lo]
        rw [swarWords64_eq n (w >>> 64) (off + 64)]
        refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma swarChunk_eq {ch w : ℕ} (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512)
    (hw : w < 2 ^ ch) :
    swarChunk ch w = (bitCount ch w, bitWeightedCount ch w, bitSqCount ch w) := by
  unfold swarChunk
  rcases hch with rfl | rfl | rfl | rfl
  · simp only [show (16 : ℕ) ≤ 64 by decide, ↓reduceIte, swar64_eq]
    have hhi : ∀ k, 16 ≤ k → w.testBit k = false := fun k hk =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) hk))
    have hEq : ∀ (f : ℕ → ℕ), (∑ k ∈ Finset.range 64, if w.testBit k then f k else 0) =
        ∑ k ∈ Finset.range 16, if w.testBit k then f k else 0 := fun f => by
      rw [show (64 : ℕ) = 16 + 48 by decide, Finset.sum_range_add]
      have hz : ∑ k ∈ Finset.range 48, (if w.testBit (16 + k) then f (16 + k) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [hhi (16 + k) (by lia)]
      rw [hz, add_zero]
    rw [bitCount_eq_sum, bitCount_eq_sum, bitWeightedCount_eq_sum, bitWeightedCount_eq_sum,
        bitSqCount_eq_sum, bitSqCount_eq_sum, hEq, hEq, hEq]
  · simp [swar64_eq]
  · simp only [show ¬ (256 : ℕ) ≤ 64 by decide, ↓reduceIte, show 256 / 64 = 4 by decide, swarWords64_eq]
    simp
  · simp only [show ¬ (512 : ℕ) ≤ 64 by decide, ↓reduceIte, show 512 / 64 = 8 by decide, swarWords64_eq]
    simp

/-- Real quadratic Taylor upper bound for `1 / (dLo + 2*i)` around `dMid = dLo + half` (`0 ≤ 2*i ≤ 2*half`):
    `1 / (dLo + 2*i) ≤ 1/dMid - (2*i - half)/dMid^2 + (2*i - half)^2/dMid^3 + half^3/(dMid^3 * dLo)`. -/
private lemma inv_quad_taylor_le {dLo half delta : ℝ}
    (hdLo : 0 < dLo) (hhalf : 0 ≤ half) (hdelta : |delta| ≤ half) :
    1 / (dLo + half + delta) ≤
      1 / (dLo + half) - delta / (dLo + half) ^ 2 + delta ^ 2 / (dLo + half) ^ 3 +
        half ^ 3 / ((dLo + half) ^ 3 * dLo) := by
  set m := dLo + half
  have hm : 0 < m := by linarith
  have hp : dLo ≤ m + delta := by linarith [neg_le_of_abs_le hdelta]
  have hp_pos : 0 < m + delta := by linarith
  have hid : 1 / (m + delta) - (1 / m - delta / m ^ 2 + delta ^ 2 / m ^ 3) =
      -(delta ^ 3) / (m ^ 3 * (m + delta)) := by
    field_simp; ring
  have hneg_d3 : -(delta ^ 3) ≤ half ^ 3 := by
    have h1 : -half ≤ delta := neg_le_of_abs_le hdelta
    have h2 : delta ≤ half := le_of_abs_le hdelta
    have h3 : -(delta ^ 3) = (-delta) ^ 3 := by ring
    rw [h3]
    by_cases hnd : 0 ≤ -delta
    · exact pow_le_pow_left₀ hnd (by linarith) 3
    · have : (-delta) ^ 3 ≤ 0 := by nlinarith
      have : (0 : ℝ) ≤ half ^ 3 := by positivity
      linarith
  have hrem : -(delta ^ 3) / (m ^ 3 * (m + delta)) ≤ half ^ 3 / (m ^ 3 * dLo) := by
    calc -(delta ^ 3) / (m ^ 3 * (m + delta))
        ≤ half ^ 3 / (m ^ 3 * (m + delta)) :=
          div_le_div_of_nonneg_right hneg_d3 (by positivity)
      _ ≤ half ^ 3 / (m ^ 3 * dLo) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hp (by positivity))
  linarith

/-- One chunk of width `ch` starting at odd integer `baseVal = 2 * L + 1` (`dLo = baseVal - 1 = 2 * L > 0`). -/
private lemma quad_chunk_sum_le {ch L w : ℕ}
    (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512) (hL : 1 ≤ L) (hw : w < 2 ^ ch) :
    let half := ch - 1
    let r := swarChunk ch w
    let c := r.1; let s := r.2.1; let q := r.2.2
    let dLo := 2 * L
    let dMid := dLo + half
    let dMid2 := dMid * dMid
    let dMid3 := dMid2 * dMid
    let inv1 := PREC32 / dMid
    let inv2 := PREC32 / dMid2
    let inv3 := PREC32 / dMid3
    let rem4 := ceilDivNat (half * half * half * PREC32) (dMid3 * dLo)
    let sqSum := 4 * q + c * half * half - 4 * half * s
    (PREC32 : ℝ) * (∑ i ∈ Finset.range ch, if w.testBit i then (1 : ℝ) / ((2 * (L + i) : ℕ) : ℝ) else 0) ≤
      ((c * (inv1 + 1) + c * half * (inv2 + 1) + sqSum * (inv3 + 1) + c * rem4 : ℕ) : ℝ) -
        ((2 * s * inv2 : ℕ) : ℝ) := by
  intro half r c s q dLo dMid dMid2 dMid3 inv1 inv2 inv3 rem4 sqSum
  have hP32 : (0 : ℝ) < (PREC32 : ℝ) := by unfold PREC32; positivity
  have hr : c = bitCount ch w ∧ s = bitWeightedCount ch w ∧ q = bitSqCount ch w := by
    have := swarChunk_eq hch hw
    exact ⟨congrArg Prod.fst this, congrArg (fun p => p.2.1) this, congrArg (fun p => p.2.2) this⟩
  have hdLo_pos : (0 : ℝ) < (dLo : ℝ) := by dsimp [dLo]; positivity
  have hhalf_nn : (0 : ℝ) ≤ (half : ℝ) := Nat.cast_nonneg half
  have hch_ge1 : 1 ≤ ch := by rcases hch with rfl | rfl | rfl | rfl <;> decide
  have hm_pos : (0 : ℝ) < (dMid : ℝ) := by dsimp [dMid]; positivity
  -- Exact nonnegativity of `4*q + c*half^2 - 4*half*s`:
  have hsq_ge : 4 * half * s ≤ 4 * q + c * half * half := by
    have hR : (0 : ℝ) ≤ ∑ i ∈ Finset.range ch, if w.testBit i then (2 * (i : ℝ) - (half : ℝ)) ^ 2 else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have hexp : ∑ i ∈ Finset.range ch, (if w.testBit i then (2 * (i : ℝ) - (half : ℝ)) ^ 2 else 0) =
        4 * (q : ℝ) + (c : ℝ) * (half : ℝ) * (half : ℝ) - 4 * (half : ℝ) * (s : ℝ) := by
      have h1 : (c : ℝ) = ∑ i ∈ Finset.range ch, if w.testBit i then (1 : ℝ) else 0 := by
        rw [hr.1, bitCount_eq_sum]; push_cast; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      have h2 : (s : ℝ) = ∑ i ∈ Finset.range ch, if w.testBit i then (i : ℝ) else 0 := by
        rw [hr.2.1, bitWeightedCount_eq_sum]; push_cast; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      have h3 : (q : ℝ) = ∑ i ∈ Finset.range ch, if w.testBit i then (i : ℝ) * (i : ℝ) else 0 := by
        rw [hr.2.2, bitSqCount_eq_sum]; push_cast; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [h1, h2, h3, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    have : (4 * half * s : ℕ) ≤ (4 * q + c * half * half : ℕ) := by
      have : ((4 * half * s : ℕ) : ℝ) ≤ ((4 * q + c * half * half : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    exact this
  have hsq_R : (sqSum : ℝ) = 4 * (q : ℝ) + (c : ℝ) * (half : ℝ) * (half : ℝ) - 4 * (half : ℝ) * (s : ℝ) := by
    dsimp [sqSum]; rw [Nat.cast_sub hsq_ge]; push_cast; ring
  -- Termwise bound from `inv_quad_taylor_le`:
  have hsum_le : ∑ i ∈ Finset.range ch, (if w.testBit i then (1 : ℝ) / ((2 * (L + i) : ℕ) : ℝ) else 0) ≤
      (c : ℝ) / (dMid : ℝ) + ((c : ℝ) * (half : ℝ) - 2 * (s : ℝ)) / (dMid : ℝ) ^ 2 +
        (sqSum : ℝ) / (dMid : ℝ) ^ 3 + (c : ℝ) * ((half : ℝ) ^ 3 / ((dMid : ℝ) ^ 3 * (dLo : ℝ))) := by
    have h1 : (c : ℝ) = ∑ i ∈ Finset.range ch, if w.testBit i then (1 : ℝ) else 0 := by
      rw [hr.1, bitCount_eq_sum]; push_cast; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    have h2 : (s : ℝ) = ∑ i ∈ Finset.range ch, if w.testBit i then (i : ℝ) else 0 := by
      rw [hr.2.1, bitWeightedCount_eq_sum]; push_cast; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    have h3 : (q : ℝ) = ∑ i ∈ Finset.range ch, if w.testBit i then (i : ℝ) * (i : ℝ) else 0 := by
      rw [hr.2.2, bitSqCount_eq_sum]; push_cast; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    calc ∑ i ∈ Finset.range ch, (if w.testBit i then (1 : ℝ) / ((2 * (L + i) : ℕ) : ℝ) else 0)
        ≤ ∑ i ∈ Finset.range ch, if w.testBit i then
            1 / (dMid : ℝ) - (2 * (i : ℝ) - (half : ℝ)) / (dMid : ℝ) ^ 2 +
              (2 * (i : ℝ) - (half : ℝ)) ^ 2 / (dMid : ℝ) ^ 3 +
              (half : ℝ) ^ 3 / ((dMid : ℝ) ^ 3 * (dLo : ℝ)) else 0 := by
          refine Finset.sum_le_sum fun i hi => ?_
          split_ifs
          · have hilt : i < ch := Finset.mem_range.mp hi
            have habs : |2 * (i : ℝ) - (half : ℝ)| ≤ (half : ℝ) := by
              rw [abs_le]
              have h1' : (i : ℝ) ≤ (half : ℝ) := by exact_mod_cast (show i ≤ half by dsimp [half]; lia)
              have h0' : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
              constructor <;> linarith
            have heq : ((2 * (L + i) : ℕ) : ℝ) = (dLo : ℝ) + (half : ℝ) + (2 * (i : ℝ) - (half : ℝ)) := by
              dsimp [dLo]; push_cast; ring
            have hmid : (dMid : ℝ) = (dLo : ℝ) + (half : ℝ) := by dsimp [dMid]; push_cast; ring
            rw [heq, hmid]
            exact inv_quad_taylor_le hdLo_pos hhalf_nn habs
          · exact le_rfl
      _ = (c : ℝ) / (dMid : ℝ) + ((c : ℝ) * (half : ℝ) - 2 * (s : ℝ)) / (dMid : ℝ) ^ 2 +
            (sqSum : ℝ) / (dMid : ℝ) ^ 3 + (c : ℝ) * ((half : ℝ) ^ 3 / ((dMid : ℝ) ^ 3 * (dLo : ℝ))) := by
          rw [hsq_R, h1, h2, h3]
          simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  -- Now compare exact real ratios against integer `inv1, inv2, inv3, rem4`:
  have hinv1 : (PREC32 : ℝ) / (dMid : ℝ) ≤ ((inv1 + 1 : ℕ) : ℝ) := by
    have hd : (0 : ℝ) < (dMid : ℝ) := hm_pos
    rw [div_le_iff₀ hd]
    have hlt : PREC32 < (PREC32 / dMid + 1) * dMid := by
      have h1 := Nat.div_add_mod PREC32 dMid
      have h2 := Nat.mod_lt PREC32 (show 0 < dMid by dsimp [dMid, dLo]; lia)
      nlinarith
    exact_mod_cast hlt.le
  have hinv2_hi : (PREC32 : ℝ) / (dMid : ℝ) ^ 2 ≤ ((inv2 + 1 : ℕ) : ℝ) := by
    have hd : (0 : ℝ) < (dMid2 : ℝ) := by dsimp [dMid2]; positivity
    have hd_eq : (dMid : ℝ) ^ 2 = (dMid2 : ℝ) := by dsimp [dMid2]; push_cast; ring
    rw [hd_eq, div_le_iff₀ hd]
    have hlt : PREC32 < (PREC32 / dMid2 + 1) * dMid2 := by
      have h1 := Nat.div_add_mod PREC32 dMid2
      have h2 := Nat.mod_lt PREC32 (show 0 < dMid2 by dsimp [dMid2, dMid, dLo]; positivity)
      nlinarith
    exact_mod_cast hlt.le
  have hinv2_lo : (inv2 : ℝ) ≤ (PREC32 : ℝ) / (dMid : ℝ) ^ 2 := by
    have hd : (0 : ℝ) < (dMid2 : ℝ) := by dsimp [dMid2]; positivity
    have hd_eq : (dMid : ℝ) ^ 2 = (dMid2 : ℝ) := by dsimp [dMid2]; push_cast; ring
    rw [hd_eq, le_div_iff₀ hd]
    exact_mod_cast Nat.div_mul_le_self PREC32 dMid2
  have hinv3_hi : (PREC32 : ℝ) / (dMid : ℝ) ^ 3 ≤ ((inv3 + 1 : ℕ) : ℝ) := by
    have hd : (0 : ℝ) < (dMid3 : ℝ) := by dsimp [dMid3, dMid2]; positivity
    have hd_eq : (dMid : ℝ) ^ 3 = (dMid3 : ℝ) := by dsimp [dMid3, dMid2]; push_cast; ring
    rw [hd_eq, div_le_iff₀ hd]
    have hlt : PREC32 < (PREC32 / dMid3 + 1) * dMid3 := by
      have h1 := Nat.div_add_mod PREC32 dMid3
      have h2 := Nat.mod_lt PREC32 (show 0 < dMid3 by dsimp [dMid3, dMid2, dMid, dLo]; positivity)
      nlinarith
    exact_mod_cast hlt.le
  have hrem4 : (PREC32 : ℝ) * ((half : ℝ) ^ 3 / ((dMid : ℝ) ^ 3 * (dLo : ℝ))) ≤ (rem4 : ℝ) := by
    have hd : (0 : ℝ) < ((dMid3 * dLo : ℕ) : ℝ) := by dsimp [dMid3, dMid2, dMid, dLo]; positivity
    have hnum : (PREC32 : ℝ) * ((half : ℝ) ^ 3 / ((dMid : ℝ) ^ 3 * (dLo : ℝ))) =
        ((half * half * half * PREC32 : ℕ) : ℝ) / ((dMid3 * dLo : ℕ) : ℝ) := by
      dsimp [dMid3, dMid2]; push_cast; ring
    rw [hnum, div_le_iff₀ hd]
    have hge : half * half * half * PREC32 ≤ ceilDivNat (half * half * half * PREC32) (dMid3 * dLo) * (dMid3 * dLo) := by
      unfold ceilDivNat
      have hdpos : 0 < dMid3 * dLo := by dsimp [dMid3, dMid2, dMid, dLo]; positivity
      generalize half * half * half * PREC32 = N
      generalize dMid3 * dLo = D at hdpos ⊢
      have h1 := Nat.div_add_mod (N + D - 1) D
      have h2 := Nat.mod_lt (N + D - 1) hdpos
      rw [Nat.mul_comm] at h1; lia
    exact_mod_cast hge
  have hmul := mul_le_mul_of_nonneg_left hsum_le hP32.le
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hsq_nn : (0 : ℝ) ≤ (sqSum : ℝ) := Nat.cast_nonneg sqSum
  have ht1 : (c : ℝ) * ((PREC32 : ℝ) / (dMid : ℝ)) ≤ (c : ℝ) * ((inv1 + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hinv1 hc_nn
  have ht2a : (c : ℝ) * (half : ℝ) * ((PREC32 : ℝ) / (dMid : ℝ) ^ 2) ≤ (c : ℝ) * (half : ℝ) * ((inv2 + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hinv2_hi (mul_nonneg hc_nn hhalf_nn)
  have ht2b : 2 * (s : ℝ) * (inv2 : ℝ) ≤ 2 * (s : ℝ) * ((PREC32 : ℝ) / (dMid : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hinv2_lo (by positivity)
  have ht3 : (sqSum : ℝ) * ((PREC32 : ℝ) / (dMid : ℝ) ^ 3) ≤ (sqSum : ℝ) * ((inv3 + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hinv3_hi hsq_nn
  have ht4 : (c : ℝ) * ((PREC32 : ℝ) * ((half : ℝ) ^ 3 / ((dMid : ℝ) ^ 3 * (dLo : ℝ)))) ≤ (c : ℝ) * (rem4 : ℝ) :=
    mul_le_mul_of_nonneg_left hrem4 hc_nn
  have hlin : (PREC32 : ℝ) * ((c : ℝ) / (dMid : ℝ) + ((c : ℝ) * (half : ℝ) - 2 * (s : ℝ)) / (dMid : ℝ) ^ 2 +
      (sqSum : ℝ) / (dMid : ℝ) ^ 3 + (c : ℝ) * ((half : ℝ) ^ 3 / ((dMid : ℝ) ^ 3 * (dLo : ℝ)))) =
      (c : ℝ) * ((PREC32 : ℝ) / (dMid : ℝ)) + (c : ℝ) * (half : ℝ) * ((PREC32 : ℝ) / (dMid : ℝ) ^ 2) -
        2 * (s : ℝ) * ((PREC32 : ℝ) / (dMid : ℝ) ^ 2) + (sqSum : ℝ) * ((PREC32 : ℝ) / (dMid : ℝ) ^ 3) +
        (c : ℝ) * ((PREC32 : ℝ) * ((half : ℝ) ^ 3 / ((dMid : ℝ) ^ 3 * (dLo : ℝ)))) := by ring
  push_cast at hmul ht1 ht2a ht3 ⊢
  linarith only [hmul, hlin, ht1, ht2a, ht2b, ht3, ht4]

private lemma scanQuadInner_valid (ch : ℕ) (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512) :
    ∀ (n L blk mP mN : ℕ), 1 ≤ L → blk < 2 ^ (n * ch) →
      let r := scanQuadInner ch (ch - 1) ((1 <<< ch) - 1) (2 * L + 1) n blk mP mN
      (PREC32 : ℝ) * (∑ k ∈ Finset.range (n * ch), if blk.testBit k then (1 : ℝ) / ((2 * (L + k) : ℕ) : ℝ) else 0) +
        ((mP : ℝ) - (mN : ℝ)) ≤ (r.1 : ℝ) - (r.2 : ℝ)
  | 0, L, blk, mP, mN, _, _ => by simp [scanQuadInner]
  | n + 1, L, blk, mP, mN, hL, hblk => by
    unfold scanQuadInner
    by_cases h0 : blk = 0
    · subst h0; simp
    · have hne : (blk == 0) = false := by simp [h0]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hmask : (1 <<< ch) - 1 = 2 ^ ch - 1 := by rw [Nat.shiftLeft_eq, one_mul]
      set w := blk &&& ((1 <<< ch) - 1)
      have hw_eq : w = blk % 2 ^ ch := by dsimp [w]; rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
      have hw_lt : w < 2 ^ ch := by rw [hw_eq]; exact Nat.mod_lt blk (Nat.two_pow_pos ch)
      have hshr_lt : blk >>> ch < 2 ^ (n * ch) := by
        rw [Nat.shiftRight_eq_div_pow]
        refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos ch)).mpr ?_
        rwa [← pow_add, show n * ch + ch = (n + 1) * ch by ring]
      have hsum_split :
          ∑ k ∈ Finset.range ((n + 1) * ch), (if blk.testBit k then (1 : ℝ) / ((2 * (L + k) : ℕ) : ℝ) else 0) =
          (∑ i ∈ Finset.range ch, if w.testBit i then (1 : ℝ) / ((2 * (L + i) : ℕ) : ℝ) else 0) +
          ∑ k ∈ Finset.range (n * ch), if (blk >>> ch).testBit k then (1 : ℝ) / ((2 * ((L + ch) + k) : ℕ) : ℝ) else 0 := by
        rw [show (n + 1) * ch = ch + n * ch by ring, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [hw_eq, Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp hi), Bool.true_and]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.testBit_shiftRight, show L + (ch + k) = L + ch + k by ring]
      have hbase : 2 * L + 1 + 2 * ch = 2 * (L + ch) + 1 := by ring
      by_cases hc0 : (swarChunk ch w).1 = 0
      · have hct : ((swarChunk ch w).1 == 0) = true := beq_iff_eq.mpr hc0
        simp only [hct, ↓reduceIte, hbase]
        have hbc0 : bitCount ch w = 0 := by rw [swarChunk_eq hch hw_lt] at hc0; exact hc0
        have hwz : ∑ i ∈ Finset.range ch, (if w.testBit i then (1 : ℝ) / ((2 * (L + i) : ℕ) : ℝ) else 0) = 0 := by
          rw [bitCount_eq_sum] at hbc0
          refine Finset.sum_eq_zero fun i hi => ?_
          have hti : w.testBit i = false := by
            by_contra h
            have ht : w.testBit i = true := by cases hm : w.testBit i <;> simp_all
            have hge := Finset.single_le_sum (f := fun j => if w.testBit j then 1 else 0) (fun _ _ => Nat.zero_le _) hi
            simp only [ht, ↓reduceIte] at hge
            lia
          simp [hti]
        rw [hsum_split, hwz, zero_add]
        exact scanQuadInner_valid ch hch n (L + ch) (blk >>> ch) mP mN (by lia) hshr_lt
      · have hcf : ((swarChunk ch w).1 == 0) = false := by simp [hc0]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, hbase, Nat.add_sub_cancel]
        have hchunk := quad_chunk_sum_le hch hL hw_lt
        have hih := scanQuadInner_valid ch hch n (L + ch) (blk >>> ch)
          (mP + (swarChunk ch w).1 * (PREC32 / (2 * L + (ch - 1)) + 1) +
            (swarChunk ch w).1 * (ch - 1) * (PREC32 / ((2 * L + (ch - 1)) * (2 * L + (ch - 1))) + 1) +
            (4 * (swarChunk ch w).2.2 + (swarChunk ch w).1 * (ch - 1) * (ch - 1) - 4 * (ch - 1) * (swarChunk ch w).2.1) *
              (PREC32 / ((2 * L + (ch - 1)) * (2 * L + (ch - 1)) * (2 * L + (ch - 1))) + 1) +
            (swarChunk ch w).1 * ceilDivNat ((ch - 1) * (ch - 1) * (ch - 1) * PREC32)
              ((2 * L + (ch - 1)) * (2 * L + (ch - 1)) * (2 * L + (ch - 1)) * (2 * L)))
          (mN + 2 * (swarChunk ch w).2.1 * (PREC32 / ((2 * L + (ch - 1)) * (2 * L + (ch - 1)))))
          (by lia) hshr_lt
        rw [hsum_split, mul_add]
        dsimp only at hchunk hih ⊢
        push_cast at hchunk hih ⊢
        linarith only [hchunk, hih]

private lemma scanQuadOuter_valid (ch blkBits : ℕ)
    (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512)
    (hdiv : ch ∣ blkBits) :
    ∀ (n L pm mP mN : ℕ), 1 ≤ L → pm < 2 ^ (n * blkBits) →
      let r := scanQuadOuter ch (ch - 1) ((1 <<< ch) - 1) (blkBits / ch) blkBits ((1 <<< blkBits) - 1) (2 * L + 1) n pm mP mN
      (PREC32 : ℝ) * (∑ k ∈ Finset.range (n * blkBits), if pm.testBit k then (1 : ℝ) / ((2 * (L + k) : ℕ) : ℝ) else 0) +
        ((mP : ℝ) - (mN : ℝ)) ≤ (r.1 : ℝ) - (r.2 : ℝ)
  | 0, L, pm, mP, mN, _, _ => by simp [scanQuadOuter]
  | n + 1, L, pm, mP, mN, hL, hpm => by
    unfold scanQuadOuter
    by_cases h0 : pm = 0
    · subst h0; simp
    · have hne : (pm == 0) = false := by simp [h0]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hmask : (1 <<< blkBits) - 1 = 2 ^ blkBits - 1 := by rw [Nat.shiftLeft_eq, one_mul]
      set blk := pm &&& ((1 <<< blkBits) - 1)
      have hblk_eq : blk = pm % 2 ^ blkBits := by dsimp [blk]; rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
      have hblk_lt : blk < 2 ^ blkBits := by rw [hblk_eq]; exact Nat.mod_lt pm (Nat.two_pow_pos blkBits)
      have hmul_ch : blkBits / ch * ch = blkBits := Nat.div_mul_cancel hdiv
      have hshr_lt : pm >>> blkBits < 2 ^ (n * blkBits) := by
        rw [Nat.shiftRight_eq_div_pow]
        refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos blkBits)).mpr ?_
        rwa [← pow_add, show n * blkBits + blkBits = (n + 1) * blkBits by ring]
      have hsum_split :
          ∑ k ∈ Finset.range ((n + 1) * blkBits), (if pm.testBit k then (1 : ℝ) / ((2 * (L + k) : ℕ) : ℝ) else 0) =
          (∑ i ∈ Finset.range blkBits, if blk.testBit i then (1 : ℝ) / ((2 * (L + i) : ℕ) : ℝ) else 0) +
          ∑ k ∈ Finset.range (n * blkBits), if (pm >>> blkBits).testBit k then (1 : ℝ) / ((2 * ((L + blkBits) + k) : ℕ) : ℝ) else 0 := by
        rw [show (n + 1) * blkBits = blkBits + n * blkBits by ring, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [hblk_eq, Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp hi), Bool.true_and]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.testBit_shiftRight, show L + (blkBits + k) = L + blkBits + k by ring]
      have hbase : 2 * L + 1 + 2 * blkBits = 2 * (L + blkBits) + 1 := by ring
      by_cases hb0 : blk = 0
      · have hbt : (blk == 0) = true := beq_iff_eq.mpr hb0
        simp only [hbt, ↓reduceIte, hbase]
        rw [hsum_split, hb0]
        simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add]
        exact scanQuadOuter_valid ch blkBits hch hdiv n (L + blkBits) (pm >>> blkBits) mP mN (by lia) hshr_lt
      · have hbf : (blk == 0) = false := by simp [hb0]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hbase]
        have hin := scanQuadInner_valid ch hch (blkBits / ch) L blk 0 0 hL (by rwa [hmul_ch])
        rw [hmul_ch] at hin
        have hih := scanQuadOuter_valid ch blkBits hch hdiv n (L + blkBits) (pm >>> blkBits)
          (mP + (scanQuadInner ch (ch - 1) ((1 <<< ch) - 1) (2 * L + 1) (blkBits / ch) blk 0 0).1)
          (mN + (scanQuadInner ch (ch - 1) ((1 <<< ch) - 1) (2 * L + 1) (blkBits / ch) blk 0 0).2)
          (by lia) hshr_lt
        rw [hsum_split, mul_add]
        dsimp only at hin hih ⊢
        push_cast at hin hih ⊢
        linarith only [hin, hih]

theorem evalQuadMassHi28Seg_valid {ch L0 W : ℕ}
    (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512)
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + W) ≤ 13368 * 13368) :
    ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / ((2 * i : ℕ) : ℝ) ≤
      (evalQuadMassHi28Seg ch L0 W : ℝ) / (SW28 : ℝ) := by
  unfold evalQuadMassHi28Seg
  dsimp only
  obtain ⟨hpm_lt, hpm_bit⟩ := segPrimeMask_spec hL0 hhi
  set blkBits : ℕ := if ch == 16 then 1024 else 4096
  have hblk_mask : (if ch == 16 then BLOCK_MASK1024 else BLOCK_MASK4096) = (1 <<< blkBits) - 1 := by
    rcases hch with rfl | rfl | rfl | rfl <;> rfl
  have hdiv : ch ∣ blkBits := by rcases hch with rfl | rfl | rfl | rfl <;> decide
  have hbb_pos : 0 < blkBits := by rcases hch with rfl | rfl | rfl | rfl <;> decide
  set nBlocks := (W + blkBits - 1) / blkBits
  have hW_le : W ≤ nBlocks * blkBits := by
    dsimp [nBlocks]
    have h1 := Nat.div_add_mod (W + blkBits - 1) blkBits
    have h2 := Nat.mod_lt (W + blkBits - 1) hbb_pos
    rw [Nat.mul_comm] at h1; lia
  have hpm_lt2 : segPrimeMask L0 W < 2 ^ (nBlocks * blkBits) :=
    lt_of_lt_of_le hpm_lt (Nat.pow_le_pow_right (by norm_num) hW_le)
  have hout := scanQuadOuter_valid ch blkBits hch hdiv nBlocks L0 (segPrimeMask L0 W) 0 0 hL0 hpm_lt2
  rw [← hblk_mask] at hout
  have hsum_eq : ∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / ((2 * i : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (nBlocks * blkBits),
        if (segPrimeMask L0 W).testBit k then (1 : ℝ) / ((2 * (L0 + k) : ℕ) : ℝ) else 0 := by
    have h1 : ∑ k ∈ Finset.range (nBlocks * blkBits),
        (if (segPrimeMask L0 W).testBit k then (1 : ℝ) / ((2 * (L0 + k) : ℕ) : ℝ) else 0) =
        ∑ k ∈ Finset.range W, if (segPrimeMask L0 W).testBit k then (1 : ℝ) / ((2 * (L0 + k) : ℕ) : ℝ) else 0 := by
      have hsub : nBlocks * blkBits = W + (nBlocks * blkBits - W) := (Nat.add_sub_of_le hW_le).symm
      rw [hsub, Finset.sum_range_add]
      have hz : ∑ k ∈ Finset.range (nBlocks * blkBits - W),
          (if (segPrimeMask L0 W).testBit (W + k) then (1 : ℝ) / ((2 * (L0 + (W + k)) : ℕ) : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have : (segPrimeMask L0 W).testBit (W + k) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hpm_lt (Nat.pow_le_pow_right (by norm_num) (by lia)))
          simp [this]
      rw [hz, add_zero]
    rw [h1]
    unfold oddPrimesIdx
    rw [Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun k => L0 + k) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Ico.mpr ⟨by lia, by have := Finset.mem_range.mp hk; lia⟩
    · intro k₁ _ k₂ _ h; lia
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
      exact ⟨i - L0, Finset.mem_coe.mpr (Finset.mem_range.mpr (by lia)), by lia⟩
    · intro k hk
      rw [hpm_bit k (Finset.mem_range.mp hk)]
      by_cases hp : (2 * (L0 + k) + 1).Prime <;> simp [hp]
  rw [← hsum_eq] at hout
  have hP32 : (PREC32 : ℝ) = (SW28 : ℝ) * 10000 := by unfold PREC32 SW28; norm_num
  have hSW28_pos : (0 : ℝ) < (SW28 : ℝ) := by unfold SW28; positivity
  set r := scanQuadOuter ch (ch - 1) ((1 <<< ch) - 1) (blkBits / ch) blkBits
    (if ch == 16 then BLOCK_MASK1024 else BLOCK_MASK4096) (2 * L0 + 1) nBlocks (segPrimeMask L0 W) 0 0
  have hcd : (((r.1 : ℤ) - (r.2 : ℤ) : ℤ) : ℝ) / (10000 : ℝ) ≤ (ceilDiv ((r.1 : ℤ) - (r.2 : ℤ)) 10000 : ℝ) := by
    have h := le_ceilDiv_real ((r.1 : ℤ) - (r.2 : ℤ)) (by decide : (0 : ℤ) < 10000)
    simpa using h
  have hbound : (SW28 : ℝ) * (∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / ((2 * i : ℕ) : ℝ)) ≤
      (ceilDiv ((r.1 : ℤ) - (r.2 : ℤ)) 10000 : ℝ) := by
    have h1 : (SW28 : ℝ) * (∑ i ∈ oddPrimesIdx L0 (L0 + W), (1 : ℝ) / ((2 * i : ℕ) : ℝ)) ≤
        (((r.1 : ℤ) - (r.2 : ℤ) : ℤ) : ℝ) / (10000 : ℝ) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
      push_cast at hout ⊢
      rw [hP32] at hout; linarith only [hout]
    exact h1.trans hcd
  exact (le_div_iff₀ hSW28_pos).mpr (by linarith only [hbound])

private lemma runQuadMassHi28_valid {ch segW : ℕ}
    (hch : ch = 16 ∨ ch = 64 ∨ ch = 256 ∨ ch = 512) (hsw : 0 < segW) :
    ∀ (f L L1 : ℕ) (acc : ℤ),
      1 ≤ L → L ≤ L1 → 2 * L1 ≤ 13368 * 13368 → L1 ≤ L + f * segW →
      ∑ i ∈ oddPrimesIdx L L1, (1 : ℝ) / ((2 * i : ℕ) : ℝ) + (acc : ℝ) / (SW28 : ℝ) ≤
        (runQuadMassHi28 ch segW f L L1 acc : ℝ) / (SW28 : ℝ)
  | 0, L, L1, acc, _, hLL1, _, hfuel => by
    have heq : L = L1 := by lia
    subst heq
    have hemp : oddPrimesIdx L L = ∅ := by unfold oddPrimesIdx; simp
    simp [runQuadMassHi28, hemp]
  | f + 1, L, L1, acc, hL, hLL1, hhi, hfuel => by
    unfold runQuadMassHi28
    by_cases hle : L1 ≤ L
    · simp only [hle, ↓reduceIte]
      have hemp : oddPrimesIdx L L1 = ∅ := by
        unfold oddPrimesIdx; rw [Finset.Ico_eq_empty (by lia), Finset.filter_empty]
      simp [hemp]
    · simp only [hle, ↓reduceIte]
      set W := min segW (L1 - L)
      have hseg := evalQuadMassHi28Seg_valid (W := W) hch hL (by dsimp [W]; lia)
      have hfuel' : L1 ≤ (L + W) + f * segW := by
        dsimp [W]
        by_cases hm : segW ≤ L1 - L
        · rw [Nat.min_eq_left hm]; nlinarith
        · rw [Nat.min_eq_right (by lia)]; lia
      have hih := runQuadMassHi28_valid hch hsw f (L + W) L1 (acc + evalQuadMassHi28Seg ch L W)
        (by lia) (by dsimp [W]; lia) hhi hfuel'
      have hunion : oddPrimesIdx L L1 = oddPrimesIdx L (L + W) ∪ oddPrimesIdx (L + W) L1 := by
        ext i; simp only [oddPrimesIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hlt : i < L + W
          · exact Or.inl ⟨⟨h1, hlt⟩, hp⟩
          · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · have hWle : W ≤ L1 - L := Nat.min_le_right _ _; exact ⟨⟨h1, by lia⟩, hp⟩
          · exact ⟨⟨by lia, h2⟩, hp⟩
      have hdisj : Disjoint (oddPrimesIdx L (L + W)) (oddPrimesIdx (L + W) L1) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have a := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
        have b := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
        lia
      rw [hunion, Finset.sum_union hdisj]
      push_cast at hseg hih ⊢
      rw [add_div] at hih
      linarith only [hseg, hih]

/-- **Master Soundness of `quadMassHi28Table` (`225 ≤ j ≤ 304`)**:
    Every `1/16`-bin `j ∈ [225, 304]` has its exact prime reciprocal sum bounded above by
    `quadMassHi28Table j / SW28` (17+ significant digits of precision, unconditionally!). -/
theorem quadMassHi28Table_valid {j : ℕ} (hj1 : 225 ≤ j) (hj2 : j ≤ 304) :
    ∑ p ∈ swBinPrimes 16 j, (1 : ℝ) / ((p : ℝ) - 1) ≤ (quadMassHi28Table j : ℝ) / (SW28 : ℝ) := by
  rw [← quadMassHi28Table_eq hj1 hj2]
  unfold certQuadMassHi28
  dsimp only
  have hA_eq : eps16 (j - 1) = Nat.floor (Real.exp (((j - 1 : ℕ) : ℝ) / 16)) := eps16_eq_floor_exp (by lia)
  have hB_eq : eps16 j = Nat.floor (Real.exp ((j : ℝ) / 16)) := eps16_eq_floor_exp hj2
  have hA_ge3 : 3 ≤ eps16 (j - 1) := by
    have hmono : ∀ a b, a ≤ b → b ≤ 304 → eps16 a ≤ eps16 b := fun a b hab hb => by
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ k hak ih =>
        exact (ih (by lia)).trans (Nat.ble_eq.mp (List.all_eq_true.mp eps16_mono_0_304 k (List.mem_range.mpr (by lia))))
    have h224 := hmono 224 (j - 1) (by lia) (by lia)
    rw [eps16_224_eq] at h224; lia
  have hAB : eps16 (j - 1) ≤ eps16 j := by
    have := Nat.ble_eq.mp (List.all_eq_true.mp eps16_mono_0_304 (j - 1) (List.mem_range.mpr (by lia)))
    simpa [Nat.sub_add_cancel (by lia : 1 ≤ j)] using this
  have hB_le : eps16 j ≤ 178482300 := by
    have hmono : ∀ a b, a ≤ b → b ≤ 304 → eps16 a ≤ eps16 b := fun a b hab hb => by
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ k hak ih =>
        exact (ih (by lia)).trans (Nat.ble_eq.mp (List.all_eq_true.mp eps16_mono_0_304 k (List.mem_range.mpr (by lia))))
    have hle := hmono j 304 hj2 le_rfl
    rwa [eps16_304_eq] at hle
  set L0 := (eps16 (j - 1) + 1) / 2
  set L1 := (eps16 j + 1) / 2
  have hL0 : 1 ≤ L0 := by dsimp [L0]; lia
  have hL0L1 : L0 ≤ L1 := by dsimp [L0, L1]; lia
  have hL1_hi : 2 * L1 ≤ 13368 * 13368 := by dsimp [L1]; lia
  -- Bijection `i ↦ 2 * i + 1` between `oddPrimesIdx L0 L1` and `swBinPrimes 16 j`!
  have hbij : ∑ p ∈ swBinPrimes 16 j, (1 : ℝ) / ((p : ℝ) - 1) =
      ∑ i ∈ oddPrimesIdx L0 L1, (1 : ℝ) / ((2 * i : ℕ) : ℝ) := by
    symm
    refine Finset.sum_nbij (fun i => 2 * i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hIco, hpr⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi0, hi1⟩ := Finset.mem_Ico.mp hIco
      have hgtA : eps16 (j - 1) < 2 * i + 1 := by dsimp [L0] at hi0; lia
      have hleB : 2 * i + 1 ≤ eps16 j := by dsimp [L1] at hi1; lia
      simp only [swBinPrimes, Finset.mem_filter, Finset.mem_range, show ¬ j ≤ 1 by lia, ↓reduceIte]
      refine ⟨by have hB' : eps16 j = Nat.floor (Real.exp ((j : ℝ) / ((16 : ℕ) : ℝ))) := by simpa using hB_eq
                 rw [← hB']; lia, hpr, by lia, ?_⟩
      have hfl : Real.exp (((j - 1 : ℕ) : ℝ) / 16) < ((eps16 (j - 1) + 1 : ℕ) : ℝ) := by
        rw [hA_eq]; exact_mod_cast Nat.lt_floor_add_one (Real.exp (((j - 1 : ℕ) : ℝ) / 16))
      have hleR : ((eps16 (j - 1) + 1 : ℕ) : ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) := by exact_mod_cast hgtA
      simpa using hfl.trans_le hleR
    · intro i₁ _ i₂ _ h; lia
    · intro p hp
      simp only [Finset.mem_coe, swBinPrimes, Finset.mem_filter, Finset.mem_range, show ¬ j ≤ 1 by lia, ↓reduceIte] at hp
      obtain ⟨hlt, hpr, hp3, hgt⟩ := hp
      have hodd : p % 2 = 1 := by
        rcases hpr.eq_two_or_odd with rfl | h
        · lia
        · exact h
      have hleB : p ≤ eps16 j := by
        have hB' : eps16 j = Nat.floor (Real.exp ((j : ℝ) / ((16 : ℕ) : ℝ))) := by simpa using hB_eq
        rw [hB']; lia
      have hgtA : eps16 (j - 1) < p := by
        by_contra hle; push Not at hle
        have h1 : (p : ℝ) ≤ (eps16 (j - 1) : ℝ) := by exact_mod_cast hle
        have h2 : (eps16 (j - 1) : ℝ) ≤ Real.exp (((j - 1 : ℕ) : ℝ) / 16) := by
          rw [hA_eq]; exact Nat.floor_le (Real.exp_pos _).le
        linarith
      refine ⟨p / 2, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [L0]; lia, by dsimp [L1]; lia⟩, ?_⟩), by lia⟩
      rwa [show 2 * (p / 2) + 1 = p by lia]
    · intro i _
      push_cast; ring
  rw [hbij]
  by_cases hle : L1 ≤ L0
  · simp only [hle, ↓reduceIte]
    have hemp : oddPrimesIdx L0 L1 = ∅ := by
      unfold oddPrimesIdx; rw [Finset.Ico_eq_empty (by lia), Finset.filter_empty]
    simp [hemp]
  · simp only [hle, ↓reduceIte]
    have hch : chQuadForBin j = 16 ∨ chQuadForBin j = 64 ∨ chQuadForBin j = 256 ∨ chQuadForBin j = 512 := by
      unfold chQuadForBin; split_ifs <;> simp
    have hsw : 0 < segWQuadForCh (chQuadForBin j) := by
      rcases hch with h | h | h | h <;> rw [h] <;> decide
    have hfuel : L1 ≤ L0 + ((L1 - L0) / segWQuadForCh (chQuadForBin j) + 2) * segWQuadForCh (chQuadForBin j) := by
      have h1 := Nat.div_add_mod (L1 - L0) (segWQuadForCh (chQuadForBin j))
      have h2 := Nat.mod_lt (L1 - L0) hsw
      rw [Nat.mul_comm] at h1; lia
    have hr := runQuadMassHi28_valid hch hsw ((L1 - L0) / segWQuadForCh (chQuadForBin j) + 2) L0 L1 0 hL0 hL0L1 hL1_hi hfuel
    simpa using hr

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
