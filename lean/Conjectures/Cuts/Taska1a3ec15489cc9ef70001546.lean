import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.MertensSmallRangeCert

namespace GBMacroQuotient

def rep (q : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2 ^ q * rep q k + 1

theorem rep_mul (q k : Nat) : rep q k * (2 ^ q - 1) + 1 = 2 ^ (q*k) := by
  have hB : 1 ≤ 2 ^ q := Nat.two_pow_pos q
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc,
      Nat.sub_add_cancel hB, ← Nat.mul_succ, Nat.succ_eq_add_one, ih, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

theorem rep_support {q : Nat} (hq : 2 ≤ q) (k j : Nat)
    (h : (rep q k).testBit j = true) : q ∣ j := by
  induction k generalizing j with
  | zero => simp [rep] at h
  | succ k ih =>
    have hone : 1 < 2 ^ q := Nat.one_lt_two_pow (by omega)
    rw [rep, Nat.testBit_two_pow_mul_add _ hone] at h
    split at h
    next =>
      have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
      simp [hz]
    next hle =>
      have hd := ih _ h
      have hz : q ∣ q + (j-q) := Nat.dvd_add (Nat.dvd_refl q) hd
      rwa [Nat.add_sub_of_le (by omega : q ≤ j)] at hz

theorem shared_div_eq (e q : Nat) (hq : 2 ≤ q) :
    (1 <<< e) / ((1 <<< q) - 1) = 2 ^ ((e % q)) * rep q (e / q) := by
  have hrem := Nat.mod_lt e (by omega : 0 < q)
  have hsmall : 2 ^ ((e % q)) < 2 ^ q - 1 := by
    have hq2 : 2 ≤ 2 ^ (q-1) := Nat.one_lt_two_pow (by omega)
    have hpow : 2^q = 2 ^ (q-1) * 2 := by
      have h : q = (q-1)+1 := by omega
      conv => lhs; rw [h, Nat.pow_succ]
    have hle : 2 ^ ((e % q)) ≤ 2 ^ (q-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpos : 0 < 2^q-1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hsmall
  have hexp : 2 ^ e = (2 ^ (e % q) * rep q (e / q)) * (2 ^ q - 1) + 2 ^ (e % q) := by
    calc
      2 ^ e = 2 ^ ((e % q) + q*(e/q)) := by rw [Nat.mod_add_div]
      _ = 2 ^ ((e % q)) * (rep q (e/q)*(2^q-1)+1) := by rw [Nat.pow_add, rep_mul]
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hexp, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hsmall, Nat.zero_add]

def markedQ (a w q : Nat) : Nat :=
  let e := w+20000
  ((1 <<< e) / ((1 <<< q)-1)) >>> ((e % q) + (a % q))

theorem markedQ_support (a w q i : Nat) (hq : 2 ≤ q)
    (h : (markedQ a w q).testBit i = true) : q ∣ a+i := by
  let e := w+20000
  change (((1 <<< e) / ((1 <<< q)-1)) >>> ((e % q) + (a % q))).testBit i = true at h
  rw [shared_div_eq e q hq, Nat.testBit_shiftRight, Nat.testBit_two_pow_mul] at h
  have hrep : (rep q (e/q)).testBit ((a % q) + i) = true := by
    simpa [Nat.add_assoc] using h
  have hd := rep_support hq _ _ hrep
  obtain ⟨c,hc⟩ := hd
  refine ⟨a/q+c, ?_⟩
  calc
    a+i = (a % q) + q*(a/q)+i := by rw [Nat.mod_add_div]
    _ = q*(a/q) + ((a % q) + i) := by omega
    _ = _ := by rw [hc, Nat.mul_add]

end GBMacroQuotient


namespace GoldbachMertensSieve
open Finset

def kill (a w : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => if q*q > a+w then 0 else if 2 ≤ q ∧ q < a then GBMacroQuotient.markedQ a w q ||| kill a w qs else kill a w qs

theorem kill_safe (a w i : ℕ) (qs : List ℕ) (hp : (a+i).Prime) :
    (kill a w qs).testBit i = false := by
  induction qs with
  | nil => simp [kill]
  | cons q qs ih =>
    simp only [kill]
    split
    next => simp
    next _ =>
      split
      next h =>
        rw [Nat.testBit_or, ih, Bool.or_false]
        apply Bool.eq_false_iff.mpr
        intro he
        have hd := GBMacroQuotient.markedQ_support _ _ _ _ h.1 he
        have hx := hp.eq_one_or_self_of_dvd q hd
        omega
      next => exact ih

def mask (a w : ℕ) (qs : List ℕ) : ℕ :=
  (2^w-1) ^^^ ((kill a w qs).mod (2^w))

theorem mask_safe (a w i : ℕ) (qs : List ℕ) (hi : i < w) (hp : (a+i).Prime) :
    (mask a w qs).testBit i = true := by
  have hmod : ((kill a w qs).mod (2^w)).testBit i = (decide (i < w) && (kill a w qs).testBit i) := Nat.testBit_mod_two_pow _ _ _
  simp [mask, Nat.testBit_xor, hmod, hi, kill_safe a w i qs hp]

def unitCharge (n : ℕ) : ℕ := 10^16 / n + 1

def treeCharge : ℕ → ℕ → ℕ → ℕ
  | 0, a, m => if m.testBit 0 then unitCharge a else 0
  | k+1, a, m =>
    if m = 0 then 0 else
      let w := 2^k
      treeCharge k a (m.mod (2^w)) + treeCharge k (a+w) (m >>> w)

theorem treeCharge_eq (k a m : ℕ) :
    treeCharge k a m = ∑ i ∈ range (2^k), if m.testBit i then unitCharge (a+i) else 0 := by
  induction k generalizing a m with
  | zero => simp [treeCharge]
  | succ k ih =>
    rw [treeCharge]
    split
    next h => simp [h]
    next =>
      dsimp only
      rw [pow_succ, Nat.mul_two, sum_range_add, ih, ih]
      congr 1
      · apply sum_congr rfl
        intro i hi
        have hmod : (m.mod (2^(2^k))).testBit i = (decide (i < 2^k) && m.testBit i) := Nat.testBit_mod_two_pow _ _ _
        simp [hmod, mem_range.mp hi]
      · apply sum_congr rfl
        intro i hi
        simp [Nat.testBit_shiftRight, Nat.add_assoc]

def primeTable : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973]
theorem unit_bound (p : ℕ) (hp : p.Prime) :
    (1:ℝ) / p ≤ (unitCharge p : ℝ) / 10^16 := by
  apply (div_le_div_iff₀ (by exact_mod_cast hp.pos) (by norm_num)).2
  rw [one_mul, mul_comm]
  unfold unitCharge
  exact_mod_cast (Nat.lt_mul_div_succ (10^16) hp.pos).le

def smallCharge (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => smallCharge a w + if (a+w).Prime then unitCharge (a+w) else 0

theorem smallCharge_eq (a w : ℕ) :
    smallCharge a w = ∑ i ∈ range w, if (a+i).Prime then unitCharge (a+i) else 0 := by
  induction w with
  | zero => simp [smallCharge]
  | succ w ih => simp [smallCharge, sum_range_succ, ih]

end GoldbachMertensSieve

namespace GoldbachMertensSieve

def macMask (start width : ℕ) : ℕ := mask start width primeTable

theorem mac_safe {start width i : ℕ} (hi : i < width) (hp : (start + i).Prime) :
    (macMask start width).testBit i = true :=
  mask_safe start width i primeTable hi hp

def slice (m start a b : ℕ) : ℕ := Nat.mod (m >>> (a - start)) (2 ^ (b - a))

theorem slice_lt (m start a b : ℕ) : slice m start a b < 2 ^ (b - a) :=
  Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

end GoldbachMertensSieve

namespace GoldbachMertensMoments
open Finset

def K : Nat := 4294967295

def laneMask (n : Nat) : Nat := (2^(32*n)-1) / K

theorem laneMask_succ (n : Nat) : laneMask (n+1) = laneMask n + 2^(32*n) := by
  unfold laneMask K
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  have hp : 0 < 2^(32*n) := Nat.two_pow_pos _
  have he : 2^(32*n) * 2^32 - 1 = (2^(32*n) - 1) + 2^(32*n)*4294967295 := by
    norm_num
    omega
  rw [he, Nat.add_mul_div_right _ _ (by decide)]

theorem laneMask_lt (n : Nat) : laneMask n < 2^(32*n) := by
  unfold laneMask
  have hu := Nat.div_le_self (2^(32*n)-1) K
  have hp := Nat.two_pow_pos (32*n)
  omega

def bit (m i : Nat) : Nat := if m.testBit i then 1 else 0

theorem and_single (m i : Nat) : m &&& 2^i = bit m i * 2^i := by
  unfold bit
  split
  next h =>
    rw [one_mul]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : i = j
    · simp [← hj, h, Nat.testBit_two_pow]
    · simp [Nat.testBit_two_pow, hj]
  next h =>
    rw [Nat.zero_mul]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : i = j
    · simp [← hj, h, Nat.testBit_two_pow]
    · simp [Nat.testBit_two_pow, hj]

theorem extract_succ (m n : Nat) :
    m &&& laneMask (n+1) = (m &&& laneMask n) + bit m (32*n)*2^(32*n) := by
  rw [laneMask_succ, ← Nat.or_two_pow_eq_add_of_lt (laneMask_lt n), Nat.and_or_distrib_left,
    and_single]
  have hh : m &&& laneMask n < 2^(32*n) := Nat.lt_of_le_of_lt Nat.and_le_right (laneMask_lt n)
  unfold bit
  split <;> simp [Nat.or_two_pow_eq_add_of_lt hh]

theorem pow_mod (n : Nat) : Nat.ModEq (K*K) (2^(32*n)) (1+n*K) := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    refine (ih.mul_right (2^32)).trans ?_
    have h : (1+n*K)*2^32 = (1+(n+1)*K) + n*(K*K) := by unfold K; ring
    rw [h]
    exact Nat.add_mul_mod_self_right _ _ _

def count (m n : Nat) := ∑ j ∈ range n, bit m (32*j)
def moment (m n : Nat) := ∑ j ∈ range n, j * bit m (32*j)

theorem extract_mod (m n : Nat) :
    Nat.ModEq (K*K) (m &&& laneMask n) (count m n + K*moment m n) := by
  induction n with
  | zero => simp [Nat.ModEq,count,moment,laneMask]
  | succ n ih =>
    rw [extract_succ]
    have hx := ih.add ((pow_mod n).mul_left (bit m (32*n)))
    convert hx using 1
    simp only [count,moment,sum_range_succ]
    ring

theorem bit_le (m i : Nat) : bit m i ≤ 1 := by unfold bit; split <;> decide

theorem count_le (m n : Nat) : count m n ≤ n := by
  unfold count
  calc
    _ ≤ (∑ _j ∈ range n, 1 : Nat) := sum_le_sum (fun j _ => bit_le m (32*j))
    _ = n := by simp

theorem moment_le (m n : Nat) : moment m n ≤ n*n := by
  unfold moment
  refine le_trans (sum_le_sum (g := fun _ => n) ?_) (by simp)
  intro j hj
  exact (Nat.mul_le_mul_left j (bit_le _ _)).trans (by simpa using (mem_range.mp hj).le)

def laneValue (m g : Nat) := Nat.mod (m &&& g) (K*K)

theorem lane_value_eq (m n : Nat) (hn : n ≤ 10000) :
    laneValue m (laneMask n) = count m n + K * moment m n := by
  have h := extract_mod m n
  have hc := count_le m n
  have hs := moment_le m n
  have hsq : n*n ≤ 10000*10000 := Nat.mul_le_mul hn hn
  have bound : count m n + K * moment m n < K*K := by unfold K; omega
  exact Eq.trans h (Nat.mod_eq_of_lt bound)

theorem lane_count (m n : Nat) (hn : n ≤ 10000) :
    Nat.mod (laneValue m (laneMask n)) K = count m n := by
  rw [lane_value_eq _ _ hn]
  refine Eq.trans (Nat.add_mul_mod_self_left (count m n) K (moment m n)) (Nat.mod_eq_of_lt ?_)
  have := count_le m n
  unfold K
  omega

theorem lane_moment (m n : Nat) (hn : n ≤ 10000) :
    laneValue m (laneMask n) / K = moment m n := by
  rw [lane_value_eq _ _ hn, Nat.add_mul_div_left _ _ (by decide : 0 < K)]
  rw [Nat.div_eq_of_lt]
  · simp
  · have := count_le m n
    unfold K
    omega

def accumulate (m g : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | r+1 =>
    let old := accumulate m g r
    let v := laneValue (m >>> r) g
    let c := Nat.mod v K
    (old.1 + c, old.2 + (r*c + 32*(v/K)))

def moments (m w : Nat) : Nat × Nat :=
  accumulate m (laneMask ((w+31)/32)) 32

theorem accu_count (m n r : Nat) (hn : n ≤ 10000) :
    (accumulate m (laneMask n) r).1 = ∑ i ∈ range r, count (m >>> i) n := by
  induction r with
  | zero => simp [accumulate]
  | succ r ih => simp only [accumulate, sum_range_succ, ih, lane_count _ _ hn]

theorem accu_moment (m n r : Nat) (hn : n ≤ 10000) :
    (accumulate m (laneMask n) r).2 =
    ∑ i ∈ range r, (i*count (m >>> i) n + 32*moment (m >>> i) n) := by
  induction r with
  | zero => simp [accumulate]
  | succ r ih => simp only [accumulate, sum_range_succ, ih, lane_count _ _ hn, lane_moment _ _ hn]

theorem regroup (f : Nat → Nat) (n : Nat) :
    (∑ r ∈ range 32, ∑ j ∈ range n, f (32*j+r)) = ∑ i ∈ range (32*n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh (r : Nat) : (∑ j ∈ range (n+1), f (32*j+r)) = (∑ j ∈ range n, f (32*j+r)) + f (32*n+r) := sum_range_succ _ _
    simp_rw [hh]
    rw [sum_add_distrib, ih, Nat.mul_succ, sum_range_add]

theorem trim_sum (f : Nat → Nat) (w W : Nat) (h : w ≤ W) (hz : ∀ i, w ≤ i → f i = 0) :
    ∑ i ∈ range W, f i = ∑ i ∈ range w, f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add]
  simp [hz]

theorem moments_eq (m w : Nat) (hw : w ≤ 100000) (hm : m < 2^w) :
    (moments m w).1 = (∑ i ∈ range w, if m.testBit i then 1 else 0) ∧
    (moments m w).2 = (∑ i ∈ range w, if m.testBit i then i else 0) := by
  let n := (w+31)/32
  have hn : n ≤ 10000 := by dsimp [n]; omega
  have hbig : w ≤ 32*n := by dsimp [n]; omega
  have hzero (i : Nat) (hi : w ≤ i) : m.testBit i = false :=
    Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) hi))
  constructor
  · change (accumulate m (laneMask n) 32).1 = _
    rw [accu_count _ _ _ hn]
    trans ∑ r ∈ range 32, ∑ j ∈ range n, bit m (32*j+r)
    · simp [count,bit, Nat.testBit_shiftRight, Nat.add_comm]
    rw [regroup,trim_sum _ _ _ hbig]
    · rfl
    · intro i hi
      simp [bit,hzero _ hi]
  · change (accumulate m (laneMask n) 32).2 = _
    rw [accu_moment _ _ _ hn]
    trans ∑ r ∈ range 32, ∑ j ∈ range n, (32*j+r) * bit m (32*j+r)
    · apply sum_congr rfl
      intro r hr
      simp only [count,moment,Finset.mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      simp only [bit, Nat.testBit_shiftRight, Nat.add_comm r (32*j)]
      split <;> simp [Nat.add_comm]
    rw [regroup (fun i => i * bit m i) n,trim_sum _ _ _ hbig]
    · apply sum_congr rfl
      intro i hi
      unfold bit
      split <;> simp
    · intro i hi
      simp [bit,hzero _ hi]

end GoldbachMertensMoments

namespace GBChord
open Finset

theorem chord_bound (a b m c s : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (safe : ∀ i, i < b-a → (a+i).Prime → m.testBit i = true)
    (hc : c = ∑ i ∈ range (b-a), if m.testBit i then 1 else 0)
    (hs : s = ∑ i ∈ range (b-a), if m.testBit i then i else 0) :
    (∑ p ∈ (Ico a b).filter Nat.Prime, (1:ℝ)/p) ≤
    ((((c*b-s)*10^16)/(a*b)+1 : ℕ):ℝ)/10^16 := by
  let t : ℕ := ∑ i ∈ range (b-a), if m.testBit i then b-i else 0
  have eq : t + s = c * b := by
    rw [hs,hc,sum_mul]
    dsimp only [t]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    cases h : m.testBit i <;> simp [h, Nat.sub_add_cancel (show i ≤ b by omega)]
  have et : t = c*b-s := by omega
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have bp : (0:ℝ) < b := by exact_mod_cast ha.trans_le hab
  have us : (∑ p ∈ (Ico a b).filter Nat.Prime, (1:ℝ)/p) ≤ (t:ℝ)/((a:ℝ)*b) := by
    rw [sum_filter, sum_Ico_eq_sum_range]
    dsimp only [t]
    rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
    apply sum_le_sum
    intro i hi
    have ih := mem_range.mp hi
    by_cases hp : (a+i).Prime
    · have hbit := safe i ih hp
      have hir : (i:ℝ) + a ≤ b := by exact_mod_cast (show i+a ≤ b by omega)
      simp only [Nat.add_comm i a, hp, if_true, hbit, Nat.cast_sub (show i ≤ b by omega), Nat.cast_add]
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by positivity) (mul_pos ap bp)).2
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ i) (sub_nonneg.mpr hir)]
    · simp only [Nat.add_comm i a, hp, if_false]
      positivity
  rw [et] at us
  apply us.trans
  have h := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (((c*b-s)*10^16)/(a*b))) (Nat.mul_pos ha (ha.trans_le hab))
  apply (div_le_div_iff₀ (mul_pos ap bp) (by norm_num)).2
  have hr : ((c*b-s:ℕ):ℝ)*10^16 ≤ ((((c*b-s)*10^16)/(a*b)+1:ℕ):ℝ)*((a:ℝ)*b) := by exact_mod_cast h.le
  exact hr

end GBChord

namespace GBMid
open Finset

-- Directed exponential bound adapted from Conjectures.Goldbach.MertensSmallRangeCert.
private abbrev D : ℕ := 10^32
private abbrev K : ℕ := 4398046511104
private def up (a b : ℕ) := a / b + 1

private theorem up_ge (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ (up a b : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a/b)) hb).le

private def sq : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => let b := sq k a; up (b*b) D
private def ex (a : ℕ) := sq 42 (up (D*D*K) (D*K-a))

private theorem sq_ge (k a : ℕ) (t : ℝ) (h : Real.exp t ≤ (a:ℝ)/D) :
    Real.exp ((2:ℝ)^k*t) ≤ (sq k a : ℝ)/D := by
  induction k with
  | zero => simpa [sq] using h
  | succ k ih =>
    rw [show (2:ℝ)^(k+1)*t=2^k*t+2^k*t by ring, Real.exp_add]
    apply (mul_self_le_mul_self (Real.exp_pos _).le ih).trans
    have hh := up_ge (sq k a * sq k a) D (by decide)
    push_cast at hh
    change _ ≤ (up (sq k a * sq k a) D : ℝ)/D
    norm_num [D] at hh ⊢
    linarith

private theorem ex_ge (a : ℕ) (ha : a < D*K) : Real.exp ((a:ℝ)/D) ≤ (ex a : ℝ)/D := by
  have hpos : 0 < D*K-a := by omega
  have hk : (a:ℝ) < (D:ℝ)*K := by exact_mod_cast ha
  have hh := up_ge (D*D*K) (D*K-a) hpos
  rw [Nat.cast_sub ha.le] at hh
  push_cast at hh
  have hfrac : (a:ℝ)/D/K < 1 := by
    apply (div_lt_iff₀ (by norm_num [K])).mpr
    apply (div_lt_iff₀ (by norm_num [D])).mpr
    simpa [mul_comm] using hk
  have ht := Real.exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ (a:ℝ)/D/K) hfrac
  have h1 : Real.exp ((a:ℝ)/D/K) ≤ (up (D*D*K) (D*K-a) : ℝ)/D := by
    refine ht.trans ?_
    calc 1/(1-(a:ℝ)/D/K) = (((D:ℝ)*D*K)/((D:ℝ)*K-a))/D := by
           field_simp
           <;> ring
         _ ≤ _ := div_le_div_of_nonneg_right (by norm_num [D,K] at hh ⊢; exact hh) (by norm_num [D])
  have h2 := sq_ge 42 _ _ h1
  convert h2 using 2 <;> norm_num [K,ex] <;> ring

abbrev Q : ℕ := 10^16

private def offset (v z l : ℕ) := v * Q - (261497 * 10^26 + (2 * D) / (z*l))

private def valid (a b v z l : ℕ) : Prop :=
  1 < a ∧ 0 < z ∧ 0 < l ∧ b ≤ z*z ∧
  b * 10^(10*l) ≤ 27182818283^l ∧
  offset v z l < D*K ∧ ex (offset v z l) < D*K ∧ ex (ex (offset v z l)) ≤ a*D

private instance (a b v z l : ℕ) : Decidable (valid a b v z l) := by
  unfold valid
  infer_instance

private theorem point_bound (a b v z l : ℕ) (hv : valid a b v z l)
    (x : ℝ) (hx : (a:ℝ) ≤ x) (hxb : x ≤ (b:ℝ)) :
    (v:ℝ)/Q ≤ Real.log (Real.log x) + 0.261497 + 2/(Real.sqrt x*Real.log x) := by
  obtain ⟨ha,hz,hl,hz2,hlb,h1,h2,h3⟩ := hv
  have za : (0:ℝ) < z := by exact_mod_cast hz
  have la : (0:ℝ) < l := by exact_mod_cast hl
  have xa : (1:ℝ) < x := lt_of_lt_of_le (by exact_mod_cast ha) hx
  have xp : 0 < x := lt_trans zero_lt_one xa
  have lp := Real.log_pos xa
  have zl : 0 < z*l := Nat.mul_pos hz hl
  have flo : (((2*D)/(z*l):ℕ):ℝ) * ((z:ℝ)*l) ≤ 2*(D:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2*D) (z*l)
  have fs : (((2*D)/(z*l):ℕ):ℝ) / D ≤ 2/((z:ℝ)*l) := by
    apply (div_le_div_iff₀ (by norm_num [D]) (mul_pos za la)).2
    linarith [flo]
  have sub : (v:ℝ)/Q - (0.261497 + 2/((z:ℝ)*l)) ≤ (offset v z l : ℝ)/D := by
    have eqn := Nat.le_add_of_sub_le (show v*Q-(261497*10^26+(2*D)/(z*l)) ≤ offset v z l from le_rfl)
    have h : (v:ℝ)*Q ≤ (offset v z l : ℝ) + (261497*10^26 + (((2*D)/(z*l):ℕ):ℝ)) := by
      exact_mod_cast eqn
    norm_num [D,Q] at fs h ⊢
    linarith
  have le1 := (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr sub)).trans
    ((Real.exp_le_exp.mpr (ex_ge _ h1)).trans (ex_ge _ h2))
  have hh : (ex (ex (offset v z l)) : ℝ) ≤ (a:ℝ)*D := by exact_mod_cast h3
  have le2 := le1.trans (((div_le_iff₀ (by norm_num [D] : (0:ℝ)<D)).mpr hh).trans hx)
  have le3 := (Real.le_log_iff_exp_le lp).mpr ((Real.le_log_iff_exp_le xp).mpr le2)
  have sqrt_le : Real.sqrt x ≤ (z:ℝ) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨za.le,hxb.trans ?_⟩
    simpa only [pow_two] using (show (b:ℝ) ≤ (z:ℝ)*z by exact_mod_cast hz2)
  have log_le : Real.log x ≤ (l:ℝ) := by
    apply (Real.log_le_iff_le_exp xp).2
    have hh : (b:ℝ) * (10^10)^l ≤ (27182818283:ℝ)^l := by
      rw [← pow_mul]
      exact_mod_cast hlb
    have bound : (b:ℝ) ≤ (27182818283/(10^10):ℝ)^l := by
      rw [div_pow]
      exact (le_div_iff₀ (by positivity)).2 hh
    apply hxb.trans (bound.trans ?_)
    have e : (27182818283 / 10^10 : ℝ) ≤ Real.exp 1 := by
      convert Real.exp_one_gt_d9.le using 1 <;> norm_num
    simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27182818283/10^10) e l
  have den := mul_le_mul sqrt_le log_le lp.le za.le
  have frac := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (mul_pos (Real.sqrt_pos.2 xp) lp) den
  linarith only [le3, frac]

end GBMid

open scoped BigOperators

namespace GBMid

noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / p



def Cover (a b u v : ℕ) : Prop :=
  S a ≤ (u : ℝ) / Q → S b ≤ (v : ℝ) / Q ∧
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) →
      S ⌈x⌉₊ ≤ Real.log (Real.log x) + 0.261497 + 2 / (Real.sqrt x * Real.log x)

theorem Cover.join {a b c u v w : ℕ} (hab : Cover a b u v) (hbc : Cover b c v w) :
    Cover a c u w := by
  intro hu
  obtain ⟨hv, habx⟩ := hab hu
  obtain ⟨hw, hbcx⟩ := hbc hv
  refine ⟨hw, ?_⟩
  intro x hax hxc
  rcases le_total x (b : ℝ) with hxb | hbx
  · exact habx x hax hxb
  · exact hbcx x hbx hxc

theorem lowerEndpoint : (22026 : ℝ) ≤ Real.exp 10 := by
  have hexp : Real.exp (10 : ℝ) = (Real.exp 1)^10 := by
    simpa using Real.exp_nat_mul 1 10
  rw [hexp]
  exact (show (22026 : ℝ) ≤ (2.7182818283 : ℝ)^10 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 10)

theorem finish {u v : ℕ} (cover : Cover 22026 100000000 u v)
    (start : S 22026 ≤ (u : ℝ) / Q) {M0 : ℝ} (hM0 : (0.261497 : ℝ) ≤ M0)
    (x : ℝ) (hx : Real.exp 10 < x) (hxmax : x ≤ (10 : ℝ)^8) :
    S ⌈x⌉₊ ≤ Real.log (Real.log x) + M0 + 2 / (Real.sqrt x * Real.log x) := by
  have hxlo : ((22026 : ℕ) : ℝ) ≤ x := by simpa using lowerEndpoint.trans hx.le
  have hxhi : x ≤ ((100000000 : ℕ) : ℝ) := by
    norm_num at hxmax ⊢
    exact hxmax
  exact ((cover start).2 x hxlo hxhi).trans (add_le_add (add_le_add le_rfl hM0) le_rfl)

end GBMid

namespace GBMid

open Finset GoldbachMertensSieve

private def startUnits (n : ℕ) : ℕ :=
  ∑ p ∈ range n, if p.Prime then unitCharge p else 0

private def startCharge (a w : ℕ) : ℕ :=
  if a < 150 then smallCharge a w
  else treeCharge (w.log2+1) a (mask a w primeTable)

private theorem startCharge_bound (a w : ℕ) :
    (∑ i ∈ range w, if (a+i).Prime then unitCharge (a+i) else 0) ≤ startCharge a w := by
  unfold startCharge
  split
  next => rw [smallCharge_eq]
  next =>
    rw [treeCharge_eq]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (f := fun i => if (mask a w primeTable).testBit i then unitCharge (a+i) else 0)
      (s := range w) (t := range (2^(w.log2+1)))
      (range_mono (Nat.lt_log2_self (n := w)).le) (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro i hi
    by_cases hp : (a+i).Prime
    · simp [hp, mask_safe a w i primeTable (mem_range.mp hi) hp]
    · simp [hp]

private theorem startStep {a b u v : ℕ} (hab : a ≤ b)
    (ha : startUnits a ≤ u) (habudget : u + startCharge a (b-a) ≤ v) :
    startUnits b ≤ v := by
  have hs : startUnits b = startUnits a +
      ∑ i ∈ range (b-a), if (a+i).Prime then unitCharge (a+i) else 0 := by
    unfold startUnits
    simpa only [Nat.add_sub_of_le hab, Nat.add_comm] using
      (sum_range_add (fun p : ℕ => if p.Prime then unitCharge p else 0) a (b-a))
  rw [hs]
  exact (Nat.add_le_add ha (startCharge_bound a (b-a))).trans habudget

private theorem startZero : startUnits 0 ≤ 0 := by simp [startUnits]

private theorem start150 : startUnits 150 ≤ 18865091204607868 :=
  startStep (a := 0) (by decide) startZero (by decide +kernel)

private theorem start1174 : startUnits 1174 ≤ 22212358393427544 :=
  startStep (a := 150) (by decide) start150 (by decide +kernel)

private theorem start2198 : startUnits 2198 ≤ 23039411922867350 :=
  startStep (a := 1174) (by decide) start1174 (by decide +kernel)

private theorem start3222 : startUnits 3222 ≤ 23524040236521245 :=
  startStep (a := 2198) (by decide) start2198 (by decide +kernel)

private theorem start4246 : startUnits 4246 ≤ 23863575333964188 :=
  startStep (a := 3222) (by decide) start3222 (by decide +kernel)

private theorem start5270 : startUnits 5270 ≤ 24108494152626914 :=
  startStep (a := 4246) (by decide) start4246 (by decide +kernel)

private theorem start6294 : startUnits 6294 ≤ 24316774702046163 :=
  startStep (a := 5270) (by decide) start5270 (by decide +kernel)

private theorem start7318 : startUnits 7318 ≤ 24484869977967399 :=
  startStep (a := 6294) (by decide) start6294 (by decide +kernel)

private theorem start8342 : startUnits 8342 ≤ 24629414739454906 :=
  startStep (a := 7318) (by decide) start7318 (by decide +kernel)

private theorem start9366 : startUnits 9366 ≤ 24757124444793884 :=
  startStep (a := 8342) (by decide) start8342 (by decide +kernel)

private theorem start10390 : startUnits 10390 ≤ 24872788208445317 :=
  startStep (a := 9366) (by decide) start9366 (by decide +kernel)

private theorem start11414 : startUnits 11414 ≤ 24969174395890539 :=
  startStep (a := 10390) (by decide) start10390 (by decide +kernel)

private theorem start12438 : startUnits 12438 ≤ 25059670691337873 :=
  startStep (a := 11414) (by decide) start11414 (by decide +kernel)

private theorem start13462 : startUnits 13462 ≤ 25144762698122646 :=
  startStep (a := 12438) (by decide) start12438 (by decide +kernel)

private theorem start14486 : startUnits 14486 ≤ 25217848138718066 :=
  startStep (a := 13462) (by decide) start13462 (by decide +kernel)

private theorem start15510 : startUnits 15510 ≤ 25293229774837921 :=
  startStep (a := 14486) (by decide) start14486 (by decide +kernel)

private theorem start16534 : startUnits 16534 ≤ 25358230993121714 :=
  startStep (a := 15510) (by decide) start15510 (by decide +kernel)

private theorem start17558 : startUnits 17558 ≤ 25419219427951708 :=
  startStep (a := 16534) (by decide) start16534 (by decide +kernel)

private theorem start18582 : startUnits 18582 ≤ 25478445526444606 :=
  startStep (a := 17558) (by decide) start17558 (by decide +kernel)

private theorem start19606 : startUnits 19606 ≤ 25530177888107907 :=
  startStep (a := 18582) (by decide) start18582 (by decide +kernel)

private theorem start20630 : startUnits 20630 ≤ 25580375724285381 :=
  startStep (a := 19606) (by decide) start19606 (by decide +kernel)

private theorem start21654 : startUnits 21654 ≤ 25630477534513715 :=
  startStep (a := 20630) (by decide) start20630 (by decide +kernel)

private theorem start22026 : startUnits 22026 ≤ 25646506269274116 :=
  startStep (a := 21654) (by decide) start21654 (by decide +kernel)


theorem startingBound : S 22026 ≤ (25646506269274116 : ℝ) / Q := by
  unfold S
  rw [sum_filter]
  trans (startUnits 22026 : ℝ) / Q
  · unfold startUnits
    rw [Nat.cast_sum, sum_div]
    apply sum_le_sum
    intro p hp
    by_cases hp' : p.Prime
    · simpa only [if_pos hp', Q, Nat.cast_pow, Nat.cast_ofNat] using unit_bound p hp'
    · simp [hp']
  · exact div_le_div_of_nonneg_right (by exact_mod_cast start22026) (by norm_num)

end GBMid

namespace GBMid

open Finset GoldbachMertensSieve

private theorem chunkAdvance {a b u v c : ℕ} (hab : a ≤ b)
    (start : S a ≤ (u : ℝ) / Q)
    (inc : (∑ p ∈ (Ico a b).filter Nat.Prime, (1 : ℝ) / p) ≤ (c : ℝ) / Q)
    (combined : u + c ≤ v) : S b ≤ (v : ℝ) / Q := by
  have iden : S a + (∑ p ∈ (Ico a b).filter Nat.Prime, (1 : ℝ) / p) = S b := by
    simpa only [S, sum_filter] using
      (sum_range_add_sum_Ico (fun p : ℕ => if p.Prime then (1 : ℝ) / p else 0) hab)
  have cap : (u : ℝ) + (c : ℝ) ≤ (v : ℝ) := by exact_mod_cast combined
  norm_num [Q] at start inc iden ⊢
  linarith only [iden, start, inc, cap]

private theorem chunkMonoS : Monotone S := by
  intro i j h
  unfold S
  apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_mono h))
  intro p _ _
  positivity

private theorem chunkStep {a b u v c z l : ℕ} (hab : a ≤ b)
    (inc : (∑ p ∈ (Ico a b).filter Nat.Prime, (1 : ℝ) / p) ≤ (c : ℝ) / Q)
    (combined : u + c ≤ v) (check : valid a b v z l) : Cover a b u v := by
  intro hs
  have endp := chunkAdvance hab hs inc combined
  refine ⟨endp, ?_⟩
  intro x hax hxb
  exact ((chunkMonoS (Nat.ceil_le.mpr hxb)).trans endp).trans
    (point_bound a b v z l check x hax hxb)

private def chunkLogCap (b : ℕ) :=
  if b ≤ 59874 then 11 else if b ≤ 162754 then 12 else if b ≤ 442413 then 13 else
  if b ≤ 1202604 then 14 else if b ≤ 3269017 then 15 else if b ≤ 8886110 then 16 else
  if b ≤ 24154952 then 17 else if b ≤ 65659969 then 18 else 19

def chunkWalk (ccharge : ℕ → ℕ → ℕ → ℕ) (base width bits : ℕ)
    (fuel code a u last cap : ℕ) : Bool :=
  let b := a + code.mod 65536
  let v := u + ccharge a b (slice bits base a b)
  let z := (b - 1).sqrt + 1
  let l := chunkLogCap b
  decide (b ≤ base + width) && (decide (valid a b v z l) &&
    match fuel with
    | 0 => decide (b = last ∧ v ≤ cap)
    | n + 1 => chunkWalk ccharge base width bits n (code / 65536) b v last cap)

private theorem chunkSliceSafe {base width bits a b i : ℕ}
    (safe : ∀ j, j < width → (base + j).Prime → bits.testBit j = true)
    (hbase : base ≤ a) (hend : b ≤ base + width) (hi : i < b-a) (hp : (a+i).Prime) :
    (slice bits base a b).testBit i = true := by
  have hbits : (slice bits base a b).testBit i =
      (decide (i < b-a) && (bits >>> (a-base)).testBit i) :=
    Nat.testBit_mod_two_pow (bits >>> (a-base)) (b-a) i
  rw [hbits, Nat.testBit_shiftRight]
  have hidx : a-base+i < width := by omega
  have heq : base+(a-base+i) = a+i := by omega
  simp [hi, safe _ hidx (heq.symm ▸ hp)]

theorem chunkWalk_sound (ccharge : ℕ → ℕ → ℕ → ℕ)
    (chargeSound : ∀ a b m : ℕ, 0 < a → a ≤ b → b-a < 65536 → m < 2^(b-a) →
      (∀ i, i < b-a → (a+i).Prime → m.testBit i = true) →
        (∑ p ∈ (Ico a b).filter Nat.Prime, (1 : ℝ) / p) ≤ (ccharge a b m : ℝ) / Q)
    (base width bits : ℕ)
    (safe : ∀ i, i < width → (base+i).Prime → bits.testBit i = true)
    (fuel code a u last cap : ℕ) (hbase : base ≤ a)
    (ok : chunkWalk ccharge base width bits fuel code a u last cap = true) :
    Cover a last u cap := by
  induction fuel generalizing code a u with
  | zero =>
    simp only [chunkWalk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hend, validity, ending, budget⟩ := ok
    subst last
    have hab := Nat.le_add_right a (code.mod 65536)
    have hpos : 0 < a := Nat.zero_lt_one.trans validity.1
    have hwidth : a + code.mod 65536 - a < 65536 := by
      rw [Nat.add_sub_cancel_left]
      exact Nat.mod_lt _ (by decide)
    have charge := chargeSound a _ _ hpos hab hwidth (slice_lt bits base a _)
      (fun _ hi hp => chunkSliceSafe safe hbase hend hi hp)
    have seg := chunkStep hab charge (le_refl _) validity
    intro hu
    obtain ⟨hv, hx⟩ := seg hu
    refine ⟨hv.trans ?_, hx⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast budget) (by positivity)
  | succ n ih =>
    simp only [chunkWalk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hend, validity, rest⟩ := ok
    have hab := Nat.le_add_right a (code.mod 65536)
    have hpos : 0 < a := Nat.zero_lt_one.trans validity.1
    have hwidth : a + code.mod 65536 - a < 65536 := by
      rw [Nat.add_sub_cancel_left]
      exact Nat.mod_lt _ (by decide)
    have charge := chargeSound a _ _ hpos hab hwidth (slice_lt bits base a _)
      (fun _ hi hp => chunkSliceSafe safe hbase hend hi hp)
    exact (chunkStep hab charge (le_refl _) validity).join
      (ih _ _ _ (hbase.trans hab) rest)

end GBMid

namespace GBMid
open Finset GoldbachMertensSieve GoldbachMertensMoments

private def windowCharge (a b m : ℕ) :=
  let cs := moments m (b-a)
  (cs.1*b-cs.2) * 10^16 / (a*b) + 1

private theorem windowSound (a b m : ℕ) (ha : 0<a) (hab : a≤b) (hw : b-a<65536)
    (hm : m < 2^(b-a)) (safe : ∀ i, i < b-a → (a+i).Prime → m.testBit i = true) :
    (∑ p ∈ (Ico a b).filter Nat.Prime, (1:ℝ)/p) ≤ (windowCharge a b m:ℝ)/Q := by
  have e := moments_eq m (b-a) (by omega) hm
  have h := GBChord.chord_bound a b m (moments m (b-a)).1 (moments m (b-a)).2 ha hab safe e.1 e.2
  simpa only [windowCharge,Q,Nat.cast_pow,Nat.cast_ofNat] using h

private theorem chunkCertificate (fuel code a b u v : ℕ)
    (ok : chunkWalk windowCharge a (b-a) (macMask a (b-a)) fuel code a u b v = true) :
    Cover a b u v :=
  chunkWalk_sound windowCharge windowSound a (b-a) _ (fun _ hi hp => mac_safe hi hp)
    fuel code a u b v le_rfl ok

end GBMid

namespace GBMid

-- Check the finite sieve certificates sequentially to bound peak memory.

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk0 : Cover 22026 35311 25646506269274116 26107138889742190 :=
  chunkCertificate 95 0x9e007e009c007c007400840094008c00b4008e007a0082007400ae00ba00ae00ba00be00a800ba00f8010c00c800d600ae00d400d600d200d200c200c000b400a0008a006e0084008a008200740072007c00a800c000a2009c009e00ca00ae009c008a0072006e007e007e00940084008c009c0084009c009a00a80096008600940084008a0074005e00560054004e001c002c002a001e002e00440052004e005a00780072008c0064006e006400560078007e006c00880074007800760067 22026 35311 25646506269274116 26107138889742190 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk1 : Cover 35311 54941 26107138889742190 26518534641131712 :=
  chunkCertificate 95 0x10c00ec0112010800f200ee00f600ec010e011400e400ea00d800e200f6011c011200f200d200d000ec00fa00f00104010e01260136011a01020110012c012600ea00fa00fc00fe00d600d400b400be009800a200a000cc008600a800be009600a400a60084007a004e005a0066005e0072007a006c00a200ae00ae00e400d200e400f400f6010e010400c000ca00ce00c000b400c600ca00c600f200ae00d600b400960074009c00a200a0008a009800b200bc00c400c200c000d2008e008a 35311 54941 26107138889742190 26518534641131712 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk2 : Cover 54941 75503 26518534641131712 26805144103486667 :=
  chunkCertificate 95 0x11e011400e001140112011c01140118012200dc010200fc00da00f0011800f0013e01260144014601730167013401180102010800cc00c200c600ca00f801060122010e012000dc00cc00f0011601020126011400d200b2008c009c00c400e0010200d800d800c400b600b400c6009400ba00c200b40082008c0072008a008a00700066004e006e006b00670064005a0072006e0096009000a600da00a8008e009e008a009c00a600b400bc00a200ae00be00e400fc0122010e012001380114 54941 75503 26518534641131712 26805144103486667 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk3 : Cover 75503 100981 26805144103486667 27060488958786661 :=
  chunkCertificate 95 0x14c012001300108010a011e00f801060120012c011a00fc00d400e400d800d600de00b400aa00c400a800aa00a600c200ca010400fa00e6010c00fe011800d200d800f200ee014601620168012c013801440120012c012401620174018601ac01500108012c013601400126010001440128011801080116010200fc0118010200d800d200f600da00c000b200ba00cc00e600de00fc00e400de00fa01500114012001140122015a012c012800f000f000f0013e01420126011c0108010200e4 75503 100981 26805144103486667 27060488958786661 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk4 : Cover 100981 134873 27060488958786661 27307977323164139 :=
  chunkCertificate 95 0x1b4016801940172015e016c01a0018a016e01920168012001680168011a01520154015801a2017401be01a40174015c015a018e016e0144015a016a014a017a01720162016401740148018c018e01ea01a601f0019e01a40182017401ae01ac01b60180018601c001a401b80190018601400184016e0144016a017e015e01840198012601520136013a01720170017201740122010e0100013a015a0152011a014e0116014a013801480138013400fc00d200b200c000c200e201040100012c 100981 134873 27060488958786661 27307977323164139 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk5 : Cover 134873 167017 27307977323164139 27487006714400976 :=
  chunkCertificate 95 0x1c8020601aa0180019c0158011e014c015601500142013201bc0170017a016e016601820156015601860198016001560134013801180162014a0150010800ba00fe011a01200108011e010a013000f200f0011800d20110010e00f6010e00fa01460168016601340154015e016201a201ce01ac017e0198019801980192019a01da01aa0190018001580160010e0116010800e80102010a011a013001260146015a015e0138016601260132013a014e0122013801180126015e018c016001be 134873 167017 27307977323164139 27487006714400976 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk6 : Cover 167017 208367 27487006714400976 27669494899528570 :=
  chunkCertificate 95 0x1aa01cc01e801f801b601f601e6022a01f601dc01da01a401c2018c01c601dc01e0017a017e019a0172015e016001740182017401aa01960170017e01640184019e013801260150016e0158015a0170018a019a0186018c018001500162019c019a0184014a0138013e018e01740138016e01b0019c01c801bc01e001bc01b201d801fe021601d601600170019201cc01d0022e022601ec01c801ec025e023c01e001da01f201b601ae01b801fe020801ce01e8021a0246022401e001c20196 167017 208367 27487006714400976 27669494899528570 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk7 : Cover 208367 248167 27669494899528570 27811212651217836 :=
  chunkCertificate 95 0x1ac01e001ea01f201e801ce01e401e002240222020401e601ea021e0256024e024402420220022e026a020a022a01e601a8017a01a0019e01cc01880178014c01480102011400fe012400e400ea00e600f6011a0106016e0192019e01d401a001ce01ba01a001800192019001a4019e01b00186017a01c40192019601bc01a401b601b801a401f801fc021e01f201c001f201fe01a4019201920168018801800178017a019201460112010e01160102012c01260102011a0168017a01c20174 208367 248167 27669494899528570 27811212651217836 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk8 : Cover 248167 294341 27811212651217836 27947002870077534 :=
  chunkCertificate 95 0x29802ba0256025a023a021a02120234024c02b802aa0234023001f801a801a40186018801f201ea01e001ac0192018c01c801f00200023201fe01dc01cc01e801ba019e018e019c01b601b801f2022e01f601da016e017c0160019a0192018c017201a401c4017a01a401f2018c016c01e602240238024c0252029c0246027c0268025e023a0206022601ee01fc01b801e4021001d601fc01ac0172019201a401ee01c601a401ec01b801a2018601a001b601ea01ce01700174017a014201a4 248167 294341 27811212651217836 27947002870077534 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk9 : Cover 294341 347057 27947002870077534 28077525692671867 :=
  chunkCertificate 95 0x1c2019001e001f401de01ec01ac01b601ce01cc01a401ec01da01c2020401e001e60186014a012601be017a0192017e01d601d401a2017c018601bc01a4017a01b001a40160017a016e01a40180018601a601c601c801a001a2018001ca01c201f201b001d401da0210023401fe01e001d401cc01ec021c01f201d60222023e027c028e02be02fc02f402ec02ae030603300376030c030c02a602fa02ca025a02aa02b2029402d002fa03500372034203480376035a0314031602e8032402b4 294341 347057 27947002870077534 28077525692671867 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk10 : Cover 347057 396733 28077525692671867 28181658408912065 :=
  chunkCertificate 95 0x216024201f601f4022201e60202025e026c02da02c602e803240352032c02b8028202b002b402be02f2030e02f802ac02d6028e02a602ba029e025a0282025c026602dc02ce02b202dc02e202b80270027201e001ae019e01a0019c019a01ce01aa01e001e001ec01ec01de0212023e01da022a0244024001aa01220136013401740180019e017201aa01aa014a011c00f400f8011200da011a011e015201600198015001580142018e0186016e01a201d6019601c201d601aa01b601c801c8 347057 396733 28077525692671867 28181658408912065 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk11 : Cover 396733 461639 28181658408912065 28297812772061199 :=
  chunkCertificate 95 0x34e0370032002c202d8027602a002ce028802c402a002be025801d601d801d601ae020c0282027002ac023a0228021001aa018c017401320144014a01500196019401ec023402bc0272028202aa02de0298025402280214020401e602300276029a027002a402f00316038003520374038e036e033c02dc02f2031a0366034c0332030002fe030c0338037203100324033e03ba034802d6035e033603680366038803c60362037802d6031002d602e202a80264022c021e0244022e028e0270 396733 461639 28181658408912065 28297812772061199 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk12 : Cover 461639 524599 28297812772061199 28395849570364779 :=
  chunkCertificate 95 0x21e0234022201ae01e001f8020c024002020230022e02320206021a029a02ca02fa02a8027a02b802ba02e6025a02ce026a02b8029402900282024602800222026402a802b202bc026a022401cc01fa0202021e02520270024a0252027002280222028e02c602bc02ca02dc0288029602b002d202b202d003340314036602c2022a020e024202100264026a026a025e0280026602820294026a02320212029802c002be030402e202b202e4030a03600320037803e80368030a03ae03de03b6 461639 524599 28297812772061199 28395849570364779 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk13 : Cover 524599 587579 28395849570364779 28481578845715367 :=
  chunkCertificate 95 0x20e025202a802c402ac02fe02a002d802a002c802f402d802fe02e2030002e40300034802f402d402fa0318035a031e03720398035a03ac034802dc0374036602ce036602d6028e02f00342030602ec029c033002e002b402aa02e202d8029e02a802d002b202be030402e4030002b002b2029602080246028a0276027002a4026c023e01fa0204022e023201b6021c0266026a021401e0022201b001ec01f4021401e801b401be01d401ea01c201e801b601960186017601bc01d40202022e 524599 587579 28395849570364779 28481578845715367 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk14 : Cover 587579 645941 28481578845715367 28552111095577832 :=
  chunkCertificate 95 0x3ae03ca046a042a03ce03b403ac039802c802ae02ac02aa02ea02e202fe02e202e40336031e02e0030802a6029202660286022801e201c201d2021c023001e001e001de01da01b001c201dc01ec01aa016e01980136015c017a01ce01ec02040254021c01fe01de022802360202022201fe025201f801f40220026a024c022202660246023e0230026202840222024c0288026a028002960298028a023e02400242021a022e021e026a029e027202a602ec02940266023e020001de01bc01b8 587579 645941 28481578845715367 28552111095577832 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk15 : Cover 645941 731909 28552111095577832 28645251673399946 :=
  chunkCertificate 95 0x31803480334033203700308032e030202f402da03120366037e033003de04140398032a030c02bc031a034e02aa02a602d602e4031202e8033c02f4036c0328036c0326039403cc03d403fa03d203a8033c0318035c0366037e03ba03c0038e03fe037603740364034403c403a2038c03ac03fe03780378034e03e40438040e03ba03dc03ea038a03e403f003d4043604080390039c0360035403b003b203c8035a03b403f403f003d403b2035a03a803ea03ce040c03aa0370039e038e03da 645941 731909 28552111095577832 28645251673399946 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk16 : Cover 731909 819443 28645251673399946 28728405013314034 :=
  chunkCertificate 95 0x3ca0366039203c00358036603900366034a03480318038e03800366035a02c202c003600372033a02e802c0028c031e034e02ca02cc029e031e034e02fa034a0358036803780390039c036603a003c6036603b003c003be034803d4040603d203de03f803e403a6037e03ae037e0338037603b4038a03cc038403a403b403f4046a0426046e049804b604cc045c040a041e0462045204d8049404cc04b80480041e038403560352031a02ee02b80316032c032a032802e80318033c03140336 731909 819443 28645251673399946 28728405013314034 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk17 : Cover 819443 893261 28728405013314034 28791812539986266 :=
  chunkCertificate 95 0x29202b8029c031e02f202b2027e02be02b002d202b602d602e402b802b002ae02b2025c028e02a602dc0314032e02ea02aa030e0346036c02fc02da03000282028a029e02c6030003180364030e035a0370034a033403c603b003ca03cc038a03b003ee040e03ba035a03680390033c03480394034803ae035c03060324033002e2038203540344034c033c030202be02c402da029602560242022c02a802c402be030c02f202b8026a027602360268027202ce02ae02fe0300036203300378 819443 893261 28728405013314034 28791812539986266 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk18 : Cover 893261 969869 28791812539986266 28851374520742641 :=
  chunkCertificate 95 0x4240422046e03d203ae03de040603f8044404a8045c04920450039e03be03cc03560378035a037803d8039403740346031402fe02d602e202de02b802e8033a0338031202bc030602d202f202a802c202d802d002b002f602d60294027c029e029c028e024c023e024c024e029e02b2032602e603360330034e02fc0310030c038403440340037202d802700244025e028a024c0216024402b802f00324037003aa03d203a203540348033a033802f8028a02ce02d80286026002a4028402e2 893261 969869 28791812539986266 28851374520742641 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk19 : Cover 969869 1086073 28851374520742641 28932826684127017 :=
  chunkCertificate 95 0x5fa0596057005700582065405d405640644066a05d605d8064e061605d8064c05a2053a056e05900550053c051004e404ca0462048a047a0470041a047204b0047604f60474040a041e04220414043c0428045603c003c003d603f003ae03b00408040003d803c003bc03f00454042604100408041e042803b8044a047a03ea044004c004e0052e04ca050e0554056e054605b2058a05be05640570057a054c04b0050604ec04ce049004ce0470041e042c0390038403c203dc038403cc0422 969869 1086073 28851374520742641 28932826684127017 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk20 : Cover 1086073 1191719 28932826684127017 28999982814993697 :=
  chunkCertificate 95 0x2620254028202580262024e025002b202d2025c02c0029a02ac02dc031e030c02c40334036603c003ec041a043c0426043803f203de03d803ac03c603fe03c603ba03a203a00458049c04e004aa04f4051c0594057c0592054005c0058c055e0524054404ee049604c804bc0470042c046e043e047a04d204ce04bc04aa04ec055a051004f804a4041404d403fc0414045c03c0040e041a03e80420049a048004e604ba04fa056a0520058a054005d00540053a04f6059605dc06ba05b005ee 1086073 1191719 28932826684127017 28999982814993697 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk21 : Cover 1191719 1273637 28999982814993697 29047237343579922 :=
  chunkCertificate 95 0x2b802ce02be02ba03160362033a03380348032e03ba03e003d203c603d803a203b8036203f40438044c047204e20468043803cc03dc040a045404be046e04b004e40468044c04a2049a04e00454045603c2034c033203a20364036e036a0332032a034203a8035e0320031602e402fe0228030c02c00292028a030402ca02d6030c0330036e034e039603c003de0378030a030c02ea02e2026e0288024e02d002b202c202d602ac02900276025c0290027c02520216023e0218025c02640224 1191719 1273637 28999982814993697 29047237343579922 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk22 : Cover 1273637 1374551 29047237343579922 29100968670115594 :=
  chunkCertificate 95 0x568051804fc04e004c4052e050a04b404c2050a050004f004fe052a047404fc04fa050a04f005240490048e044e0422040203e803f604280438046c04e2046804f2042a047a048804b0043803f0043c038003f603a003900372041404e204500454043a047e04860428042c03d203be03ea042e044a03ae040803f4038003cc03b203d803e604000398036a03d403cc03be0374034e0384032a02ca02b20304030c034e038603b203d80386036003d803d0039203ae03b20372035c039402cc 1273637 1374551 29047237343579922 29100968670115594 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk23 : Cover 1374551 1481743 29100968670115594 29154123565174546 :=
  chunkCertificate 95 0x41c03c404040444047204e2049e042a0426042c0482040c0410032e0348037403ca03d403b803c0044c043c042e040e03de038203cc044a046804520438045a045203e8043e048804a804520406043803f20450042a0420043e04b004c404e0059a0598050a053005a605ce05f605ca05c4055c052804d003de03be044c045a04460450042a049403e20414041003900372030c02dc03a603fe044a04bc04e405240504049e04ba0482046c046a04e404e0040a03c604500468047e050c052e 1374551 1481743 29100968670115594 29154123565174546 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk24 : Cover 1481743 1561499 29154123565174546 29190985136893217 :=
  chunkCertificate 95 0x3dc03aa039a040403ba03f00444047a0414047e03fe0436042004440492047c0496045203ee03ce03f6040c03d4040603fc046e0402043a03de035e030c032603240330034002ac0290027402d0032c030a02b802a6027e02620258025a02380264023602520276020e01ee01ea01e8022802100202023401ee021c0294025602a602be025a02560284026802f60348038e035403ae03960372035c02fa03120300030402d00300036c034e03c803ae03c0044e03e0041403e8036603b603e8 1481743 1561499 29154123565174546 29190985136893217 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk25 : Cover 1561499 1688803 29190985136893217 29245632220731534 :=
  chunkCertificate 95 0x54805340526059404ce048c045c045804bc04f8051005400594058804da04d8054e05c4068a05a6061c059c058c05360522052805b0062405a2062405a4056a05d2060a05fc059e056c0474041a043e046d049f053a053404cc04d00576060005d005ee05c805dc05ee05fc05b605be051c054e056404ce04da04ea04be054405c6065405d6060a05b406280648054e053a056a055804f804fe053e049a04de049e04380444042004280460040e04aa04a004a8044403fc040e0476044a0444 1561499 1688803 29190985136893217 29245632220731534 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk26 : Cover 1688803 1839997 29245632220731534 29305112225320813 :=
  chunkCertificate 95 0x6cc066206060534055804e0056e05c0062e05e2062606ca06f6071406da0604063c065c060605ee0666067006e6067206640666069c06d806ae06f20706078606c006e006d606ae068406e4079e0716072c07b6075a076a075c0730075e06c605da0594057c050005580586057e0616064a06e206e406c6063c06da06e206ce0664069e0648061205ce067a0688058a05b605ae05c40516058e059e04fe04f405040514054e053a0516049c047404da04ca055205b8058c0560059805940594 1688803 1839997 29245632220731534 29305112225320813 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk27 : Cover 1839997 1956341 29305112225320813 29347827539014496 :=
  chunkCertificate 95 0x39c03a0039003fc0432043203aa03ba036003540334037803c603d404020406041a0422049804a20474043a044a040003aa03dc03b0040e03f4043204dc053404ec04fe048404b2043003e6046204a204f804b004fe052804fa054c0588058c05780508051c04ec046404b0044a0484040a044e04a00466048804d804ac04ce053404e4049204e0054604b804e0052c056c04f004b004ce04820492048004d8058205c6056e058205a2059a052e05f8069e06a0064a06600676066e068a0730 1839997 1956341 29305112225320813 29347827539014496 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk28 : Cover 1956341 2066321 29347827539014496 29385475211063448 :=
  chunkCertificate 95 0x3f403f2041a04a40480045c044e047c04ba0536049c04da04c2043e046a0462041803bc03f003b4036a038a03d803ec036603e403a603260370035c032803480344041e041603e203d203de0432045c045603d803a203a803ae040e03c2040203de03b203ba03f804420488045604140400045e04f004ca053204ec04d004bc04b004fe054405ee05be05e805de060405de06000582059805fa05fc068e0684067405b205ee056e050c04bc04620454044003e80414040a046e047e046803d4 1956341 2066321 29347827539014496 29385475211063448 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk29 : Cover 2066321 2177069 29385475211063448 29421324773633517 :=
  chunkCertificate 95 0x3b80456041a03f003ae0456040e041003de0472040403d6035a03540372037a037803180334036203c00432045c04bc047e04c404e004b40462042e043603cc047a04b004be04d8050604e004c0053004fc04c404c8049e046604d0053e054c052204f4051004ec04f60458045a04c80528050604ae049204b0049a047804e804c2053405260534054e05640556051004bc04ac04b404a6047204b204f80538050a04ec050404880496051e04d804740474041403f0040a03e20420044a0422 2066321 2177069 29385475211063448 29421324773633517 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk30 : Cover 2177069 2293831 29421324773633517 29456983443063511 :=
  chunkCertificate 95 0x4a4048e04d2049204e204de0518052e04ba042803ee03c00384037a03300364030e02e602ee035a0350036603d00422044e048204aa050a04d8056004ec0498051a053c0552062a061c065c0624054a05ca0576059c05a6059a05a0054c054004d2054c057c059605820568056c05ee06120616065405f405ba051c05200594047a04280412041404f204dc0538055405280582053a057404a604480438043e03ec0432044804160450043e04c20474045c046804c0042603f603f0037a03a2 2177069 2293831 29421324773633517 29456983443063511 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk31 : Cover 2293831 2454119 29456983443063511 29502820075693936 :=
  chunkCertificate 95 0x71207c2079807fe078c07e208260846080a075007be0774075006b40706072c068406d206ec06e20762071007b407dc0748072006c006d806aa064606fe076806900666062406e406c0079006ec070c07b60798075806ea06d2069c06ae06b806ba06b6077e0722078407aa077a07860708073a072a06a40648063606ac0674060a0630062a06d80684060c060606860612061c05be059605d40572052204f604da0428048c045604c005120502045204ae0414044404a604d40550051604e0 2293831 2454119 29456983443063511 29502820075693936 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk32 : Cover 2454119 2638879 29502820075693936 29552007658906002 :=
  chunkCertificate 95 0x794071a067e0682073a07a407c00770076807cc074406ae07340720078a07b007b60786070a070806be065a0644069a06cc06e406b60618066c06ac067e067206a4072606e407c60842085c0870083c088207d2082e08b2087007fa084408ae085607e007da082207ee07a4073c073a06f406d407ae072c070a082808a4083c07f2079c078c07f8080a0782079807f208340822082607e808580780077a07e0086e0824080407da07f60804077007a4073806fc0690075a06c2070007c20764 2454119 2638879 29502820075693936 29552007658906002 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk33 : Cover 2638879 2808023 29552007658906002 29593927822798751 :=
  chunkCertificate 95 0x7d207520736080607f808b20850085408560824072c076607e807d807d0076c0734077e0738079407440766075e073007d4084207da07fc073807aa07260764071a069c076807b607d4071e0690066206f406bc06720612058205ca05460468052805a005b605b805d6061a05e006300606060006d8065005e8060c068a067206c406cc066e07620748072e0750070e0750073c075807680726068e05f405f00556067e062a05c005a405be0618068606cc06b206b006d8066a073a077207c8 2638879 2808023 29552007658906002 29593927822798751 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk34 : Cover 2808023 2950403 29593927822798751 29627199667309342 :=
  chunkCertificate 95 0x7ae07ee075c07660726065c0636068e07140744071406a406de062a0664064e0680062a06c6072606e4067e067005e20672068c068806a406cc06ac074406a8063e0648061805f206060602062e068a06120650063a05e205f60546056e05be05a604c804d604c60578056a05400544054804ec0526042e046604b6048204740460042604c4051c04b0041a040204980492045a040a043e04d8048c04e205d6060005d40630055804fe04da04ca056e059a05d005fc060c05b2060a062a06c8 2808023 2950403 29593927822798751 29627199667309342 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk35 : Cover 2950403 3146719 29627199667309342 29670305101732625 :=
  chunkCertificate 95 0x89008aa08c007ec083207e80792074e07a007b007e40746079007aa07ee082208860846080408580854087a091a081c075407e80726078c07ba086a088208720832084608760900093809f60aa209fe08f2096009840902093608b2084c0852082208e0089008aa07d6080807ec0764079c07e007dc073207a4074a06d2069a06ae075006ce073806dc06fe0730072007a607c6078807b4079e073206cc0746079e07de07e007e2083407c20736079407fe07e407e8086e0872077a077a074a 2950403 3146719 29627199667309342 29670305101732625 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk36 : Cover 3146719 3277993 29670305101732625 29697844108600361 :=
  chunkCertificate 95 0x2ca0336035603c003cc03ea03d2039a034e037e031404180416043e04bc0490047604120468052804da04e2051c04cc0492046a0472048e042a044404800464046c0444042003900348035a03d803a8046e048e047804c204f404c604b004fa04ae04a604b604d204b604ec04ac049204b0053a057a050004e605020548054605ee0594054005bc05dc066606ec06ea06ea06e406dc0774076407c607ca082007c2079e071406cc07ee080e074c080a090a07fe07fa0774079807fc08660874 3146719 3277993 29670305101732625 29697844108600361 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk37 : Cover 3277993 3382453 29697844108600361 29718603582507989 :=
  chunkCertificate 95 0x52e0576050a04f2058e05a0060c05700528054005ae05d60634077406aa06a80640057804f804ec0496048e042403fd046104860468041a03fe03c403f003fe049c04be04b004f805080474047004320412037803bc03ee03d403ba03fc049803de04860492043803d603d403b4039003ba03de03ac0422043803e40450046c0492049204fa04c6049a041a037003680334036e0384034c0378031802a002c4030002d803520360033c033603a2036e0366034803ba0334033e03660292025e 3277993 3382453 29697844108600361 29718603582507989 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk38 : Cover 3382453 3473111 29718603582507989 29736223584442841 :=
  chunkCertificate 95 0x44a046c045003e403c2043e040c045e042603e803a803980372034e02bc0302029e02d20298029c0300031802d60294022801cc01e001fe026402a0030602ca027e022e01c602240214025e029602b202ca02ee02ec02be030002f002d6034c03a803fe039003b403fc0420043803e803ba03a803fe0406044a0498043e03c8046003da03d8041a0424036803c0039c03a60426049a049c049e04aa04340406047404f405640540048a052405220580058e04f204b804de04c4058805400568 3382453 3473111 29718603582507989 29736223584442841 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk39 : Cover 3473111 3678517 29736223584442841 29774135088609340 :=
  chunkCertificate 95 0x7d408a208f20960095a0954097e0a320944090c0a2409cc08ac07d607b6079606f00726073a072606cc069a068406960734072c072a0798080c0778082e07bc086a087c09180a1009e20a340a3e0a9e0b5e0a9e0a180a520ad20a4c0a180a0a096409b609f40a640a3c0a320a980a6e0a7609ac09e40a3e09cc09560928091e09e609840894083a079c081007e607100738078407f207dc06f6078c07f806f0075c06e406b806f0076806e0068406b806540596058205a4054e05160480043e 3473111 3678517 29736223584442841 29774135088609340 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk40 : Cover 3678517 3850723 29774135088609340 29804419901198919 :=
  chunkCertificate 95 0x64a060006700674068a06600702072406d8071c0690066405fa06cc073406480624065206d206cc076807a4081607b608c407c207b8086a081a084208d4085a08460816076e07aa07fe07fc07b00798080a08580834079e073a07ae078606ea05f005bc057805e8055e05da05ca063c06b60640069605e4060c05ca0582054c055005c405220518053a05be063006a006e0071207020738076a07bc075c08020762076a06fc071e06f20738079e077a07ec07d8081207fe08320830080a075a 3678517 3850723 29774135088609340 29804419901198919 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk41 : Cover 3850723 4028573 29804419901198919 29834052572425814 :=
  chunkCertificate 95 0x8ac085e085e093408ee0920091208c2090608c009fa08e4090608f80866088e08e00870083407ec075606e006ee065606ee070a0798079007e807d406d6072806a206600624063c0646062005380524052605be062005b206240658069e065e070206ae060c05ea064e067806d606a2077c076806f007c006e4076806ea0626070c074c07ba078e06f606940678064e05fc06f6076807860780083407600794082607fa077807e607700726070e06ea06ea066606ac064a06ac072606b4066c 3850723 4028573 29804419901198919 29834052572425814 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk42 : Cover 4028573 4205147 29834052572425814 29862288411235155 :=
  chunkCertificate 95 0x6f0070006f2079806f406f0070a066606cc07000762079407b0080a07e6086807ee07f807b4079a071e0726076407ae083c087c08c809000882096c091808c008e2093c092808be085407960792076e078807960776074806440684064005ca0594060806360678070606da064005a0060e062805f6067806ca0686063a0656070206f6063606100678069c066607080726070e0720072006fc06e0070006a2073e06da0664063005ea05da0626068206a406de06f6070207b6083e086a088a 4028573 4205147 29834052572425814 29862288411235155 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk43 : Cover 4205147 4428091 29862288411235155 29895987569969417 :=
  chunkCertificate 95 0x9f80a7a0a8a0b160b940b300c4e0c480b8e0c2e0bfa0b940ae20ac20a7a0a720abe0b760ade0a0a0b940baa0b400ba20b3a0ae40aa00a980a7a0a1809d4098409a00a4c097e09be09cc0a920a140932096609dc094209de09780962093c09ac0a6209bc095a09d008f008f20872087008920834074a07be07e0081007b406f20774078007960746073806f6076807a2084c07ee077a07bc084007c2071406c00766077006d6069c067a067e0648076c06b0071406ba066c0658067206860642 4205147 4428091 29862288411235155 29895987569969417 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk44 : Cover 4428091 4629827 29895987569969417 29925113593196631 :=
  chunkCertificate 95 0x88c088e07e608a007d607da08b8083207aa07ee088208d0090c091e08e6081e084c085208be090c08f2087608c4086a08d6092a091e0846080008a608c4096a098a08c008c209a40996090c096409c0097209aa09660898087c08b4088608ca07d407b807e407bc07d40798073a06cc0646065c06be0726070e06de0692068e06ae0686061e063c066406da07c207de076a07e007f207f0079207aa07ce07ec0782080807fe081e07bc0846081008d0083e0884082e090a09560a2c09e409ca 4428091 4629827 29895987569969417 29925113593196631 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk45 : Cover 4629827 4849687 29925113593196631 29955262320586763 :=
  chunkCertificate 95 0x9900a2009a2094208f6090a0a7a0ab80a4e0ac409520996098409c809ee0a1c096a090609060a1a0a560a640a6c0a4a0954099c097e09720996092a098c09300894088c08cc08a4089408ca08f4091408ac081a07e807ec07c0080a07880708076e0750081c085e08460834088e0804080a082c0878089808a6086407e607ac0798080e075c07fa091c08b807fe079207ee082c08a00914094809f609d009c60aa009c40a280a9e0a680946088808640854097608e20860088608b408be0888 4629827 4849687 29925113593196631 29955262320586763 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk46 : Cover 4849687 5010977 29955262320586763 29976634648409946 :=
  chunkCertificate 95 0x550056a04c4053e05a8049e0544046804ee05140522046e041c03d803ee03b403a403de0450046e04a804b8052005b205460516050a04d005800612065005dc05e0052e053a05ba05d005ee067007160688063c0690068a06c806d006fc063c06b40740072406fe074806f206f606dc06d206d406e806f606d8072e079e081606f4071a06c0070206240686071206a40622064a06c606fa0744075e07a8087208d408dc0924096009e4098008d008e208c4094209ba09a209b40a0e098e0966 4849687 5010977 29955262320586763 29976634648409946 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk47 : Cover 5010977 5160307 29976634648409946 29995605100440222 :=
  chunkCertificate 95 0x6a80662067c06180668063c067c069c0620060405ea05d005760618064206060606063006c606ca06a805d2065e063c06c20744070c072e068e06e0069c068e070206d405f8062405e405fa058e06340594057c05e8058a05e20538059605e6061805ea06000616064806560634064e06080682065c0666063005e0061405be058c05ae05f4067e06ae06b8068a063c0626058e05be05f205ca05d805bc0564056a0558056004e60552050805be05e40642058205e805ee058205e605e4059a 5010977 5160307 29976634648409946 29995605100440222 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk48 : Cover 5160307 5317913 29995605100440222 30015060365933780 :=
  chunkCertificate 95 0x64c060206060660064c0590053404ec0550051805be05a6060c05d605ce05a205e005d605fa069006ea073e066e05c205ac058805840562054804fc0536053a05d405ee05a80588056a0604061a062406120574056c051c04ba0548056a05e005f6069406320726067606960770072c06f606ba06de06e8070406d206cc069c073806ee06a4070807b0071206ea064806f8078a07c207da0846086a086607f607ec07b807ba07ee07aa074e075806720694063c06b606be06fe071806900654 5160307 5317913 29995605100440222 30015060365933780 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk49 : Cover 5317913 5463077 30015060365933780 30032480726956888 :=
  chunkCertificate 95 0x4c805880592055e05f0061805b205da058205f00636068e062406ae05de05a60636060006b205c405ee05a005dc062c05c805fc063c067c068406720612063606740654064e061c06540690062c05d4056a057205c205ac05a805ac04f8055605460536052604dc049204b005440618058e05b205a806a606c2074e0642063c0654060805e6053c05d60628060005e406460648067a060405a204fc0578055e05be05ca061205e005c6058e05d005f205fc0672068405ec06c2064e06840594 5317913 5463077 30015060365933780 30032480726956888 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk50 : Cover 5463077 5656577 30032480726956888 30054711875361283 :=
  chunkCertificate 95 0xad20abc0a9e0a580a2a0a5209ba093608f209540956093a0a5009ec098a0904093008cc08a608f409cc094e08dc085e08f408e008fa09300888084e085608ac091a088008160780079a083808dc095608ee08c4092a091e089808be085a08940802079a06b207040744076208ac08ce083a085a07b607ec079806ee06e0069a06ec068e06540612060e062e05ea06600652064a06be064406d606e606f4064e06800646062c0618066006d005e2063e05e605ca063605be055a0546049c0536 5463077 5656577 30032480726956888 30054711875361283 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk51 : Cover 5656577 5931713 30054711875361283 30085255777783485 :=
  chunkCertificate 95 0x95208fc08d4090c0930097a098809ec0a8c0af20b380b600b520b340af20ba60bb80ba00c280d6e0d3e0d280d8a0d800dbe0d600c1e0c080cb80c960ce40d220d260d5a0d080d440c300c1a0c220c060b840bb60c1e0c7e0c360c900c1e0c680c120bb20c280bcc0ad20b8a0b380aac0a740a3809a6095609fc09cc0a500a000a040a780a940a12092a09b00934097e08dc092009900a140a920a8c0a1e09b609d20a380afe0ac00af80c1e0bca0c440b800b780b4c0b5e0b620b0a0af20b06 5656577 5931713 30054711875361283 30085255777783485 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk52 : Cover 5931713 6184687 30085255777783485 30111950885774244 :=
  chunkCertificate 95 0xb280ab80a780a500a3a0a020a1e0b000b040acc0afa0a420af40b580b800b2e0ae20b160b760b740aa60b020b100ac20a440a760aa40a900b040a8c0aca0b560bde0b520b8c0c480b280af80b100ac80ae60b820b420b520ac60a6e0a520ac20b760b640a860a860ab60ac208da0834082e0836091e098e09c809be09c809ae09d209de0a800aba0ab80b320a7c09de09f00a5c0ab60a740a320a780a6409a8094e094009420954095009060940095008ca08ca084c087a08b80882081c0860 5931713 6184687 30085255777783485 30111950885774244 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk53 : Cover 6184687 6449419 30111950885774244 30138649498671179 :=
  chunkCertificate 95 0xdfa0d980d4a0dc80d320c7c0c300bc00c3c0c240cae0c5a0c5a0c000c9a0c260c760c780c600c4e0b840b4a0b880abc0abe09e20926099a09a8090808bc0924091409060904089c0870087608c207e00824084407b8080207fe087e08ca0850090808ee09c408a00884081007b0081008b008fc09940a5009f60a3e0a580a6e0ae00c060b220b320b880bca0bba0c060be60c3e0c3a0cf20c9a0bf40c680bd60c720bec0cf60c920cf40bcc0b5c0ab60b520ab00ab80b100bda0c900bb20b82 6184687 6449419 30111950885774244 30138649498671179 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk54 : Cover 6449419 6759569 30138649498671179 30168651060607419 :=
  chunkCertificate 95 0xa6e0b200bba0bbe0bc40c480c340bdc0bca0bf60bd00bb80bce0cbc0c120c6c0cb40cf00dce0dcc0dd40dfe0ea60e2a0dc00d520d0e0d920d1e0d3e0d2c0d6e0c860c5a0c060bee0bc20c4e0c860bbc0b540b640b760aaa09cc0a260af00b900b880bbc0ba00c1e0c860c300bb20b500b3c0cac0cc20d0c0cc00d1c0cd00c740dc80d6e0da80cb00d3c0d860d260d340d020d600d680d200d280cb40d2a0d500c560d2a0de80e2e0dae0d8e0d9e0dde0db20d7e0d1c0cf40cba0d2e0cf00d3c 6449419 6759569 30138649498671179 30168651060607419 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk55 : Cover 6759569 7003463 30168651060607419 30191206221211846 :=
  chunkCertificate 95 0x8b20898080008be088608a8085e089808d80864084a0830079c0744083407c807fa07e606d00818083808dc07a607480738082a08a409660930090608e4098209060a1009b20a1409bc08fa091c09480a020986099409c609840942093e0906086e092008860912093e08d6093a09de09d409cc09fc098a097209c009fc0afe0ad20b840c760be80bb20bd00c620c120be20c1e0bf20c6e0bb00c360c140be00c8a0c380c9c0ccc0d840d7a0bea0bf40be80bb00be80b480b800bb40aea0ad0 6759569 7003463 30168651060607419 30191206221211846 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk56 : Cover 7003463 7170881 30191206221211846 30206212100734155 :=
  chunkCertificate 95 0x75a0732077007c20816079e074e07b007be076807b007bc07c207ec074407fe087c079807ea080c07e60708067805dc05b6060c066c06360530050404cc0542057a0536050a052e04ea052204b6050a057c059c06a006cc06c80660069c05f8063e06ee06ae06e4070e070e066206d006ce0702076207b007ce06fc071406a8060a059a059c0568055a05e2055c05460552057205ca064e067c063006c206f606f4072007a4072e07780896085e085e08700870093009360910086c08b608c0 7003463 7170881 30191206221211846 30206212100734155 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk57 : Cover 7170881 7374161 30206212100734155 30223874160421839 :=
  chunkCertificate 95 0x8ac08c80824086408ce08ba08e8089208a209100984092a09a209a408c408c2083c07b407f807c407ae07e607940816079207f2074408aa08de07f8072007d807e207ec07e0073606f8078606fc072607a4082007e007e8081007a80746074407bc0822086407d407c207f6084c090608a20814086008380858086c0846088008f0091608f609120918082208100834084a08d6089608a4085208460864086c081c0870081a08a808e0092a081608e208ae08a00906082c084c08ee077407a6 7170881 7374161 30206212100734155 30223874160421839 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk58 : Cover 7374161 7619861 30223874160421839 30244541331015344 :=
  chunkCertificate 95 0xa660a8009e6098209740a1e0aa40adc0b740b760c4e0bee0cda0c720c040bcc0b820a780bd00afe09fc0a400a720a7a0a560a680af80b360b280c360c300bb80c6c0c060b700b400ade0b240b500aa40a1c0b040aba0ae00a7609d2095e090c096009800924097209de0b0e0a400a66097e0a0e08a0088e08d207f6081607d0083e083a09540962099c08b208dc090a09120900096209780952094209a80a5209fa09bc095408da09480912092a08f6085008a607ac072c0810080207f407fe 7374161 7619861 30223874160421839 30244541331015344 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk59 : Cover 7619861 7881521 30244541331015344 30265843016623788 :=
  chunkCertificate 95 0x9900a140a240a5e0ae60b080a5c0a760ad20ac40a3c0a6e0a740a820b460bec0c440ccc0c3c0c4e0be20be80c280b5e0b2a0c120c4e0d020cd20c940ce40cce0c960bc80b060b8e0af60bc60c7c0b820b5e0bb20b000ae00b220acc0b580ace0a5c0a5c09a409f6096a096e0940088a08bc09a4099c09b809ae0a2209f409380946093608f4092c098e09c809e80a160a480a500a02096e09be0a140a200a3a09f409e00a0e0a140a7a0a180a8c0aac0b160a7e09d809c0092409860a6e0bc4 7619861 7881521 30244541331015344 30265843016623788 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk60 : Cover 7881521 8155183 30265843016623788 30287236317066822 :=
  chunkCertificate 95 0xd7a0d800ef40e220e100cff0cdd0ce20bbe0ce00dae0dca0e020e340e2e0e160de60ce60d0c0be40c8e0c660b480b440ab80a600ae20a300a400af60abe0c400cda0be80b7c0c040d5c0c8a0bee0b640aa00b860b420b340b1c0ac80a560ad20aa00a7e0a800ab20a5c0a2a095a09c00a2c0a5e09ee0a940ac60a7a0adc0a660aa60ae00aae098a095a091e093809e80a100a200a5a0a1a0a2209f60a8a0a4a0a5609e6098e09d809f809f60af00a5c095c0982092408b4094808f809c208dc 7881521 8155183 30265843016623788 30287236317066822 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk61 : Cover 8155183 8463457 30287236317066822 30310506831332508 :=
  chunkCertificate 95 0xe7e0e9a0ee80f720ef40f0c0e100da80d560d4a0cda0c340c800c820c6c0cf80cee0c600c140c700be40c0c0c7c0c5c0cd60c5a0cd20d1c0c8a0ca00c380b140b400ae00b7c0b5a0c2a0c520cda0d200cfa0c620c4c0c320bac0c640c020cbe0bfc0be20c8e0c660c840c1e0bca0b040c900c660c600cc00ca40cfa0c4a0bfe0bba0be00b660b860a980b0c0bfa0baa0bca0c5c0cee0c1e0c260b320b540bee0c940d1c0cc00d560d4a0ce20cc80c6a0cd40dae0d9e0d2c0d200ce00d740cf4 8155183 8463457 30287236317066822 30310506831332508 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk62 : Cover 8463457 8734237 30310506831332508 30330353064394122 :=
  chunkCertificate 95 0x80007f608ac0834088208c0089208a008e8093609240a3409540a0e09ba0a020a080a1e0a1c0a200a960a820b020adc0aaa095e099c09ce09d00914094c09ae09740a120ab80b7c0ac60a7609dc0a040a840ad00a180a56097809e009d0094409d209700a1c0b0a0ac80ad20ae00ae80ab40aec0aa40a5609fe0a900a740b5a0bfa0cde0c6a0c0e0b920b300bac0ccc0bfa0bd60bfe0c080c2e0cb00b9e0c440d3c0d440da40d820e2e0e080dfe0d9e0e1c0e6a0dfa0eca0f3c0f780fd20f0a 8463457 8734237 30310506831332508 30330353064394122 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk63 : Cover 8734237 8945003 30330353064394122 30345234382234623 :=
  chunkCertificate 95 0x80407a80720075e075c07b6082007b80756078a07ec086408d608f608ce09380966098e0a020a320954088408dc089809660954087609480a2809dc097a0ab00a480af80ae80a6c099c09f609b40848092a08fa08b609aa09ba0910094808de08c4085007e20796088e091408bc08ac0854082608f407dc084007da076607ee0786076807ba079807d00754068a06d2066206f407da08b807d0077e079a076c073a07c2081607e4087008e2091e09f208fe096c096608d608dc08ba08a40906 8734237 8945003 30330353064394122 30345234382234623 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk64 : Cover 8945003 9202429 30345234382234623 30362892640939960 :=
  chunkCertificate 95 0xaec0ab00ab80b460b320b4e0b860bca0b220c080c040b720be00c720c2a0c480b820b100ba60ad40b8a0af60c020cb40cfc0c520d1c0be60c2a0bb40b440ab00a0a0a1e0b040bac0ad40aee0a920afe0b560c4e0bcc0c240baa0bca0c180c000c260c120bc40b680a460ab60b8c0b7e0b5e0ac80b040b500a520a780a460ae40a700a1809d409be092a085a076807cc078807f8083807c2080c08d008e8098e098c0922096608f409240836088e096a08c00832073e071a072607f4076e0774 8945003 9202429 30345234382234623 30362892640939960 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk65 : Cover 9202429 9435281 30362892640939960 30378453020967677 :=
  chunkCertificate 95 0xb940b260a740a800a020a460a300a0209c20a12096e098409e408f20942098609ae08d6089a0940096809a00930095408b20890083208880836086a08b60884089808d6090e088e08d6093c0a4a0a50093409c8099409e409a4095a09ca09c8095208a608d20916095a098a08e2085208e8097809980a5009f60a000900095c09060960094c091408e609b009d609960918089c085c0936088208b4099c0a0e08fe09540908095a096c0912096009ac0a0e0a340aae0afa0aa40b740b2a0ba4 9202429 9435281 30362892640939960 30378453020967677 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk66 : Cover 9435281 9698021 30378453020967677 30395564655411937 :=
  chunkCertificate 95 0xa20097e091808d408d208c40912089208de097608a0087e089408ee098e09da098a095e093e09c009a209880a280ab60a9c0a400a8c0a1209e409b009ac0a8609fe09e20a440b280a2c0a0409c609480936091c091a0904095008b6098a0a5e0b7c0ba60c240ca80cb80cda0bf40b760b880c480bb80be00be40c040c020b6e0cc20bf20be20ba60c420b1c0b400b540b640c060c3c0c520b9a0c240bcc0c780c420c220b6c0ba60b940c520c260c060c2e0b1e0a8c0a900b6a0ad40b6a0bb4 9435281 9698021 30378453020967677 30395564655411937 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk67 : Cover 9698021 9977909 30395564655411937 30413163422030924 :=
  chunkCertificate 95 0xe940eaa0e300e500e2e0e3c0dbc0db00dc60d340cfc0d660ccc0e160e3c0db60d500cb20d8e0d3e0d180cbc0c580be40c820c560cd60c440c100c500bd40b900bce0b040b900b520c240c7e0b860b000b5c0b4809ea0a0e09ee092a098c0a1a0a3e0916098c0a5c0b0a0a9e0a02098209a40a1e0a940b220aa80b360b9a0b500b9a0b7c0b4e0b380af80aa00a3c09aa09a80a3009c60996093e098e08fc0a08096a095a099e0a3c09fc0aa40b480b2c0b6a0ace0a1c09fc0a5a0abe0ac60a1c 9698021 9977909 30395564655411937 30413163422030924 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk68 : Cover 9977909 10369823 30413163422030924 30437009761489168 :=
  chunkCertificate 95 0x10bc1162112411bc116411d20fe4108410e010e21150120011f6120c10d8119c103610740fe410c4100e0f480f780f7c10581078117c11521194118a10e4107a10ca1114127412a611cc110210ce117e10ba0f9e0f720fb40f940e6c0f480f040e660e320e1e0d680d9c0dd00e140ea80fa80e940eaa0f0e0efa0ef40ebe0eca0f180e140e940eb40e700e640e980f6c0efc0f5e0e600e560ed20eda0e820ed20f420fba0fd6109e0fec100010da1094111a10ec10be1072107410ac0f720f96 9977909 10369823 30413163422030924 30437009761489168 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk69 : Cover 10369823 10712623 30437009761489168 30457217795210850 :=
  chunkCertificate 95 0xa6a0a620ac80b500b9a0af40b040b740b040b0c0c100bea0bd00c340ce40e460de60d860ddc0dea0c920d680e3a0e2e0e820e200dec0e120ee00e9c0e1c0e880e560eb80de00dc40db40d760dc00e1e0e0e0dac0c760c780cf60d6a0d9e0d740d660d8e0ed60ea40e880ea80eb00dd60dd80d080ca40d7a0cf00d960d680d6e0dce0d320e760e9a0e940de60e400e180ebe0f600f000ef20f7e0edc0fe00f000f160ec40f5c0f640f6e0f1e100610080f5c0ffc10481160112211c2118a107a 10369823 10712623 30437009761489168 30457217795210850 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk70 : Cover 10712623 11006773 30457217795210850 30473917885529020 :=
  chunkCertificate 95 0xbd20b7a0bf60bca0ba00c700bd60ae60b640b940b960c340afa0ace0a8c0b220b820b7a0b2a0ad40b2c0b520b760c120c720cba0b820b760cae0cfc0d340cde0c000c600bbe0cd60d020daa0d760d540d6a0d2a0c8a0cb00b8c0c5a0be40c0c0cee0c180bca0c620c5a0c160cd40d680e4c0e280db00d980d300ce60cb40d500d740d1a0d720d740d1c0d960cf00c780c0e0cea0d120c660b520b9a0aee0b880af20a6e0b020af80a580a780a1a0b180a500a1e09f009b60946091e094409dc 10712623 11006773 30457217795210850 30473917885529020 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk71 : Cover 11006773 11288567 30473917885529020 30489492589555045 :=
  chunkCertificate 95 0xc300d000c1e0cb00b980c4e0ba80b0a0a6e0b680ada0a860a100b260b820b6a0ba20bce0b940bf00b7c0b4a0b360a980b200b400a3e0a580a5c094e09f60a360a34099a09920a78091e09a80a920a040a2c0b140bac0b540af80bc20c320bce0bd60bdc0ce40cd20c9e0d080cd00c5c0c3c0ba00a780a28097c090c09b40a6e0a740ad00a6c0a8e0b160aae0b940b460b3a0aec0b360b8e0c3c0ba00bd00bfe0bc00c540c960d240ce00d200d900db60d820da40d120d680e280d440cb40cae 11006773 11288567 30473917885529020 30489492589555045 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk72 : Cover 11288567 11610097 30489492589555045 30506790235433262 :=
  chunkCertificate 95 0xace0b660c400cbc0c420bfe0b3c0bbe0bc20c920c420ca00bd20c5a0b9a0c0a0c1a0c420b560b940bf40bd60b300d060da00d200e2c0db80ed00ed40ec60e460dc80d800d440d300de00dbc0d740cce0d1e0ca80bd00d6e0d0a0d740d660e2a0f340ef60e9e0f2a0fa40f220daa0dca0e460e040f300e080e2e0de80dd20daa0db80f2a0db60d6e0dfe0d3e0dc20d5a0d020d080cc20d420ca20ce00d3e0d900c920cc00c4c0b8a0b980cae0cb40c8a0c8c0cd00cc20d440ca80b760b040c18 11288567 11610097 30489492589555045 30506790235433262 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk73 : Cover 11610097 11870759 30506790235433262 30520424160992148 :=
  chunkCertificate 95 0xb2e0b220b0e0c080c480d2a0c4e0c960d020c7a0af80b6e0ab80af80a260a560a620a000a520a300ae209d00a0409ba0a600a940b2e0b4a0a980ace0aaa0bb20c800c880c420b780c760b160aec0ad60b500a7c0a9c0abe0b320ac80b180a680ad20b760b460b040a8e0aea0ac40af00a440a680a14093e09a00ad40b460ab20af20a840b340c240ba60a2809b209d4096409c609560960095a094c09bc0ac20a920b4c0b640a920a2c098808e207f8081607dc07fc084c089a08b209d80a2c 11610097 11870759 30506790235433262 30520424160992148 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk74 : Cover 11870759 12128477 30520424160992148 30533598661645549 :=
  chunkCertificate 95 0xb5c0b660a840b540ad40b280ba40bd60bea0cdc0c8a0c300b780aaa0b280a8a0ac809da09f60a4a0ae009d80958094a09a80a420b160b9c0ae00b4a0afa0ad20b480b100b5e0aba0b600a6e0a9e09e2096c0a260a940b2e0a840aa00a1a08e2097c0960089c094808f4093a0a760a02092a098809b0090408fc0892087c089608b208f4091c09b60a2a0a0e0afa0ae60ae40a0a0a6e08e8098e0ae80bb60abe0b560b040b160af40ab40b2a0b7a0b880bde0ae00aa80ada0aa60ac60bd20c66 11870759 12128477 30520424160992148 30533598661645549 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk75 : Cover 12128477 12391867 30533598661645549 30546796951229832 :=
  chunkCertificate 95 0x88a08b6087c07d007a407d4083a086a07f007da0744071c08520898095c0a900a5e0b580b7c0b6a0b940c160b960a840a3e09fe09c6098a090a08a208ce08f408e808ba09ba0aa40ae60b8c0adc0c1e0ad20bc00be60c860c6a0b760b9a0b880c120bcc0bee0bd60c120c3c0c240c540b620b2e0b2e0a9809c00ad40b0a0c260b860ba60af80b5e0c8c0ce20c860c9a0d220bfa0b920ba60c060bf40c320b500b100bee0b540b860abc0afa0a5c0aea09c60a5e0a1e0a820ba00bc20bc40c50 12128477 12391867 30533598661645549 30546796951229832 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk76 : Cover 12391867 12602329 30546796951229832 30557078944715030 :=
  chunkCertificate 95 0xa5c0a9e0a6e0a700a780a0a0ace0ab60afc0aaa0b180a9e0ade0b000acc09d209f8097e09600a2609ee098a09860a6e0a8a0980085e07ea0840086007ec085008720904098a0a5c0ae20a2c0a7e0a5c09d8092a08ae0732079e0756078c077e06da07680798072607f60812081c08c4080807b206d6067a074a075a07da07d40768076407ce076c0756076407f207e00766075c077c072006c406ba06ae074406b6064c073a073c06d4070e06e4076e07e00840084008700894087008560834 12391867 12602329 30546796951229832 30557078944715030 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk77 : Cover 12602329 12805087 30557078944715030 30566890402768750 :=
  chunkCertificate 95 0x5f60666062e05d0065606d606bc06a80714067e0682061a064e061205ca05f4058606320618068a06540696069006ee070406ca066606bc074a06d606bc07ba0756075206e406d806fc06be0734071207aa07b607b008fc0898081e088c0900086c08260936098009840aa40a2c0a000980099c09ea09de098209f009ba09f2095a09e20af80b240a960ace0a560a6209f609f80a2c0912090a093209a6088a08da08d609180884093a0984099e098809c608b409ae0a0c0882098c09760a44 12602329 12805087 30557078944715030 30566890402768750 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk78 : Cover 12805087 12972803 30566890402768750 30574790430875929 :=
  chunkCertificate 95 0x9de0972095e09d20986097609ae09060930094a09600934096e0958092c08dc090608fe08d208ce088a08ac07e60844089407d007da07b007e60768073807bc072006be06bc05e8055e064e063c06b806fe06b8064a05b605ac0570054604ec0524049c044c041a042404da047c04a804b004d405160554056a05d6059e050a059405dc05ee0554052e05e8058c068a06720636058a05a605dc05d405ee055205f4064405ec06cc06aa06b807080738069206ae06ee06c20672076c0620057a 12805087 12972803 30566890402768750 30574790430875929 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk79 : Cover 12972803 13285931 30574790430875929 30589292697621304 :=
  chunkCertificate 95 0xdf00e660e5e0e800ea60eb40f700ed00d760e3a0d660e460dda0d640dbc0d020d740d4a0db40d020dd60db40d800d560dac0dd40e140df20e600e200f240f4e10220f280f1a0e1c0e880e080e6a0da00da40e100e700e580ea00f040f5c0eb20dfe0d840e640ea60ec60ea00d800d140d2a0c800d0c0d0e0d380c6c0c5c0bc80ab00a320ad60af00b400a7c0a3c0a920aee0a6009da096c08da087c08fc09b40a2609ee0966094a09a80a1e0a0a0a200b460b380b6a0b360b6e0aa00a42096e 12972803 13285931 30574790430875929 30589292697621304 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk80 : Cover 13285931 13668989 30589292697621304 30606594281293671 :=
  chunkCertificate 95 0xf1c10560fc6102c10c4111a1016109e104a10a211ca10460fee0f981042115e120e11b0116c11321256125a12c612721266122a1264123012b410e011a8120c113a11ce113011aa115410ae106210d410161078107a102210ec1032109e10660fd80faa0f0a0f8c0e3e0de60e4c0f080edc0e980f360e5e0e240df80ce80d340c820d560da60d680dba0cde0cfe0ca00dac0cbe0d220dec0dfe0eb80e8e0e380e2e0e460dc20e3c0ed60e9a0d660cb60dda0de00e1a0e760ecc0f880fa40e04 13285931 13668989 30589292697621304 30606594281293671 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk81 : Cover 13668989 14004937 30606594281293671 30621345937590700 :=
  chunkCertificate 95 0x10820f340f740f700ebe0e540e7a0e7e0dfe0d420d6e0da00c480cc40c8a0b540bc40c220b760b360b020a920afa0aae09ba0aac0a5a0b160b2a0aea0b940b120ad80b8a0c280cfc0c480c360cfe0d8c0cd20d6e0d2c0e320cf00d820db60d1a0cee0de60e1e0f9a0ede0e700e9e0e660e200e820e760e7e0e6a0f220d8e0d3e0e0a0e620f6810180fe00f9c0f220f960f840db00efa0fc0105c0fa20f5a0e6a0e940e700dec0e9a0f2c0ebe0e700fae0f420f180dde0e8e0ef40e160e460e60 13668989 14004937 30606594281293671 30621345937590700 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk82 : Cover 14004937 14386733 30621345937590700 30637732319042238 :=
  chunkCertificate 95 0xb940c760d040d060d4c0cb20c900ce00c400c660cea0e9c0fac0f620f4010040f7810680f600e9e0f600fce103c10380f5c0f5e0ef00f3a0f5a0f801038111a10c2112a1078119610f611181146110a123611ca11c2119011aa11e21238118811aa10be10440fc60f2a0f540f100f0e0e560ec00e8e0ee60e600df20e220eda0e780e280f280ee80eca0e8e0e9c0fdc10160ff00fba0fba0f820fda10ae0f78111c10f410121182107a10740fba0f180f260e9e0f7e0fc8103e10ae0fc8105a 14004937 14386733 30621345937590700 30637732319042238 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk83 : Cover 14386733 14714047 30637732319042238 30651330530703005 :=
  chunkCertificate 95 0xf800f520ebe0f740eec0e400e7e0e020dbc0f120faa0fbe0f62100e10ba0f980fe20ffe0f220e880ed20ed00ec20e760db20d360d500cf80ca80c3a0bea0b620cd80c4a0ca20ca00c9c0cd80d7c0d980dde0dac0da80e2a0e040e0e0e060d560e380e700e040d8e0e020e700e8a0dc20d260dfe0cdc0d760d0e0ca60cba0c440b940b6a0c060d440d680d7a0d1e0bea0cca0c3c0c540c320bd40c300c4e0cce0c000c2a0c340c120c4a0b7a0bfc0b620b780b160b640ac60ada0b300a9e0b82 14386733 14714047 30637732319042238 30651330530703005 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk84 : Cover 14714047 15060943 30651330530703005 30665435327693996 :=
  chunkCertificate 95 0xfea0fbc0fd0102e0fd00fb41080102e0ff6109211101158108610741084104a0fcc10dc10b01092106c102210720fde0ef00d200d000dbe0ebc0ee80f720f9c0edc10340eb00f440eac0f100e640dbc0e1e0d9e0dd40dfe0dea0d500c900ccc0c380c6a0bf40c000c920c240cd00c3c0b360b380b9a0cc20cea0c900cdc0c7e0c7e0c960d340c660c4e0bf40c880cea0d040cd20bfa0c120c400c1a0c120bb80d540d8c0e340dd40e1c0e040e3c0e340e3e0e2a0e5e0e440ed80ea40e000eda 14714047 15060943 30651330530703005 30665435327693996 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk85 : Cover 15060943 15504329 30665435327693996 30682930338178557 :=
  chunkCertificate 95 0x1476159415ae15a215a215b615d0157215c215dc16d6158415b814f614ec13e6151e14e4146a1456132e12841314120611c812060ffc0f8c100c1056106810b8113210e010dc108c0fc610001008113010781014105210321078107a0fbc104a103610e010c4119a113211b4113211ea127c12901364137e1298130012cc135e12a0123611581118112210360fa80ff0103211a01214118c11ba11be116a113211a8118e112c113a10fe10ee10c2104810fe10a010d811c01036112e10561044 15060943 15504329 30665435327693996 30682930338178557 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk86 : Cover 15504329 15921047 30682930338178557 30698981719947309 :=
  chunkCertificate 95 0x1002107210220f1e0f8a0f6c0f880ec00e2e0efa0dde0ed60f4e0ec40f500fb40fa80fa011301276126c124812cc124413da135a12c812ee132e131a12581184125811c61186116a1092104c10d210ee107a107e0fc0119010ba10b0103a0fae0fba106010941096106a1002102a10fe10800fa80fcc0f2c1018114810ea1104114810fe103e109e10661158107a1076107810ec10c211000fa00faa115c11c0118611b811421162111c1172124212ca1322120612b412ca130e1332137a1466 15504329 15921047 30682930338178557 30698981719947309 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk87 : Cover 15921047 16347469 30698981719947309 30714867109718225 :=
  chunkCertificate 95 0x1452152a133812c812e812501122105c102010cc115810f21136119e1208115c10b21026119411a41184128a113a1198120e1246128611f211161268126c12641382132a1424142c13e2137e12e0130012e4120611e410da118e12541194121011be122011f2129811ac114611e2120410c2114c100e110c114c123612fc12a0113a10b2111610a40f900ff01068102010a21044106a10260fb40ff00f9c10200fca10200fc80fb20f5a0f801042106a102410fa0f660ec40ed40f240f300f3e 15921047 16347469 30698981719947309 30714867109718225 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk88 : Cover 16347469 16828577 30714867109718225 30732351189791875 :=
  chunkCertificate 95 0x109010440fce108c115811e61100106c10ee128a12a6124a121c1232126a12fe1264131c136e12b2134a13f8145813ec13da141e14a0148012f212c01380135c12f4134c13b0139212de134813dc13c013dc1428138612ae13ae13c21424147414901516166816a4168815a015b415c015b41416137c13b013b01384137412fc11ea12701272130212a813e013ac137a1492147214ee14d4141812c412a2130813ec12f2153a145214de14ac14f8142414dc153c14d61438152a14d2152e13fe 16347469 16828577 30714867109718225 30732351189791875 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk89 : Cover 16828577 17204753 30732351189791875 30745615001322034 :=
  chunkCertificate 95 0x123012fa1220120c11f811121098108a0fc20f400f3e0ea00f160dec0e340e600da40d680d2a0d700da20d940d240db60c900d4c0d480bde0c720c7c0c980dfe0d320c940c9e0cfa0cd80d620e0c0dec0ec80eee0dac0d7a0d3e0cf60cca0c4e0cea0d380db20d800d840d1a0d5c0e840e8c0df40dec0f1e0e680dee0dda0f400f540fc60f0e0e820f5e10fa117a11ae129412981296132c11ce12ba126c122c1248123c12de1320126011f811ca125011b21254123a115410c010fa10e0115e 16828577 17204753 30732351189791875 30745615001322034 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk90 : Cover 17204753 17546699 30745615001322034 30757493379777628 :=
  chunkCertificate 95 0x9e209fe0a2c0a9c0ab20a600a380a320ada0a140a680a3409a209180900088c084008d609840ada0a8e0b5c0b880af80b240b340bf40ca00cd20dc80dc80e0a0d6e0cce0d020c3c0cc00cb80d200d2c0d020d3a0c7c0cb60bf40bda0c740d3e0d900df40ec210140f200f120f780f660fdc0f840fde0ec40e780e1c0ed00e700d1a0d540eb40d0c0d400e2e0e6e0e40105e10ce110810c8113411ca12c612c812ac134c12e8131c125812e612ea11ee112e11dc122a12fc12d6137013f812d2 17204753 17546699 30745615001322034 30757493379777628 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk91 : Cover 17546699 17805737 30757493379777628 30766256750631727 :=
  chunkCertificate 95 0xbee0bd00b7a0ada0b300b220d0e0d3c0db20dce0ed40e760eea0e440ddc0df20dda0cee0c120bea0b440b640b6c0b4a0bf40b9a0b580bde0be80b100a980a300ada0a6a0a560a480ae80b5c0b5e0b600be00c4a0c760b180b700b320af40a4a0a8a09d809c809f008b2085008dc07f2081208a008a40870093c093e093a096809f60aa20a1c09b80a2009b009e209b009ea089208b207ac083e080008860818086e0896087008a4092a08c6092209c609e009de09d209e4090c08e60894090e 17546699 17805737 30757493379777628 30766256750631727 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk92 : Cover 17805737 18093109 30766256750631727 30775820670682100 :=
  chunkCertificate 95 0xe700f360e100d2c0c4e0d140cd20ca20ba00abc0ada0ad00be00be20bc00b6a0a720ab00a980b600b200ab00a2c09bc09a0097809de09b4097a09300912087c082e083e08c008f207e60888083a086608a408a20880095608f40978090c09a8099a0a1c0b040a7a0ac20bb20c960d3c0cfe0d4e0e400e0c0e200e820eae0ee80e640e3e0dca0d020e380d220dc80d7e0d820cdc0cc20cbe0d220c9c0ca60de80f0a0ede0e1a0de80d4e0df20d200cda0cb40d120c840ca40bda0be20b000b76 17805737 18093109 30766256750631727 30775820670682100 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk93 : Cover 18093109 18414413 30775820670682100 30786371074074846 :=
  chunkCertificate 95 0xbb80c120c9a0ce40dc40dde0db60db80cbe0d760d5c0d260d500d300d3e0cf00cf60b940af20b480b020a980a700a3009440a60099c091e097a094e09f40ae80ae60ade0b7c0aec0c1e0c6c0bc00b700b0e0c020c640b5e0b900bc20c420ca40bc80bfa0c660d8c0d440de20d440d2c0d2a0cd80e4e0f2a114a0fec0fea108c10c21198110411361066110010980efa0e880eb20f300f8a0ee00e600e740d5e0d240c800d060de80e580e280e400e160d4a0dba0d6e0ca80d580cfa0d820e14 18093109 18414413 30775820670682100 30786371074074846 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk94 : Cover 18414413 18766523 30786371074074846 30797681683129339 :=
  chunkCertificate 95 0xc480c720d920d6e0d2a0d380d320c800d0e0dba0e6c0eb20f9c0fde0f1e0eda0ee40f760f420e660ea60ed60e1a0d980c7e0c260bc20b8a0bf20c180c200bf40c580c4e0d080df20e000e100e5e0e500e520e4e0f1e0e1c0ee80ee00e880f420e340f120f1e1038107c10240ff6106810ee108410e0105e111a100e10dc10a2107c107e1116107411581068109210160f900f1e0f3a0e9c0f8a0f4e0e740d760d260c480d1e0d8e0c720cb20c020c280c440d7e0dca0e1a0d220ca60b780bd0 18414413 18766523 30786371074074846 30797681683129339 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk95 : Cover 18766523 19119769 30797681683129339 30808775227606627 :=
  chunkCertificate 95 0x109a119210f80fe40f6e0fb20e580e6a0e840eda0f260f160fa4100c0efc0e340e0a0df20de40dfa0e860ebe0e2e0f620fb20f480e0c0eb60dee0eb20e020dd00d9c0e2a0d620dc80f2a0efa0eb80e880e020d920e100daa0ce60c6c0da40dc00e1e0d8a0db20f40104610360f50106210d20fda0ee80fa00ef60e380db20d560d260d180c6c0d280dd40dcc0de80d960dca0ee60e720db40d3e0eea0e2e0e880f1e0f480ed60e4c0e2e0e560e4e0d660c6e0cd20d660d3a0d0e0c600c5a0d08 18766523 19119769 30797681683129339 30808775227606627 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk96 : Cover 19119769 19500841 30808775227606627 30820554316069479 :=
  chunkCertificate 95 0xea60f840f2a0e780d7a0cb40d2a0d4a0dca0d980cd60b7c0b8a0c960d500c400c5c0c580d040d7a0e860dd40dee0ce80e0c0dcc0e000ece0f960f9e0e260e2e0e0a0f180fe1104710320fc20fcc0fe20fec0fd2111a10dc1048106e0f4a10061032112e105610a6105c118811e011d611f611b611781168115a110e105810ba10f8118e120212961150116410d0117c115610fe11360eda0f440ffc0fc60fe8103410a410720fd80f9e0fac0f4e0f500fc4100a10020ff60f6010840fce0f9a 19119769 19500841 30808775227606627 30820554316069479 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk97 : Cover 19500841 19931291 30820554316069479 30833544871934618 :=
  chunkCertificate 95 0xfa20f6c0fdc10701176113e1140115810fa0f0a0fba0fc21084106a10e010260fb40f7c0f740f8e0ffc108c118210d410820fbe1008109e10200f440f5210021092107011821224124c11721186118811ca11f011fe121e12d813a413a613a813ac1216118e11d612ce12ee131013c613fa13fc14161386144e13ec136e1384133e1238126011a41202127c134c13d212d21410143c1540154a140212cc1236126e127611c6110a110210500f9e0fd60f9c0fa40f420ec80e340f8c0f280eb2 19500841 19931291 30820554316069479 30833544871934618 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk98 : Cover 19931291 20283313 30833544871934618 30843956459878009 :=
  chunkCertificate 95 0xf9810ae10b6108c0f600f680ff60f9a0f360f320fa60fbc105c10f210140fd610d00f4e0e560e540d600dac0da40cc00cb20c0c0c500c480d7a0c5e0e060e460f0a0f4a0eec0eae0f900fd20f7e0e1a0dd60e3e0e460d7a0d800ca80cbc0c5a0d0e0cb20cb40d0a0cee0d680cd40cca0cea0cc60d980c9e0df20d860d7e0d520d420d860ce40ddc0c8a0d260dc80e380eae0e9a0efa0f060eac0eb80e7c0e6e0eb80f620f160f3c0fce0f900eb60dac0dda0ea40f560f180e68102c0ec60fa8 19931291 20283313 30833544871934618 30843956459878009 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk99 : Cover 20283313 20725721 30843956459878009 30856776628464832 :=
  chunkCertificate 95 0xef40eda0e940eae0f780f8e0f38104e10920ff6111011ac125c1410143e1392135e12b214ba12ca127811fc122213321400125e13ce1296114e11c2127a131812e012ba132a138814c4136c135c13ce13b2134412a211fa121013321448130013ee143a148c14ca139a130812c4136e13281354143c148c13e21318127412d012ea125611ec119a1068104010780f900ffc100e107011160fac1016118011641172118e11d41230118e10fe10380f960fde10641078113410d6107e10920fd8 20283313 20725721 30843956459878009 30856776628464832 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk100 : Cover 20725721 21142477 30856776628464832 30868569169190425 :=
  chunkCertificate 95 0x116c116a11ec1124117a119a12561258115e1200125c1188113810e010dc10f210fe102a0f840faa107410d410320ffc10ba111c0ff60fe60fea10861110111c122a1288119011f81242132e13b6139012ae1202127c12f01382120011101128117611c411fa11c81206111e10ae10d410a00fb210921022112210de10c2111211fa10b0116e10d6120a130e1232114611d010c210ba0ffc10c80f0c104a0faa106010760f280f5010180eee0ef00fa60e7e0f0a0f860fd80ee20f180f240e4c 20725721 21142477 30856776628464832 30868569169190425 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk101 : Cover 21142477 21607249 30868569169190425 30881450975908673 :=
  chunkCertificate 95 0x11b212fc127212f012e6123c135a13ee13e01324135813ae12e61332132c12f01342132c1308127a122a11340f420fb810200ff20f040f60100a103e1060110c10bc12101386132e13ec13d213a0149a130e1254129013f612c61322127013081362133e132e132413a6142213a8123012b4139412b812a812fe12de12ae127c11d61166121e11861266127a133c143014a0156c15661614166615e016181544144014ac147413b8139813a213c41372127e133e137a14cc13fc125a10e8113e 21142477 21607249 30868569169190425 30881450975908673 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk102 : Cover 21607249 21997849 30881450975908673 30892085717502223 :=
  chunkCertificate 95 0xd080cae0c800ce20dbe0d5a0d520cf40cea0c9c0be20b6a0ba20c3a0b2e0b640bb80c660d040cee0dd00ee20e500eca0f0c0f2a0fe60f9c0ffc10000f600eb40f1810140fd80fd80fd6107c102010c00fc210301022106c109210d0100610b810d81100105c10d210fe0fb00edc0fd60ff00f7e0f9c11ae10c6107011f41140105c1074106210c6120c119a11ae117c1192111810f811ac11e2121011ae12d211e8121c12801342130e132013c81370128a126c1156119411b411d412141108 21607249 21997849 30881450975908673 30892085717502223 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk103 : Cover 21997849 22400737 30892085717502223 30902749051561056 :=
  chunkCertificate 95 0x16bc1796172215f415e41658166815e815e015d6151a1518136e12fc12e813ce151814ba14a4157e156015a2148214ae1488146414e613dc151613da144014ca137413dc137e123c1262128811901120106e0f501000103a0ffc101a103610f20fe010120f500ef810680f860f7e0fb40f580fce0f240f66102c0f3a0e7c0e8e0ec00e4a0ce00c760c980b880abc0b860b300af80a3e0a3c0a500986091c094809e409da0af80a620acc0b000be60cb00c900d660d940c840d3e0d9c0cea0cc0 21997849 22400737 30892085717502223 30902749051561056 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk104 : Cover 22400737 22922083 30902749051561056 30916362105022718 :=
  chunkCertificate 94 0x129212a81432134612ea1396140a13bc1436144a144c13c2148214a6148214ae168a17361690163e15aa151c15a8159c149a13e2146e13dc14c413d2130a130e131e13ce12c8131a134e13be13f81390134612de13c6136814b4158215c6151e174215b815de164c161e1542147e136e131a13d815861626159c158e147814d414dc1604153415801668160216561660171816f818061798184e1920187a17e6186217fe187418e4185218801956187e18f017f4176e16b216e0162c16a8 22400737 22922083 30902749051561056 30916362105022718 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk105 : Cover 22922083 23381893 30916362105022718 30928086617634572 :=
  chunkCertificate 95 0x10a40fc00f9e1038115c100e1158114e12a01188123811b8113a10ce112811ee10d41204125a1326140412ba12361386138614641478154c150e156615401458151e13ce14d214a4157213dc1458140a12fa11d611a2107410a21064128e13ca14341426144e1420149a1406133812901236134a1306132612e61228113010bc10bc11e61220111010f010bc11de110a115c10e0113410b811b211fe124212361374142e155c145c1412145c137c142213c2140e133213d013421386137a12ba 22922083 23381893 30916362105022718 30928086617634572 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk106 : Cover 23381893 23874007 30928086617634572 30940309910840275 :=
  chunkCertificate 95 0x17b217fc18d8189a1802161a172615061428156c162c15b015ba158a150a150e14581540157814f614ee160e155a16841562156a151414b814461392128e12de128a12f012e412e611ec12f61256134213941392146e1394136212941272137613de138013bc13a613841458157213581312131c135c129012be1256129612ca1340138a135e140e14281386135c1316125213e61262113411f210e611de126c130c12a814a0135e13de14a6149a14781464146e138e13ea1404133a13001194 23381893 23874007 30928086617634572 30940309910840275 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk107 : Cover 23874007 24354157 30940309910840275 30952063187504923 :=
  chunkCertificate 95 0xf680fca10760f3a0f440f900f460fba0f620e8e0efa0ea60e580f780fb20fce0f0a0f62101a10f811a411401202106811521162124211fc10ea1104119a12a812c2130813c0133a12ee1220121612fc12da136612c2122a125a12be163e169e1886180a1856179e15a8163e16621686158a13e61466142c14ac149a148214d015501588145e16701528153e1560142614a2153a15e0165a16b2175016dc1684176a15f015cc155a154415f4155015ac1466145e1500168016ce16aa171a178e 23874007 24354157 30940309910840275 30952063187504923 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk108 : Cover 24354157 24729893 30952063187504923 30961083642480470 :=
  chunkCertificate 95 0xb940bb60be20cf00cb60c900d020daa0e1c0dce0db00de40d200e000ee00f4a0ff0106e11921238111c11dc112210d4112210e60fa2107a1162119410d611b6111810840ff00fba0fce0f720f820ea00f7a10420efc0fd60efc0e200e640faa0fb40fc41028102a0fae104c105c0fa00f9c101c102a105610140f0c103a107210fe11f4107610e610ec0f880f380f420e6e0e400e9a0d5c0e3a0e160d880cba0d720dfe0dac0dce0e500e6a0e5e0ec40f120f1e104c0f78101a0f060f3c0e7a 24354157 24729893 30952063187504923 30961083642480470 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk109 : Cover 24729893 25105699 30961083642480470 30969917477473846 :=
  chunkCertificate 95 0xf240fc0106a10500ff40fc0104410a0112e111010fc115a11ee12101274121810ea10ec0f200f240f1e0f360ee8101210bc115810640fea10920f480e7a0fec10981114117c121411ac125211f0117c11641114116c10f8101e0f360f3c0f680fb40ed40f2a0f140f5e0f0e0d980dde0ef60f340f0e0e4a0f44109c1088105c0fac10440faa0f1e0eb60da60d380cae0d680eb20dda0d7e0c300bb80c920be20b680c140bac0bdc0cd00d800ec00e740d4c0df20d7e0d860d8e0dc20d4e0c08 24729893 25105699 30961083642480470 30969917477473846 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk110 : Cover 25105699 25625863 30969917477473846 30981896747476672 :=
  chunkCertificate 94 0x1784180a17301704167a163e162a16dc1728188417bc175817d8172016d6177c185818de199e189218781740172015f815f615ca161c178817f4185418e219b21936186e17bc18321650169616c2176c17bc1844188e180c1848174616ac15a0156c163a162616241728160a174a18c2175016b2158a15f417cc1726180617ca166a169014f0141c14f813d613d4136e12721254117c11dc12ae11e2111a121211ae12d211fe106e102e0ef80e4c0df20dca0db00d680d1a0dba0e240f40 25105699 25625863 30969917477473846 30981896747476672 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk111 : Cover 25625863 26147039 30981896747476672 30993710733520793 :=
  chunkCertificate 94 0x145c13a61422136e1452149a15ba15d814f2146c1452140815fe15ae14b213cc13aa14b414e213da140e14dc152a14f0148214941468137c13fe128e1350138c14c01548160015fe1548150013ba13c2133414b01478153a14cc15b414f2142a13d413b61546158014be1440149a143e141e12f61380148614d6145e15cc14d2159615b8169e164617161728166c15ce16f0161a17de181e17f21944178215ea172817c4185c18fa197018661a0219c81824173014dc160816181698183c 25625863 26147039 30981896747476672 30993710733520793 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk112 : Cover 26147039 26654413 30993710733520793 31004969332809391 :=
  chunkCertificate 95 0x123e11fa112e1230123a126612a412dc12f012ec1278119e110c10fc112e11ca12da11ce1176106a10e41140122411cc129a12b612ca135c142a1330127a11fe131013b0149a147414dc151a14d015c61552162e16541644155c138013921266126412de142e1466163e1702174616ec17ac17b4177a180c179c17fe172e16021682179a18161736175e16f017b21778180c17b218901972184418c0164e1478155814c61482157e16661664169615921548150c1428147c13ae13b214d6147c 26147039 26654413 30993710733520793 31004969332809391 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk113 : Cover 26654413 27122311 31004969332809391 31015149320636233 :=
  chunkCertificate 95 0x10e8106e109810740fa00f120fec0ece10dc117a119a1242131a12ba12d4130e13ba13621374130411d011a011d611f21226116411f811b4127c135012d812f8120412b411d612d81484136c142812e41320134c136612ce13e6136e145c13b813d8139e13b8142e143814ae15881506158c159015e41548162a158414dc1446156814f2155414d2155e16581690141e1512163e150614761404138a1356132211ee114c1080109811c4129012ac1296125610f0114c120e10de11661216117c 26654413 27122311 31004969332809391 31015149320636233 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk114 : Cover 27122311 27587407 31015149320636233 31025071243590662 :=
  chunkCertificate 95 0x1220135a140c13c2140e13b2144a13f813bc14c0150414881446147214b21560160e158814e8145414e6138e1398138a147e142c12f811dc11f2134612ba148c13f214e814a814ca14f8150615da157c158a167c14d61468141c14e414d6148214921590156014661474142212ea13fe12fc1370145c149413e6131a1200128c11be121812401206118a108c10fe116211481168121a105a10b211aa10260ff00f6c0ea80ebe0fa00fe00f420e340e3e0e7e0f0c0f88102c0ff0100a106810f0 27122311 27587407 31015149320636233 31025071243590662 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk115 : Cover 27587407 28033571 31025071243590662 31034439784003493 :=
  chunkCertificate 95 0x10740fde10501188117c127e130812f01210124a124611ba1102107a10ce11b211c4122c11e211a6125411dc1138124e11b811b8135612ce136813b614c2154a13e413aa14d2161e159016461542159414d613ac1474137a129812f6118011b811c01288128411be10b81158125410c2107e10ac11760e680f620f7e0ee80ff0113e140013d8149c12e81326133e143c13f013e212e41266132611d4111011ee11e411e01154105a107a1028111011fa11bc10f810920f2a0ed0104610a41210 27587407 28033571 31025071243590662 31034439784003493 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk116 : Cover 28033571 28463437 31034439784003493 31043300941338168 :=
  chunkCertificate 95 0x121a11e0114e10b6106811ec12d4122a1216130813da128411c011501184119812bc128e115e10941116116411740fe010e00f6a0f8c0f2a0e220e020efa0df80e2e0e340ed20ed60f940f320f940fa40ff011dc112e104210b2113211ac126c12781172116a11581258126211d4136214ac133812fc140a158c14ce14ba1350123c11c212bc122a121e10ae10dc1164125a132a132813381332124612921282116a10d411a211b811da11c0129a1242131412cc12c811500f7410300f140eca 28033571 28463437 31034439784003493 31043300941338168 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk117 : Cover 28463437 28883093 31043300941338168 31051821325233417 :=
  chunkCertificate 95 0x12ac134412d413bc122213b013a0148214c4141413d413fa14d61510134a1326120c113a122c12be129c127e12b012ae126010c6103410800fba0fde1096110c10fc118e1148118611c4111011d210900ff20e5c0de60f2c0f960fa20f900f6a0fd20f6c0f080f5e0e9c0f540fe210020f420f74101e10fe10d010b610ae117e0fd60ed80fa00fe010e010ce10e0102410a410380ffe0ff610721116102610aa0fa40fac0f140ef20f200f480f060f48105411101298133013b8134e11f412c6 28463437 28883093 31043300941338168 31051821325233417 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk118 : Cover 28883093 29399113 31051821325233417 31062120956952521 :=
  chunkCertificate 95 0x135613d012d61278118811be136a128e11c612fa146a14e415b414a61608157815e415cc153415ea1650169218d4190e18c418ea19d419da1a4819d2193417e616e015f816e0168016e418861744172e17661794158a15f015c615b415c6154014a2151e1446150414c614f214b814d614d814e015e01596149a156c14c8138e13a813401326138a13f413aa13fc143613cc13ee13ea13ce14e81488143614c413ba12e013841490129a117c11d211f8117e12b4143412b81340139613ce1382 28883093 29399113 31051821325233417 31062120956952521 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk119 : Cover 29399113 29923303 31062120956952521 31072386911060165 :=
  chunkCertificate 89 0x147c156814dc14ce13e6137414ac145a15a815c61528166e17961798195219c2192c199019a0198c191a180a184218a41750174017fc16f6154215b014741334123a127812da135613f615a415c61564160e16b617ba16a215d4170a1702177017e4171a1884179416bc170c17d617b816ec173e188618b8183818581860175a172c174215fa1748176a1840180818ae17fe17841752175c183618cc186018c617d6176416e016a0174c162615e4144013f6137a 29399113 29923303 31062120956952521 31072386911060165 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk120 : Cover 29923303 30273049 31072386911060165 31079172905331909 :=
  chunkCertificate 95 0xcd80c8c0c120c640c4e0cf60cce0bc20b720b580baa0bcc0c2a0c100b900b280c1e0bf40ba60d360c620c9a0cf00c540d020db60db00d160d900dee0d780d880dea0dec0d520c5e0cbc0c2a0bb20b6e0b9a0d940d000d260d3e0e2e0ede0e380f120e760e360e680d320de80cbe0c600c0e0cb80cf80ed60ebe0eb00ed60f260eee10260fbe0ea20f0c0ec40efe0e720eec0f3e0eec0eb80fd2100e105e109c10c210ee10c011d2115e11761198128012d8120a110a111811f813641462151e 29923303 30273049 31072386911060165 31079172905331909 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk121 : Cover 30273049 30549271 31079172905331909 31084448671404880 :=
  chunkCertificate 95 0xbd80bec0c180c1a0d480eb20e5a0db40d9e0d4a0eae0f180f340ede0e560d8e0d7e0dd00e820d920dce0d720df20e5e0dfe0dc80e8e0e7e0dea0d020dc80c320b7a0b240b740a760a3608ca0968087a081c07d008260800082208aa099c08d0090c09e00970097809ba08be09e00a6e0a680ade0a06091a09c6099c08b2093808d6085009240a0208f0092a094c089408a608ca0942096009860a060ae00b160bc40aac0b280bec0b5e0b7c0a740b400b100c120c5c0c9c0b820bdc0ce40c6a 30273049 30549271 31079172905331909 31084448671404880 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk122 : Cover 30549271 30758909 31084448671404880 31088435456192386 :=
  chunkCertificate 95 0x7c2082607bc083008340774076206ea072c06b8063206fc0730070e07a4079206fe06ba075a0758076c078c089607f806ba073e07900716069406ba06d206a2073a06ee06e606f4065a06ae065c06a6073a070e068e06ea06540624058a05c405ee05aa0638067c06a206e0066a0710074e077407ec0816082a0964096c097209ea0a440af20a860b0a0a0409a00a100ac80a060a4a0a880a8a0a6e0b360a3e09780a3c0a880bb00bcc0c240c700c560c940d400cd00d260d0e0e180cb20c8a 30549271 30758909 31084448671404880 31088435456192386 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk123 : Cover 30758909 30935731 31088435456192386 31091765082365450 :=
  chunkCertificate 95 0x6900630063e05bc05d606e406f0063e05ca053a052e04aa04fc057e0580051e04c6049a042404ce0566057c05c8059a05e805fa05d206280620064005d605be05e205ca064405a6062e065a05e8063006840684075c075c071c0732075006b40682067a0780083207b2083408c808c4089007c20780082c07ec07c807b20786075407b208620890099a08dc090c086607fe0960094c0992097c08a808ee08ce08f00a3c09ea089608bc086008c208a608f008b808a0083a089a083e0896084c 30758909 30935731 31088435456192386 31091765082365450 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk124 : Cover 30935731 31205231 31091765082365450 31096750843203020 :=
  chunkCertificate 95 0xf4610740fd20fc60f7a0f6a0f960e7e0eb60e400d760cfa0cba0cc80d000ca80ca80d040cc00d4e0d6a0d9c0dc40eca0e940ee00f860ff00eb00ea80e380e1e0d720df40c8a0ca80cc40dca0d020bf40c100c8c0d060c7e0afa0a7808fc09480912091c096c0a04092e08f40932095e08e409a20978091e096009ee095c09b80a680a740b2209d80a34098a0970091e084608c00912083e07b8075a06e406fe0798072606960730073a07840780071c06100648064e06ba066c06b4068c05e6 30935731 31205231 31091765082365450 31096750843203020 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk125 : Cover 31205231 31593517 31096750843203020 31103904601049357 :=
  chunkCertificate 95 0x114e11861142113e120c11fa120013a61566142015b0150a142813c4140e12f213b4132813b0124812ae1278118212281128108c10a40fd2105c103a0f420f9c0f780f6a0ed00f120e820e060e7c0eb60e1c0e580e7c0e100e360e8e0d7a0f100e6a0e900e340e880df60e4c0de00cec0d0e0c960d860d480cc60d260d640d7a0ef20e420d480cc00cb60d720e420dfc0f260e080d9e0d9a0e260fe00fac10fe111e108c104e100e104c0eca0ec40e1a0eee0fc60fc80ff40ffe0fea10180f62 31205231 31593517 31096750843203020 31103904601049357 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk126 : Cover 31593517 32017523 31103904601049357 31111623185861722 :=
  chunkCertificate 95 0x10f60f9810c2107e0fe610a2108210fe11500f9e0fa210c210cc10801134108010741188111c114e1162107c0f9410a6108c107810ee10a410b010de0fea0ef60e740f74103c0fb00fa00f9e0f48100c115410cc11b211cc1206118811941192122a12721322136213ce11c8127a12fc12c6132c13ec14161392125a11f8132e1234128612f612a011cc0fd810ea0f9610260ff2112e110e10980fd410c0122c12ba116211de1212118e12a8119e112811761188111212361210125611d61108 31593517 32017523 31103904601049357 31111623185861722 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk127 : Cover 32017523 32432929 31111623185861722 31119081725185628 :=
  chunkCertificate 95 0x107c0ea40f260fcc103c10e2106c0fb00f8a0ee21030112410de115a0ff40fb41014109e106411341068108410501032112e112410c2101a10aa10c6102c0ff010821132123811f212861198126c125a124e117012261158114a121e13ee143213d0123411fa11e2119410f4113a10b60ff00ff00fe40ff40f4e0fb40ea00eca0e7e0f160f1a0f16102610dc102c1006102e0ef40e5e0e56105611c412ae125c128210fe118411b211f412fc11e8127612721272123212701250121e12a210c2 32017523 32432929 31111623185861722 31119081725185628 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk128 : Cover 32432929 32778331 31119081725185628 31125211175669719 :=
  chunkCertificate 95 0xf0e0f540df20d540e460e540e440cbc0cac0d380d9a0d320cf00ce40d240c8a0cc00d820cfa0d0e0e040cec0cfa0ce00d620d5c0d980e200e460d820dc80c8e0cda0e820ece0ea00eee0e7e0d620cee0cd20ce00bdc0bbe0cc40ce60cb40d3c0cd80d580db60cac0c980bfe0cba0c3c0d220d840e3c0d980df20f2e0eac0f800f420f180f160e180df20da80ea20f3a0f560efe0f8a0efa0e9a0f560eda0efa0e400e040eea0e5c0e3c0e0a0ef40ff010c0102e0ffc109010f4115611de10de 32432929 32778331 31119081725185628 31125211175669719 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk129 : Cover 32778331 33144707 31125211175669719 31131626941433678 :=
  chunkCertificate 95 0x10320f54101e0eb40fcc0fb410600efa0f240f98106811321190107a1062109c10340fb2108010980f6e1084104a0f180ea20fa00edc0e9c0dc80dae0e0c0dba0d640cfa0c9c0c860d0c0cea0c4e0c920c580c140c7e0cb20cb40c860c1e0c6c0ccc0ca80cee0cd40e440e540e040e100f6c0e620f0c105c10ac113210260fc20f700f120f5c0fee0fd80ff010ee1114110c10c8107a10440ffc110410cc0fb40fc00ff210ae103e0eb20eac0e2e0de80e760e940d9c0d2c0d860ec00eb20e38 32778331 33144707 31125211175669719 31131626941433678 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk130 : Cover 33144707 33448409 31131626941433678 31136921829629839 :=
  chunkCertificate 95 0x9a2096609cc09ae0a1809860a240974099c09a009da0a300a3a08ac08be08d0095e098609900a2c0a2a09c209e20a0a092409a20a360b360ada0ad20b4e0bb80ae40ba20bf20c1e0bb80bb20bc60b0a0b800bf40c200bca0b680c8c0cb20ce40d440cda0c9a0cce0c540cde0e220c7e0c160cf00dac0dec0e740e8e0d740d100ca80d6e0d500dce0e560ee80f180f6e0f5a0f7e0eee0f940fce0eca0eb00f440ed00efa0e7a0e120de40e640e480ec80e5e0e1c0e8a0e380f540edc0ec40f98 33144707 33448409 31131626941433678 31136921829629839 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk131 : Cover 33448409 33730747 31136921829629839 31141760536171816 :=
  chunkCertificate 95 0xc2a0c800c360d000b660b860ba20c960cac0c660cd20d2c0c6e0d080cbe0d440d680d5c0c840c360bea0cc40cf00d500d520cca0d860d700df20d920d840db60c500cf60cfc0c040d340bc20bf00c100c080b520bda0c660bfa0bd20afc0a620a8e0a300a940a320b220a1e0a4c0a9c0bf60c460cc00c140c480d200ccc0c8a0c3c0c6c0c9c0b680a680ab00a800ad409d8095a09aa0a5c08fe09080858092e08f60a2609c40954089a08d00942093209b809800a1e0a6409ca0960094e0980 33448409 33730747 31136921829629839 31141760536171816 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk132 : Cover 33730747 33984043 31141760536171816 31146068706334951 :=
  chunkCertificate 95 0xdb20dc00d0a0cb20d820cd00cbc0d000d040c480b680ae60b780af00a4a09f20a00090e0976090e08ec092608be0934090008cc09d809be0980090008a008b8084c07e40858080a07c808880842090c090008bc0930098608d008fa08d6091609140988099009ec0a080994094408d0085c0980098e097a09a6097408c4085c087c0930099e0ab00b940bb60b8e0cd40bda0bba0b0e0a620ac809780a700ab00a3e0a9e0a720ab20b6a0a920b1a0b900b320c840c440ca60d4a0d8e0d120cae 33730747 33984043 31141760536171816 31146068706334951 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk133 : Cover 33984043 34464569 31146068706334951 31154104347334802 :=
  chunkCertificate 95 0x1b121af41c961bc01b441ab61b741a021a9c1b881b4e1b021bdc1be01b4619f21a721986177617ec177618a416b0165615ea158a15f6169815a015fc162c162c1652176815f61500161c154c149a140a142e145a14e614e4153614ca1476135013d412a212a611d0114e10fc10d410f811b210ac10ae0f2c0ff00fee0f7e0fa20fc2112610440f560f8a102010a40ff40fec0f5210200f500e940df80e020d3a0e400e8c0e040e4e0e3e0d920db80ce80c9e0d180d6e0d2c0d040dc80c9c0dde 33984043 34464569 31146068706334951 31154104347334802 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk134 : Cover 34464569 34987993 31154104347334802 31162782082151105 :=
  chunkCertificate 73 0x1c041a861ad01b1a1a281bfc1b721b821a661a6a1c921b761c461c301c701c9e1c4e1e0c1fc220ea20861f941f601df41db41d801e6e1f201f201eae20ee20861e121dc41c2c1c8e1dce1eae1df41dd81dd41e361da61d9a1ae81a88181818b01990186c184819141868187018ba192218e818ec1884188218f218a61830175a17ca18a0194a1a28199219fe1a5e19a61a2e1a40 34464569 34987993 31154104347334802 31162782082151105 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk135 : Cover 34987993 35505719 31162782082151105 31171228327195676 :=
  chunkCertificate 67 0x1da61dda1cce1ddc1d8e1c7c1b841b0c1c4a1bdc1c2c1b9c1adc1bf01b781d0c1d321eaa1eee1e721ecc1d0c1cde1d241d701d3a1d741f1a1ebc1e061edc1de81c981d2a1d221dd41e1e1e001e861ee81f621fe81fa41f721e8a1d601e5a1f421fb61fbc1f0a1edc1d9a1f6e1ff21f981ee61ec01eb21d821de81d7c1cce1ce81c7a1bf61ca21c6e 34987993 35505719 31162782082151105 31171228327195676 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk136 : Cover 35505719 36028477 31171228327195676 31179638959448386 :=
  chunkCertificate 68 0x1c081d421d881f0e1f06203a20d820622024203e1fb81f381fa2203a1ffa20461eea1ee21df61ddc1d821c441c381c2a1c401d6e1d701cc21c7a1ab81a781b521bda1c901c881d3e1bba1c2c1ddc1e021f6c1f0a1e0c1ccc1ca01c2c1c7a1c261c5c1d321cbc1dd61e0e1dec1da21e361e4c1e201d881d461c621c6e1bac1c621b9e1d341dd41e441dfa 35505719 36028477 31171228327195676 31179638959448386 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk137 : Cover 36028477 36547573 31179638959448386 31187857734787006 :=
  chunkCertificate 69 0x1bfc1b721c881c201ac81c401c141ab01ad81b3a1b781bba1cd61d021c6e1ca41d461cec1cf21bbc1cd81bc81ae01a4e199219fe1a881af219f21a4e1a081c381db81d1c1b001b901b841d281e841d1c1e081ed6202e20401f76210c21782116206621061ea61f021ec01dc41c3e1ce81d041ce41dac1c5c1e241dd81f061e021f661e241e601dbe1c021c08 36028477 36547573 31179638959448386 31187857734787006 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk138 : Cover 36547573 37065701 31187857734787006 31195917764541392 :=
  chunkCertificate 63 0x213c22d22198215222ce220e2274221c22482304236024ba24c424d424e8252025d0260a22fe22661ff4206a1f981f361fec20ae20801d0c1c561d501e961ee41e261d621d221df01e9620e22164203420fa209c1f741eee1e841e921d1a1cc81b541c741d8a1d041c421b7e1bfc1b2c1b761b141ab81b641d661e701cda1ba8 36547573 37065701 31187857734787006 31195917764541392 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk139 : Cover 37065701 37584133 31195917764541392 31203887998494839 :=
  chunkCertificate 64 0x20781ec01e301d881caa1cc61d001eb41d141e1a1f6c20b41fe02080226421e821bc227421821fdc20861e4e1e841f4a1fda205e1fc21fac203a2122219620ea212420b22148220c2066201c216420ca1ff21e141ed21eee1d3a1c3a1c601c201cf81cb21d7a1d1e1d021c6e1b481b421bb41c681d401e8a1f76211c220a21962178 37065701 37584133 31195917764541392 31203887998494839 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk140 : Cover 37584133 38105999 31203887998494839 31211792719619891 :=
  chunkCertificate 62 0x202821d21f501f56213621ac220e234e23e8233a220822422300242a222422a021642274229e221c21602188218a217e21e0220c2150215e1f7c1f061fc81f4420902190207020ac1f561f441f5c1eee1f981e961d701eb01e121e7c1ebc1e961fb61e0c1f9e1daa1d821efc1f321df01e7c1f921e0c1ebc20821f2a202e 37584133 38105999 31203887998494839 31211792719619891 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk141 : Cover 38105999 38623579 31211792719619891 31219531070284011 :=
  chunkCertificate 72 0x1cfe1cf21cbe1c0c1be61c7a1d221c621bd21b941b781bc819f0184818b4193a18d61a9c1b5e1a941adc1a7219c21a981a6018ea19181a721a701a561bfe1cc01b5a1b361a9c19901a181b181b6c1a5c19561962187e18ba194c1a1a188a198c19ca1b121c841bbc1c5a1bf81d341d6a1d441e5a1e0e1d201ddc1d4c1cac1c961e3e1e1820be20381f321ff81ff81f3e20f0 38105999 38623579 31211792719619891 31219531070284011 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk142 : Cover 38623579 39145087 31219531070284011 31227229473412731 :=
  chunkCertificate 83 0x16b816ba17ae16d4178217be1858174816741800180a1892187817dc185e17ee1742173418dc184e171c1772171c186c170a165c16aa16a415ca15ba14e413ce146e13e6139413c212dc13b015621674165616ce15a016da14f61602158416421616162616f6174018c21944185e1892194a18d017a0177618c819d21a6019681a6e1aca195c19ec19a41afa1b561b161afa1cb21d981d3a1d8e1f1c1e5a1e101dc01e1c1e001da6 38623579 39145087 31219531070284011 31227229473412731 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk143 : Cover 39145087 39579373 31227229473412731 31233565344008850 :=
  chunkCertificate 95 0xf681002102a0f860f120e0a0e0e0e580e820da40e940f560e800e8a0d720c380c720d9c0ee20f980fee0fe410920fd20f4e10f8115e112a1062116e109e0fea0fea10020ffe10c810c210360f120fc00f0810000fa8109a10de118211e41122112811e210c8116a118810441062108c0f8a0fd010b210ea0fb40f801000102610e210e410ec11c01270122a12ec1450153616fa173417221716157214ee15a215f0156c1666176417e2176a1752172216dc16ec17c215d214f015dc162016a4 39145087 39579373 31227229473412731 31233565344008850 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk144 : Cover 39579373 39877511 31233565344008850 31237859833384637 :=
  chunkCertificate 95 0xdcc0c600d920d200cf20d2c0d8c0d440ccc0d5c0d500d740e0e0d700d200db60e380cbc0c780ba60bdc0c100c000ba80c340b960b940b740b600bc40b460ca80cee0cd40d0c0c900c140cd00d820d140cbe0c9e0d1a0cba0cb40c8e0d0e0c780c080ba40bae0bac0b5e0978094009660aaa0a320ab00aa409f60a2209a609ae09e60a9e0a740a420b180bb20baa0b660b040a740a980a8a0b3c0b8e0ad20a6e0a340b3e0b360b340bd40bb40c360d020d980e820f420f8a0f540f100f360f42 39579373 39877511 31233565344008850 31237859833384637 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk145 : Cover 39877511 40297133 31237859833384637 31243831266258489 :=
  chunkCertificate 95 0xfdc0f020fc01042107610ea11ca12e6142c1454133813b0127612e413401306127a13001268124e11e2118e114a109a1162117c103a0f5a0f96101a113e10dc1170104e0fb010a810be102010841038111e114c11d01188111611f8139813e612b0131e13a613c612f2135012c61378123612c211aa12241116115810b8105610a4113411f81194120c1178111a104011da11a8117c11e8116e10f410a40f820e1c0e3a0e820e5a0dc60dce0d080dec0eac0e4c0eba0f7c0f3e0e9a0ed40e30 39877511 40297133 31237859833384637 31243831266258489 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk146 : Cover 40297133 40660717 31243831266258489 31248947869922211 :=
  chunkCertificate 95 0x12ec130c12d812ea13b0138612fc128011ee1228120e11b811b012241136120611d6113210c410140fe80ffe10120f600ebe0dee0d6e0dda0e160e6a0eca0dc20df80dde0e820efc0da80dc40cde0d860e5e0ed60e620f200f4c0e6c0e6a0e340e3a0ed60e940f460eee0ed00ef00e560ed80e4c0dce0e5e0e9e0e9a0d4a0cf80c0a0b900c240b100b8e0bec0c5c0dae0c260c780c640cd40d720d220cc40c560cf40d700dd40e220dc20ca20dae0d2c0d7a0d640ece0f320e2c0ed80ebe0fba 40297133 40660717 31243831266258489 31248947869922211 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk147 : Cover 40660717 41017099 31248947869922211 31253937341556981 :=
  chunkCertificate 95 0x10161036109a10020fe80e5e0ec60fbe101610da118610ce112811ae109210fe115c112a11041000112a10ae108c0fc80f120f600f5e0e700efc0dcc0d860bbe0b9c0b100a620a920b0e0a4a0a700b140aaa0af20b9a0b600c220b8a0a6e0a780ae00aec0aec0aca0bc80d700d800d380c8e0c860d480cd20c3c0bbe0b240c300bda0c860c3c0dea0d6e0de00e3c0e380ebe0e420e700e3a0f2a0eac0ef20eba0e5c0ebe101410ca1186121e134012521298136c1484137413601322131812f6 40660717 41017099 31248947869922211 31253937341556981 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk148 : Cover 41017099 41408179 31253937341556981 31259340384676071 :=
  chunkCertificate 95 0x128c11d4126c11fc10d210f411d410fa1150112810b20ff0107810340f4c0f140fae0fdc112210e611c6119410ea123c1164111810ae109a1128114a111e103e10b4105c10ac10860fb80f240f5a0ef60ec40f4e0dce0e1a0e2e0fc00f4a0f600e0e0d6e0d460d900da60e340e260f140ee00ecc0e200f5a0f6c0eb80de60e600e100f420eec0f600f1e0f080f220e180fb20f0e0f480f3c0e880f060fc6105a10e8104a10c2118c126c11061260123c1128107a10180ffc108e0eee0f480f94 41017099 41408179 31253937341556981 31259340384676071 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk149 : Cover 41408179 41907751 31259340384676071 31266171754499617 :=
  chunkCertificate 95 0x13a0142813a2140c143a131813da14a812e4130012181298129c1288129e137414b2141015221586151e166c150e170a1656163215d61694170817481684174e17f8171216a8169e173c15ee163a169016fe17ee173617b8179e17a018021944191418c0183a1742173216a615ba14e8151e151813c213d413fe12b2118a10cc10c211cc113a128813021364130812521274121210f61100114c116211d811e61266128a110a11480ff4109e11be118a11ca126c1252132213fe13fe12de126a 41408179 41907751 31259340384676071 31266171754499617 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk150 : Cover 41907751 42430643 31266171754499617 31273227819372178 :=
  chunkCertificate 87 0x157815b414ee14b0151e146c1404141612de12341238134e139213c81400146a14dc139e138a130414281354117812ca12fe124e13d214a0158c16a815ea1626170417161650163817ca191418361808180617fa188a196619a6187c188a18bc18fc18b218a419b61a521ab81c6c1b901b201a9e1a241a081b7e1b2c1bae1c2a1b981a7c1a4a1b4a1bac191a19741ae81a901b0a19981994183617e8167216b216ba173017f4169616ce166215601494 41907751 42430643 31266171754499617 31273227819372178 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk151 : Cover 42430643 42949013 31273227819372178 31280127042550339 :=
  chunkCertificate 93 0x18fc18f019361a961a4c1ab81a08196818fc178a171017341810156614d814d414e415fa15d214b2158613ec1356140414161518166c15aa15ee162016b215d815ee166a153c15d01646163e15f4150814f814ae146e15c615fe155e15f0152014d014081428135214c81706170e165616a414be158a16261602163a15dc16ee16001538153614521414137c137a154c14ae14b813021264131012d0126c13ac12ea137e12de1352138013c8145e1510158a15b414f4155416081544 42430643 42949013 31273227819372178 31280127042550339 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk152 : Cover 42949013 43467773 31280127042550339 31286950035359025 :=
  chunkCertificate 72 0x1abc1a3419d419921be61cb41a961b1c1ca01bb21b621b9c1b061bea1c9e1b3c1ae61bfe1cb61d741dc41ba41c781cb61dc01c7a1d741cc81cc21c021b481b2c1a941b481ab81afe1a5e1af01b521a9619c21b1219981a441c921b621c3e1b121b9a1bf21b3c1af21a881b3e1b8e1cf41dd41d821ec61e3e1c3c1cd01d981d7c1d301b701b261bb41c1e1c341b5e19e61a12 42949013 43467773 31280127042550339 31286950035359025 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk153 : Cover 43467773 43988827 31286950035359025 31293724841369177 :=
  chunkCertificate 72 0x1a341b321ba61c701d8e1e061fc22124221a2112210621341fec1f201e0e1cfe1db61f2c1ee61da61e3c1fcc1f221ea21e2a1d9a1e581db81df01d561ee41ddc1cb61dc01e121dee1e001de01cce1c081cda1ce61c641a981a9a1a4c19d0190219901946197e1766178c179015e216801584167a168817ac17401810189618f21932199018b6187218b819b61a881b301ae4 43467773 43988827 31286950035359025 31293724841369177 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk154 : Cover 43988827 44509813 31293724841369177 31300397064596143 :=
  chunkCertificate 67 0x1f0a1f4e20541e281d821e5a1d6c1ed61e2c1ed21e8e1dc61ea81f801f5c1f481ef81eb81dcc1de61e561e2a1db61d6c1d681cc41b641b981c0e1c421dc41e9020841f901fc41f001f5e1eca1cbe1e121ec420121eea1fba1f261f2820021f7c1faa1fa41e1e1e541d821d7a1bda1b241ba81c361bea1b381c2a1c6a1e2a1c7a1c1e1b241c5c1a94 43988827 44509813 31293724841369177 31300397064596143 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk155 : Cover 44509813 45031813 31300397064596143 31307023639963621 :=
  chunkCertificate 73 0x1c8e1b301abc1bba1ad81bc41b621aa61ad41a6c1a461af41c321c6c1b721c521b781b9c1b0a1ba41bb41b1e1ab81b941a781c2a1c621c4c1c381afa19e01aa019d8192218ba1866193819081798188c197a1a761a1c1a201a761ad21aec1a2e1ae41ad01c3e1cc21d7c1ca81aa61b5c1ba61c2c1c3a1b8e1a8e1b9e1bee1c981d121dc41eae1f121fce1f861eba1f561f4a2004 44509813 45031813 31300397064596143 31307023639963621 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk156 : Cover 45031813 45553657 31307023639963621 31313597852123448 :=
  chunkCertificate 94 0x108010ee0ee20e761032104811ac10e0116a11d211e211b611ca121811d010d010680fb40ec20f440fd21150103e113411ba125e12aa139c14b2160a155e14761466131812d213dc13d413421226130611e211d812ca12ba12f013c41522156e12fc13d414fe151417021716174816ba16f41846184a192618881824192e18d618ce1a881a981bba1c701c5a1c3a1a9a1b421c0c1bba1ae218da18e2193a181218f0187e19861902196e19001836168c16ca18a0180c18001b901b961c6e 45031813 45553657 31307023639963621 31313597852123448 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk157 : Cover 45553657 45934513 31313597852123448 31318327220553246 :=
  chunkCertificate 95 0xd980ca40c300d420e060dbc0daa0e4c0e4c0e5e0e620f561018103810b010ac101810f4108610c611b211221152115412de12dc127a118010e210b61158110e1244115c0ed60ed00e700d820d420d8c0cb00cca0d080d1a0da40db60e540ea60f641034111a10ce10680f2a0fc80f520f120f9c0ff00f780ff00f0c0eb20f960f500e7c0fa20f6610000ff00eee0f7a0fa00f500f1e0eca0e4c0f360ea00efa0e020eac0ede0f460fcc0f960ea60ef00fc4104a10d011fe11d810ba113a11b2 45553657 45934513 31313597852123448 31318327220553246 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk158 : Cover 45934513 46339459 31318327220553246 31323284434009013 :=
  chunkCertificate 95 0x12c2130c132613a4147c137c1482146e14d214da147013bc136811ae11f8119011ce1200116c123410d01098110e10c210c811240ffc10200f8e1082111a12c21252112e10e211d011fa12b21248126c124211a0126012bc11ce1164108e0ffc11380fe61012102e0f0a0ed80f580e8e0ea20e340e1c0e880eac0e020eea0eec0e720ec40f9a0fba104c107e0f860f280ec40e580e9a0ef0100e0ef80f540f0e0ffc103210a810220f960f820e700d380cd80d200d220d960cec0c7e0d0e0ce2 45934513 46339459 31318327220553246 31323284434009013 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk159 : Cover 46339459 46793323 31323284434009013 31328808621577855 :=
  chunkCertificate 95 0x115a115610bc100e1190126012b2118a11b8123a123c124812cc1296122c11ec112a10ba0f000fa80fce1044100c10ee108a10e0102c11341050111c11a0121a11bc1076105610e4114010a41176116612a012a81218135e147414a0138e14521516145a138013fe14981356121e127e121a12a812ac117c118810e0119413a6137a12c4138c13d013ce13f2154014ea14f814fa13b012fe1410133212c412bc134813c4136e13a4146413901308132c131c12f013ba14461376127013681362 46339459 46793323 31323284434009013 31328808621577855 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk160 : Cover 46793323 47215877 31328808621577855 31333899639141000 :=
  chunkCertificate 95 0x10980fba0fea109610da104c11f8115e11fc1258122012b412d611de122812b41298125a12ca137a144e14741376135a14cc15a61472159415501504146013f01238128a121211260f8c0fae103e103e0fa20ff6100810f20f900f040e9c0fe810ac1104106c1134108e1216117e10ec108a0faa0ff00fc60f5a10321074109210ea0fe40f680f9c0ec80df20eea0ee80fca110611b8115210ea10fe118a11b8116a110810f410fe10421008104c0ff0105610061050103e10040fae1086110e 46793323 47215877 31328808621577855 31333899639141000 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk161 : Cover 47215877 47667817 31333899639141000 31339271131967965 :=
  chunkCertificate 95 0x167c15f61506142c1490136212e41282141013a0128e129012ba12d41260128e12fc127e123212821208115c11ee115a11e811b2113a10e6117a1340127811ac11d411941170113611b612d413381362137e15c0151e14de140a147012961380134211f41208128211b81254127e113a115e106a10cc118a11b011ac127a131412e8135c12481124112210da11380ff0104a10d6106210c610f411201154128a1162122a11581116120c13341392138612cc12e8125a129e129a127a11821182 47215877 47667817 31333899639141000 31339271131967965 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk162 : Cover 47667817 48188269 31339271131967965 31345395429584416 :=
  chunkCertificate 86 0x1bba19fa1a621ac61b041a5a1a5c19c4194a197a1a3e19ac199e1a801b6e1bfc1c741ba81bcc1a6a194a193017e4171c1762181a1894193a18301780188017aa171015d2163a163016e0161a157815681536153614b8152213ee146a13da13561362137211ea13c814e81570155615d6167415d4173e16e816261738171216de187417ac17ee1654174816f2178e17d01716177015fc166615b01660168c176c158e166415ae160c164a17521698 47667817 48188269 31339271131967965 31345395429584416 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk163 : Cover 48188269 48707389 31345395429584416 31351442426519839 :=
  chunkCertificate 70 0x1e7e1da21da61d641e241d461ccc1f801eba1d821c321c221bea1bde1c1e1b4a1cfc1dc61eca1e0c1dbe1aae1b0a1b5019a81a1c1a8a1ae21c321c241d901e0c1d681d7e1f4e1e541e501d9e1c0e1b681b361a321b121ad61c0e1c501ce61bde1a8e1ad01b801b661c121b6c1c8c1ce81d101d4a1c461ca21d5a1e461ec81de81e181df21ca61aec1aa01a541bfa 48188269 48707389 31345395429584416 31351442426519839 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk164 : Cover 48707389 49224317 31351442426519839 31357408819232098 :=
  chunkCertificate 62 0x1d201d241dce1f68200621c621ca210220d62196216c21a0205820f01ffc1fc4204c215e209420401fc420a6217021aa213421241ff2201e1f481f701f6e1ed21f021eba1ef41f2820be20561f8c1f0a1ee41dda1eae1f8c208a1fd41f721e061dbe1d9c1f362136222c218422b023602284224420721ed21f561fcc1e48 48707389 49224317 31351442426519839 31357408819232098 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk165 : Cover 49224317 49746341 31357408819232098 31363379729422082 :=
  chunkCertificate 77 0x1768189c183017c4182a175217a217aa16b01706161a16f6177c15e616301620170a165c160814a8152e14e215981590157e15ea162616d41702178218ae189219ae194a1916196c18da18d61856182a19321936194a19ec1ac41cec1cc41c721bf61d001c141b6a1bda1cae1d041cc21d8a1d3e1d941db41ea01e001ece1fa21fc21ef61fb81fcc1f641e6c1e421e041ee61e781de61e6c1d3a1d30 49224317 49746341 31357408819232098 31363379729422082 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk166 : Cover 49746341 50268971 31363379729422082 31369268339998431 :=
  chunkCertificate 89 0x19c0198e19c61802173416b6183a17c41866180e17f218681860184c17a617461784165a158615ea16a415721480153c165e1698175816e417de17c4190017ca175a18ee18f617f016ce181217f41674165416b616f816c215681594157413c21408141c15121650162215c6159a157814fc149e1598151813de145414b01464136815d2165c16ec172216a616a2160e16b0171218be18381878170e162e15f016d216c8169e16ce16b6171c16ce169e15ec1662 49746341 50268971 31363379729422082 31369268339998431 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk167 : Cover 50268971 50790871 31369268339998431 31375108694617074 :=
  chunkCertificate 89 0x139e144614a213d41434138614581438143c15d216b6164a17021886170216b615b415ea1634171615b81622178616b6163e156815a6152c1666158014f214e8159c159015321516146014d615a01562152814c414a81644177c17b8169216061628170a1780180c177e17ec186e187e17ac17641896184c18c0187818ae1920195e19cc19ac191e184217fa1820177c178c16c8179a16da15b6157215fc15b2171816ae1772172817ac17be187018f2189418fe 50268971 50790871 31369268339998431 31375108694617074 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk168 : Cover 50790871 51313597 31375108694617074 31380857167150071 :=
  chunkCertificate 87 0x1ad61b661a5e1a581a1e190c190a188218fc199a194419b419ac1c4e1a6a1a101a3a19861ade19a219f81af618f41994194a19b0192417b21700171c17bc1838199819d81a581a90198c19ce1ab21a3419cc187e1838184018d417fe15d416ea1724165c181c174c184417881648171016e0167a161414ae15541422143a137e13ce153e151e149412fa135812e411d6113e1208120a125412b01266133e11fe12fe141c13d81548154215cc15561408 50790871 51313597 31375108694617074 31380857167150071 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk169 : Cover 51313597 51837421 31380857167150071 31386599458509208 :=
  chunkCertificate 87 0x1296132612d21380143c1498153215581668169a176e177017ac17ae17bc1778172e18b8196819b019d019c018ea1938191019e61930187818b617b017b41684171216c6176a15c21482147414b214ba146815aa15fc1510147c158c14b016aa17b4187e17f41894168816cc177c174217be18ba18e21a2e1a1819ce1ac2199a179e1784184e167e15ce14ce1560162615fc160214f615ba15c6160c179418ec192c197219c81a9a1b541aea19721a2e 51313597 51837421 31380857167150071 31386599458509208 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk170 : Cover 51837421 52340917 31386599458509208 31392020246477531 :=
  chunkCertificate 95 0x198019021776182618601978198218ca17f417ea15e8152c152215fc167c1596166614a614b814d0151a163e155414d41494144014641400147a161016381606147813b61426143a148213b8136613c413d213aa13e011841228129812ea1252115811361266127e140413f013ac157e1530147c14ce14d814ca153615a013b212f0149213e813d2132c13c4137e1340132413b2144c13bc13e013da12b8141c148a14b81402141814341372121a124013a614a4142212cc12c611de121010b0 51837421 52340917 31386599458509208 31392020246477531 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk171 : Cover 52340917 52861999 31392020246477531 31397597168476540 :=
  chunkCertificate 86 0x17b817a2171c174a1658161e1604166c16dc16e0177016c616a415ea15a21782175218fe184c17ea1786182617aa17ca167617b818421788182a176e182017021748165c166016e2147a14a815881724186a18aa17d41998190a19a41870197c18d6190a17be185a18ea196c18f6191618de1866178817921772179218e417f017941750171c176017461620174417d818521542157e16b0162215be16081562168c16f0160a168617a017da1806 52340917 52861999 31392020246477531 31397597168476540 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk172 : Cover 52861999 53381179 31397597168476540 31403096697416788 :=
  chunkCertificate 92 0x15d21532139612ec1296122a11e8125a126c135c141c123a122612a6128a126c12c213f8148c150815d014d0148a15b4159a15a815fe16f0169e15a213ec1664179a17d017d017c815e6158a1492145214c614d4152415f616f2176c16681746185a16c616e21632158e16141644160e1644179a17ca174c16861716167a1758182418c2175c178e16fa174a15d2162c173c17ac18c6175c183c17721804167a15901646161a16a8158616aa16cc16b6163e162615ea15bc157c 52861999 53381179 31397597168476540 31403096697416788 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk173 : Cover 53381179 53899319 31403096697416788 31408509787909311 :=
  chunkCertificate 76 0x1b181c861de01dc61ed21e161dca1f081d721d381c4c1aac1a501bfe1bcc1ada1c2e1b701b901afa1b361a161a7e1a6a1a821c0c1cd41b8c1b581b8a1ab819041a2c1b481ca41c321ddc1f681e2a1d181c481cf21bda1c8c1c1e1bd21a6c1a7a197019681a7c19981932194a18dc18a2191418d418be18fc177e177a1794165c15c215fc1638152e1434153e15ae1618160a157615c2158e169e 53381179 53899319 31403096697416788 31408509787909311 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk174 : Cover 53899319 54423181 31408509787909311 31413919297328157 :=
  chunkCertificate 70 0x237622d4223e215621be1fd61e961ee41fd41e041cee1e5e1eaa201c20b01e961f341f421f2c1e7220541fe41f321f561f381ec61dea1dda1c681ce81cc61c821b281a041a2219821a401a0e1a7c1aa81ba81a8e193c1a341b121bc61b321c681b761b6c1b661bf21bdc1a3a1b2a1a841a881a3e19a418f61a5e1aca1a881b901c821ce41b9c1b8019841b061b08 53899319 54423181 31408509787909311 31413919297328157 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk175 : Cover 54423181 54938579 31413919297328157 31419196414336555 :=
  chunkCertificate 58 0x28962954277627f22760267424d222e023d224102238224a2160210221de217c210c20cc224422ba22882220206421b4215820ba1fd81fa41dae1df41d9a1e7c1de81e481df01f6e215220a8211e2026218622ba2394224c21ac22a0205e2200225e2380249e23aa22b02366228623a021fc2152222c 54423181 54938579 31413919297328157 31419196414336555 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk176 : Cover 54938579 55461143 31419196414336555 31424526971447665 :=
  chunkCertificate 59 0x20f82138215a2104227c221422b622622212231c23f6230422202322231020ee22b021f6241e234622b021ca22142112200020881fa4208021fc211a21f0218e226e21a220b820ac219e202620a821001f721f2c1f2e1e961eca1f6420c8224a22fa22ec235c2306246624962428248a26462514243e26ac 54938579 55461143 31419196414336555 31424526971447665 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk177 : Cover 55461143 55982539 31424526971447665 31429769650708661 :=
  chunkCertificate 59 0x22762260239623b822302210209e210021b620a4201c20e81f2e1fe01f421f2c1e201f621f261eb41ffc1f92200a1f4a1c521d741e921ef01ffe2082213421e021d221a222922238227423b024f8248222dc241e2476255625e2267625d4242e2546271025ec243825502464232222be220221dc221621c0 55461143 55982539 31424526971447665 31429769650708661 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk178 : Cover 55982539 56503927 31429769650708661 31434965089365536 :=
  chunkCertificate 68 0x225021c6205e22be21ba22de225e212820b21f161f681eea1e101e5c1cf01cf81c801c561c081b8a1c461c681cfe1bd81b7e1a641aee1b4e1b041b301aa81b5a1d321c0a19b419e619e219e01a221a221944187218dc18c6196e1a961bde1bc61d341b881bb41c9a1cda1d8e1e601efc1f181ec81f78210621a2222221fa212a20b4217e211c209c20d4 55982539 56503927 31429769650708661 31434965089365536 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk179 : Cover 56503927 57026503 31434965089365536 31440139836051255 :=
  chunkCertificate 73 0x1aee1a7e1a4a19a61ace1aca1c461b6c1aee1926197817ca173618661a7c19ce18dc196e198219c01a581be41bae1b021a94195a18c017b21754170216e0167a173a180617c0185a17e0187a17d6185e192219f81ab819aa188a19a41a0a195019ba1a881a6a1b1a1d741e421f141f861ff4208e20e0215a20e21eda1f1a20a6225c216a22102062222e2260222621b6224a22c0 56503927 57026503 31434965089365536 31440139836051255 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk180 : Cover 57026503 57545821 31440139836051255 31445225061564148 :=
  chunkCertificate 84 0x16bc15ea169816f817fc167216c818ea1752186c18a818a4181c175817ac165c172a1540159615d815ea153c1532144014321452134413a41560149c144014a614e213361358131a14dc155e165e157e160616d0164e1586160816de18c219b619ae19e01908181a1a581b101a881a041b061b381a521b221a361a9a196819ea19821a2c19e6198019a418661968196818a21b1a1aca1a08191419a01aee1b281c7c1c261c0e1b761a70 57026503 57545821 31440139836051255 31445225061564148 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk181 : Cover 57545821 58068827 31445225061564148 31450270458992757 :=
  chunkCertificate 75 0x1d8e1ddc1db61ec21eb21f461f8c1eee1fc41fea1ebc1d7c1bd21cc01c581d1a1c581d141cf21c1a1c201c8c1c141c101b221d061c5c1cec1d9a1db01c5c1c4c1b181c061b801b4219e41b8a1a121bc41bae1b681b701af41be61a101ad41a4e19aa18f019cc19dc19d418c01842174017c8183c191418d418ee182617bc198217ce1842176c1632161a159c16ea166816ec170c166216ba 57545821 58068827 31445225061564148 31450270458992757 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk182 : Cover 58068827 58591349 31450270458992757 31455282986939824 :=
  chunkCertificate 68 0x1c621cd41cb61bb41c961d4e1daa1e5a1dcc1c801ca41e4e1ea01f8c1fa020141ec01e801e8a1f2c1e481d9a1d941d2e1d081bc21c2c1d9e1d0c1cd41ba81e221ec81ec41eaa1ee81fb61fa41e981cf21c861bc61d401d201d641de21eda1e461dee1d601dd01d681f041e2e1e3e1d881cfc1b381d1a1d101d7e1d981e6c1dba1b541c5c1be81cdc1bfc 58068827 58591349 31450270458992757 31455282986939824 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk183 : Cover 58591349 59111683 31455282986939824 31460228223440976 :=
  chunkCertificate 79 0x1b0e191e1a781a3e1a6c1b221b841a4218fc18a61772185819921acc1af21afa1b421a881a96191e19441aa819c818cc17e8165015b4159c15f6158817a216ea163e1616161e17041704165c163a16a417e6173017521762158a159e16621644179818f2199019e21b7219601ba21b621a281a161b821c8c1be01c441bbe1d2a1d081bf21bd61d581d5e1b961b0019c4198619181a821ad01b5c1bea1c0c1b7a 58591349 59111683 31455282986939824 31460228223440976 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk184 : Cover 59111683 59635549 31460228223440976 31465151261755078 :=
  chunkCertificate 65 0x1dae1da01e3a1eba2048207c2188210820d01f441eb21f561f5e1fb42012205220b020c4212a21a821a221a2207621002036207c1ffe22f623b221da217c1ffe1f4a1eae1f281d7c1d6e1efc1f161f901f021dc61e3c1fc81f6c21201ffc1e961ebc1efc1d501cd41d9a1cfa1c481a6c1af21baa1c141d741caa1d2e1d1c1b4a1a9a1bd0 59111683 59635549 31460228223440976 31465151261755078 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk185 : Cover 59635549 60155867 31465151261755078 31469991211104061 :=
  chunkCertificate 63 0x225622de223a229223ac218e20c620da21741fea1ff4207020bc203a20581f221e8e1fd41fce211e212c21a220261f98203c1f2c1f8c1e901e401e061e621d701e101de21e2c1d381c341bb81c521dc81e5a1e681ec41ee01e841f361ef6205820a22238216a227420de1fd81f9a1ff220bc1fb01f5c201220041fb41f401f66 59635549 60155867 31465151261755078 31469991211104061 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk186 : Cover 60155867 60675421 31469991211104061 31474803414662771 :=
  chunkCertificate 64 0x1d121cb61d1a1c701c081c4e1cbc1d961f7a20be21301f8420a220d620a420cc1fa21fa61f8020621efe1f3c1dc01d6e1d421f7a1efc1f621f601e361d101bde1cca1d4c1c601d8e1e7e1f581eb41d641f5020801f5e1e401ea21fac1fec21ca219e22442178215a1fb01f2c1e761ee61fe0203a21ca228221b8223220ea20942166 60155867 60675421 31469991211104061 31474803414662771 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk187 : Cover 60675421 61197583 31474803414662771 31479581115851639 :=
  chunkCertificate 78 0x1e421d8e1e201e1e1dd61c601a3a1a761a341a2219a0196c1a461b4419b01894184217a8188a179a18241740176a17e815ea1594166217ae176a179a178e185818721872186e186a18d8190219be198c1848181c18561914188a186a1818191c187e183018ee17ac164c15dc179c1770188e18da19861a2c1b741b3c1c141be41b4c1aea1b6a1b0c1ad61c221d401de01dd01f0e1dd01ea81db81cc41ca8 60675421 61197583 31474803414662771 31479581115851639 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk188 : Cover 61197583 61715411 31479581115851639 31484260724712441 :=
  chunkCertificate 59 0x2664258c25b024b223e424c6252025d224ae24bc23e6240e251223fa23f6227423da22622204227a2106226622a620e02066205e218e211e21a221ba2328241e239023e822a4219a21a2217a22aa228a2262222e224e20ac2034202820361eb41d561d961cf61e481d041e0e1ce01d861dac1cce1dba1d98 61197583 61715411 31479581115851639 31484260724712441 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk189 : Cover 61715411 62232967 31484260724712441 31488925276287615 :=
  chunkCertificate 55 0x221424362438230a20fa2298224221cc21d2201c1e0c1f1020f8220e21ba2214234823fa24e424a2259226d6241023d6250e2394242425a42570243624fa247a23ce25222632274225be24c02404249c2406249224fc254225e625d6275a26b626b2253e257c245a23d024de24ee268a 61715411 62232967 31484260724712441 31488925276287615 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk190 : Cover 62232967 62748689 31488925276287615 31493514612262241 :=
  chunkCertificate 55 0x25bc267025f82652274e26f828762796272e27ec27cc27ba270425b6265e269627d827a2269223d023cc2272214e225621d8224a233c22b4212a21f62180227a211821de222a2130229a22c0226221c221e81f701f481ffe2090221a21ca228c2348254224aa248e254a24da238023b8 62232967 62748689 31488925276287615 31493514612262241 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk191 : Cover 62748689 63271531 31493514612262241 31498139764438099 :=
  chunkCertificate 54 0x23b824ae24aa2532251e252624f826082658262225fe27c828082760265c26e82670252e248a24ae2440257c27dc26de2632240c24e6258025a2244223ae23c2237222ea239a240e239222b223102596262e256225b2257224ae25d0241c248624d62450238e24222490254a2732 62748689 63271531 31493514612262241 31498139764438099 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk192 : Cover 63271531 63788503 31498139764438099 31502672430572497 :=
  chunkCertificate 55 0x222e23e8228023aa239c240024a82598260e23d624aa226e23142480233823cc23e623ee23c622de221022d222f221de228822a2222e2314233625842544233c225c22ba21c6224a22ce22a622ec24d62576250c2550245a253e264e272e27f027fe276a26de254e237e249023c42554 63271531 63788503 31498139764438099 31502672430572497 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk193 : Cover 63788503 64307801 31502672430572497 31507197198802670 :=
  chunkCertificate 67 0x1bd81afa1b8e1c761e101e8c1df81f7a1efe1f0c1e261d141c381cd41d241db21daa1ffe1e621bf61c2c1b641c461d561d6a1d8e1d1e1c721d241d6a1d981e2a1f4c1e961e781f721f9a1f081ecc1f241d6a1dd61dfc1d381c981c5c1cf21da81ca21c281c921c0c1d101d9a1dae1d341d8e1ec01f74203e1f861ed21ec820861f9a1f861f1e213c 63788503 64307801 31502672430572497 31507197198802670 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk194 : Cover 64307801 64831219 31507197198802670 31511680166601443 :=
  chunkCertificate 63 0x271a277627e0276626402830270624a8255e258022fc22ec2324224e23a8226e225023aa2364238423fa225424ea223821f821242094208e1f741e4c1d781df41d401c541c681d1e1ccc1e9e1d201d461d941c281bdc1baa1c181bce1b601c481b301a841b1e1b301ce01c0c1cd61de61d461cfe1c5c1c6a1ccc1d5e1ce81d1c 64307801 64831219 31507197198802670 31511680166601443 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk195 : Cover 64831219 65352809 31511680166601443 31516132956301904 :=
  chunkCertificate 50 0x27b2285628ee291a29182916290a2aa62c102b642a52295a2b542b522a1c29ba29bc27ba27ce299428ec26ac26b825f82628256e250824ee255c24f823462514263a271e26f22828277227242866280a272e279c278c26d626c4282428fa29b028d427862602 64831219 65352809 31511680166601443 31516132956301904 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk196 : Cover 65352809 65874559 31516132956301904 31520550489555035 :=
  chunkCertificate 51 0x2496266025b0274e274e270426de27d8290e27ae282c27cc267626ea26c82738267a24ec26c4266e279027aa29762938284628f2281a28d226ba277225ec25ae25b825aa2596248c248a233223b2235823be2408282c27822810280029822c182db42b0c2bda289a 65352809 65874559 31516132956301904 31520550489555035 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk197 : Cover 65874559 66393931 31520550489555035 31524939724005223 :=
  chunkCertificate 62 0x1790178c1a361b521b621ae81bee1a881a181a801ab41bea1ada1d101f7a1ffe1f521fde1f821d981d5e1d2a1dfe1ebc1e4e1f6c1f701e642066209e2084232223a621ba21b8208a20ac20d420a61f70213020b6203a204e20fa22722252236822ca21d0230a22fe248a25be26a626b62648254425e0264426ca279c27e4 65874559 66393931 31520550489555035 31524939724005223 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk198 : Cover 66393931 66911417 31524939724005223 31529241752410682 :=
  chunkCertificate 79 0x1b2e19921802181019a0191218ec19f61a9c1a441bf21b6c1ae6196219ce19b0196e18b4191a18d418d818fa1914190e189818461860184e187217e8172216ec16da167c162616e41794187217c01918187a199018ec18fc191a189018661812193219261bae1b041afc1a621ad21a9a1a2e195c1a1018a218ee1952192419441a6a1b961a6a1ac01a6a1b361a0e1ac61a16199e195c1a7418fe181218dc17f4 66393931 66911417 31524939724005223 31529241752410682 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk199 : Cover 66911417 67434013 31529241752410682 31533567760268942 :=
  chunkCertificate 76 0x16c8175217d2163e170417f818381864181e18f8193c1812181218de19a417821638175a174a170616d81964193c19b018b61af41b661b8a1afe1b001c821bf01c1e1c341b5a1a8e1c7e1c861c8e1caa1d581e241e1e1f721d821bf21c8a1cb01a181aec1c161c5a1c0e1bc61bd81b5c1b781aaa1b201cc61b781b441a9a1a881ada1a9c1c361b301b721b201b3a1ab41a321a281a601b121b5a 66911417 67434013 31529241752410682 31533567760268942 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk200 : Cover 67434013 67943773 31533567760268942 31537752369574601 :=
  chunkCertificate 95 0x12fe131a13b012e2132212dc13d6146a14c4150414ee146015fa15da148c150813ce14b615bc160c159e15a0157e15661506153814fa157c15861488153615dc14be123e134812e612f4124212081392138c137a145e13ec148615da15b4154614ea159614dc14581494152415ca15c0159214d0160016ce160a14c8141c138214d413b6121a137413ba13ca138a156615861554150c1554145e1582163a14401570156c140a158414fa150c150c15a414d615d215541524154816c616f216fe 67434013 67943773 31533567760268942 31537752369574601 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk201 : Cover 67943773 68448517 31537752369574601 31541841503905160 :=
  chunkCertificate 95 0x19bc17ae17261626161615461610165016ba17ae1806172c17cc1774158015f01530157015ea15c0157215ce1576141013e0133a13621470144a143c149814e81296134a145213c8138614a21408140014ee14801484153614be158815ba165c16d01506153a155a149a14f4151a153014aa1404137a13fe150e14e615aa14ce157212bc138a13d013c214b612c6116a12fe143a127614b4146413c0136a138a135c128413261394131812f612501228131012d611a6112a11ac11e011e2137a 67943773 68448517 31537752369574601 31541841503905160 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk202 : Cover 68448517 68972269 31541841503905160 31546060287183449 :=
  chunkCertificate 83 0x1c441b9e1bfc1c021bf01bba1a3e1ae21a101a8218ec18d8189c19a219d419aa1a961b6a1b121ad81c001ca61bd01b1a199818a217fe19be185a18281874192419e218c618a217a416ec17ca170416dc18cc186c180c191417b81806161e16e21746185818d2183e187e18421774182016d816fa163c16fa1654164c175216a2180818f41766180418441564151e15fe1564146c150014681508152e1566168616161662174a1824 68448517 68972269 31541841503905160 31546060287183449 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk203 : Cover 68972269 69491729 31546060287183449 31550225121993520 :=
  chunkCertificate 73 0x180c18dc17ca17ee17d6185a18721890197a1ae21aea198018c4197a19621ac41c341cf01d0c1c841cca1d561f321e6c1f3e1f561f861f04200e1ffe1ff8214e20461ee41fd61eea1d681c2c1c681c501c201c8e1c361bf21b701c9a1c1a1b581a04190219d01af41b461b801a801adc19b81a40199c1a1819c0196a19aa1ac81ad219c218dc177017ae190e19741a921a7c1b6c 68972269 69491729 31546060287183449 31550225121993520 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk204 : Cover 69491729 70014569 31550225121993520 31554372957150390 :=
  chunkCertificate 94 0x193c1a54191a19b41982198c183c17e816b4168015121554163e164615b2166215ec1560161a171a15aa14b614fc14a0141014d61504140412c21270135e128412d01352145e14dc14f41362139012bc126412f8119e1334126a12e012c012d2125e154214a01536144c146a13dc143413e0133c13a414b8158c149e14701670153a158015de162a163a16fe16da1774166a169016f816ca16a416ae15a81392152c14ca14aa1620167a174817f4165a1776185617c2187e17d6180e1902 69491729 70014569 31550225121993520 31554372957150390 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk205 : Cover 70014569 70535173 31554372957150390 31558482113339635 :=
  chunkCertificate 85 0x14b8136a150013fc1406123612761236121812bc141014da14e815bc178e15b4156c13f6144013fe159c157416061692162817141856180418ba171c1742170816ee175017be18781770176a173a171015e0172e16cc171818e21926198818d8180a1880184e19121a3419b01b4e1c3e1b4219a0188e18c618f617f619f81aec1b901a6c19b41a301a321a2818a4198c18a618f01a7c1aba1b0419d4193e1968199a1914197a19bc194218c8 70014569 70535173 31554372957150390 31558482113339635 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk206 : Cover 70535173 71055377 31558482113339635 31562532127215244 :=
  chunkCertificate 85 0x1c481c3a1ab219b4192e190e1a081b181a7219e01a0a19c8190619da1a1819fe1a2219a21ad01b901b601c621b0c19aa1b8c1b8819c419d419da1ac21b121ba41a941bd21aec1ae81aea1a1c1a32198219681968182a16981578153c16661692153e15ba173a17a6178c186217e6179c165c160c169417941752167817e8180e166614d813f812ae121611a010e610c21134122413f2124412a0122c12ac13be13c812e81238130c13b6149a 70535173 71055377 31558482113339635 31562532127215244 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk207 : Cover 71055377 71576419 31562532127215244 31566585518717902 :=
  chunkCertificate 81 0x15b6149a14e2148e14c815b01578150c15121464155e1482161a168c164615a214141428158c157e15ca14c014b215d016d617d41752188418901a721a5c1b981b9c1b641b081a861bb01b301aa01be81cb81ab21a6419c81a041a401abc1a6c196619a019961ac01ac21a4c196e18c819861ac81af61b2e1ab21b241bf61d0a1ad619fa19b618c01746184c18f21a8e1b001c2a19e219c01a881a361a8c1b6e1c2c1c02 71055377 71576419 31562532127215244 31566585518717902 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk208 : Cover 71576419 72100297 31566585518717902 31570614282208650 :=
  chunkCertificate 86 0x16f216e8188e186e191e187e1a3618f419981ac01ad41bda1afe1a7e1bdc1bcc1baa1a56197419381a4e196818a218c6194a1774167018a618ea18c218de196e19c218fa187219081a361920192a1a4c1acc1aa419c41a6a1af21b141c7a1b8a1bb21b86188a1728168a149615f416a4170616861726161616e014f213b8139012fe13c813ce147413f8132e132a13ce13b613c8149a13e8128e12601278124812c212be1388134214be14ea1516 71576419 72100297 31566585518717902 31570614282208650 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk209 : Cover 72100297 72527359 31570614282208650 31573885763123281 :=
  chunkCertificate 95 0x12c012de12c0136a125a12de12d211a4112a11e812121168107a114e11a610f8102a0f8c0fc0104a1014101810580ff60ea60e4c0f9a0e360f6a0ee20f3e0fee0ff00f360fec0f7c10920f9e0eb00e0c0eb00faa0f7c0e760ebe0e760dfa0e8e0ee60e480da20ede0fd00ea80ece0dac0ec20fa20fc210bc10c210c61190115210ea1164118e117612021236117610a21068109e1182111c1116135c125c149e143c14b615fe1596172216ba15e0156a16aa177016b816b41784179e179c174a 72100297 72527359 31570614282208650 31573885763123281 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk210 : Cover 72527359 72966967 31573885763123281 31577228578820813 :=
  chunkCertificate 95 0x10441058111010b00fba0fbe10881102109810b610ac10d80ff8104e10a610ea1172124c10f210c41158128a11b2115211b610be10a410e61242122a12b21266123e11e8128e134013a414b815c6167a1626157814ca163c148e12a810fe11761232122a127c1232113211c411181186129213981308128a135c14ec13d0149e13b2133013f4135c137813b813561248120611921296120c120212de12a2107a10ec0f760f8c0f9c102a0f9e0f5a0d9c0d6a0f5a11681034110e1028108a11ca 72527359 72966967 31573885763123281 31577228578820813 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk211 : Cover 72966967 73391741 31577228578820813 31580432487802338 :=
  chunkCertificate 95 0x110811881284129012ce11fe12a2136a11a612361188123a1370130813121292130812a212d612f21482135414a8148e13f612ea1392143013f013e213f613f4139013ce13f4142813b0146a13cc13b8136813441416136c13e812b811b410c2119810d01090112410a41072107a10ce103e0f740efe0eca0f320eda0f860f300f7e0e760ea40ef60f100f420f180e840dfe0d900df20e160d920e540ea60f7e10120f8c0e620f500ffa0f680ee20f060e400fdc0fba0fc210720f78114010aa 72966967 73391741 31577228578820813 31580432487802338 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk212 : Cover 73391741 73852927 31580432487802338 31583886468136909 :=
  chunkCertificate 95 0x13221302130c1232115611de11ee12ba11fa128812381242120a11121236113a121e11f811f6117c109010c2123810ce1134111c10900f680fae0f460f9c102c0f960f720fd8104410d6115010b610ec1134115a11e6116a11fc12961270126e1170135c13181376142212b411c4120a113c110a10cc111e120a128a11f012d81302127013ee14d4148a150614c2152c16d4165a159017ac1656161a166415cc166215e2171016e815d8153614aa159e14c81596157214a613be12d0122a1298 73391741 73852927 31580432487802338 31583886468136909 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk213 : Cover 73852927 74364397 31583886468136909 31587682948068462 :=
  chunkCertificate 95 0x19681964197a1a521a46199019a019c81a8819c219ec1926193e18f0196019b618f61838184016e6177616ee15e2159c164017f418d218ae181618f617c41a00172e172817861694164217ba17fa1674166016e8182e193218ce17e01884165814d413ce137c13f0117c1292131412b8120c10f8118811d611b8118411aa10c41006112211dc1104106a0f5a0fac0ecc0ffa114612001182117e10560f960fc00fbe0f62105010a8107c103e10b010ba11481260124e126a118a120c119a11c2 73852927 74364397 31583886468136909 31587682948068462 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk214 : Cover 74364397 74884951 31587682948068462 31591525674497074 :=
  chunkCertificate 78 0x1c281b821be41ae819b619fe1842183c181a191a18b4187e18e2193418c6195c1a1619e619981a621b1e1b501a321a721ada1b3c1be41b201b9a1be01c021c1e1aae1960199e1a6a1b081abe19d4185817c4181e18901a881b741c481b8a1cd61cb61a741a78190819ae1ad81a3e19da19681a0a1ae41a0a17e81824183a1794177c16f2171618c8199018f818fc18281742177617f8189c183017b8189c 74364397 74884951 31587682948068462 31591525674497074 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk215 : Cover 74884951 75405881 31591525674497074 31595365965112408 :=
  chunkCertificate 83 0x12b813ec145a152e15861686152e15ba15b615d6162c15cc14dc15121554155415a4155e161a16a016141672174215be1628164a16f0167616b616ec169e171616a415dc1742197e18ba18d2197c19921974199219b41a661b9a1c021ab219d6193819c019fe1a8a19c01a8e1b3c1c021c1a1c981c561d8a1cd81cda1c4a1a8e1a4018381968191a1a92196e182a18c6190a17b618e01774179a17be18541832184217d418841a7c 74884951 75405881 31591525674497074 31595365965112408 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk216 : Cover 75405881 75876181 31595365965112408 31598799405507887 :=
  chunkCertificate 95 0xf501038109011ea115e116810fe10a4104c11ec11d012fe1306121810b2118c12001344120c11a61428147813e4141e142612ea128c129a15bc15fc15c414dc13681376131413b4138613821410143e14b414f213b0124e138014121390141614ac142414ce15c215de15fa15ce151815e813a6134e142813bc1550147413b6131a13f814ac14461370125a11d0107211b2118411e0115811fa13bc12e012e8131012ba1300128a11f4124e11fa1250116e11d812401250136814b6134412e6 75405881 75876181 31595365965112408 31598799405507887 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk217 : Cover 75876181 76228679 31598799405507887 31601352265077729 :=
  chunkCertificate 95 0xff60eec0e0c0e700e4c0ea60f160e8e0e520f060e600df20f520e9c0daa0d060df20e460ea00e2e0e180ee60dce0df40ed00eb60dee0eb60ed20f940df40e560e600fc40f960ec40eb80e460e220e400dc40e520e140e2a0db00d6e0dae0d9a0d200df60d5c0e060d720cb40d460ca60bea0ba60bb20c300ca20c3a0c720cc00cf20cb20d140d140d2c0d3e0e0a0e000db60ec80f800f040fcc0fde11ba116811341154103c0e6c0e520ed40f780f5a0f1a0fe810140f1a0f8810860f200ee0 75876181 76228679 31598799405507887 31601352265077729 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk218 : Cover 76228679 76730981 31601352265077729 31604951922377601 :=
  chunkCertificate 95 0x19e41af0197818f018fc1958195a196219fa1980184816f217041782171615d215d6176017ce17e816c2174c1650169415cc144a1302135213d2148a14ac1482161215961742166016e0172217e216d6146214de1510145813141370136e135a11a012d4121e113e11be11cc11e81282126e130e138013b01266121810f610a0113a11ec12c014341356142a146413f214ca14581432131a12e4130412121362132c12a61334122211a211c410cc10700fb41164113a11041140110211d61070 76228679 76730981 31601352265077729 31604951922377601 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk219 : Cover 76730981 77249713 31604951922377601 31608668497599843 :=
  chunkCertificate 81 0x1668152a1572157815aa160c15361518172215e0159c165416d0155e160816c816f217281802174417fc1854187218a8187017c0180c179418361878182e183e17b21686177a189e174a1686152c15ba15d8161217c018e2192e1a081892190818d61976199c1afa1bb41b4e1b0e1a861a9a198219a41a2e1ab61b321b521af61a801a821b0019c8199819ce1ad81cbc1bd21be81a9a1b4e1cac1cf81c7e1ca01afe1c0a 76730981 77249713 31604951922377601 31608668497599843 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk220 : Cover 77249713 77771819 31608668497599843 31612367217319416 :=
  chunkCertificate 79 0x1b721b821bd41a321a8819f81a8a1b8a1d281e461d8e1d3c1be41d501c861cf21d281b0e1a441a8a1b8a19e61a0219641a1617bc19561a181a7419b21a881a1619901968197019c619e019fa1a2019f41a02190a1a5219e61a761aca186a18c017fc172c185617a4192817bc17f6166c170c182a17a61794165c1686168c16bc177418b018fa18ec18de191e17461848186e17fa177a16ac178e190016d016de 77249713 77771819 31608668497599843 31612367217319416 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk221 : Cover 77771819 78290731 31612367217319416 31616022970979899 :=
  chunkCertificate 76 0x1d761d5e1bba1bae1b18197a1a78190e1812185218ec19021a021a0418a4182a17b017d018de19c21a5a19e418b018e4182e186819c0196819561bbc1b7e19de1a181a401a7418da195419221a681a781b1819ba19f41a501aee1aea19f81a221a1619f0195c19461a281a081844196c1992196819fa1a8c1b7a1c0e1bd61bc01bb61c861d741d421cc21ccc1bf81aee1b301bc01c121bda1bfc 77771819 78290731 31612367217319416 31616022970979899 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk222 : Cover 78290731 78813517 31616022970979899 31619682567485389 :=
  chunkCertificate 63 0x1e3c1d0c1d501d821e481fc21dc41e001d0a1f161f50212e20b821f22112214e21361f902148201e210a21aa20ce20581f861fc41f5c1ede1f381e8820d020b81fe820da2180228c224222022372244222a2236622fc21ae224a21a421d621261ef61e821d401df41e8c1e221e901dd01eea1f221f801f621d801d041c801db2 78290731 78813517 31616022970979899 31619682567485389 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk223 : Cover 78813517 79330117 31619682567485389 31623263507758715 :=
  chunkCertificate 60 0x24b6235c240e23f4229e2188214e215021421f1a1fe01fda20ca201a1ff220b81fee2086202220ee21b61f241fac203a20441f741e321e821fa01f9e207420ee214822462196221a22ba22bc2396230820d620f021a620c020b822782258220821d62240215e212620ac21822280232821021e641efe1edc1f6e 78813517 79330117 31619682567485389 31623263507758715 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk224 : Cover 79330117 79851097 31623263507758715 31626862968627159 :=
  chunkCertificate 59 0x23f6225623b823e222ce22f621ec224a230a22b023aa20d81fcc1fb61fc42178221a225622b620941f7a209a1e9c1f681f481fce216e22ae2210245822682114214822b4223421a02162228c219c202620d82164223a20622024214e213421b420a61fe2220c21cc23ca237e235e2466252a24e024d62454 79330117 79851097 31623263507758715 31626862968627159 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk225 : Cover 79851097 80373329 31626862968627159 31630441085957627 :=
  chunkCertificate 54 0x262c24ea2498236e23a8233e230a239422ec244e24e025ec25d225c227d8292e29462816288a285c27ba2678256e262c2526256a239e25fa25d225c826de286c2882277c280228bc285027d825ec24aa22062204216c219c230a23a022cc229422b022a420b22206229e22ac21b2 79851097 80373329 31626862968627159 31630441085957627 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk226 : Cover 80373329 80892667 31630441085957627 31633990264357271 :=
  chunkCertificate 57 0x1fb81edc1f321f621fb6219623ae22cc2190229822f82136230a22042238228422b22454255c25fe2650247e2460263425a0242a23b624c023be25a02544258023a0234423ba218a24b222a623b02346219e1fea20c42072217821dc229e227421f221cc23a623ee23522232234a23ca253824bc 80373329 80892667 31630441085957627 31633990264357271 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk227 : Cover 80892667 81416837 31633990264357271 31637553738097424 :=
  chunkCertificate 83 0x15f016c6182c17e8177c165c174417ae1852175818d818ba170a176418961814180618c6183c16e016ba1710159c158c14d613aa14a6149a15b414da17641716170c16f8163015da151e156a1586160e151e1624146c135014c214fa1472155215ea157e15c815f615721746177a178a17461842176e177c195819a81a4e1b3c1a9e1a7c18c81a461a461ba61dee1d541e001e1e1ff61ec61fb81f9c2070200a1e6c1fa61ffc1f6e 80892667 81416837 31633990264357271 31637553738097424 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk228 : Cover 81416837 81940009 31637553738097424 31641067405463653 :=
  chunkCertificate 89 0x172217001858184818081860174017641764194418dc18d4181c18a416ae173c17be1840193419da18c0192619f81a1018e417ca17b6191a176617e8170a16cc16b21866174a183e174c151815de17221566150c15b215fe18161776169217221706154e151e150615f61726168c181e16e8165c15b4166e176817641800171e164a1698177a173617341624155a1562153c14b01332128a13a0129a13881420133a13fe13f613f414c8148e150e15d6158c162c 81416837 81940009 31637553738097424 31641067405463653 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk229 : Cover 81940009 82462621 31641067405463653 31644549858059055 :=
  chunkCertificate 87 0x1aa21a62196219141a941b261ab81b541bca1a8e1b241ad01ad01ad81b00199e198a19e81abc1af41b601aea1c081c261b881bc61b901b501a3a1a1c19f2191418dc16ce17ac192618ae1794175a16bc1564143c143e15a814a01572153213bc12e4122e11b411fe12f01424151814dc138612ea1318135212841164122a13c2148c15a413d814be153613521404146414b614be145e150c155c1666159e177017ac174a183218a0176a171217fe1704 81940009 82462621 31641067405463653 31644549858059055 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk230 : Cover 82462621 82982441 31644549858059055 31648007205924709 :=
  chunkCertificate 85 0x14681562145c125a1314141c136813f813e613e613dc14d413fe13fe13a4144013c413f2139c1398123e12e41360130a135614dc14e015ba15981488154015c2175c1764169a17161768189e199e1b841a5c1a2219981a001918178417e21666171c170c1798169a1882187419f61aa21a521a1c1af219d41b7a1ad01bd01c7a1b381a521902195c18b81a2e19e21ada1b8a1acc1b601b481bd61c641b1e1c201c1e1c3a1a7a18f818721a3e 82462621 82982441 31644549858059055 31648007205924709 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk231 : Cover 82982441 83506147 31648007205924709 31651444914734343 :=
  chunkCertificate 81 0x1b621c061ba21d6c1d981d2e1ca01bdc1c9a1d2c1cd61c501c841c381d161d3a1cda1d101ca61cf01c981cca1ba61a961b541c1a1bf41b8019f21a921ae81bc81b541bac1c701bd61c881af21c221b181ae01ac41b121a28191a18d817c617821834175817ea1740184816d8178417f2168c17a21630166a1636151e159214f2141014ae15ac140a12fc1304120411d2112e123a137413ee13ce148e140813a0136e1452 82982441 83506147 31648007205924709 31651444914734343 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk232 : Cover 83506147 84029807 31651444914734343 31654885221471909 :=
  chunkCertificate 76 0x132413741494143c138413a0139c1374143a145213c21380139a134e13c414c414aa16281768178a184618e4191a1a9c1ab01a8a19cc1ab41b281b381b2a1ace1af01aec1cc81cc21ca01d4c1fc61e921d581bbe1c281cf01cdc1c421dc41e321f2c2032219c206c1fc21f7e1f801fca1fea20101f081c621b5c1a8e1b001b941ca01bb21d521c381d0c1d201c341d821d561d761c6e1c701bd6 83506147 84029807 31651444914734343 31654885221471909 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk233 : Cover 84029807 84551977 31654885221471909 31658264208046542 :=
  chunkCertificate 74 0x1c701b8a1b161aae1aaa1a4e195c17a0183c19ba19c81bb41bb01bac1b9c1d4e1eca1f281ede1dda1e801ed81d701cb01c981c4a1c5a1cc41dc21c521c4a1cd41c361d241d981eae1d3c1e401e001dd61c461d381dc01e221e201e121d501d341b801c9c1bcc1bf81b661aaa19fa1894199a18f0190019521a521a741b201a8c1952193218841744165214d414dc15ae1508141c1308 84029807 84551977 31654885221471909 31658264208046542 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk234 : Cover 84551977 85068509 31658264208046542 31661586464006506 :=
  chunkCertificate 62 0x24d826ce267c24c2260223a221be212c2140220221d820de22a82262229e23dc23102226220821b020081ffe1f281e9c1f0e1f6020601f061fe21ffe1e5a1dfe1db21da21f541ef01d821e501eea1ee21eb41ef01faa1e3620ae20101fea1f5820761fae1f4c1f441f681e8e1dae1cce1bd61d701d881c161b2a1b3c1cd8 84551977 85068509 31658264208046542 31661586464006506 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk235 : Cover 85068509 85588301 31661586464006506 31664927326302765 :=
  chunkCertificate 56 0x21ae221221a820c01f141f721e541ea41efa20ac20dc226821801f92214c217a1ffe202620c0220822e4231c2352248c24a625ca260a23b022d422f42590268e26ee277a279626882598248e26b82720283625a02638254626a02572241825202576249024fa26302548244e233c246025aa 85068509 85588301 31661586464006506 31664927326302765 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk236 : Cover 85588301 86109407 31664927326302765 31668252357730842 :=
  chunkCertificate 59 0x204c20401e9a1e442058229e215a2134224022c822c622fe234621c621c621b42204210422f821562136210420d6208a20fe21742220217022f422a42166221222b021de22a4216621d4231622a8227c229e226e21fc226e23ec2472247822b62258210c21902112215a21e422b021be21ea22fa233821da 85588301 86109407 31664927326302765 31668252357730842 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk237 : Cover 86109407 86630597 31668252357730842 31671555803905254 :=
  chunkCertificate 58 0x1f86214e22d2227c21a821d6210c1f801f6821021f981f481eb41fb0200622aa2266218621ee221421b6226822f0243c242625d8245c23b2238c24d223ba240c252a254023c823702316223e245023be2446254424f823ec259224cc23a221e823302370221e23782188222022162092212a1f941f56 86109407 86630597 31668252357730842 31671555803905254 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk238 : Cover 86630597 87153043 31671555803905254 31674838746540751 :=
  chunkCertificate 60 0x2354241824642426228021521f7a20101f801f5220c4207a20ba20a620522020217e229a22fe231621d822d223102282221220ac21b4204c20581fca206e1fe220fa2100225422c8224622802146219c208a20d6208e204a22ce210622ec21e0226021da21f6222021be21a421e82118221c212821321efa1e4a 86630597 87153043 31671555803905254 31674838746540751 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk239 : Cover 87153043 87668729 31674838746540751 31678062497358627 :=
  chunkCertificate 55 0x24f6258a259a25e424de243c24fc263a26cc24e425a82574252e256c25c82676263626e628e8277c26d8273626f2276827ac27f2281825c4237a225e22bc227e219e220821cc2146206a21f6219e2128200c211e21f620d621c0201620fe204221b2218020ce233c236421c621ba22f6 87153043 87668729 31674838746540751 31678062497358627 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk240 : Cover 87668729 88189417 31678062497358627 31681300448056450 :=
  chunkCertificate 53 0x248c235c2162229224a02534232022a02116211e2114205c21b0207a21b42394243623d8248426702532256023ac25ee27ba269e2670270826bc275a25d0271625ee280e27de28f027c02790287428e627f2294a282e28502902287427d82912283c279625ee26a0264a2738 87668729 88189417 31678062497358627 31681300448056450 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk241 : Cover 88189417 88706473 31681300448056450 31684492094937181 :=
  chunkCertificate 61 0x269a26de24342400243c239422e823bc237e25a225ee277c2864269227ae27c02714248223cc22c2227e20be20a01f521e701f801dd01d6c1d521c6c1bf21c481c861ec61eaa1edc1ef21fb61d561d4e1e1e1c561dc41c601ce81bcc1d161c841c4c1c021d521e041ce21c7a1cfc1d1c1f161f382170236c23922364 88189417 88706473 31681300448056450 31684492094937181 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk242 : Cover 88706473 89226253 31684492094937181 31687695459195843 :=
  chunkCertificate 59 0x1f561ef01ec81f54202a1ff21fd21eec200e213c221a221c2170207021322212223420ce21e0232222fe222a2186237a22e2210420101f381f4420a81ea61faa1fb61ea21f621e3c1fd6212e21e020ca21c4218a231e2286216c233e23d62390244024a42554260625c22602253825b8263e252223c8262e 88706473 89226253 31684492094937181 31687695459195843 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk243 : Cover 89226253 89744131 31687695459195843 31690836797009118 :=
  chunkCertificate 58 0x2bd42ace2ad62a9229fe287a27502928282c26da255823fa23f4254825f424f62526247224a826082294231c22d223fa237e22e422a4227c21f620dc220c21f020042126208c2024217c21a2201c20f4207c1ea41e481cf01d121d101ede1de21c841c6e1ca61d6a1ddc1ca41d381caa1d001e421e82 89226253 89744131 31687695459195843 31690836797009118 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk244 : Cover 89744131 90260861 31690836797009118 31693975363986670 :=
  chunkCertificate 44 0x295e28d429f42ac629c82990281827fc29062a5a2a602bd82b7a2c842d182b7a2bec2bb62d602f7a2d962ca22dd62ee62f482fd4311a30182fea2f582d0c2d662ce82ee02cfe2c762e4a2fd82faa30202e922f9e2eb82bfe2c7a 89744131 90260861 31690836797009118 31693975363986670 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk245 : Cover 90260861 90775513 31693975363986670 31697082496306194 :=
  chunkCertificate 51 0x26f6274c27f229f82852270027a0279e280829b62a30290627e42718268e260228d026f22672266e26182592271025e22404234c22b6249e23d6241023d02486254e26c6283c26d0260425c227302666267c23aa247e252e254226a2270627d22806289a299429c4 90260861 90775513 31693975363986670 31697082496306194 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk246 : Cover 90775513 91292171 31697082496306194 31700188036021130 :=
  chunkCertificate 52 0x21542158221423122334236e240e24ae2574251a25bc276027a62904287a284a26f6282028cc28502796265827ba26ac26c625d225882692274a26402742265624b4238a21c622ce225a24c025e8278827ec277c286a283627f628ce25d0267c26382774271e2724272e 90775513 91292171 31697082496306194 31700188036021130 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk247 : Cover 91292171 91809559 31700188036021130 31703269817081625 :=
  chunkCertificate 57 0x21f021e0220820d62152210620ba20be204c1f721f161f6c2196219e215421f6242224a422b024b22568238a243c23e225b626e22640256c234e250622ee24182580253c2388233a24cc24e625022500249224e2246623a023a62250221621ca22141fc2214e232e22b0225e21a21ff21ef42090 91292171 91809559 31700188036021130 31703269817081625 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk248 : Cover 91809559 92324723 31703269817081625 31706313569372772 :=
  chunkCertificate 52 0x26f427b426dc27122682268626782616265c25ce246c24a4250e23f425ae25a026d024542410235a244824e425b025ba23de251e2574263c26e0257a262a27d825c625da24c8259624b423d2264026562a06291e27ba269a28d226be269a27122654268e2694254823ee 91809559 92324723 31703269817081625 31706313569372772 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk249 : Cover 92324723 92842507 31706313569372772 31709366367115133 :=
  chunkCertificate 50 0x2454241823182458263c2614267e2736267c249a25562654255026ac263426c4281e290a298a27ee269c280e27e229782a222baa2864275827a82820292229c627a22796276a27aa27de278427fa27e4297029782aba284227de28dc29ee29dc29ee28fe2748 92324723 92842507 31706313569372772 31709366367115133 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk250 : Cover 92842507 93359561 31709366367115133 31712384147264079 :=
  chunkCertificate 47 0x2a482c0e2cfc2d9c2db82c642f122d942bf22c7c2c062b982cca2aee2af82b002c702c842c862d622e182bfa2cda2ccc2e862dbe2c702cd62d202bb42b322a32296e27602652262426142502240823ac23dc2422240c257c2592263a24582244 92842507 93359561 31709366367115133 31712384147264079 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk251 : Cover 93359561 93876641 31712384147264079 31715386031277424 :=
  chunkCertificate 44 0x2f38303630362fb82f482efe31723096304a2dfc2f282f702f34308e2fea2da62d9e2d242d3c2d602d462b8e2d642d442c022aae2c282af02b5c2a0228f029702a8c2c0e292a2a782afa2c662c5e2a3c2ba42a882a84291229a6 93359561 93876641 31712384147264079 31715386031277424 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk252 : Cover 93876641 94397389 31715386031277424 31718402091717368 :=
  chunkCertificate 46 0x2d2a2bca2d1e2cce2d362ca02a902a082bfe2a102b3a2bfc2a7a29fa29e829a62b082a422c5c2c342990287229f42a182a30296626b627d427d6287a28762a0a2ade2a7a2b8a2e942d6c2e122e3e2d7a2d3a2d122c182c1a2d182d7e2f00 93876641 94397389 31715386031277424 31718402091717368 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk253 : Cover 94397389 94913719 31718402091717368 31721385107180176 :=
  chunkCertificate 46 0x247e249625a025a4263a25bc274026de26c228622a4a2b7a2c262bd62d0c2d422b3c2d062d602d862bde2bb02c602caa2c0c2b802b962c2a2b0e2bf62d4e2dda2d482b0e2ab22ac22ac0293a2ca62c642c522cb02e822cac2d962cd62caa 94397389 94913719 31718402091717368 31721385107180176 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk254 : Cover 94913719 95432153 31721385107180176 31724352975247300 :=
  chunkCertificate 56 0x229e22922410249c2466258c251a27f62532250e25702322229823a0239e243623fc245824bc23e822fc2300220622fa23ee2478235625c425ce256024f025882592248423e2240a2486239e22ce22e822f221d623a222f620ac21062100212a20e220c620c22228212422d822022276242e 94913719 95432153 31721385107180176 31724352975247300 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk255 : Cover 95432153 95948557 31724352975247300 31727290374429681 :=
  chunkCertificate 58 0x221a2252229020c02178213422442234238c224c238e2416245424ea25522524266a25e225f0277e2610251425b2245e24e0251a232c2286224c2308230421e4225821fa225821d8220e20fa202c20461f2e1f961f9e1e381e001f0c1e741e401eb41f8c1f7c20fe1fa41f2e1fe622422294223c2174 95432153 95948557 31724352975247300 31727290374429681 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk256 : Cover 95948557 96471121 31727290374429681 31730239354757600 :=
  chunkCertificate 56 0x2628252825f623fa2432233824ae24f62576259c271e27c026c02628262c261625f826fa267026842622264626fe2768276a277a27782460241c220220be210820e023a624d4236822ca224e228023c422fa238023be234e230421ae203e2094212420581eb01e901e421f601e6620a821f4 95948557 96471121 31727290374429681 31730239354757600 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk257 : Cover 96471121 96988327 31730239354757600 31733152428789421 :=
  chunkCertificate 55 0x228c2184226a231623f4247c2570251224c625bc251c229e227a2346237a23b221ea1ff4213420ae21ee228c230a233c22f222aa231624e8235421ee217a202c216620e222ee2356224023e2230822d4237824962644272c261a270827002820286e293829962a1e27942568264826c2 96471121 96988327 31730239354757600 31733152428789421 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk258 : Cover 96988327 97506991 31733152428789421 31736053665887518 :=
  chunkCertificate 54 0x2184230c23d4233a24d226e8289a27542718267a27bc2796277e289e27e4292627d427f027ca2628273626b8274426ca26bc26a228022a102a66292a2788274e24a825022330230823a0237822662268204e217820ce210c21a221421fa01f9c20b421a220fe2156211c202821ba 96988327 97506991 31733152428789421 31736053665887518 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk259 : Cover 97506991 98031091 31736053665887518 31738973222838857 :=
  chunkCertificate 69 0x1d5e1ef61e961d461c741a701a481a9e19b21a34198c19f61a8a197217fa1a541b6c1c0e1caa1f6c1ea41e701d881d4e1e341c7a1b5c1b721ad61c481c7a1dd61ed41ddc1c9c1ef61f381e5c1d861d6c1dc21dae1e721f7e1f861f521e301f241f2c1c621d6a1d661e761e5c1ce41d541cf21d281d9e1da21c421d1e1d921df61f4e1ebc201420ba2100215e 97506991 98031091 31736053665887518 31738973222838857 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk260 : Cover 98031091 98554019 31738973222838857 31741863858950751 :=
  chunkCertificate 61 0x1d741c981d2e1dc61ec41fb81fea21d4214821241f841f741f6e1e54200421a2216e21e422482070203420d21fbc21ba225621d0219221a6230021cc21d820501fd4208a21942150226c228c217420e6223224002322232a24422356247e239621fa2214221021d0210620ea20441f9e1fc41f1e1ef81f5a208e1f92 98031091 98554019 31738973222838857 31741863858950751 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk261 : Cover 98554019 99074999 31741863858950751 31744717178959146 :=
  chunkCertificate 58 0x2506247a251e247e2772282628e22a762b6a2b842be82a402952282e279627a825182588243a2540242e249c23be22262444251e25ee249024cc259224fa232420c81ef220921fec1f9a1fc01fe21f781e681ee41d9a1bb21c141c9a1cb01dac1d261bb01d0e1cd61d941cc81c901c321d961cde1d36 98554019 99074999 31741863858950751 31744717178959146 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk262 : Cover 99074999 99594169 31744717178959146 31747545385930732 :=
  chunkCertificate 46 0x2c522bc22c122cca2ed82e742db42c042c122b7a2c1a2f582f5e2fa02de02d282d782b8e2b0c2d782b202be62cfc2e1a30242dbe2dbc2d8a2b922ac629c229b82b882aae296827c8273028002696261c2658283028642634268025402442 99074999 99594169 31744717178959146 31747545385930732 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private def chunk263 : Cover 99594169 100000000 31747545385930732 31749758385041889 :=
  chunkCertificate 38 0xd1327dc28da27f828c8291a2a722a662ae429b42b1e29542b062b942caa2b702c582bba2b922c102b0a2a1c2ae42a8a2ace27d82818297c297827de27b42742271025b6254c259824e827da29d4 99594169 100000000 31747545385930732 31749758385041889 (by decide +kernel)

private theorem chunk0j : Cover 22026 54941 25646506269274116 26518534641131712 := chunk0.join chunk1

private theorem chunk2j : Cover 54941 100981 26518534641131712 27060488958786661 := chunk2.join chunk3

private theorem chunk4j : Cover 100981 167017 27060488958786661 27487006714400976 := chunk4.join chunk5

private theorem chunk6j : Cover 167017 248167 27487006714400976 27811212651217836 := chunk6.join chunk7

private theorem chunk8j : Cover 248167 347057 27811212651217836 28077525692671867 := chunk8.join chunk9

private theorem chunk10j : Cover 347057 461639 28077525692671867 28297812772061199 := chunk10.join chunk11

private theorem chunk12j : Cover 461639 587579 28297812772061199 28481578845715367 := chunk12.join chunk13

private theorem chunk14j : Cover 587579 731909 28481578845715367 28645251673399946 := chunk14.join chunk15

private theorem chunk16j : Cover 731909 893261 28645251673399946 28791812539986266 := chunk16.join chunk17

private theorem chunk18j : Cover 893261 1086073 28791812539986266 28932826684127017 := chunk18.join chunk19

private theorem chunk20j : Cover 1086073 1273637 28932826684127017 29047237343579922 := chunk20.join chunk21

private theorem chunk22j : Cover 1273637 1481743 29047237343579922 29154123565174546 := chunk22.join chunk23

private theorem chunk24j : Cover 1481743 1688803 29154123565174546 29245632220731534 := chunk24.join chunk25

private theorem chunk26j : Cover 1688803 1956341 29245632220731534 29347827539014496 := chunk26.join chunk27

private theorem chunk28j : Cover 1956341 2177069 29347827539014496 29421324773633517 := chunk28.join chunk29

private theorem chunk30j : Cover 2177069 2454119 29421324773633517 29502820075693936 := chunk30.join chunk31

private theorem chunk32j : Cover 2454119 2808023 29502820075693936 29593927822798751 := chunk32.join chunk33

private theorem chunk34j : Cover 2808023 3146719 29593927822798751 29670305101732625 := chunk34.join chunk35

private theorem chunk36j : Cover 3146719 3382453 29670305101732625 29718603582507989 := chunk36.join chunk37

private theorem chunk38j : Cover 3382453 3678517 29718603582507989 29774135088609340 := chunk38.join chunk39

private theorem chunk40j : Cover 3678517 4028573 29774135088609340 29834052572425814 := chunk40.join chunk41

private theorem chunk42j : Cover 4028573 4428091 29834052572425814 29895987569969417 := chunk42.join chunk43

private theorem chunk44j : Cover 4428091 4849687 29895987569969417 29955262320586763 := chunk44.join chunk45

private theorem chunk46j : Cover 4849687 5160307 29955262320586763 29995605100440222 := chunk46.join chunk47

private theorem chunk48j : Cover 5160307 5463077 29995605100440222 30032480726956888 := chunk48.join chunk49

private theorem chunk50j : Cover 5463077 5931713 30032480726956888 30085255777783485 := chunk50.join chunk51

private theorem chunk52j : Cover 5931713 6449419 30085255777783485 30138649498671179 := chunk52.join chunk53

private theorem chunk54j : Cover 6449419 7003463 30138649498671179 30191206221211846 := chunk54.join chunk55

private theorem chunk56j : Cover 7003463 7374161 30191206221211846 30223874160421839 := chunk56.join chunk57

private theorem chunk58j : Cover 7374161 7881521 30223874160421839 30265843016623788 := chunk58.join chunk59

private theorem chunk60j : Cover 7881521 8463457 30265843016623788 30310506831332508 := chunk60.join chunk61

private theorem chunk62j : Cover 8463457 8945003 30310506831332508 30345234382234623 := chunk62.join chunk63

private theorem chunk64j : Cover 8945003 9435281 30345234382234623 30378453020967677 := chunk64.join chunk65

private theorem chunk66j : Cover 9435281 9977909 30378453020967677 30413163422030924 := chunk66.join chunk67

private theorem chunk68j : Cover 9977909 10712623 30413163422030924 30457217795210850 := chunk68.join chunk69

private theorem chunk70j : Cover 10712623 11288567 30457217795210850 30489492589555045 := chunk70.join chunk71

private theorem chunk72j : Cover 11288567 11870759 30489492589555045 30520424160992148 := chunk72.join chunk73

private theorem chunk74j : Cover 11870759 12391867 30520424160992148 30546796951229832 := chunk74.join chunk75

private theorem chunk76j : Cover 12391867 12805087 30546796951229832 30566890402768750 := chunk76.join chunk77

private theorem chunk78j : Cover 12805087 13285931 30566890402768750 30589292697621304 := chunk78.join chunk79

private theorem chunk80j : Cover 13285931 14004937 30589292697621304 30621345937590700 := chunk80.join chunk81

private theorem chunk82j : Cover 14004937 14714047 30621345937590700 30651330530703005 := chunk82.join chunk83

private theorem chunk84j : Cover 14714047 15504329 30651330530703005 30682930338178557 := chunk84.join chunk85

private theorem chunk86j : Cover 15504329 16347469 30682930338178557 30714867109718225 := chunk86.join chunk87

private theorem chunk88j : Cover 16347469 17204753 30714867109718225 30745615001322034 := chunk88.join chunk89

private theorem chunk90j : Cover 17204753 17805737 30745615001322034 30766256750631727 := chunk90.join chunk91

private theorem chunk92j : Cover 17805737 18414413 30766256750631727 30786371074074846 := chunk92.join chunk93

private theorem chunk94j : Cover 18414413 19119769 30786371074074846 30808775227606627 := chunk94.join chunk95

private theorem chunk96j : Cover 19119769 19931291 30808775227606627 30833544871934618 := chunk96.join chunk97

private theorem chunk98j : Cover 19931291 20725721 30833544871934618 30856776628464832 := chunk98.join chunk99

private theorem chunk100j : Cover 20725721 21607249 30856776628464832 30881450975908673 := chunk100.join chunk101

private theorem chunk102j : Cover 21607249 22400737 30881450975908673 30902749051561056 := chunk102.join chunk103

private theorem chunk104j : Cover 22400737 23381893 30902749051561056 30928086617634572 := chunk104.join chunk105

private theorem chunk106j : Cover 23381893 24354157 30928086617634572 30952063187504923 := chunk106.join chunk107

private theorem chunk108j : Cover 24354157 25105699 30952063187504923 30969917477473846 := chunk108.join chunk109

private theorem chunk110j : Cover 25105699 26147039 30969917477473846 30993710733520793 := chunk110.join chunk111

private theorem chunk112j : Cover 26147039 27122311 30993710733520793 31015149320636233 := chunk112.join chunk113

private theorem chunk114j : Cover 27122311 28033571 31015149320636233 31034439784003493 := chunk114.join chunk115

private theorem chunk116j : Cover 28033571 28883093 31034439784003493 31051821325233417 := chunk116.join chunk117

private theorem chunk118j : Cover 28883093 29923303 31051821325233417 31072386911060165 := chunk118.join chunk119

private theorem chunk120j : Cover 29923303 30549271 31072386911060165 31084448671404880 := chunk120.join chunk121

private theorem chunk122j : Cover 30549271 30935731 31084448671404880 31091765082365450 := chunk122.join chunk123

private theorem chunk124j : Cover 30935731 31593517 31091765082365450 31103904601049357 := chunk124.join chunk125

private theorem chunk126j : Cover 31593517 32432929 31103904601049357 31119081725185628 := chunk126.join chunk127

private theorem chunk128j : Cover 32432929 33144707 31119081725185628 31131626941433678 := chunk128.join chunk129

private theorem chunk130j : Cover 33144707 33730747 31131626941433678 31141760536171816 := chunk130.join chunk131

private theorem chunk132j : Cover 33730747 34464569 31141760536171816 31154104347334802 := chunk132.join chunk133

private theorem chunk134j : Cover 34464569 35505719 31154104347334802 31171228327195676 := chunk134.join chunk135

private theorem chunk136j : Cover 35505719 36547573 31171228327195676 31187857734787006 := chunk136.join chunk137

private theorem chunk138j : Cover 36547573 37584133 31187857734787006 31203887998494839 := chunk138.join chunk139

private theorem chunk140j : Cover 37584133 38623579 31203887998494839 31219531070284011 := chunk140.join chunk141

private theorem chunk142j : Cover 38623579 39579373 31219531070284011 31233565344008850 := chunk142.join chunk143

private theorem chunk144j : Cover 39579373 40297133 31233565344008850 31243831266258489 := chunk144.join chunk145

private theorem chunk146j : Cover 40297133 41017099 31243831266258489 31253937341556981 := chunk146.join chunk147

private theorem chunk148j : Cover 41017099 41907751 31253937341556981 31266171754499617 := chunk148.join chunk149

private theorem chunk150j : Cover 41907751 42949013 31266171754499617 31280127042550339 := chunk150.join chunk151

private theorem chunk152j : Cover 42949013 43988827 31280127042550339 31293724841369177 := chunk152.join chunk153

private theorem chunk154j : Cover 43988827 45031813 31293724841369177 31307023639963621 := chunk154.join chunk155

private theorem chunk156j : Cover 45031813 45934513 31307023639963621 31318327220553246 := chunk156.join chunk157

private theorem chunk158j : Cover 45934513 46793323 31318327220553246 31328808621577855 := chunk158.join chunk159

private theorem chunk160j : Cover 46793323 47667817 31328808621577855 31339271131967965 := chunk160.join chunk161

private theorem chunk162j : Cover 47667817 48707389 31339271131967965 31351442426519839 := chunk162.join chunk163

private theorem chunk164j : Cover 48707389 49746341 31351442426519839 31363379729422082 := chunk164.join chunk165

private theorem chunk166j : Cover 49746341 50790871 31363379729422082 31375108694617074 := chunk166.join chunk167

private theorem chunk168j : Cover 50790871 51837421 31375108694617074 31386599458509208 := chunk168.join chunk169

private theorem chunk170j : Cover 51837421 52861999 31386599458509208 31397597168476540 := chunk170.join chunk171

private theorem chunk172j : Cover 52861999 53899319 31397597168476540 31408509787909311 := chunk172.join chunk173

private theorem chunk174j : Cover 53899319 54938579 31408509787909311 31419196414336555 := chunk174.join chunk175

private theorem chunk176j : Cover 54938579 55982539 31419196414336555 31429769650708661 := chunk176.join chunk177

private theorem chunk178j : Cover 55982539 57026503 31429769650708661 31440139836051255 := chunk178.join chunk179

private theorem chunk180j : Cover 57026503 58068827 31440139836051255 31450270458992757 := chunk180.join chunk181

private theorem chunk182j : Cover 58068827 59111683 31450270458992757 31460228223440976 := chunk182.join chunk183

private theorem chunk184j : Cover 59111683 60155867 31460228223440976 31469991211104061 := chunk184.join chunk185

private theorem chunk186j : Cover 60155867 61197583 31469991211104061 31479581115851639 := chunk186.join chunk187

private theorem chunk188j : Cover 61197583 62232967 31479581115851639 31488925276287615 := chunk188.join chunk189

private theorem chunk190j : Cover 62232967 63271531 31488925276287615 31498139764438099 := chunk190.join chunk191

private theorem chunk192j : Cover 63271531 64307801 31498139764438099 31507197198802670 := chunk192.join chunk193

private theorem chunk194j : Cover 64307801 65352809 31507197198802670 31516132956301904 := chunk194.join chunk195

private theorem chunk196j : Cover 65352809 66393931 31516132956301904 31524939724005223 := chunk196.join chunk197

private theorem chunk198j : Cover 66393931 67434013 31524939724005223 31533567760268942 := chunk198.join chunk199

private theorem chunk200j : Cover 67434013 68448517 31533567760268942 31541841503905160 := chunk200.join chunk201

private theorem chunk202j : Cover 68448517 69491729 31541841503905160 31550225121993520 := chunk202.join chunk203

private theorem chunk204j : Cover 69491729 70535173 31550225121993520 31558482113339635 := chunk204.join chunk205

private theorem chunk206j : Cover 70535173 71576419 31558482113339635 31566585518717902 := chunk206.join chunk207

private theorem chunk208j : Cover 71576419 72527359 31566585518717902 31573885763123281 := chunk208.join chunk209

private theorem chunk210j : Cover 72527359 73391741 31573885763123281 31580432487802338 := chunk210.join chunk211

private theorem chunk212j : Cover 73391741 74364397 31580432487802338 31587682948068462 := chunk212.join chunk213

private theorem chunk214j : Cover 74364397 75405881 31587682948068462 31595365965112408 := chunk214.join chunk215

private theorem chunk216j : Cover 75405881 76228679 31595365965112408 31601352265077729 := chunk216.join chunk217

private theorem chunk218j : Cover 76228679 77249713 31601352265077729 31608668497599843 := chunk218.join chunk219

private theorem chunk220j : Cover 77249713 78290731 31608668497599843 31616022970979899 := chunk220.join chunk221

private theorem chunk222j : Cover 78290731 79330117 31616022970979899 31623263507758715 := chunk222.join chunk223

private theorem chunk224j : Cover 79330117 80373329 31623263507758715 31630441085957627 := chunk224.join chunk225

private theorem chunk226j : Cover 80373329 81416837 31630441085957627 31637553738097424 := chunk226.join chunk227

private theorem chunk228j : Cover 81416837 82462621 31637553738097424 31644549858059055 := chunk228.join chunk229

private theorem chunk230j : Cover 82462621 83506147 31644549858059055 31651444914734343 := chunk230.join chunk231

private theorem chunk232j : Cover 83506147 84551977 31651444914734343 31658264208046542 := chunk232.join chunk233

private theorem chunk234j : Cover 84551977 85588301 31658264208046542 31664927326302765 := chunk234.join chunk235

private theorem chunk236j : Cover 85588301 86630597 31664927326302765 31671555803905254 := chunk236.join chunk237

private theorem chunk238j : Cover 86630597 87668729 31671555803905254 31678062497358627 := chunk238.join chunk239

private theorem chunk240j : Cover 87668729 88706473 31678062497358627 31684492094937181 := chunk240.join chunk241

private theorem chunk242j : Cover 88706473 89744131 31684492094937181 31690836797009118 := chunk242.join chunk243

private theorem chunk244j : Cover 89744131 90775513 31690836797009118 31697082496306194 := chunk244.join chunk245

private theorem chunk246j : Cover 90775513 91809559 31697082496306194 31703269817081625 := chunk246.join chunk247

private theorem chunk248j : Cover 91809559 92842507 31703269817081625 31709366367115133 := chunk248.join chunk249

private theorem chunk250j : Cover 92842507 93876641 31709366367115133 31715386031277424 := chunk250.join chunk251

private theorem chunk252j : Cover 93876641 94913719 31715386031277424 31721385107180176 := chunk252.join chunk253

private theorem chunk254j : Cover 94913719 95948557 31721385107180176 31727290374429681 := chunk254.join chunk255

private theorem chunk256j : Cover 95948557 96988327 31727290374429681 31733152428789421 := chunk256.join chunk257

private theorem chunk258j : Cover 96988327 98031091 31733152428789421 31738973222838857 := chunk258.join chunk259

private theorem chunk260j : Cover 98031091 99074999 31738973222838857 31744717178959146 := chunk260.join chunk261

private theorem chunk262j : Cover 99074999 100000000 31744717178959146 31749758385041889 := chunk262.join chunk263

private theorem chunk0jj : Cover 22026 100981 25646506269274116 27060488958786661 := chunk0j.join chunk2j

private theorem chunk4jj : Cover 100981 248167 27060488958786661 27811212651217836 := chunk4j.join chunk6j

private theorem chunk8jj : Cover 248167 461639 27811212651217836 28297812772061199 := chunk8j.join chunk10j

private theorem chunk12jj : Cover 461639 731909 28297812772061199 28645251673399946 := chunk12j.join chunk14j

private theorem chunk16jj : Cover 731909 1086073 28645251673399946 28932826684127017 := chunk16j.join chunk18j

private theorem chunk20jj : Cover 1086073 1481743 28932826684127017 29154123565174546 := chunk20j.join chunk22j

private theorem chunk24jj : Cover 1481743 1956341 29154123565174546 29347827539014496 := chunk24j.join chunk26j

private theorem chunk28jj : Cover 1956341 2454119 29347827539014496 29502820075693936 := chunk28j.join chunk30j

private theorem chunk32jj : Cover 2454119 3146719 29502820075693936 29670305101732625 := chunk32j.join chunk34j

private theorem chunk36jj : Cover 3146719 3678517 29670305101732625 29774135088609340 := chunk36j.join chunk38j

private theorem chunk40jj : Cover 3678517 4428091 29774135088609340 29895987569969417 := chunk40j.join chunk42j

private theorem chunk44jj : Cover 4428091 5160307 29895987569969417 29995605100440222 := chunk44j.join chunk46j

private theorem chunk48jj : Cover 5160307 5931713 29995605100440222 30085255777783485 := chunk48j.join chunk50j

private theorem chunk52jj : Cover 5931713 7003463 30085255777783485 30191206221211846 := chunk52j.join chunk54j

private theorem chunk56jj : Cover 7003463 7881521 30191206221211846 30265843016623788 := chunk56j.join chunk58j

private theorem chunk60jj : Cover 7881521 8945003 30265843016623788 30345234382234623 := chunk60j.join chunk62j

private theorem chunk64jj : Cover 8945003 9977909 30345234382234623 30413163422030924 := chunk64j.join chunk66j

private theorem chunk68jj : Cover 9977909 11288567 30413163422030924 30489492589555045 := chunk68j.join chunk70j

private theorem chunk72jj : Cover 11288567 12391867 30489492589555045 30546796951229832 := chunk72j.join chunk74j

private theorem chunk76jj : Cover 12391867 13285931 30546796951229832 30589292697621304 := chunk76j.join chunk78j

private theorem chunk80jj : Cover 13285931 14714047 30589292697621304 30651330530703005 := chunk80j.join chunk82j

private theorem chunk84jj : Cover 14714047 16347469 30651330530703005 30714867109718225 := chunk84j.join chunk86j

private theorem chunk88jj : Cover 16347469 17805737 30714867109718225 30766256750631727 := chunk88j.join chunk90j

private theorem chunk92jj : Cover 17805737 19119769 30766256750631727 30808775227606627 := chunk92j.join chunk94j

private theorem chunk96jj : Cover 19119769 20725721 30808775227606627 30856776628464832 := chunk96j.join chunk98j

private theorem chunk100jj : Cover 20725721 22400737 30856776628464832 30902749051561056 := chunk100j.join chunk102j

private theorem chunk104jj : Cover 22400737 24354157 30902749051561056 30952063187504923 := chunk104j.join chunk106j

private theorem chunk108jj : Cover 24354157 26147039 30952063187504923 30993710733520793 := chunk108j.join chunk110j

private theorem chunk112jj : Cover 26147039 28033571 30993710733520793 31034439784003493 := chunk112j.join chunk114j

private theorem chunk116jj : Cover 28033571 29923303 31034439784003493 31072386911060165 := chunk116j.join chunk118j

private theorem chunk120jj : Cover 29923303 30935731 31072386911060165 31091765082365450 := chunk120j.join chunk122j

private theorem chunk124jj : Cover 30935731 32432929 31091765082365450 31119081725185628 := chunk124j.join chunk126j

private theorem chunk128jj : Cover 32432929 33730747 31119081725185628 31141760536171816 := chunk128j.join chunk130j

private theorem chunk132jj : Cover 33730747 35505719 31141760536171816 31171228327195676 := chunk132j.join chunk134j

private theorem chunk136jj : Cover 35505719 37584133 31171228327195676 31203887998494839 := chunk136j.join chunk138j

private theorem chunk140jj : Cover 37584133 39579373 31203887998494839 31233565344008850 := chunk140j.join chunk142j

private theorem chunk144jj : Cover 39579373 41017099 31233565344008850 31253937341556981 := chunk144j.join chunk146j

private theorem chunk148jj : Cover 41017099 42949013 31253937341556981 31280127042550339 := chunk148j.join chunk150j

private theorem chunk152jj : Cover 42949013 45031813 31280127042550339 31307023639963621 := chunk152j.join chunk154j

private theorem chunk156jj : Cover 45031813 46793323 31307023639963621 31328808621577855 := chunk156j.join chunk158j

private theorem chunk160jj : Cover 46793323 48707389 31328808621577855 31351442426519839 := chunk160j.join chunk162j

private theorem chunk164jj : Cover 48707389 50790871 31351442426519839 31375108694617074 := chunk164j.join chunk166j

private theorem chunk168jj : Cover 50790871 52861999 31375108694617074 31397597168476540 := chunk168j.join chunk170j

private theorem chunk172jj : Cover 52861999 54938579 31397597168476540 31419196414336555 := chunk172j.join chunk174j

private theorem chunk176jj : Cover 54938579 57026503 31419196414336555 31440139836051255 := chunk176j.join chunk178j

private theorem chunk180jj : Cover 57026503 59111683 31440139836051255 31460228223440976 := chunk180j.join chunk182j

private theorem chunk184jj : Cover 59111683 61197583 31460228223440976 31479581115851639 := chunk184j.join chunk186j

private theorem chunk188jj : Cover 61197583 63271531 31479581115851639 31498139764438099 := chunk188j.join chunk190j

private theorem chunk192jj : Cover 63271531 65352809 31498139764438099 31516132956301904 := chunk192j.join chunk194j

private theorem chunk196jj : Cover 65352809 67434013 31516132956301904 31533567760268942 := chunk196j.join chunk198j

private theorem chunk200jj : Cover 67434013 69491729 31533567760268942 31550225121993520 := chunk200j.join chunk202j

private theorem chunk204jj : Cover 69491729 71576419 31550225121993520 31566585518717902 := chunk204j.join chunk206j

private theorem chunk208jj : Cover 71576419 73391741 31566585518717902 31580432487802338 := chunk208j.join chunk210j

private theorem chunk212jj : Cover 73391741 75405881 31580432487802338 31595365965112408 := chunk212j.join chunk214j

private theorem chunk216jj : Cover 75405881 77249713 31595365965112408 31608668497599843 := chunk216j.join chunk218j

private theorem chunk220jj : Cover 77249713 79330117 31608668497599843 31623263507758715 := chunk220j.join chunk222j

private theorem chunk224jj : Cover 79330117 81416837 31623263507758715 31637553738097424 := chunk224j.join chunk226j

private theorem chunk228jj : Cover 81416837 83506147 31637553738097424 31651444914734343 := chunk228j.join chunk230j

private theorem chunk232jj : Cover 83506147 85588301 31651444914734343 31664927326302765 := chunk232j.join chunk234j

private theorem chunk236jj : Cover 85588301 87668729 31664927326302765 31678062497358627 := chunk236j.join chunk238j

private theorem chunk240jj : Cover 87668729 89744131 31678062497358627 31690836797009118 := chunk240j.join chunk242j

private theorem chunk244jj : Cover 89744131 91809559 31690836797009118 31703269817081625 := chunk244j.join chunk246j

private theorem chunk248jj : Cover 91809559 93876641 31703269817081625 31715386031277424 := chunk248j.join chunk250j

private theorem chunk252jj : Cover 93876641 95948557 31715386031277424 31727290374429681 := chunk252j.join chunk254j

private theorem chunk256jj : Cover 95948557 98031091 31727290374429681 31738973222838857 := chunk256j.join chunk258j

private theorem chunk260jj : Cover 98031091 100000000 31738973222838857 31749758385041889 := chunk260j.join chunk262j

private theorem chunk0jjj : Cover 22026 248167 25646506269274116 27811212651217836 := chunk0jj.join chunk4jj

private theorem chunk8jjj : Cover 248167 731909 27811212651217836 28645251673399946 := chunk8jj.join chunk12jj

private theorem chunk16jjj : Cover 731909 1481743 28645251673399946 29154123565174546 := chunk16jj.join chunk20jj

private theorem chunk24jjj : Cover 1481743 2454119 29154123565174546 29502820075693936 := chunk24jj.join chunk28jj

private theorem chunk32jjj : Cover 2454119 3678517 29502820075693936 29774135088609340 := chunk32jj.join chunk36jj

private theorem chunk40jjj : Cover 3678517 5160307 29774135088609340 29995605100440222 := chunk40jj.join chunk44jj

private theorem chunk48jjj : Cover 5160307 7003463 29995605100440222 30191206221211846 := chunk48jj.join chunk52jj

private theorem chunk56jjj : Cover 7003463 8945003 30191206221211846 30345234382234623 := chunk56jj.join chunk60jj

private theorem chunk64jjj : Cover 8945003 11288567 30345234382234623 30489492589555045 := chunk64jj.join chunk68jj

private theorem chunk72jjj : Cover 11288567 13285931 30489492589555045 30589292697621304 := chunk72jj.join chunk76jj

private theorem chunk80jjj : Cover 13285931 16347469 30589292697621304 30714867109718225 := chunk80jj.join chunk84jj

private theorem chunk88jjj : Cover 16347469 19119769 30714867109718225 30808775227606627 := chunk88jj.join chunk92jj

private theorem chunk96jjj : Cover 19119769 22400737 30808775227606627 30902749051561056 := chunk96jj.join chunk100jj

private theorem chunk104jjj : Cover 22400737 26147039 30902749051561056 30993710733520793 := chunk104jj.join chunk108jj

private theorem chunk112jjj : Cover 26147039 29923303 30993710733520793 31072386911060165 := chunk112jj.join chunk116jj

private theorem chunk120jjj : Cover 29923303 32432929 31072386911060165 31119081725185628 := chunk120jj.join chunk124jj

private theorem chunk128jjj : Cover 32432929 35505719 31119081725185628 31171228327195676 := chunk128jj.join chunk132jj

private theorem chunk136jjj : Cover 35505719 39579373 31171228327195676 31233565344008850 := chunk136jj.join chunk140jj

private theorem chunk144jjj : Cover 39579373 42949013 31233565344008850 31280127042550339 := chunk144jj.join chunk148jj

private theorem chunk152jjj : Cover 42949013 46793323 31280127042550339 31328808621577855 := chunk152jj.join chunk156jj

private theorem chunk160jjj : Cover 46793323 50790871 31328808621577855 31375108694617074 := chunk160jj.join chunk164jj

private theorem chunk168jjj : Cover 50790871 54938579 31375108694617074 31419196414336555 := chunk168jj.join chunk172jj

private theorem chunk176jjj : Cover 54938579 59111683 31419196414336555 31460228223440976 := chunk176jj.join chunk180jj

private theorem chunk184jjj : Cover 59111683 63271531 31460228223440976 31498139764438099 := chunk184jj.join chunk188jj

private theorem chunk192jjj : Cover 63271531 67434013 31498139764438099 31533567760268942 := chunk192jj.join chunk196jj

private theorem chunk200jjj : Cover 67434013 71576419 31533567760268942 31566585518717902 := chunk200jj.join chunk204jj

private theorem chunk208jjj : Cover 71576419 75405881 31566585518717902 31595365965112408 := chunk208jj.join chunk212jj

private theorem chunk216jjj : Cover 75405881 79330117 31595365965112408 31623263507758715 := chunk216jj.join chunk220jj

private theorem chunk224jjj : Cover 79330117 83506147 31623263507758715 31651444914734343 := chunk224jj.join chunk228jj

private theorem chunk232jjj : Cover 83506147 87668729 31651444914734343 31678062497358627 := chunk232jj.join chunk236jj

private theorem chunk240jjj : Cover 87668729 91809559 31678062497358627 31703269817081625 := chunk240jj.join chunk244jj

private theorem chunk248jjj : Cover 91809559 95948557 31703269817081625 31727290374429681 := chunk248jj.join chunk252jj

private theorem chunk256jjj : Cover 95948557 100000000 31727290374429681 31749758385041889 := chunk256jj.join chunk260jj

private theorem chunk0jjjj : Cover 22026 731909 25646506269274116 28645251673399946 := chunk0jjj.join chunk8jjj

private theorem chunk16jjjj : Cover 731909 2454119 28645251673399946 29502820075693936 := chunk16jjj.join chunk24jjj

private theorem chunk32jjjj : Cover 2454119 5160307 29502820075693936 29995605100440222 := chunk32jjj.join chunk40jjj

private theorem chunk48jjjj : Cover 5160307 8945003 29995605100440222 30345234382234623 := chunk48jjj.join chunk56jjj

private theorem chunk64jjjj : Cover 8945003 13285931 30345234382234623 30589292697621304 := chunk64jjj.join chunk72jjj

private theorem chunk80jjjj : Cover 13285931 19119769 30589292697621304 30808775227606627 := chunk80jjj.join chunk88jjj

private theorem chunk96jjjj : Cover 19119769 26147039 30808775227606627 30993710733520793 := chunk96jjj.join chunk104jjj

private theorem chunk112jjjj : Cover 26147039 32432929 30993710733520793 31119081725185628 := chunk112jjj.join chunk120jjj

private theorem chunk128jjjj : Cover 32432929 39579373 31119081725185628 31233565344008850 := chunk128jjj.join chunk136jjj

private theorem chunk144jjjj : Cover 39579373 46793323 31233565344008850 31328808621577855 := chunk144jjj.join chunk152jjj

private theorem chunk160jjjj : Cover 46793323 54938579 31328808621577855 31419196414336555 := chunk160jjj.join chunk168jjj

private theorem chunk176jjjj : Cover 54938579 63271531 31419196414336555 31498139764438099 := chunk176jjj.join chunk184jjj

private theorem chunk192jjjj : Cover 63271531 71576419 31498139764438099 31566585518717902 := chunk192jjj.join chunk200jjj

private theorem chunk208jjjj : Cover 71576419 79330117 31566585518717902 31623263507758715 := chunk208jjj.join chunk216jjj

private theorem chunk224jjjj : Cover 79330117 87668729 31623263507758715 31678062497358627 := chunk224jjj.join chunk232jjj

private theorem chunk240jjjj : Cover 87668729 95948557 31678062497358627 31727290374429681 := chunk240jjj.join chunk248jjj

private theorem chunk0jjjjj : Cover 22026 2454119 25646506269274116 29502820075693936 := chunk0jjjj.join chunk16jjjj

private theorem chunk32jjjjj : Cover 2454119 8945003 29502820075693936 30345234382234623 := chunk32jjjj.join chunk48jjjj

private theorem chunk64jjjjj : Cover 8945003 19119769 30345234382234623 30808775227606627 := chunk64jjjj.join chunk80jjjj

private theorem chunk96jjjjj : Cover 19119769 32432929 30808775227606627 31119081725185628 := chunk96jjjj.join chunk112jjjj

private theorem chunk128jjjjj : Cover 32432929 46793323 31119081725185628 31328808621577855 := chunk128jjjj.join chunk144jjjj

private theorem chunk160jjjjj : Cover 46793323 63271531 31328808621577855 31498139764438099 := chunk160jjjj.join chunk176jjjj

private theorem chunk192jjjjj : Cover 63271531 79330117 31498139764438099 31623263507758715 := chunk192jjjj.join chunk208jjjj

private theorem chunk224jjjjj : Cover 79330117 95948557 31623263507758715 31727290374429681 := chunk224jjjj.join chunk240jjjj

private theorem chunk0jjjjjj : Cover 22026 8945003 25646506269274116 30345234382234623 := chunk0jjjjj.join chunk32jjjjj

private theorem chunk64jjjjjj : Cover 8945003 32432929 30345234382234623 31119081725185628 := chunk64jjjjj.join chunk96jjjjj

private theorem chunk128jjjjjj : Cover 32432929 63271531 31119081725185628 31498139764438099 := chunk128jjjjj.join chunk160jjjjj

private theorem chunk192jjjjjj : Cover 63271531 95948557 31498139764438099 31727290374429681 := chunk192jjjjj.join chunk224jjjjj

private theorem chunk0jjjjjjj : Cover 22026 32432929 25646506269274116 31119081725185628 := chunk0jjjjjj.join chunk64jjjjjj

private theorem chunk128jjjjjjj : Cover 32432929 95948557 31119081725185628 31727290374429681 := chunk128jjjjjj.join chunk192jjjjjj

private theorem chunk0jjjjjjjj : Cover 22026 95948557 25646506269274116 31727290374429681 := chunk0jjjjjjj.join chunk128jjjjjjj

private theorem chunk0jjjjjjjjj : Cover 22026 100000000 25646506269274116 31749758385041889 := chunk0jjjjjjjj.join chunk256jjj

end GBMid

theorem Conjectures.Cuts.Taska1a3ec15489cc9ef70001546 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  dsimp only
  intro x hx hmax
  exact GBMid.finish GBMid.chunk0jjjjjjjjj GBMid.startingBound Conjectures.Goldbach.MertensSmallRangeCert.1.1 x hx hmax
