import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

-- Portions adapted from Garald1/RSBounds at 82d7a55f02e52cd071cd8ed800cc889a23ad3e61
-- and calr3/ternary-goldbach at 192ca57362fa3ee737cd83205cb9ea99526c4553.
-- Ternary Goldbach portions copyright 2026 Charlie Reams.
-- Endpoint arithmetic adapted from gersh/attested-compute at
-- 028462066f8537e3b90fcd83c32194f1cd526e46.
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
MIT License

Copyright (c) 2026 SparkInterval contributors
Copyright (c) 2026 Gershon Bialer. All rights reserved.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Adapted from RSBounds.PsiFinite.BasePrimes
section
namespace PsiFinite

set_option maxRecDepth 100000 in


def basePrimes : List Nat := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
  839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
  1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
  1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
  1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
  1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
  1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
  1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
  2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131,
  2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269,
  2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381,
  2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659,
  2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749,
  2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879,
  2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019,
  3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
  3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
  3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433,
  3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547,
  3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673,
  3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803,
  3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
  3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073,
  4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217,
  4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339,
  4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483,
  4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637,
  4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759,
  4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919,
  4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021,
  5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171,
  5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323,
  5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449,
  5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581,
  5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717,
  5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851,
  5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011,
  6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143,
  6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277,
  6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389,
  6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569,
  6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703,
  6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841,
  6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977,
  6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127,
  7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283,
  7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459,
  7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573,
  7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699,
  7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867,
  7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011,
  8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167,
  8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293,
  8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447,
  8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623,
  8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737,
  8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863,
  8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013,
  9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173,
  9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319,
  9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437,
  9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601,
  9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739,
  9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859,
  9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973
]

end PsiFinite
end

-- Adapted from RSBounds.PsiFinite.Kernel
section
namespace PsiFinite

universe u



def brk {α : Sort u} (x : α) : α := x



def D : Nat := 1000000000000000000000000000000



def baseCover : Nat := 100020001



structure St where
  plo : Nat
  phi : Nat
  llo : Nat
  lhi : Nat
deriving Repr, DecidableEq






def logIncLo (A h : Nat) : Nat :=
  let q := 2 * A + h
  2 * D * h / q + 2 * D * h ^ 3 / (3 * q ^ 3) + 2 * D * h ^ 5 / (5 * q ^ 5)



def logIncHi (A h : Nat) : Nat :=
  let q := 2 * A + h
  logIncLo A h + 2 * D * h ^ 7 / (7 * q ^ 5 * (4 * A * (A + h))) + 4



def guardUp (num den point up : Nat) : Bool :=
  Nat.ble up (point * D) ||
    Nat.ble ((up - point * D) * (up - point * D) * (den * den))
      (num * num * point * (D * D))



def guardLow (num den point low : Nat) : Bool :=
  Nat.ble (point * D) low ||
    Nat.ble ((point * D - low) * (point * D - low) * (den * den))
      (num * num * point * (D * D))



def blockStep (num den A h c ppLo ppHi : Nat) (s : St) : Option St :=
  let lhi' := s.lhi + logIncHi A h
  let plo' := s.plo + c * s.llo + ppLo
  let phi' := s.phi + c * lhi' + ppHi
  bif guardUp num den A phi' && guardLow num den (A + h) s.plo then
    some ⟨plo', phi', s.llo + logIncLo A h, lhi'⟩
  else none






noncomputable def repK (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x s =>
      let y := Nat.lor x (Nat.shiftLeft x s)
      brk (ih y (Nat.add s s))) k



def startPos (lo d : Nat) : Nat :=
  bif Nat.ble lo (Nat.mul d d) then Nat.div (Nat.sub (Nat.mul d d) lo) 2
  else Nat.mod (Nat.mul (Nat.mod (Nat.sub d (Nat.mod lo d)) d) (Nat.div (Nat.add d 1) 2)) d



noncomputable def combK (lo L d : Nat) : Nat :=
  let j0 := startPos lo d
  Bool.rec 0
    (repK (Nat.succ (Nat.log2 (Nat.div (Nat.sub (Nat.sub L 1) j0) d))) (Nat.shiftLeft 1 j0) d)
    (Nat.blt j0 L)



noncomputable def powsUpK (fuel : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ _ _ _ E => E)
    (fun _ ih d q j top E =>
      Bool.rec E ((q, j) :: ih d (Nat.mul q d) (Nat.succ j) top E) (Nat.ble q top)) fuel



noncomputable def powsK (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ _ _ _ _ E => E)
    (fun _ ih d q j lo top E =>
      Bool.rec (powsUpK 64 d q j top E) (ih d (Nat.mul q d) (Nat.succ j) lo top E)
        (Nat.blt q lo)) fuel



noncomputable def sieveK (lo L hi top : Nat) (l : List Nat) :
    Nat → List (Nat × Nat) → Nat × List (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat) → Nat × List (Nat × Nat))
    (fun acc E => (acc, E))
    (fun d _ ih acc E =>
      Bool.rec (acc, E)
        (let acc' := Nat.lor acc (combK lo L d)
         let E' := powsK 64 d (Nat.mul d d) 2 lo top E
         Bool.rec (brk (ih acc' E')) (brk (ih 0 E')) (Nat.beq acc' 0))
        (Nat.ble (Nat.mul d d) hi)) l



noncomputable def swarK (L : Nat) (w : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x r =>
      let s := Nat.shiftLeft 1 r
      let M := repK (Nat.succ (Nat.log2 (Nat.shiftRight L (Nat.succ r))))
        (Nat.sub (Nat.shiftLeft 1 s) 1) (Nat.add s s)
      let x' := Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x s) M)
      Bool.rec (brk (ih x' (Nat.succ r))) (brk (ih 0 (Nat.succ r))) (Nat.beq x' 0)) w



noncomputable def ppK (A A' llo lhi : Nat) (E : List (Nat × Nat)) : Nat → Nat → Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat × Nat) (fun a b => (a, b))
    (fun e _ ih a b =>
      Bool.rec (ih a b)
        (ih (Nat.add a (Nat.div llo e.2)) (Nat.add b (Nat.succ (Nat.div lhi e.2))))
        (Bool.and (Nat.blt A e.1) (Nat.ble e.1 A'))) E



noncomputable def blockLoopK (num den h W mask : Nat) (E : List (Nat × Nat)) (B : Nat) :
    Nat → Nat → St → Option St :=
  Nat.rec (motive := fun _ => Nat → Nat → St → Option St) (fun _ _ s => some s)
    (fun _ ih A Y s =>
      let pp := ppK A (Nat.add A h) s.llo (Nat.add s.lhi (logIncHi A h)) E 0 0
      Option.rec none (fun s' => brk (ih (Nat.add A h) (Nat.shiftRight Y W) s'))
        (blockStep num den A h (Nat.land Y mask) pp.1 pp.2 s)) B



noncomputable def checkSegK (num den lo w B : Nat) (s : St) : Option St :=
  let W := Nat.shiftLeft 1 w
  let L := Nat.mul W B
  let top := Nat.sub (Nat.add lo (Nat.mul 2 L)) 1
  let all := Nat.sub (Nat.shiftLeft 1 L) 1
  let r := sieveK lo L (Nat.sub top 1) top basePrimes 0 (powsK 64 2 4 2 lo top [])
  let X := Nat.xor all (Nat.land r.1 all)
  Bool.rec none
    (blockLoopK num den (Nat.mul 2 W) W (Nat.sub (Nat.shiftLeft 1 W) 1) r.2 B
      (Nat.sub lo 1) (swarK L w X 0) s)
    (Bool.and (Bool.and (Nat.beq (Nat.mod lo 2) 1) (Nat.ble 3 lo)) (Nat.ble top baseCover))

end PsiFinite
end

-- Adapted from RSBounds.PsiFinite.Bits
section
namespace PsiFinite

theorem brk_eq {α : Sort*} (x : α) : brk x = x := rfl

theorem repK_zero (x s : ℕ) : repK 0 x s = x := rfl

theorem repK_succ (k x s : ℕ) : repK (k + 1) x s = repK k (x ||| (x <<< s)) (s + s) := rfl



theorem testBit_repK (k : ℕ) : ∀ x s i : ℕ,
    (repK k x s).testBit i = true ↔ ∃ t < 2 ^ k, s * t ≤ i ∧ x.testBit (i - s * t) = true := by
  induction k with
  | zero =>
    intro x s i
    simp only [repK_zero, pow_zero, Nat.lt_one_iff]
    constructor
    · intro h; exact ⟨0, rfl, by simp, by simpa using h⟩
    · rintro ⟨t, rfl, -, h⟩; simpa using h
  | succ k ih =>
    intro x s i
    rw [repK_succ, ih]
    constructor
    · rintro ⟨t, ht, hle, hb⟩
      have e1 : (s + s) * t = 2 * (s * t) := by ring
      rw [e1] at hle hb
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_iff] at hb
      rcases hb with hb | ⟨hs, hb⟩
      · refine ⟨2 * t, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hle
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hb
      · refine ⟨2 * t + 1, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring]; omega
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring,
            show i - (2 * (s * t) + s) = i - 2 * (s * t) - s by omega]; exact hb
    · rintro ⟨t, ht, hle, hb⟩
      rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = s * (2 * u) by ring]; exact hle
        · rw [Nat.testBit_or, show (s + s) * u = s * (2 * u) by ring, hb, Bool.true_or]
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = 2 * (s * u) by ring]
          rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle; omega
        · rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle hb
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, show (s + s) * u = 2 * (s * u) by ring]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
          right
          refine ⟨by omega, ?_⟩
          rw [show i - 2 * (s * u) - s = i - (2 * (s * u) + s) by omega]; exact hb

theorem combK_of_lt {lo L d : ℕ} (h : startPos lo d < L) :
    combK lo L d = repK (Nat.log2 ((L - 1 - startPos lo d) / d) + 1) (1 <<< startPos lo d) d := by
  unfold combK; dsimp only
  rw [show Nat.blt (startPos lo d) L = true from by simpa using h]; rfl

theorem combK_of_ge {lo L d : ℕ} (h : L ≤ startPos lo d) : combK lo L d = 0 := by
  unfold combK; dsimp only
  rw [show Nat.blt (startPos lo d) L = false from by
    rw [Bool.eq_false_iff]; intro h'
    exact absurd (Nat.le_of_ble_eq_true h' : startPos lo d + 1 ≤ L) (by omega)]



theorem combK_testBit {lo L d i : ℕ} (hd : 0 < d) (hi : i < L) :
    (combK lo L d).testBit i = true ↔ startPos lo d ≤ i ∧ d ∣ i - startPos lo d := by
  by_cases hjL : startPos lo d < L
  · rw [combK_of_lt hjL, testBit_repK]
    set j0 := startPos lo d
    constructor
    · rintro ⟨t, -, hle, hbit⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff] at hbit
      exact ⟨by omega, ⟨t, by omega⟩⟩
    · rintro ⟨hle, t, ht⟩
      refine ⟨t, ?_, by omega, ?_⟩
      · have h1 : t ≤ (L - 1 - j0) / d := by
          rw [Nat.le_div_iff_mul_le hd, mul_comm]; omega
        exact lt_of_le_of_lt h1 Nat.lt_log2_self
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff]; omega
  · rw [combK_of_ge (by omega)]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_and]
    intro h; omega

theorem startPos_of_le {lo d : ℕ} (h : lo ≤ d * d) : startPos lo d = (d * d - lo) / 2 := by
  unfold startPos
  rw [show Nat.ble lo (Nat.mul d d) = true from Nat.ble_eq_true_of_le h]; rfl

theorem startPos_of_lt {lo d : ℕ} (h : d * d < lo) :
    startPos lo d = ((d - lo % d) % d * ((d + 1) / 2)) % d := by
  unfold startPos
  rw [show Nat.ble lo (Nat.mul d d) = false from by
    rw [Bool.eq_false_iff]; intro h'
    exact absurd (Nat.le_of_ble_eq_true h' : lo ≤ d * d) (by omega)]; rfl



theorem startPos_spec {lo d : ℕ} (hlo : lo % 2 = 1) (hd : d % 2 = 1) (i : ℕ) :
    (d ∣ lo + 2 * i ∧ d * d ≤ lo + 2 * i) ↔ (startPos lo d ≤ i ∧ d ∣ i - startPos lo d) := by
  have hd0 : 0 < d := by omega
  have hcop : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hd
  
  have key : d ∣ lo + 2 * startPos lo d ∧
      (lo ≤ d * d → lo + 2 * startPos lo d = d * d) ∧
      (d * d < lo → startPos lo d < d) := by
    by_cases h : lo ≤ d * d
    · rw [startPos_of_le h]
      have hpar : (d * d - lo) % 2 = 0 := by
        have : (d * d) % 2 = 1 := by rw [Nat.mul_mod, hd]
        omega
      have e : lo + 2 * ((d * d - lo) / 2) = d * d := by omega
      exact ⟨by rw [e]; exact Dvd.intro d rfl, fun _ => e, fun h' => absurd h (by omega)⟩
    · rw [startPos_of_lt (by omega)]
      refine ⟨?_, fun h' => absurd h' h, fun _ => Nat.mod_lt _ hd0⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have h2 : 2 * ((d + 1) / 2) = d + 1 := by omega
      have hr : lo % d ≤ d := (Nat.mod_lt _ hd0).le
      have hc : (2 : ZMod d) * (((d + 1) / 2 : ℕ) : ZMod d) = 1 := by
        have := congrArg (fun n : ℕ => (n : ZMod d)) h2
        push_cast at this; rw [this]; simp
      push_cast [ZMod.natCast_mod, Nat.cast_sub hr]
      rw [show (lo : ZMod d) + 2 * (((d : ZMod d) - (lo : ZMod d)) * (((d + 1) / 2 : ℕ) : ZMod d))
          = lo + ((d : ZMod d) - lo) * (2 * (((d + 1) / 2 : ℕ) : ZMod d)) by ring, hc]
      simp
  obtain ⟨hdiv, hcase1, hcase2⟩ := key
  set j0 := startPos lo d
  constructor
  · rintro ⟨hdi, hsq⟩
    by_cases h : lo ≤ d * d
    · have e := hcase1 h
      have hij : j0 ≤ i := by omega
      refine ⟨hij, ?_⟩
      have : d ∣ 2 * (i - j0) := by
        have e2 : lo + 2 * i = (lo + 2 * j0) + 2 * (i - j0) := by omega
        rw [e2] at hdi; exact (Nat.dvd_add_right hdiv).mp hdi
      exact hcop.dvd_of_dvd_mul_left this
    · have hj := hcase2 (by omega)
      by_cases hij : j0 ≤ i
      · refine ⟨hij, ?_⟩
        have : d ∣ 2 * (i - j0) := by
          have e2 : lo + 2 * i = (lo + 2 * j0) + 2 * (i - j0) := by omega
          rw [e2] at hdi; exact (Nat.dvd_add_right hdiv).mp hdi
        exact hcop.dvd_of_dvd_mul_left this
      · exfalso
        have : d ∣ 2 * (j0 - i) := by
          have e2 : lo + 2 * j0 = (lo + 2 * i) + 2 * (j0 - i) := by omega
          rw [e2] at hdiv; exact (Nat.dvd_add_right hdi).mp hdiv
        have h3 := hcop.dvd_of_dvd_mul_left this
        have := Nat.le_of_dvd (by omega) h3
        omega
  · rintro ⟨hij, t, ht⟩
    have e2 : lo + 2 * i = (lo + 2 * j0) + d * (2 * t) := by
      rw [show d * (2 * t) = 2 * (d * t) by ring, ← ht]; omega
    refine ⟨?_, ?_⟩
    · rw [e2]; exact dvd_add hdiv (Dvd.intro _ rfl)
    · by_cases h : lo ≤ d * d
      · have := hcase1 h; rw [e2, this]; exact Nat.le_add_right _ _
      · omega

theorem sieveK_nil (lo L hi top acc : ℕ) (E : List (ℕ × ℕ)) :
    sieveK lo L hi top [] acc E = (acc, E) := rfl

theorem sieveK_cons_stop {lo L hi top d acc : ℕ} {ds : List ℕ} {E : List (ℕ × ℕ)}
    (h : hi < d * d) : sieveK lo L hi top (d :: ds) acc E = (acc, E) := by
  show Bool.rec (motive := fun _ => ℕ × List (ℕ × ℕ)) _ _ (Nat.ble (Nat.mul d d) hi) = _
  rw [show Nat.ble (Nat.mul d d) hi = false from by
    rw [Bool.eq_false_iff]; intro h'
    exact absurd (Nat.le_of_ble_eq_true h' : d * d ≤ hi) (by omega)]

theorem sieveK_cons_go {lo L hi top d acc : ℕ} {ds : List ℕ} {E : List (ℕ × ℕ)}
    (h : d * d ≤ hi) : sieveK lo L hi top (d :: ds) acc E =
      sieveK lo L hi top ds (acc ||| combK lo L d) (powsK 64 d (d * d) 2 lo top E) := by
  show Bool.rec (motive := fun _ => ℕ × List (ℕ × ℕ)) _ _ (Nat.ble (Nat.mul d d) hi) = _
  rw [show Nat.ble (Nat.mul d d) hi = true from Nat.ble_eq_true_of_le h]
  show Bool.rec (motive := fun _ => ℕ × List (ℕ × ℕ))
    (brk (sieveK lo L hi top ds (acc ||| combK lo L d) _))
    (brk (sieveK lo L hi top ds 0 _)) (Nat.beq (acc ||| combK lo L d) 0) = _
  cases hb : Nat.beq (acc ||| combK lo L d) 0
  · rfl
  · have : acc ||| combK lo L d = 0 := Nat.eq_of_beq_eq_true hb
    show brk (sieveK lo L hi top ds 0 _) = _
    rw [brk_eq, this]; rfl



theorem sieveK_fst_testBit {lo L hi top : ℕ} : ∀ (l : List ℕ), l.Pairwise (· < ·) →
    ∀ (acc : ℕ) (E : List (ℕ × ℕ)) (i : ℕ),
    (sieveK lo L hi top l acc E).1.testBit i = true ↔
      acc.testBit i = true ∨ ∃ d ∈ l, d * d ≤ hi ∧ (combK lo L d).testBit i = true := by
  intro l
  induction l with
  | nil => intro _ acc E i; simp [sieveK_nil]
  | cons d ds ih =>
    intro hl acc E i
    rw [List.pairwise_cons] at hl
    by_cases h : d * d ≤ hi
    · rw [sieveK_cons_go h, ih hl.2, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((h1 | h1) | ⟨e, he, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨d, List.mem_cons_self, h, h1⟩
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h2⟩
      · rintro (h1 | ⟨e, he, h2, h3⟩)
        · exact Or.inl (Or.inl h1)
        · rcases List.mem_cons.mp he with rfl | he
          · exact Or.inl (Or.inr h3)
          · exact Or.inr ⟨e, he, h2, h3⟩
    · rw [sieveK_cons_stop (by omega)]
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | ⟨e, he, h2, -⟩)
        · exact h1
        · exfalso
          rcases List.mem_cons.mp he with rfl | he
          · exact h h2
          · have := hl.1 e he
            exact h (le_trans (Nat.mul_le_mul this.le this.le) h2)



theorem not_prime_iff_crossed {l : List ℕ} {hi n : ℕ}
    (hodd : ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d)
    (hcomp : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ hi → p ∈ l)
    (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hnhi : n ≤ hi) :
    ¬ n.Prime ↔ ∃ d ∈ l, d * d ≤ hi ∧ d ∣ n ∧ d * d ≤ n := by
  constructor
  · intro hnp
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hdvd := Nat.minFac_dvd n
    have hodd' : n.minFac % 2 = 1 := by
      rcases hmin.eq_two_or_odd with h2 | h2
      · rw [h2] at hdvd; omega
      · exact h2
    refine ⟨n.minFac, hcomp _ hmin hodd' (by nlinarith), by nlinarith, hdvd, by nlinarith⟩
  · rintro ⟨d, hd, -, hdn, hsq⟩ hp
    have h3 := (hodd d hd).2
    rcases hp.eq_one_or_self_of_dvd d hdn with h | h
    · omega
    · subst h; nlinarith



theorem sieve_testBit_iff_prime {lo L hi top : ℕ} {l : List ℕ} {E : List (ℕ × ℕ)}
    (hl : l.Pairwise (· < ·)) (hodd : ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d)
    (hcomp : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ hi → p ∈ l)
    (hlo : lo % 2 = 1) (hlo3 : 3 ≤ lo) {i : ℕ} (hiL : i < L) (hihi : lo + 2 * i ≤ hi) :
    (sieveK lo L hi top l 0 E).1.testBit i = false ↔ (lo + 2 * i).Prime := by
  rw [← Bool.not_eq_true, sieveK_fst_testBit l hl, Nat.zero_testBit]
  simp only [Bool.false_eq_true, false_or]
  rw [← not_iff_not, not_not, not_prime_iff_crossed hodd hcomp (by omega) (by omega) hihi]
  constructor
  · rintro ⟨d, hd, h1, h2⟩
    have hd' := hodd d hd
    exact ⟨d, hd, h1, (startPos_spec hlo hd'.1 i).mpr ((combK_testBit (by omega) hiL).mp h2)⟩
  · rintro ⟨d, hd, h1, h2, h3⟩
    have hd' := hodd d hd
    exact ⟨d, hd, h1, (combK_testBit (by omega) hiL).mpr ((startPos_spec hlo hd'.1 i).mp ⟨h2, h3⟩)⟩



theorem primeBits_testBit {lo L hi top : ℕ} {l : List ℕ} {E : List (ℕ × ℕ)}
    (hl : l.Pairwise (· < ·)) (hodd : ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d)
    (hcomp : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ hi → p ∈ l)
    (hlo : lo % 2 = 1) (hlo3 : 3 ≤ lo) (hLhi : ∀ i < L, lo + 2 * i ≤ hi) (i : ℕ) :
    (Nat.xor (2 ^ L - 1) (Nat.land (sieveK lo L hi top l 0 E).1 (2 ^ L - 1))).testBit i = true ↔
      i < L ∧ (lo + 2 * i).Prime := by
  change ((2 ^ L - 1) ^^^ ((sieveK lo L hi top l 0 E).1 &&& (2 ^ L - 1))).testBit i = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hiL : i < L
  · rw [← sieve_testBit_iff_prime (top := top) (E := E) hl hodd hcomp hlo hlo3 hiL (hLhi i hiL)]
    cases (sieveK lo L hi top l 0 E).1.testBit i <;> simp [hiL]
  · simp [hiL]



noncomputable def primeBitsOf (lo L hi top : ℕ) (l : List ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  Nat.xor (2 ^ L - 1) (Nat.land (sieveK lo L hi top l 0 E).1 (2 ^ L - 1))

theorem primeBitsOf_testBit {lo L hi top : ℕ} {l : List ℕ} {E : List (ℕ × ℕ)}
    (hl : l.Pairwise (· < ·)) (hodd : ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d)
    (hcomp : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ hi → p ∈ l)
    (hlo : lo % 2 = 1) (hlo3 : 3 ≤ lo) (hLhi : ∀ i < L, lo + 2 * i ≤ hi) (i : ℕ) :
    (primeBitsOf lo L hi top l E).testBit i = true ↔ i < L ∧ (lo + 2 * i).Prime :=
  primeBits_testBit hl hodd hcomp hlo hlo3 hLhi i

end PsiFinite
end

-- Adapted from RSBounds.PsiFinite.Swar
section
namespace PsiFinite



def fld (t x k : ℕ) : ℕ := (x >>> (t * k)) % 2 ^ t



def cnt (x a n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (x.testBit (a + j)).toNat

theorem cnt_add (x a n m : ℕ) : cnt x a (n + m) = cnt x a n + cnt x (a + n) m := by
  unfold cnt; rw [Finset.sum_range_add]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_; rw [Nat.add_assoc]

theorem cnt_le (x a n : ℕ) : cnt x a n ≤ n := by
  unfold cnt
  calc ∑ j ∈ Finset.range n, (x.testBit (a + j)).toNat ≤ ∑ _j ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun j _ => Bool.toNat_le _
    _ = n := by simp

theorem fld_one (x k : ℕ) : fld 1 x k = cnt x k 1 := by
  unfold fld cnt
  rw [Finset.sum_range_one, add_zero, one_mul, Nat.testBit, pow_one]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h, Nat.one_and_eq_mod_two]

theorem fld_shiftRight (t x k : ℕ) : fld t (x >>> t) k = fld t x (k + 1) := by
  unfold fld; rw [← Nat.shiftRight_add]; congr 2; ring

theorem testBit_fld (t x k j : ℕ) :
    (fld t x k).testBit j = (decide (j < t) && x.testBit (t * k + j)) := by
  unfold fld; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]



theorem fld_add (t : ℕ) : ∀ k a b : ℕ, (∀ j ≤ k, fld t a j + fld t b j < 2 ^ t) →
    fld t (a + b) k = fld t a k + fld t b k := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have h0 := h 0 le_rfl
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ k ih =>
    intro a b h
    have h0 := h 0 (Nat.zero_le _)
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0
    have hsplit : (a + b) >>> t = (a >>> t) + (b >>> t) := by
      simp only [Nat.shiftRight_eq_div_pow]
      rw [Nat.add_div (by positivity), ite_eq_right (show ¬ 2 ^ t ≤ a % 2 ^ t + b % 2 ^ t by omega), add_zero]
    rw [← fld_shiftRight, hsplit, ih, fld_shiftRight, fld_shiftRight]
    intro j hj
    rw [fld_shiftRight, fld_shiftRight]
    exact h (j + 1) (by omega)



def HalfMask (s C M : ℕ) : Prop := ∀ i < C, M.testBit i = decide (i % (2 * s) < s)

theorem fld_land_mask {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C) :
    fld (2 * s) (x &&& M) k = fld s x (2 * k) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_fld, testBit_fld, Nat.testBit_and]
  by_cases hj : j < s
  · have h2 : j < 2 * s := by omega
    rw [hM _ (by nlinarith)]
    have : (2 * s * k + j) % (2 * s) = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    simp [h2, hj, this, show s * (2 * k) = 2 * s * k by ring]
  · by_cases h2 : j < 2 * s
    · rw [hM _ (by nlinarith)]
      have : (2 * s * k + j) % (2 * s) = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      simp [hj, this]
    · simp [h2, hj]

theorem fld_shift_land_mask {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C) :
    fld (2 * s) ((x >>> s) &&& M) k = fld s x (2 * k + 1) := by
  rw [fld_land_mask hM hk]
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_fld, testBit_fld, Nat.testBit_shiftRight]
  congr 2; ring

theorem fld_lt (t x k : ℕ) : fld t x k < 2 ^ t := Nat.mod_lt _ (by positivity)



theorem fld_swar_round {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C)
    (hsmall : ∀ j ≤ k, fld s x (2 * j) + fld s x (2 * j + 1) < 2 ^ (2 * s)) :
    fld (2 * s) ((x &&& M) + ((x >>> s) &&& M)) k = fld s x (2 * k) + fld s x (2 * k + 1) := by
  rw [fld_add, fld_land_mask hM hk, fld_shift_land_mask hM hk]
  intro j hj
  have hj' : 2 * s * (j + 1) ≤ C := le_trans (Nat.mul_le_mul_left _ (by omega)) hk
  rw [fld_land_mask hM hj', fld_shift_land_mask hM hj']
  exact hsmall j hj



theorem halfMask_repK (K s : ℕ) (hs : 0 < s) :
    HalfMask s (2 * s * 2 ^ K) (repK K (2 ^ s - 1) (s + s)) := by
  intro i hi
  have h2s : 0 < 2 * s := by omega
  rw [Bool.eq_iff_iff, testBit_repK, decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hle, hb⟩
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at hb
    have e : i = 2 * s * t + (i - (s + s) * t) := by
      rw [show (s + s) * t = 2 * s * t by ring] at hle ⊢; omega
    rw [e, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact hb
  · intro hmod
    refine ⟨i / (2 * s), ?_, ?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul h2s).mpr (by rw [mul_comm]; exact hi)
    · rw [show s + s = 2 * s by ring]; exact Nat.mul_div_le i (2 * s)
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff, show s + s = 2 * s by ring,
        ← Nat.mod_eq_sub_mul_div]; exact hmod

theorem swarK_zero (L x r : ℕ) : swarK L 0 x r = x := rfl



noncomputable def swarRound (L r x : ℕ) : ℕ :=
  let s := Nat.shiftLeft 1 r
  let M := repK (Nat.succ (Nat.log2 (Nat.shiftRight L (Nat.succ r))))
    (Nat.sub (Nat.shiftLeft 1 s) 1) (Nat.add s s)
  Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x s) M)

theorem swarRound_eq (L r x : ℕ) : swarRound L r x =
    (x &&& repK (Nat.log2 (L >>> (r + 1)) + 1) (2 ^ (2 ^ r) - 1) (2 ^ r + 2 ^ r)) +
      ((x >>> 2 ^ r) &&& repK (Nat.log2 (L >>> (r + 1)) + 1) (2 ^ (2 ^ r) - 1) (2 ^ r + 2 ^ r)) := by
  have h1 : Nat.shiftLeft 1 r = 2 ^ r := Nat.one_shiftLeft r
  have h2 : Nat.shiftLeft 1 (2 ^ r) = 2 ^ (2 ^ r) := Nat.one_shiftLeft _
  unfold swarRound; dsimp only; rw [h1, h2]; rfl

theorem swarK_succ (L w x r : ℕ) : swarK L (w + 1) x r = swarK L w (swarRound L r x) (r + 1) := by
  show Bool.rec (motive := fun _ => ℕ) (brk (swarK L w (swarRound L r x) (r + 1)))
    (brk (swarK L w 0 (r + 1))) (Nat.beq (swarRound L r x) 0) = _
  cases hb : Nat.beq (swarRound L r x) 0
  · rfl
  · show brk (swarK L w 0 (r + 1)) = _
    rw [brk_eq, Nat.eq_of_beq_eq_true hb]

theorem swar_cover (L r : ℕ) :
    L < 2 * 2 ^ r * 2 ^ (Nat.log2 (L >>> (r + 1)) + 1) := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 := @Nat.lt_log2_self (L / 2 ^ (r + 1))
  have h2 : 0 < 2 ^ (r + 1) := by positivity
  have h3 := Nat.lt_mul_div_succ L h2
  calc L < 2 ^ (r + 1) * (L / 2 ^ (r + 1) + 1) := h3
    _ ≤ 2 ^ (r + 1) * 2 ^ (Nat.log2 (L / 2 ^ (r + 1)) + 1) := Nat.mul_le_mul_left _ h1
    _ = 2 * 2 ^ r * 2 ^ (Nat.log2 (L / 2 ^ (r + 1)) + 1) := by ring



theorem swarK_fld (L X : ℕ) : ∀ w r x : ℕ,
    (∀ k, 2 ^ r * (k + 1) ≤ L → fld (2 ^ r) x k = cnt X (2 ^ r * k) (2 ^ r)) →
    ∀ k, 2 ^ (r + w) * (k + 1) ≤ L →
      fld (2 ^ (r + w)) (swarK L w x r) k = cnt X (2 ^ (r + w) * k) (2 ^ (r + w)) := by
  intro w
  induction w with
  | zero => intro r x h k hk; simpa [swarK_zero] using h k hk
  | succ w ih =>
    intro r x h k hk
    rw [swarK_succ, show r + (w + 1) = (r + 1) + w by ring]
    apply ih
    · intro k' hk'
      set s := 2 ^ r
      have hs : 0 < s := by positivity
      have hM := halfMask_repK (Nat.log2 (L >>> (r + 1)) + 1) s hs
      have hcov : L < 2 * s * 2 ^ (Nat.log2 (L >>> (r + 1)) + 1) := swar_cover L r
      have h2 : 2 ^ (r + 1) = 2 * s := by rw [pow_succ]; ring
      rw [h2] at hk' ⊢
      rw [swarRound_eq, fld_swar_round hM (by nlinarith)]
      · rw [h (2 * k') (by nlinarith), h (2 * k' + 1) (by nlinarith),
          show s * (2 * k' + 1) = 2 * s * k' + s by ring, show s * (2 * k') = 2 * s * k' by ring,
          show 2 * s = s + s by ring, cnt_add]
      · intro j hj
        rw [h (2 * j) (by nlinarith), h (2 * j + 1) (by nlinarith)]
        have := cnt_le X (s * (2 * j)) s
        have := cnt_le X (s * (2 * j + 1)) s
        have : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
        omega
    · rwa [show r + (w + 1) = r + 1 + w by ring] at hk



theorem swarK_block (L X w k : ℕ) (hk : 2 ^ w * (k + 1) ≤ L) :
    ((swarK L w X 0 >>> (2 ^ w * k)) &&& (2 ^ (2 ^ w) - 1)) = cnt X (2 ^ w * k) (2 ^ w) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := swarK_fld L X w 0 X (fun k _ => by simpa using fld_one X k) k (by simpa using hk)
  simpa [fld] using this

end PsiFinite
end

-- Adapted from RSBounds.PsiFinite.Pows
section
namespace PsiFinite

theorem powsUpK_zero (d q j top : ℕ) (E : List (ℕ × ℕ)) : powsUpK 0 d q j top E = E := rfl

theorem powsUpK_succ (f d q j top : ℕ) (E : List (ℕ × ℕ)) :
    powsUpK (f + 1) d q j top E =
      if q ≤ top then (q, j) :: powsUpK f d (q * d) (j + 1) top E else E := by
  show Bool.rec (motive := fun _ => List (ℕ × ℕ)) _ _ (Nat.ble q top) = _
  by_cases h : q ≤ top
  · rw [ite_eq_left h, show Nat.ble q top = true from Nat.ble_eq_true_of_le h]; rfl
  · rw [ite_eq_right h, show Nat.ble q top = false from by
      rw [Bool.eq_false_iff]; intro h'; exact h (Nat.le_of_ble_eq_true h')]

theorem powsK_zero (d q j lo top : ℕ) (E : List (ℕ × ℕ)) : powsK 0 d q j lo top E = E := rfl

theorem powsK_succ (f d q j lo top : ℕ) (E : List (ℕ × ℕ)) :
    powsK (f + 1) d q j lo top E =
      if q < lo then powsK f d (q * d) (j + 1) lo top E else powsUpK 64 d q j top E := by
  show Bool.rec (motive := fun _ => List (ℕ × ℕ)) _ _ (Nat.blt q lo) = _
  by_cases h : q < lo
  · rw [ite_eq_left h, show Nat.blt q lo = true from by simpa using h]; rfl
  · rw [ite_eq_right h, show Nat.blt q lo = false from by
      rw [Bool.eq_false_iff]; intro h'
      exact h (Nat.le_of_ble_eq_true h' : q + 1 ≤ lo)]



def PowSpec (d j lo top : ℕ) (new : List (ℕ × ℕ)) : Prop :=
  (∀ e, e ∈ new ↔ ∃ i, j ≤ i ∧ lo ≤ d ^ i ∧ d ^ i ≤ top ∧ e = (d ^ i, i)) ∧
    new.Pairwise (fun a b => a.1 < b.1)

theorem powsUpK_spec {d top : ℕ} (hd : 2 ≤ d) : ∀ (f j : ℕ) (E : List (ℕ × ℕ)),
    top < d ^ (j + f) → ∃ new, powsUpK f d (d ^ j) j top E = new ++ E ∧ PowSpec d j 0 top new := by
  have hmono : ∀ a b, a ≤ b → d ^ a ≤ d ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have hsmono : ∀ a b, a < b → d ^ a < d ^ b := fun a b h => Nat.pow_lt_pow_right hd h
  intro f
  induction f with
  | zero =>
    intro j E htop
    refine ⟨[], by simp [powsUpK_zero], ?_, List.Pairwise.nil⟩
    intro e; simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro i hi _ hle; have := hmono j i hi; simp at htop; omega
  | succ f ih =>
    intro j E htop
    rw [powsUpK_succ]
    by_cases hq : d ^ j ≤ top
    · rw [ite_eq_left hq, ← pow_succ]
      obtain ⟨new, hnew, hspec, hpw⟩ := ih (j + 1) E (by rwa [show j + 1 + f = j + (f + 1) by ring])
      refine ⟨(d ^ j, j) :: new, by rw [hnew]; rfl, ?_, ?_⟩
      · intro e
        rw [List.mem_cons, hspec]
        constructor
        · rintro (rfl | ⟨i, hi, h0, h1, rfl⟩)
          · exact ⟨j, le_rfl, Nat.zero_le _, hq, rfl⟩
          · exact ⟨i, by omega, h0, h1, rfl⟩
        · rintro ⟨i, hi, h0, h1, rfl⟩
          rcases eq_or_lt_of_le hi with rfl | hi'
          · exact Or.inl rfl
          · exact Or.inr ⟨i, hi', h0, h1, rfl⟩
      · refine List.Pairwise.cons ?_ hpw
        intro b hb
        obtain ⟨i, hi, -, -, rfl⟩ := (hspec b).mp hb
        exact hsmono j i (by omega)
    · rw [ite_eq_right hq]
      refine ⟨[], rfl, ?_, List.Pairwise.nil⟩
      intro e; simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro i hi _ hle; have := hmono j i hi; omega

theorem powsK_spec {d lo top : ℕ} (hd : 2 ≤ d) : ∀ (f j : ℕ) (E : List (ℕ × ℕ)),
    f ≤ 64 → top < d ^ (j + f) →
      ∃ new, powsK f d (d ^ j) j lo top E = new ++ E ∧ PowSpec d j lo top new := by
  have hmono : ∀ a b, a ≤ b → d ^ a ≤ d ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  intro f
  induction f with
  | zero =>
    intro j E _ htop
    refine ⟨[], by simp [powsK_zero], ?_, List.Pairwise.nil⟩
    intro e; simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro i hi _ hle; have := hmono j i hi; simp at htop; omega
  | succ f ih =>
    intro j E hf htop
    rw [powsK_succ]
    by_cases hq : d ^ j < lo
    · rw [ite_eq_left hq, ← pow_succ]
      obtain ⟨new, hnew, hspec, hpw⟩ :=
        ih (j + 1) E (by omega) (by rwa [show j + 1 + f = j + (f + 1) by ring])
      refine ⟨new, hnew, ?_, hpw⟩
      intro e; rw [hspec]
      constructor
      · rintro ⟨i, hi, h0, h1, rfl⟩; exact ⟨i, by omega, h0, h1, rfl⟩
      · rintro ⟨i, hi, h0, h1, rfl⟩
        rcases eq_or_lt_of_le hi with rfl | hi'
        · omega
        · exact ⟨i, hi', h0, h1, rfl⟩
    · rw [ite_eq_right hq]
      obtain ⟨new, hnew, hspec, hpw⟩ := powsUpK_spec hd 64 j E
        (lt_of_lt_of_le htop (hmono _ _ (by omega)))
      refine ⟨new, hnew, ?_, hpw⟩
      intro e; rw [hspec]
      constructor
      · rintro ⟨i, hi, -, h1, rfl⟩; exact ⟨i, hi, le_trans (by omega) (hmono j i hi), h1, rfl⟩
      · rintro ⟨i, hi, -, h1, rfl⟩; exact ⟨i, hi, Nat.zero_le _, h1, rfl⟩



def PowsOutside (l : List ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, ∃ p, p.Prime ∧ p ∉ l ∧ ∃ i, 1 ≤ i ∧ e.1 = p ^ i

theorem prime_pow_ne {p q i k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hi : 1 ≤ i) :
    p ^ i ≠ q ^ k := by
  intro h
  have : p ∣ q ^ k := h ▸ dvd_pow_self p (by omega)
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow this))



theorem sieveK_snd_spec {lo L hi top : ℕ} (htop : top < 2 ^ 66) : ∀ (l : List ℕ),
    l.Pairwise (· < ·) → (∀ d ∈ l, d.Prime) →
    ∀ (acc : ℕ) (E : List (ℕ × ℕ)), PowsOutside l E → E.Pairwise (fun a b => a.1 ≠ b.1) →
    let E' := (sieveK lo L hi top l acc E).2
    (∀ e, e ∈ E' ↔ e ∈ E ∨ ∃ d ∈ l, d * d ≤ hi ∧
        ∃ i, 2 ≤ i ∧ lo ≤ d ^ i ∧ d ^ i ≤ top ∧ e = (d ^ i, i)) ∧
      E'.Pairwise (fun a b => a.1 ≠ b.1) ∧ PowsOutside [] E' := by
  intro l
  induction l with
  | nil =>
    intro _ _ acc E hout hpw
    simp only [sieveK_nil, List.not_mem_nil, false_and, exists_false, or_false, implies_true,
      true_and]
    exact ⟨hpw, fun e he => by
      obtain ⟨p, hp, -, i, hi, he⟩ := hout e he; exact ⟨p, hp, by simp, i, hi, he⟩⟩
  | cons d ds ih =>
    intro hl hpr acc E hout hpw
    rw [List.pairwise_cons] at hl
    have hdp := hpr d List.mem_cons_self
    have hd2 := hdp.two_le
    by_cases h : d * d ≤ hi
    · rw [sieveK_cons_go h]
      obtain ⟨new, hnew, hspec, hnpw⟩ := powsK_spec (lo := lo) (top := top) hd2 64 2 E le_rfl
        (lt_of_lt_of_le htop (Nat.pow_le_pow_left hd2 _))
      have hdd : d * d = d ^ 2 := by ring
      rw [hdd, hnew]
      have hout' : PowsOutside ds (new ++ E) := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨i, hi, -, -, rfl⟩ := (hspec e).mp he
          exact ⟨d, hdp, fun hm => lt_irrefl d (hl.1 d hm), i, by omega, rfl⟩
        · obtain ⟨p, hp, hpl, i, hi, he⟩ := hout e he
          exact ⟨p, hp, fun hm => hpl (List.mem_cons_of_mem _ hm), i, hi, he⟩
      have hpw' : (new ++ E).Pairwise (fun a b => a.1 ≠ b.1) := by
        rw [List.pairwise_append]
        refine ⟨hnpw.imp (fun h => h.ne), hpw, ?_⟩
        intro a ha b hb
        obtain ⟨i, hi, -, -, rfl⟩ := (hspec a).mp ha
        obtain ⟨p, hp, hpl, k, -, hb⟩ := hout b hb
        rw [hb]
        exact prime_pow_ne hdp hp (fun e => hpl (e ▸ List.mem_cons_self)) (by omega)
      obtain ⟨hm, hpw'', hout''⟩ := ih hl.2 (fun e he => hpr e (List.mem_cons_of_mem _ he))
        (acc ||| combK lo L d) (new ++ E) hout' hpw'
      refine ⟨?_, hpw'', hout''⟩
      intro e
      rw [hm, List.mem_append, hspec]
      constructor
      · rintro ((⟨i, hi, h0, h1, rfl⟩ | he) | ⟨e', he', h2, rest⟩)
        · exact Or.inr ⟨d, List.mem_cons_self, h, i, hi, h0, h1, rfl⟩
        · exact Or.inl he
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h2, rest⟩
      · rintro (he | ⟨e', he', h2, rest⟩)
        · exact Or.inl (Or.inr he)
        · rcases List.mem_cons.mp he' with rfl | he'
          · obtain ⟨i, hi, h0, h1, rfl⟩ := rest; exact Or.inl (Or.inl ⟨i, hi, h0, h1, rfl⟩)
          · exact Or.inr ⟨e', he', h2, rest⟩
    · rw [sieveK_cons_stop (by omega)]
      refine ⟨?_, hpw, fun e he => by
        obtain ⟨p, hp, -, i, hi, he⟩ := hout e he; exact ⟨p, hp, by simp, i, hi, he⟩⟩
      intro e
      constructor
      · intro he; exact Or.inl he
      · rintro (he | ⟨e', he', h2, -⟩)
        · exact he
        · exfalso
          rcases List.mem_cons.mp he' with rfl | he'
          · exact h h2
          · have := hl.1 e' he'
            exact h (le_trans (Nat.mul_le_mul this.le this.le) h2)

end PsiFinite
end

-- Adapted from RSBounds.PsiSieveEndpointReduction
section
namespace TernaryGoldbach.RSBounds.PsiSieveEndpointReduction

open Set



def SignedEndpointSafe (point scaleN numerator denominator : ℕ)
    (difference : ℤ) : Prop :=
  difference ≤ 0 ∨ difference.natAbs ^ 2 * denominator ^ 2 ≤
    numerator ^ 2 * point * scaleN ^ 2



theorem signedEndpointSafe_real_generic
    {point scaleN numerator denominator : ℕ} {difference : ℤ}
    (hscaleNat : 0 < scaleN) (hnumNat : 0 < numerator)
    (hdenNat : 0 < denominator)
    (hsafe : SignedEndpointSafe point scaleN numerator denominator difference) :
    (difference : ℝ) / scaleN ≤
      ((numerator : ℝ) / denominator) * Real.sqrt point := by
  change difference ≤ 0 ∨
      difference.natAbs ^ 2 * denominator ^ 2 ≤
        numerator ^ 2 * point * scaleN ^ 2 at hsafe
  have hscale : (0 : Real) < scaleN := by exact_mod_cast hscaleNat
  have hnum : (0 : Real) < numerator := by exact_mod_cast hnumNat
  have hden : (0 : Real) < denominator := by exact_mod_cast hdenNat
  by_cases hdNonpos : difference ≤ 0
  · have hdNonposReal : (difference : Real) ≤ 0 := by
      exact_mod_cast hdNonpos
    have hpoint : (difference : Real) / scaleN ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hdNonposReal hscale.le
    exact hpoint.trans (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  · have hsquare := hsafe.resolve_left hdNonpos
    have hdPos : 0 < difference := lt_of_not_ge hdNonpos
    have habsInt : (difference.natAbs : Int) = difference :=
      Int.natAbs_of_nonneg hdPos.le
    have habsReal : (difference.natAbs : Real) = (difference : Real) := by
      calc
        (difference.natAbs : Real) = ((difference.natAbs : Int) : Real) := by
          norm_num
        _ = (difference : Real) :=
          congrArg (fun value : Int ↦ (value : Real)) habsInt
    have hsquareReal :
        (difference.natAbs : Real) ^ 2 * (denominator : Real) ^ 2 ≤
          (numerator : Real) ^ 2 * (point : Real) * (scaleN : Real) ^ 2 := by
      have hcast :
          ((difference.natAbs ^ 2 * denominator ^ 2 : Nat) : Real) ≤
            ((numerator ^ 2 * point * scaleN ^ 2 : Nat) : Real) :=
        (Nat.cast_le (α := Real)).2 hsquare
      norm_num only [Nat.cast_mul, Nat.cast_pow] at hcast
      exact hcast
    rw [habsReal] at hsquareReal
    have hdiff : 0 ≤ (difference : Real) := by exact_mod_cast hdPos.le
    let normalized : Real :=
      (difference : Real) / scaleN * denominator / numerator
    have hnormalized : 0 ≤ normalized := by
      dsimp [normalized]
      positivity
    have hnormalizedSq : normalized ^ 2 ≤ (point : Real) := by
      have hdenominator :
          0 < (scaleN : Real) ^ 2 * (numerator : Real) ^ 2 :=
        mul_pos (sq_pos_of_pos hscale) (sq_pos_of_pos hnum)
      have hdiv :
          (difference : Real) ^ 2 * (denominator : Real) ^ 2 /
                ((scaleN : Real) ^ 2 * (numerator : Real) ^ 2) ≤
              (point : Real) := by
        apply (div_le_iff₀ hdenominator).2
        calc
          (difference : Real) ^ 2 * (denominator : Real) ^ 2 ≤
              (numerator : Real) ^ 2 * (point : Real) *
                (scaleN : Real) ^ 2 := hsquareReal
          _ = (point : Real) *
              ((scaleN : Real) ^ 2 * (numerator : Real) ^ 2) := by ring
      calc
        normalized ^ 2 =
            (difference : Real) ^ 2 * (denominator : Real) ^ 2 /
              ((scaleN : Real) ^ 2 * (numerator : Real) ^ 2) := by
                dsimp [normalized]
                field_simp
        _ ≤ (point : Real) := hdiv
    have hnormalizedLe : normalized ≤ Real.sqrt point :=
      (Real.le_sqrt hnormalized (by positivity)).2 hnormalizedSq
    calc
      (difference : Real) / scaleN =
          ((numerator : Real) / denominator) * normalized := by
            dsimp [normalized]
            field_simp
      _ ≤ ((numerator : Real) / denominator) * Real.sqrt point :=
        mul_le_mul_of_nonneg_left hnormalizedLe (by positivity)




theorem upperEndpointSafe_real_generic
    {point upper scaleN numerator denominator : ℕ}
    (hscale : 0 < scaleN) (hnum : 0 < numerator) (hden : 0 < denominator)
    (hsafe : SignedEndpointSafe point scaleN numerator denominator
      ((upper : ℤ) - (point : ℤ) * scaleN)) :
    (upper : ℝ) / scaleN - point ≤
      ((numerator : ℝ) / denominator) * Real.sqrt point := by
  have h := signedEndpointSafe_real_generic hscale hnum hden hsafe
  have hd : (0 : ℝ) < scaleN := by exact_mod_cast hscale
  convert h using 1 <;> push_cast <;> field_simp [hd.ne'] <;> ring



theorem lowerEndpointSafe_real_generic
    {point lower scaleN numerator denominator : ℕ}
    (hscale : 0 < scaleN) (hnum : 0 < numerator) (hden : 0 < denominator)
    (hsafe : SignedEndpointSafe point scaleN numerator denominator
      ((point : ℤ) * scaleN - lower)) :
    (point : ℝ) - (lower : ℝ) / scaleN ≤
      ((numerator : ℝ) / denominator) * Real.sqrt point := by
  have h := signedEndpointSafe_real_generic hscale hnum hden hsafe
  have hd : (0 : ℝ) < scaleN := by exact_mod_cast hscale
  convert h using 1 <;> push_cast <;> field_simp [hd.ne'] <;> ring



theorem normalized_error_antitone {C : ℝ} (hC : 0 ≤ C) :
    AntitoneOn (fun x : ℝ => (C - x) / Real.sqrt x) (Ioi 0) := by
  intro a ha b hb hab
  have hs := Real.sqrt_le_sqrt hab
  have hd := div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr ha) hs
  simpa only [sub_div, Real.div_sqrt] using sub_le_sub hd hs



theorem constant_gap_abs_le {a b x C k : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hC : 0 ≤ C)
    (hupper : C - a ≤ k * Real.sqrt a)
    (hlower : b - C ≤ k * Real.sqrt b) :
    |C - x| ≤ k * Real.sqrt x := by
  have hx : 0 < x := ha.trans_le hax
  have hb : 0 < b := hx.trans_le hxb
  have hmono := normalized_error_antitone hC
  have hu : (C - a) / Real.sqrt a ≤ k :=
    (div_le_iff₀ (Real.sqrt_pos.mpr ha)).mpr hupper
  have hl : -k ≤ (C - b) / Real.sqrt b := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hb)).mpr
    linarith
  apply abs_le.mpr
  constructor
  · have hh := (le_div_iff₀ (Real.sqrt_pos.mpr hx)).mp
      (hl.trans (hmono hx hb hxb))
    simpa only [neg_mul] using hh
  · exact (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mp ((hmono ha hx hax).trans hu)



theorem psi_eq_of_no_prime_powers {a x : ℝ} (hax : a ≤ x)
    (hgap : ∀ n : ℕ, a < (n : ℝ) → (n : ℝ) ≤ x → ¬ IsPrimePow n) :
    Chebyshev.psi x = Chebyshev.psi a := by
  unfold Chebyshev.psi
  symm
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hax))
  intro n hnx hna
  rcases Finset.mem_Ioc.mp hnx with ⟨hnpos, hnle⟩
  have han : a < (n : ℝ) := Nat.lt_of_floor_lt (Nat.lt_of_not_ge (by
    intro hn
    exact hna (Finset.mem_Ioc.mpr ⟨hnpos, hn⟩)))
  have hreal : (n : ℝ) ≤ x := (Nat.le_floor_iff' hnpos.ne').mp hnle
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (hgap n han hreal)



theorem psi_gap_abs_le {a b x k : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x < b)
    (hgap : ∀ n : ℕ, a < (n : ℝ) → (n : ℝ) < b → ¬ IsPrimePow n)
    (hupper : Chebyshev.psi a - a ≤ k * Real.sqrt a)
    (hlower : b - Chebyshev.psi a ≤ k * Real.sqrt b) :
    |Chebyshev.psi x - x| ≤ k * Real.sqrt x := by
  have he := psi_eq_of_no_prime_powers hax
    (fun n han hnx => hgap n han (hnx.trans_lt hxb))
  rw [he]
  exact constant_gap_abs_le ha hax hxb.le (Chebyshev.psi_nonneg a) hupper hlower



theorem psi_gap_abs_le_four_fifths_of_guards
    {a b lower upper scaleN : ℕ} {x : ℝ}
    (ha : 0 < a) (hscale : 0 < scaleN)
    (hax : (a : ℝ) ≤ x) (hxb : x < (b : ℝ))
    (hgap : ∀ n : ℕ, (a : ℝ) < n → (n : ℝ) < b → ¬ IsPrimePow n)
    (henclosure : (lower : ℝ) / scaleN ≤ Chebyshev.psi a ∧
      Chebyshev.psi a ≤ (upper : ℝ) / scaleN)
    (hupper : SignedEndpointSafe a scaleN 4 5
      ((upper : ℤ) - (a : ℤ) * scaleN))
    (hlower : SignedEndpointSafe b scaleN 4 5
      ((b : ℤ) * scaleN - lower)) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  have hu := upperEndpointSafe_real_generic hscale (by norm_num : 0 < (4 : ℕ))
    (by norm_num : 0 < (5 : ℕ)) hupper
  have hl := lowerEndpointSafe_real_generic hscale (by norm_num : 0 < (4 : ℕ))
    (by norm_num : 0 < (5 : ℕ)) hlower
  norm_num only [Nat.cast_ofNat] at hu hl
  apply psi_gap_abs_le (by exact_mod_cast ha) hax hxb hgap
  · exact (sub_le_sub_right henclosure.2 (a : ℝ)).trans hu
  · exact (sub_le_sub_left henclosure.1 (b : ℝ)).trans hl



theorem psi_prejump_state {a b : ℕ} (hab : a < b)
    (hgap : ∀ n : ℕ, a < n → n < b → ¬ IsPrimePow n) :
    Chebyshev.psi ((b - 1 : ℕ) : ℝ) = Chebyshev.psi a := by
  have hpred : a ≤ b - 1 := by omega
  apply psi_eq_of_no_prime_powers (by exact_mod_cast hpred)
  intro n han hnb
  apply hgap n (by exact_mod_cast han)
  have hn : n ≤ b - 1 := by exact_mod_cast hnb
  omega



theorem psi_interval_abs_le_of_gap_cover {L R : ℕ} {k : ℝ}
    (hL : 0 < L)
    (hterminal : |Chebyshev.psi R - R| ≤ k * Real.sqrt R)
    (hcover : ∀ n : ℕ, L ≤ n → n < R → ∃ a b : ℕ,
      0 < a ∧ a ≤ n ∧ n < b ∧
      (∀ m : ℕ, a < m → m < b → ¬ IsPrimePow m) ∧
      Chebyshev.psi a - a ≤ k * Real.sqrt a ∧
      (b : ℝ) - Chebyshev.psi a ≤ k * Real.sqrt b)
    {x : ℝ} (hLx : (L : ℝ) ≤ x) (hxR : x ≤ (R : ℝ)) :
    |Chebyshev.psi x - x| ≤ k * Real.sqrt x := by
  by_cases hx : x = (R : ℝ)
  · simpa only [hx] using hterminal
  have hxlt : x < (R : ℝ) := lt_of_le_of_ne hxR hx
  have hxpos : 0 < x := (by exact_mod_cast hL : (0 : ℝ) < L).trans_le hLx
  have hfloorL : L ≤ ⌊x⌋₊ := (Nat.le_floor_iff hxpos.le).mpr hLx
  have hfloorR : ⌊x⌋₊ < R := (Nat.floor_lt hxpos.le).mpr hxlt
  obtain ⟨a, b, ha, han, hnb, hgap, hu, hl⟩ := hcover ⌊x⌋₊ hfloorL hfloorR
  have hax : (a : ℝ) ≤ x :=
    (by exact_mod_cast han : (a : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hxpos.le)
  have hxb : x < (b : ℝ) := (Nat.floor_lt hxpos.le).mp hnb
  apply psi_gap_abs_le (by exact_mod_cast ha) hax hxb
  · intro m ham hmb
    exact hgap m (by exact_mod_cast ham) (by exact_mod_cast hmb)
  · exact hu
  · exact hl

end TernaryGoldbach.RSBounds.PsiSieveEndpointReduction
end

-- Adapted from RSBounds.PsiSieveBlockReduction
section
namespace TernaryGoldbach.RSBounds.PsiSieveBlockReduction

open PsiSieveEndpointReduction



theorem psi_block_abs_le {a b x k : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hupper : Chebyshev.psi b - a ≤ k * Real.sqrt a)
    (hlower : b - Chebyshev.psi a ≤ k * Real.sqrt b) :
    |Chebyshev.psi x - x| ≤ k * Real.sqrt x := by
  apply constant_gap_abs_le ha hax hxb (Chebyshev.psi_nonneg x)
  · exact (sub_le_sub_right (Chebyshev.psi_mono hxb) a).trans hupper
  · exact (sub_le_sub_left (Chebyshev.psi_mono hax) b).trans hlower



theorem psi_block_abs_le_of_guards
    {a b lowerAtA upperAtB scaleN numerator denominator : ℕ} {x : ℝ}
    (ha : 0 < a) (hscale : 0 < scaleN)
    (hnum : 0 < numerator) (hden : 0 < denominator)
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hlowerA : (lowerAtA : ℝ) / scaleN ≤ Chebyshev.psi a)
    (hupperB : Chebyshev.psi b ≤ (upperAtB : ℝ) / scaleN)
    (hupper : SignedEndpointSafe a scaleN numerator denominator
      ((upperAtB : ℤ) - (a : ℤ) * scaleN))
    (hlower : SignedEndpointSafe b scaleN numerator denominator
      ((b : ℤ) * scaleN - lowerAtA)) :
    |Chebyshev.psi x - x| ≤
      ((numerator : ℝ) / denominator) * Real.sqrt x := by
  have hu := upperEndpointSafe_real_generic hscale hnum hden hupper
  have hl := lowerEndpointSafe_real_generic hscale hnum hden hlower
  apply psi_block_abs_le (by exact_mod_cast ha) hax hxb
  · exact (sub_le_sub_right hupperB (a : ℝ)).trans hu
  · exact (sub_le_sub_left hlowerA (b : ℝ)).trans hl



theorem psi_block_abs_le_four_fifths_of_guards
    {a b lowerAtA upperAtB scaleN : ℕ} {x : ℝ}
    (ha : 0 < a) (hscale : 0 < scaleN)
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hlowerA : (lowerAtA : ℝ) / scaleN ≤ Chebyshev.psi a)
    (hupperB : Chebyshev.psi b ≤ (upperAtB : ℝ) / scaleN)
    (hupper : SignedEndpointSafe a scaleN 4 5
      ((upperAtB : ℤ) - (a : ℤ) * scaleN))
    (hlower : SignedEndpointSafe b scaleN 4 5
      ((b : ℤ) * scaleN - lowerAtA)) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  simpa only [Nat.cast_ofNat] using psi_block_abs_le_of_guards ha hscale
    (by norm_num : 0 < (4 : ℕ)) (by norm_num : 0 < (5 : ℕ))
    hax hxb hlowerA hupperB hupper hlower

end TernaryGoldbach.RSBounds.PsiSieveBlockReduction
end

-- Adapted from TernaryGoldbach.Prelim.RamareHarm
section
open Real Finset Filter Topology

namespace TernaryGoldbach.Prelim.RamPf



theorem hasSum_log {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1))
      (Real.log (1 + a⁻¹)) := Real.hasSum_log_one_add_inv ha

theorem log_term_nonneg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) := by positivity



theorem log_one_add_inv_ge {a : ℝ} (ha : 0 < a) : 2 / (2 * a + 1) ≤ Real.log (1 + a⁻¹) := by
  have := le_hasSum (hasSum_log ha) 0 (fun k _ => log_term_nonneg ha k)
  simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
  rw [div_eq_mul_one_div]; exact this



theorem log_one_add_inv_bounds {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) ≤
        Real.log (1 + a⁻¹) ∧
      Real.log (1 + a⁻¹) ≤ ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) +
        2 / (2 * K + 1) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  have h := hasSum_log ha
  refine ⟨sum_le_hasSum _ (fun k _ => log_term_nonneg ha k) h, ?_⟩
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' K).2 h
  
  have hg : HasSum (fun k : ℕ => 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k)
      (2 / (2 * K + 1) * y ^ (2 * K + 1) / (1 - y ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 / (2 * K + 1) * y ^ (2 * K + 1))
    rwa [← div_eq_mul_inv] at this
  have hle : ∀ k, f (k + K) ≤ 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k := by
    intro k
    simp only [hf]
    have e : y ^ (2 * (↑(k + K) : ℕ) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [show (2 : ℝ) * ((k + K : ℕ) : ℝ) + 1 = 2 * (k + K : ℕ) + 1 from rfl]
    have e2 : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e2]
    have hk : (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) ≤ 2 / (2 * K + 1) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k := by positivity
    calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
        ≤ 2 / (2 * K + 1) * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := mul_le_mul_of_nonneg_right hk hp
      _ = _ := by ring
  have hT := hasSum_le hle htail hg
  linarith



end TernaryGoldbach.Prelim.RamPf
end

-- Adapted from RSBounds.PsiFinite.LogBounds
section
namespace PsiFinite

open Real

theorem floor_div_le (n m : ℕ) : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := Nat.cast_div_le

theorem le_floor_div_add_one (n m : ℕ) (hm : 0 < m) : (n : ℝ) / m ≤ ((n / m : ℕ) : ℝ) + 1 := by
  have h2 := Nat.lt_div_mul_add (a := n) hm
  have hq : (0 : ℝ) < m := by exact_mod_cast hm
  have : (n : ℝ) < ((n / m : ℕ) : ℝ) * m + m := by exact_mod_cast h2
  rw [div_le_iff₀ hq]; linarith

theorem D_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]

theorem logInc_bounds {A h : ℕ} (hA : 1 ≤ A) (hh : 1 ≤ h) :
    (logIncLo A h : ℝ) ≤ (D : ℝ) * (Real.log (A + h) - Real.log A) ∧
      (D : ℝ) * (Real.log (A + h) - Real.log A) ≤ (logIncHi A h : ℝ) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  set a : ℝ := (A : ℝ) / h with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨hlo, hhi⟩ := TernaryGoldbach.Prelim.RamPf.log_one_add_inv_bounds ha0 3
  have hlog : Real.log (1 + a⁻¹) = Real.log (A + h) - Real.log A := by
    rw [← Real.log_div (by positivity) hA0.ne']; congr 1; rw [ha]; field_simp
  rw [hlog] at hlo hhi
  have hy : 1 / (2 * a + 1) = (h : ℝ) / (2 * A + h) := by rw [ha]; field_simp
  rw [hy] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlo hhi
  have hqpos : (0 : ℝ) < 2 * A + h := by positivity
  have hApos : (0 : ℝ) < 4 * A * (A + h) := by positivity
  have L1 : 2 * (h : ℝ) / (2 * A + h) + 2 * (h : ℝ) ^ 3 / (3 * (2 * A + h) ^ 3) +
      2 * (h : ℝ) ^ 5 / (5 * (2 * A + h) ^ 5) ≤ Real.log (A + h) - Real.log A := by
    refine le_trans (le_of_eq ?_) hlo; push_cast; field_simp; ring
  have L2 : Real.log (A + h) - Real.log A ≤ 2 * (h : ℝ) / (2 * A + h) +
      2 * (h : ℝ) ^ 3 / (3 * (2 * A + h) ^ 3) + 2 * (h : ℝ) ^ 5 / (5 * (2 * A + h) ^ 5) +
      2 * (h : ℝ) ^ 7 / (7 * (2 * A + h) ^ 5 * (4 * A * (A + h))) := by
    refine le_trans hhi (le_of_eq ?_)
    have e1 : 1 - ((h : ℝ) / (2 * A + h)) ^ 2 = 4 * A * (A + h) / (2 * A + h) ^ 2 := by
      field_simp; ring
    rw [e1]; push_cast; field_simp; ring
  have hD := D_pos
  have M1 := mul_le_mul_of_nonneg_left L1 hD.le
  have M2 := mul_le_mul_of_nonneg_left L2 hD.le
  have a0 := floor_div_le (2 * D * h) (2 * A + h)
  have a1 := floor_div_le (2 * D * h ^ 3) (3 * (2 * A + h) ^ 3)
  have a2 := floor_div_le (2 * D * h ^ 5) (5 * (2 * A + h) ^ 5)
  have b0 := le_floor_div_add_one (2 * D * h) (2 * A + h) (by omega)
  have b1 := le_floor_div_add_one (2 * D * h ^ 3) (3 * (2 * A + h) ^ 3) (by positivity)
  have b2 := le_floor_div_add_one (2 * D * h ^ 5) (5 * (2 * A + h) ^ 5) (by positivity)
  have b3 := le_floor_div_add_one (2 * D * h ^ 7) (7 * (2 * A + h) ^ 5 * (4 * A * (A + h)))
    (by positivity)
  push_cast at a0 a1 a2 b0 b1 b2 b3
  have e1 : (D : ℝ) * (2 * (h : ℝ) / (2 * A + h) + 2 * (h : ℝ) ^ 3 / (3 * (2 * A + h) ^ 3) +
      2 * (h : ℝ) ^ 5 / (5 * (2 * A + h) ^ 5)) = 2 * D * h / (2 * A + h) +
      2 * D * h ^ 3 / (3 * (2 * A + h) ^ 3) + 2 * D * h ^ 5 / (5 * (2 * A + h) ^ 5) := by ring
  have e2 : (D : ℝ) * (2 * (h : ℝ) / (2 * A + h) + 2 * (h : ℝ) ^ 3 / (3 * (2 * A + h) ^ 3) +
      2 * (h : ℝ) ^ 5 / (5 * (2 * A + h) ^ 5) +
      2 * (h : ℝ) ^ 7 / (7 * (2 * A + h) ^ 5 * (4 * A * (A + h)))) = 2 * D * h / (2 * A + h) +
      2 * D * h ^ 3 / (3 * (2 * A + h) ^ 3) + 2 * D * h ^ 5 / (5 * (2 * A + h) ^ 5) +
      2 * D * h ^ 7 / (7 * (2 * A + h) ^ 5 * (4 * A * (A + h))) := by ring
  rw [e1] at M1; rw [e2] at M2
  unfold logIncHi logIncLo
  simp only
  push_cast
  constructor <;> linarith

end PsiFinite
end

-- Adapted from RSBounds.PsiFinite.Block
section
namespace PsiFinite

open Real Finset
open scoped ArithmeticFunction.vonMangoldt



def Encl (A : ℕ) (s : St) : Prop :=
  (s.plo : ℝ) ≤ D * Chebyshev.psi A ∧ D * Chebyshev.psi A ≤ s.phi ∧
    (s.llo : ℝ) ≤ D * Real.log A ∧ D * Real.log A ≤ s.lhi

theorem psi_natCast (n : ℕ) : Chebyshev.psi n = ∑ m ∈ Ioc 0 n, (Λ m : ℝ) := by
  simp [Chebyshev.psi]

theorem psi_add_nat (A n : ℕ) :
    Chebyshev.psi ((A + n : ℕ) : ℝ) = Chebyshev.psi A + ∑ m ∈ Ioc A (A + n), (Λ m : ℝ) := by
  rw [psi_natCast, psi_natCast, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le A) (Nat.le_add_right A n)]



theorem vonMangoldt_split (m : ℕ) :
    (Λ m : ℝ) = (if m.Prime then Real.log m else 0) +
      (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0) := by
  by_cases hp : m.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · by_cases hpp : IsPrimePow m
    · simp [hp, hpp]
    · simp [hp, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]



theorem prime_part_block (A : ℕ) (hA : Even A) (hA2 : 2 ≤ A) : ∀ W : ℕ,
    ∑ m ∈ Ioc A (A + 2 * W), (if m.Prime then Real.log m else 0) =
      ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0) := by
  intro W
  induction W with
  | zero => simp
  | succ W ih =>
    rw [show A + 2 * (W + 1) = (A + 2 * W + 1) + 1 by ring, Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ]
    have hev : ¬ (A + 2 * W + 1 + 1).Prime := by
      intro hp
      rcases hp.eq_two_or_odd with h | h
      · omega
      · obtain ⟨k, hk⟩ := hA; omega
    rw [ite_eq_right hev, add_zero, show A + 2 * W + 1 = A + 1 + 2 * W by ring]

theorem prime_part_bounds (A W : ℕ) (hA : 1 ≤ A) :
    (∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then (1 : ℝ) else 0)) * Real.log A ≤
      ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0) ∧
    ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0) ≤
      (∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then (1 : ℝ) else 0)) * Real.log (A + 2 * W) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · apply Finset.sum_le_sum; intro j hj
    split_ifs
    · rw [one_mul]; apply Real.log_le_log hA0; push_cast; linarith
    · simp
  · apply Finset.sum_le_sum; intro j hj
    have hj' := Finset.mem_range.mp hj
    split_ifs
    · rw [one_mul]; apply Real.log_le_log (by positivity); push_cast
      have : (j : ℝ) + 1 ≤ W := by exact_mod_cast hj'
      linarith
    · simp



theorem guardUp_safe {num den point up : ℕ} (h : guardUp num den point up = true) :
    TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((up : ℤ) - (point : ℤ) * D) := by
  unfold guardUp at h
  unfold TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
  rcases Bool.or_eq_true_iff.mp h with h | h
  · left; have := Nat.le_of_ble_eq_true h; omega
  · by_cases hle : up ≤ point * D
    · left; omega
    · right
      have h' := Nat.le_of_ble_eq_true h
      have habs : ((up : ℤ) - (point : ℤ) * D).natAbs = up - point * D := by omega
      rw [habs]
      calc (up - point * D) ^ 2 * den ^ 2 = (up - point * D) * (up - point * D) * (den * den) := by ring
        _ ≤ num * num * point * (D * D) := h'
        _ = num ^ 2 * point * D ^ 2 := by ring

theorem guardLow_safe {num den point low : ℕ} (h : guardLow num den point low = true) :
    TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((point : ℤ) * D - low) := by
  unfold guardLow at h
  unfold TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
  rcases Bool.or_eq_true_iff.mp h with h | h
  · left; have := Nat.le_of_ble_eq_true h; omega
  · by_cases hle : point * D ≤ low
    · left; omega
    · right
      have h' := Nat.le_of_ble_eq_true h
      have habs : ((point : ℤ) * D - low).natAbs = point * D - low := by omega
      rw [habs]
      calc (point * D - low) ^ 2 * den ^ 2 = (point * D - low) * (point * D - low) * (den * den) := by
            ring
        _ ≤ num * num * point * (D * D) := h'
        _ = num ^ 2 * point * D ^ 2 := by ring



theorem blockStep_sound {num den A W c ppLo ppHi : ℕ} {s s' : St}
    (hnum : 0 < num) (hden : 0 < den) (hA : Even A) (hA2 : 2 ≤ A) (hW : 1 ≤ W)
    (hstep : blockStep num den A (2 * W) c ppLo ppHi s = some s') (hs : Encl A s)
    (hc : (c : ℝ) = ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then (1 : ℝ) else 0))
    (hppLo : (ppLo : ℝ) ≤ D * ∑ m ∈ Ioc A (A + 2 * W),
      (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0))
    (hppHi : D * ∑ m ∈ Ioc A (A + 2 * W),
      (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0) ≤ ppHi) :
    Encl (A + 2 * W) s' ∧ ∀ x : ℝ, (A : ℝ) ≤ x → x ≤ ((A + 2 * W : ℕ) : ℝ) →
      |Chebyshev.psi x - x| ≤ ((num : ℝ) / den) * Real.sqrt x := by
  unfold blockStep at hstep
  simp only at hstep
  set lhi' := s.lhi + logIncHi A (2 * W)
  set plo' := s.plo + c * s.llo + ppLo
  set phi' := s.phi + c * lhi' + ppHi
  cases hg : (guardUp num den A phi' && guardLow num den (A + 2 * W) s.plo) with
  | false => rw [hg] at hstep; simp at hstep
  | true =>
  rw [hg] at hstep
  simp only [Bool.cond_true, Option.some.injEq] at hstep
  subst hstep
  obtain ⟨hgu, hgl⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hA1 : 1 ≤ A := by omega
  obtain ⟨li1, li2⟩ := logInc_bounds (h := 2 * W) hA1 (by omega)
  have hD := D_pos
  set PP := ∑ m ∈ Ioc A (A + 2 * W), (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0)
  set PR := ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0)
  have hpsi : Chebyshev.psi ((A + 2 * W : ℕ) : ℝ) = Chebyshev.psi A + PR + PP := by
    rw [psi_add_nat]
    have : ∑ m ∈ Ioc A (A + 2 * W), (Λ m : ℝ) =
        ∑ m ∈ Ioc A (A + 2 * W), (if m.Prime then Real.log m else 0) + PP := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => vonMangoldt_split m
    rw [this, prime_part_block A hA hA2 W]; ring
  obtain ⟨pb1, pb2⟩ := prime_part_bounds A W hA1
  rw [← hc] at pb1 pb2
  have hcast : ((A + 2 * W : ℕ) : ℝ) = (A : ℝ) + ((2 * W : ℕ) : ℝ) := by push_cast; ring
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hlogA : Real.log ((A + 2 * W : ℕ) : ℝ) = Real.log A + (Real.log (A + ((2 * W : ℕ) : ℝ)) -
      Real.log A) := by rw [hcast]; ring
  
  have hPlo : (plo' : ℝ) ≤ D * Chebyshev.psi ((A + 2 * W : ℕ) : ℝ) := by
    rw [hpsi]
    have : (c : ℝ) * s.llo ≤ D * PR := by
      calc (c : ℝ) * s.llo ≤ c * (D * Real.log A) := mul_le_mul_of_nonneg_left h3 hc0
        _ = D * (c * Real.log A) := by ring
        _ ≤ D * PR := mul_le_mul_of_nonneg_left pb1 hD.le
    simp only [plo']; push_cast; nlinarith
  have hPhi : D * Chebyshev.psi ((A + 2 * W : ℕ) : ℝ) ≤ phi' := by
    rw [hpsi]
    have hl : D * Real.log ((A + 2 * W : ℕ) : ℝ) ≤ lhi' := by
      rw [hlogA]; simp only [lhi']; push_cast; push_cast at li2; linarith
    have : D * PR ≤ (c : ℝ) * lhi' := by
      calc D * PR ≤ D * (c * Real.log (A + 2 * W)) := mul_le_mul_of_nonneg_left pb2 hD.le
        _ = c * (D * Real.log ((A + 2 * W : ℕ) : ℝ)) := by push_cast; ring
        _ ≤ c * lhi' := mul_le_mul_of_nonneg_left hl hc0
    simp only [phi']; push_cast; nlinarith
  refine ⟨⟨hPlo, hPhi, ?_, ?_⟩, ?_⟩
  · show ((s.llo + logIncLo A (2 * W) : ℕ) : ℝ) ≤ _
    rw [hlogA]; push_cast; push_cast at li1; linarith
  · show _ ≤ ((s.lhi + logIncHi A (2 * W) : ℕ) : ℝ)
    rw [hlogA]; push_cast; push_cast at li2; linarith
  · intro x hx1 hx2
    have hDn : 0 < D := by norm_num [D]
    refine TernaryGoldbach.RSBounds.PsiSieveBlockReduction.psi_block_abs_le_of_guards (lowerAtA := s.plo) (upperAtB := phi')
      (by omega) hDn hnum hden hx1 hx2 ?_ ?_ (guardUp_safe hgu) (guardLow_safe hgl)
    · rw [div_le_iff₀ hD]; linarith
    · rw [le_div_iff₀ hD]; linarith

end PsiFinite
end

-- Adapted from RSBounds.PsiFinite.Segment
section
namespace PsiFinite

open Real Finset
open scoped ArithmeticFunction.vonMangoldt



structure BaseFacts : Prop where
  sorted : basePrimes.Pairwise (· < ·)
  prime : ∀ d ∈ basePrimes, d.Prime ∧ d % 2 = 1
  complete : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ baseCover → p ∈ basePrimes



def BoundOn (num den a b : ℕ) : Prop :=
  ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → |Chebyshev.psi x - x| ≤ ((num : ℝ) / den) * Real.sqrt x

theorem BoundOn.trans {num den a b c : ℕ} (h1 : BoundOn num den a b) (h2 : BoundOn num den b c) :
    BoundOn num den a c := by
  intro x hx1 hx2
  by_cases hx : x ≤ b
  · exact h1 x hx1 hx
  · exact h2 x (by push Not at hx; exact hx.le) hx2




theorem ppK_eq (A A' llo lhi : ℕ) : ∀ (E : List (ℕ × ℕ)) (a b : ℕ),
    ppK A A' llo lhi E a b =
      (a + (E.map fun e => if A < e.1 ∧ e.1 ≤ A' then llo / e.2 else 0).sum,
       b + (E.map fun e => if A < e.1 ∧ e.1 ≤ A' then lhi / e.2 + 1 else 0).sum) := by
  intro E
  induction E with
  | nil => intro a b; rfl
  | cons e E ih =>
    intro a b
    show Bool.rec (motive := fun _ => ℕ × ℕ) _ _ (Bool.and (Nat.blt A e.1) (Nat.ble e.1 A')) = _
    by_cases h : A < e.1 ∧ e.1 ≤ A'
    · rw [show Bool.and (Nat.blt A e.1) (Nat.ble e.1 A') = true by
        simp [Nat.blt_eq, Nat.ble_eq, h.1, h.2]]
      show ppK A A' llo lhi E _ _ = _
      rw [ih]
      simp only [List.map_cons, List.sum_cons, ite_eq_left h, show Nat.div llo e.2 = llo / e.2 from rfl,
        show Nat.div lhi e.2 = lhi / e.2 from rfl, Nat.succ_eq_add_one, Nat.add_eq]
      ext <;> simp only <;> omega
    · rw [show Bool.and (Nat.blt A e.1) (Nat.ble e.1 A') = false by
        rw [Bool.eq_false_iff]; intro h'
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h'; exact h h']
      show ppK A A' llo lhi E _ _ = _
      rw [ih]; simp [ite_eq_right h]



structure PPExact (E : List (ℕ × ℕ)) (lo top : ℕ) : Prop where
  pow : ∀ e ∈ E, ∃ p, p.Prime ∧ 2 ≤ e.2 ∧ e.1 = p ^ e.2
  nodup : E.Pairwise (fun a b => a.1 ≠ b.1)
  complete : ∀ m, lo ≤ m → m ≤ top → IsPrimePow m → ¬ m.Prime → ∃ e ∈ E, e.1 = m

theorem PPExact.isPP {E : List (ℕ × ℕ)} {lo top : ℕ} (h : PPExact E lo top) {e : ℕ × ℕ}
    (he : e ∈ E) : IsPrimePow e.1 ∧ ¬ e.1.Prime := by
  obtain ⟨p, hp, h2, h1⟩ := h.pow e he
  rw [h1]
  exact ⟨hp.isPrimePow.pow (by omega), Nat.Prime.not_prime_pow' (by omega)⟩

theorem PPExact.vonMangoldt {E : List (ℕ × ℕ)} {lo top : ℕ} (h : PPExact E lo top) {e : ℕ × ℕ}
    (he : e ∈ E) : (Λ e.1 : ℝ) = Real.log e.1 / e.2 := by
  obtain ⟨p, hp, h2, h1⟩ := h.pow e he
  rw [h1, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  have : (e.2 : ℝ) ≠ 0 := by exact_mod_cast (show e.2 ≠ 0 by omega)
  field_simp



theorem pp_sum_eq_list {E : List (ℕ × ℕ)} {lo top A A' : ℕ} (h : PPExact E lo top)
    (hlo : lo ≤ A + 1) (htop : A' ≤ top) :
    ∑ m ∈ Ioc A A', (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0) =
      (E.map fun e => if A < e.1 ∧ e.1 ≤ A' then (Λ e.1 : ℝ) else 0).sum := by
  set F := E.map Prod.fst
  have hF : F.Nodup := by
    rw [List.Nodup, List.pairwise_map]; exact h.nodup
  have e1 : (E.map fun e => if A < e.1 ∧ e.1 ≤ A' then (Λ e.1 : ℝ) else 0) =
      F.map (fun m => if A < m ∧ m ≤ A' then (Λ m : ℝ) else 0) := by
    rw [List.map_map]; rfl
  rw [e1, ← List.sum_toFinset _ hF, ← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc, List.mem_toFinset, F, List.mem_map]
  constructor
  · rintro ⟨⟨h1, h2⟩, hpp, hnp⟩
    obtain ⟨e, he, rfl⟩ := h.complete m (by omega) (by omega) hpp hnp
    exact ⟨⟨e, he, rfl⟩, h1, h2⟩
  · rintro ⟨⟨e, he, rfl⟩, h1, h2⟩
    exact ⟨⟨h1, h2⟩, h.isPP he⟩

theorem pp_bounds {E : List (ℕ × ℕ)} {lo top A A' llo lhi : ℕ} (h : PPExact E lo top)
    (hlo : lo ≤ A + 1) (htop : A' ≤ top) (hA : 1 ≤ A)
    (hllo : (llo : ℝ) ≤ D * Real.log A) (hlhi : D * Real.log A' ≤ lhi) :
    ((E.map fun e => if A < e.1 ∧ e.1 ≤ A' then llo / e.2 else 0).sum : ℝ) ≤
        D * ∑ m ∈ Ioc A A', (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0) ∧
      D * ∑ m ∈ Ioc A A', (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0) ≤
        ((E.map fun e => if A < e.1 ∧ e.1 ≤ A' then lhi / e.2 + 1 else 0).sum : ℝ) := by
  rw [pp_sum_eq_list h hlo htop, ← List.sum_map_mul_left]
  have hD := D_pos
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  push_cast [List.map_map]
  constructor
  · apply List.sum_le_sum; intro e he
    simp only [Function.comp]
    split_ifs with hb
    · rw [h.vonMangoldt he]
      obtain ⟨p, -, h2, -⟩ := h.pow e he
      have hj : (0 : ℝ) < e.2 := by exact_mod_cast (show 0 < e.2 by omega)
      calc ((llo / e.2 : ℕ) : ℝ) ≤ llo / e.2 := floor_div_le _ _
        _ ≤ D * Real.log A / e.2 := div_le_div_of_nonneg_right hllo hj.le
        _ ≤ D * (Real.log e.1 / e.2) := by
          rw [mul_div_assoc]; apply mul_le_mul_of_nonneg_left _ hD.le
          apply div_le_div_of_nonneg_right _ hj.le
          exact Real.log_le_log hA0 (by exact_mod_cast hb.1.le)
    · simp
  · apply List.sum_le_sum; intro e he
    simp only [Function.comp]
    split_ifs with hb
    · rw [h.vonMangoldt he]
      obtain ⟨p, hp, h2, h1⟩ := h.pow e he
      have hj : (0 : ℝ) < e.2 := by exact_mod_cast (show 0 < e.2 by omega)
      have he1 : (0 : ℝ) < e.1 := by
        rw [h1]; exact_mod_cast pow_pos hp.pos _
      calc D * (Real.log e.1 / e.2) ≤ D * Real.log A' / e.2 := by
            rw [mul_div_assoc]; apply mul_le_mul_of_nonneg_left _ hD.le
            apply div_le_div_of_nonneg_right _ hj.le
            exact Real.log_le_log he1 (by exact_mod_cast hb.2)
        _ ≤ lhi / e.2 := div_le_div_of_nonneg_right hlhi hj.le
        _ ≤ ((lhi / e.2 + 1 : ℕ) : ℝ) := by push_cast; exact le_floor_div_add_one _ _ (by omega)
    · simp




theorem blockLoopK_zero (num den h W mask : ℕ) (E : List (ℕ × ℕ)) (A Y : ℕ) (s : St) :
    blockLoopK num den h W mask E 0 A Y s = some s := rfl

theorem blockLoopK_succ (num den h W mask : ℕ) (E : List (ℕ × ℕ)) (B A Y : ℕ) (s : St) :
    blockLoopK num den h W mask E (B + 1) A Y s =
      (blockStep num den A h (Y &&& mask)
        (ppK A (A + h) s.llo (s.lhi + logIncHi A h) E 0 0).1
        (ppK A (A + h) s.llo (s.lhi + logIncHi A h) E 0 0).2 s).bind
        (fun s' => blockLoopK num den h W mask E B (A + h) (Y >>> W) s') := by
  show Option.rec (motive := fun _ => Option St) none _ _ = _
  cases blockStep num den A h (Y &&& mask) _ _ s <;> rfl

theorem blockLoopK_sound {num den W mask lo top : ℕ} {E : List (ℕ × ℕ)} {Y A0 : ℕ}
    (hnum : 0 < num) (hden : 0 < den) (hW : 1 ≤ W) (hA0 : Even A0) (hA02 : 2 ≤ A0)
    (hE : PPExact E lo top) (hlo : lo ≤ A0 + 1) (B : ℕ) (htop : A0 + 2 * W * B ≤ top)
    (hcount : ∀ k < B, (((Y >>> (W * k)) &&& mask : ℕ) : ℝ) =
      ∑ j ∈ range W, (if (A0 + 2 * W * k + 1 + 2 * j).Prime then (1 : ℝ) else 0)) :
    ∀ n k0 (s s' : St), k0 + n ≤ B →
      blockLoopK num den (2 * W) W mask E n (A0 + 2 * W * k0) (Y >>> (W * k0)) s = some s' →
      Encl (A0 + 2 * W * k0) s →
      Encl (A0 + 2 * W * (k0 + n)) s' ∧
        (0 < n → BoundOn num den (A0 + 2 * W * k0) (A0 + 2 * W * (k0 + n))) := by
  intro n
  induction n with
  | zero =>
    intro k0 s s' _ hrun hs
    rw [blockLoopK_zero] at hrun; cases hrun
    exact ⟨by simpa using hs, fun h => absurd h (lt_irrefl 0)⟩
  | succ n ih =>
    intro k0 s s' hk hrun hs
    rw [blockLoopK_succ] at hrun
    set A := A0 + 2 * W * k0
    cases hb : blockStep num den A (2 * W) ((Y >>> (W * k0)) &&& mask)
        (ppK A (A + 2 * W) s.llo (s.lhi + logIncHi A (2 * W)) E 0 0).1
        (ppK A (A + 2 * W) s.llo (s.lhi + logIncHi A (2 * W)) E 0 0).2 s with
    | none => rw [hb] at hrun; cases hrun
    | some s1 =>
    rw [hb] at hrun
    simp only [Option.bind_some] at hrun
    have hAev : Even A := by
      simp only [A]; exact hA0.add (by rw [mul_assoc]; exact even_two_mul _)
    have hA2 : 2 ≤ A := by simp only [A]; omega
    rw [ppK_eq] at hb
    simp only [zero_add] at hb
    have hAt : A + 2 * W ≤ top := by
      simp only [A]; nlinarith
    have hlogA' : D * Real.log ((A + 2 * W : ℕ) : ℝ) ≤ ((s.lhi + logIncHi A (2 * W) : ℕ) : ℝ) := by
      obtain ⟨-, li2⟩ := logInc_bounds (A := A) (h := 2 * W) (by omega) (by omega)
      have h4 := hs.2.2.2
      push_cast; push_cast at li2; linarith
    obtain ⟨pb1, pb2⟩ := pp_bounds hE (by simp only [A]; omega) hAt (by omega) hs.2.2.1 hlogA'
    obtain ⟨hs1, hbd1⟩ := blockStep_sound (A := A) (W := W) hnum hden hAev hA2 hW hb hs
      (hcount k0 (by omega)) pb1 pb2
    have e1 : A + 2 * W = A0 + 2 * W * (k0 + 1) := by simp only [A]; ring
    have e2 : (Y >>> (W * k0)) >>> W = Y >>> (W * (k0 + 1)) := by
      rw [← Nat.shiftRight_add]; congr 1
    rw [e1] at hs1 hbd1 hrun
    rw [e2] at hrun
    obtain ⟨hs2, hbd2⟩ := ih (k0 + 1) s1 s' (by omega) hrun hs1
    refine ⟨by rwa [show k0 + (n + 1) = k0 + 1 + n by ring], fun _ => ?_⟩
    rw [show k0 + (n + 1) = k0 + 1 + n by ring]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [add_zero]; exact hbd1
    · exact BoundOn.trans hbd1 (hbd2 hn)




theorem cnt_primes {X lo L W k : ℕ} (hX : ∀ i, X.testBit i = true ↔ i < L ∧ (lo + 2 * i).Prime)
    (hk : W * (k + 1) ≤ L) (hlo : 1 ≤ lo) :
    ((cnt X (W * k) W : ℕ) : ℝ) =
      ∑ j ∈ range W, (if (lo - 1 + 2 * W * k + 1 + 2 * j).Prime then (1 : ℝ) else 0) := by
  unfold cnt; push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hjW := Finset.mem_range.mp hj
  have hi : W * k + j < L := by nlinarith
  have e : lo - 1 + 2 * W * k + 1 + 2 * j = lo + 2 * (W * k + j) := by
    have : 2 * W * k = 2 * (W * k) := by ring
    omega
  rw [e]
  by_cases hp : (lo + 2 * (W * k + j)).Prime
  · have := (hX _).mpr ⟨hi, hp⟩; simp [this, hp]
  · have : X.testBit (W * k + j) = false := by
      rw [Bool.eq_false_iff]; intro h; exact hp ((hX _).mp h).2
    simp [this, hp]



theorem checkSegK_sound (hb : BaseFacts) {num den lo w B : ℕ} {s s' : St}
    (hnum : 0 < num) (hden : 0 < den) (hrun : checkSegK num den lo w B s = some s')
    (hs : Encl (lo - 1) s) :
    Encl (lo - 1 + 2 * 2 ^ w * B) s' ∧
      (0 < B → BoundOn num den (lo - 1) (lo - 1 + 2 * 2 ^ w * B)) := by
  unfold checkSegK at hrun
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at hrun
  set W := 2 ^ w with hWdef
  set L := W * B with hLdef
  set top := lo + 2 * L - 1 with htopdef
  set E0 := powsK 64 2 4 2 lo top []
  set r := sieveK lo L (top - 1) top basePrimes 0 E0
  cases hc : ((lo.mod 2).beq 1 && Nat.ble 3 lo && top.ble baseCover) with
  | false => rw [hc] at hrun; cases hrun
  | true =>
  rw [hc] at hrun
  change blockLoopK num den (2 * W) W (2 ^ W - 1) r.2 B (lo - 1)
    (swarK L w ((2 ^ L - 1).xor (r.1.land (2 ^ L - 1))) 0) s = some s' at hrun
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨⟨hlo2, hlo3⟩, htopc⟩ := hc
  have hlo2' : lo % 2 = 1 := hlo2
  have hW : 1 ≤ W := Nat.one_le_two_pow
  have htop66 : top < 2 ^ 66 := lt_of_le_of_lt htopc (by norm_num [baseCover])
  have hodd : ∀ d ∈ basePrimes, d % 2 = 1 ∧ 3 ≤ d := by
    intro d hd
    obtain ⟨hp, ho⟩ := hb.prime d hd
    refine ⟨ho, ?_⟩
    rcases hp.eq_two_or_odd with h | h
    · omega
    · have := hp.two_le; omega
  
  have hX : ∀ i, ((2 ^ L - 1).xor (r.1.land (2 ^ L - 1))).testBit i = true ↔
      i < L ∧ (lo + 2 * i).Prime := by
    intro i
    apply primeBits_testBit hb.sorted hodd _ hlo2' hlo3
    · intro i hi; omega
    · intro p hp hpo hpp
      exact hb.complete p hp hpo (by omega)
  
  obtain ⟨new2, hnew2, hspec2, hpw2⟩ :=
    powsK_spec (d := 2) (lo := lo) (top := top) le_rfl 64 2 [] le_rfl
      (lt_of_lt_of_le htop66 (by norm_num))
  have hE0 : E0 = new2 := by
    simp only [E0]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, hnew2, List.append_nil]
  have hout : PowsOutside basePrimes E0 := by
    intro e he
    rw [hE0] at he
    obtain ⟨i, hi, -, -, rfl⟩ := (hspec2 e).mp he
    exact ⟨2, Nat.prime_two, fun h => by have := (hodd 2 h).1; omega, i, by omega, rfl⟩
  have hpw0 : E0.Pairwise (fun a b => a.1 ≠ b.1) := by
    rw [hE0]; exact hpw2.imp (fun h => h.ne)
  obtain ⟨hmem, hpwr, -⟩ := sieveK_snd_spec (lo := lo) (L := L) (hi := top - 1) htop66 basePrimes
    hb.sorted (fun d hd => (hb.prime d hd).1) 0 E0 hout hpw0
  have hE : PPExact r.2 lo top := by
    refine ⟨?_, hpwr, ?_⟩
    · intro e he
      rcases (hmem e).mp he with he | ⟨d, hd, -, i, hi, -, -, rfl⟩
      · rw [hE0] at he
        obtain ⟨i, hi, -, -, rfl⟩ := (hspec2 e).mp he
        exact ⟨2, Nat.prime_two, hi, rfl⟩
      · exact ⟨d, (hb.prime d hd).1, hi, rfl⟩
    · intro m hm1 hm2 hpp hnp
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpp
      have hk2 : 2 ≤ k := by
        by_contra h
        have : k = 1 := by omega
        subst this; exact hnp (by simpa using hp)
      by_cases hp2 : p = 2
      · subst hp2
        refine ⟨(2 ^ k, k), (hmem _).mpr (Or.inl ?_), rfl⟩
        rw [hE0]; exact (hspec2 _).mpr ⟨k, hk2, hm1, hm2, rfl⟩
      · have hpo : p % 2 = 1 := by
          rcases hp.eq_two_or_odd with h | h
          · exact absurd h hp2
          · exact h
        have hpp' : p * p ≤ p ^ k := by
          rw [← pow_two]; exact Nat.pow_le_pow_right hp.pos hk2
        have hsq : p * p ≤ top - 1 := by
          have h1 : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hpo]
          have h2 : top % 2 = 0 := by omega
          omega
        refine ⟨(p ^ k, k), (hmem _).mpr (Or.inr ⟨p, hb.complete p hp hpo (by omega), hsq,
          k, hk2, hm1, hm2, rfl⟩), rfl⟩
  
  have hcount : ∀ k < B, ((((swarK L w ((2 ^ L - 1).xor (r.1.land (2 ^ L - 1))) 0) >>> (W * k)) &&&
      (2 ^ W - 1) : ℕ) : ℝ) =
      ∑ j ∈ range W, (if (lo - 1 + 2 * W * k + 1 + 2 * j).Prime then (1 : ℝ) else 0) := by
    intro k hk
    have hk' : W * (k + 1) ≤ L := by simp only [L]; exact Nat.mul_le_mul_left _ hk
    rw [swarK_block L _ w k hk']
    exact cnt_primes hX hk' (by omega)
  have hA0 : Even (lo - 1) := by
    rw [Nat.even_iff]; omega
  have h2L : lo - 1 + 2 * W * B ≤ top := by
    have : 2 * W * B = 2 * L := by simp only [L]; ring
    omega
  have hloop := blockLoopK_sound hnum hden hW hA0 (by omega) hE (by omega) B h2L hcount
    B 0 s s' (by omega) (by simpa using hrun) (by simpa using hs)
  simp only [mul_zero, add_zero, zero_add] at hloop
  exact hloop



theorem seg_chain (hb : BaseFacts) {num den lo w B : ℕ} {s s' : St}
    (h : checkSegK num den lo w B s = some s') {A A' : ℕ} (hA : lo - 1 = A)
    (hA' : A + 2 * 2 ^ w * B = A') (hB : 0 < B) (hs : Encl A s)
    (hnum : 0 < num := by decide) (hden : 0 < den := by decide) :
    Encl A' s' ∧ BoundOn num den A A' := by
  subst hA hA'
  exact ⟨(checkSegK_sound hb hnum hden h hs).1, (checkSegK_sound hb hnum hden h hs).2 hB⟩

end PsiFinite
end

-- Adapted from RSBounds.PsiFinite.Chain
section
namespace PsiFinite



def Step (a : ℕ) (s : St) (b : ℕ) (t : St) : Prop := Encl a s → Encl b t ∧ BoundOn 47 50 a b

theorem Step.comp {a b c : ℕ} {s t u : St} (f : Step a s b t) (g : Step b t c u) : Step a s c u :=
  fun h => ⟨(g (f h).1).1, BoundOn.trans (f h).2 (g (f h).1).2⟩

theorem step_of_seg (hb : BaseFacts) {lo w B : ℕ} {s s' : St}
    (h : checkSegK 47 50 lo w B s = some s') {A A' : ℕ} (hA : lo - 1 = A)
    (hA' : A + 2 * 2 ^ w * B = A') (hB : 0 < B) : Step A s A' s' :=
  fun hs => seg_chain hb h hA hA' hB hs

end PsiFinite
end

-- Adapted from TernaryGoldbach.Prelim.LogWalk
section
open Finset Real

namespace TernaryGoldbach.Prelim.LogWalk

open TernaryGoldbach.Prelim.RamPf (log_one_add_inv_bounds)



def incrAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => incrAux k n + 2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))

def incrLo (n : ℕ) : ℕ := incrAux 12 n
def incrHi (n : ℕ) : ℕ := incrAux 12 n + 12 + 3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) + 1

theorem incrAux_le (n : ℕ) : ∀ k, (incrAux k n : ℝ) ≤
    10 ^ 30 * ∑ j ∈ range k, (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1)
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add]
    refine add_le_add (incrAux_le n k) ?_
    have := Nat.cast_div_le (α := ℝ) (m := 2 * 10 ^ 30) (n := (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))
    refine this.trans (le_of_eq ?_)
    rw [one_div_pow]
    push_cast
    field_simp
    norm_num

theorem le_incrAux (n : ℕ) : ∀ k, 10 ^ 30 * ∑ j ∈ range k,
    (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1) ≤ (incrAux k n : ℝ) + k
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add, Nat.cast_succ]
    have h1 := le_incrAux n k
    have hpos : 0 < (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) := by positivity
    have h2 := Nat.lt_div_mul_add (a := 2 * 10 ^ 30) hpos
    have h3 : ((2 * 10 ^ 30 : ℕ) : ℝ) < ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) *
        (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) + (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hq : (0 : ℝ) < (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
    have h4 : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) ≤
        ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) + 1 := by
      have e : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) =
          ((2 * 10 ^ 30 : ℕ) : ℝ) / (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
        rw [one_div_pow]; push_cast; field_simp; norm_num
      rw [e, div_le_iff₀ hq]; linarith
    linarith



theorem incr_bounds {n : ℕ} (hn : 1 ≤ n) :
    (incrLo n : ℝ) ≤ 10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ∧
      10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ≤ (incrHi n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := log_one_add_inv_bounds hn0 12
  refine ⟨(incrAux_le n 12).trans (by nlinarith), ?_⟩
  have h3 := le_incrAux n 12
  
  set y : ℝ := 1 / (2 * (n : ℝ) + 1) with hy
  have hy0 : 0 < y := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy3 : y ≤ 1 / 3 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htail : 2 / (2 * ((12 : ℕ) : ℝ) + 1) * y ^ (2 * 12 + 1) / (1 - y ^ 2) ≤ 3 / 25 * y ^ 25 := by
    have h1y : 8 / 9 ≤ 1 - y ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    push_cast
    have : 0 ≤ y ^ 25 := by positivity
    nlinarith
  have hfl : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) ≤ ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) + 1 := by
    have hpos : 0 < 25 * (2 * n + 1) ^ 25 := by positivity
    have h2 := Nat.lt_div_mul_add (a := 3 * 10 ^ 30) hpos
    have hq : (0 : ℝ) < ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast hpos
    have h3' : ((3 * 10 ^ 30 : ℕ) : ℝ) < ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) *
        ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) + ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast h2
    have e : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) = ((3 * 10 ^ 30 : ℕ) : ℝ) / ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by
      rw [hy, one_div_pow]; push_cast; field_simp; norm_num
    rw [e, div_le_iff₀ hq]; linarith
  unfold incrHi
  push_cast
  push_cast at h3
  nlinarith



def isPr (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 146).all (fun d => p < d * d || p % d != 0)

theorem isPr_iff {p : ℕ} (hp : p < 21609) : isPr p = true ↔ p.Prime := by
  unfold isPr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h.1, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.1 hms
    have hm : m ≤ 147 := by nlinarith
    rcases h.2 m ⟨hm2, by omega⟩ with h1 | h1
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · intro h
    refine ⟨h.two_le, fun d hd => ?_⟩
    by_cases hdd : p < d * d
    · exact Or.inl hdd
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases h.eq_one_or_self_of_dvd d hdvd with h1 | h1
      · omega
      · subst h1; nlinarith

theorem floor_div_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h2 := Nat.lt_div_mul_add (a := a) hb
  have hq : (0 : ℝ) < b := by exact_mod_cast hb
  have : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h2
  rw [div_le_iff₀ hq]; linarith

end TernaryGoldbach.Prelim.LogWalk
end

-- Adapted from RSBounds.PsiFinite.BaseCert
section
namespace PsiFinite

open TernaryGoldbach.Prelim.LogWalk (isPr isPr_iff)



noncomputable def chainK (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun d _ ih prev => Bool.rec false (brk (ih d)) (Nat.blt prev d)) l



noncomputable def oddK (l : List ℕ) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun b => b)
    (fun d _ ih b => Bool.rec false
      (brk (ih true)) (Bool.and b (Bool.and (Nat.beq (Nat.mod d 2) 1)
        (Bool.and (Nat.ble 3 d) (Nat.ble d 10001))))) l



noncomputable def encK (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun d _ ih acc =>
      let a := Nat.lor acc (Nat.shiftLeft 1 (Nat.div (Nat.sub d 3) 2))
      Bool.rec (brk (ih a)) (brk (ih 0)) (Nat.beq a 0)) l



def smallK : Bool :=
  (List.range 101).all fun n => !(isPr n && n % 2 == 1) || basePrimes.contains n



noncomputable def baseBits : ℕ := primeBitsOf 3 5000 10001 10001 basePrimes []

theorem chainK_true : chainK basePrimes 0 = true := by decide +kernel
theorem oddK_true : oddK basePrimes true = true := by decide +kernel
theorem smallK_true : smallK = true := by decide +kernel
theorem baseBits_eq : Nat.beq baseBits (encK basePrimes 0) = true := by decide +kernel

theorem chainK_spec : ∀ (l : List ℕ) (p : ℕ), chainK l p = true →
    (∀ d ∈ l, p < d) ∧ l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro p _; simp
  | cons d ds ih =>
    intro p h
    change Bool.rec (motive := fun _ => Bool) false (brk (chainK ds d)) (Nat.blt p d) = true at h
    cases hb : Nat.blt p d
    · rw [hb] at h; cases h
    · rw [hb] at h
      have hpd : p < d := by simpa using hb
      obtain ⟨h1, h2⟩ := ih d h
      refine ⟨?_, List.Pairwise.cons h1 h2⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hpd
      · exact hpd.trans (h1 e he)

theorem oddK_spec : ∀ (l : List ℕ) (b : Bool), oddK l b = true →
    ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 10001 := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons d ds ih =>
    intro b h
    change Bool.rec (motive := fun _ => Bool) false (brk (oddK ds true))
      (Bool.and b (Bool.and (Nat.beq (Nat.mod d 2) 1) (Bool.and (Nat.ble 3 d) (Nat.ble d 10001))))
      = true at h
    cases hb : Bool.and b (Bool.and (Nat.beq (Nat.mod d 2) 1) (Bool.and (Nat.ble 3 d)
        (Nat.ble d 10001)))
    · rw [hb] at h; cases h
    · rw [hb] at h
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hb
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2⟩
      · exact ih true h e he

theorem encK_testBit : ∀ (l : List ℕ) (acc i : ℕ),
    (encK l acc).testBit i = true ↔ acc.testBit i = true ∨ ∃ d ∈ l, (d - 3) / 2 = i := by
  intro l
  induction l with
  | nil => intro acc i; simp [encK]
  | cons d ds ih =>
    intro acc i
    have e : encK (d :: ds) acc = encK ds (acc ||| 2 ^ ((d - 3) / 2)) := by
      change Bool.rec (motive := fun _ => ℕ)
        (brk (encK ds (Nat.lor acc (Nat.shiftLeft 1 (Nat.div (Nat.sub d 3) 2)))))
        (brk (encK ds 0)) (Nat.beq (Nat.lor acc (Nat.shiftLeft 1 (Nat.div (Nat.sub d 3) 2))) 0) = _
      have h1 : Nat.lor acc (Nat.shiftLeft 1 (Nat.div (Nat.sub d 3) 2)) = acc ||| 2 ^ ((d - 3) / 2) := by
        rw [← Nat.one_shiftLeft]; rfl
      rw [h1]
      cases hb : Nat.beq (acc ||| 2 ^ ((d - 3) / 2)) 0
      · rfl
      · show brk (encK ds 0) = _
        rw [brk_eq, Nat.eq_of_beq_eq_true hb]
    rw [e, ih, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
    tauto

theorem smallK_spec (p : ℕ) (hp : p.Prime) (ho : p % 2 = 1) (hp101 : p < 101) : p ∈ basePrimes := by
  have h := List.all_eq_true.mp smallK_true p (List.mem_range.mpr hp101)
  have hi : isPr p = true := (isPr_iff (by omega)).mpr hp
  simp only [hi, ho, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_iff_mem] at h
  exact h



theorem baseFacts : BaseFacts := by
  obtain ⟨-, hsorted⟩ := chainK_spec basePrimes 0 chainK_true
  have hodd := oddK_spec basePrimes true oddK_true
  have hodd3 : ∀ d ∈ basePrimes, d % 2 = 1 ∧ 3 ≤ d := fun d hd => ⟨(hodd d hd).1, (hodd d hd).2.1⟩
  have hsmall : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ 10001 → p ∈ basePrimes := by
    intro p hp ho hpp
    exact smallK_spec p hp ho (by nlinarith)
  have hX : ∀ i, baseBits.testBit i = true ↔ i < 5000 ∧ (3 + 2 * i).Prime := by
    intro i
    exact primeBitsOf_testBit (lo := 3) (L := 5000) (hi := 10001) (top := 10001) (E := [])
      hsorted hodd3 hsmall rfl le_rfl (by intro i hi; omega) i
  have heq : baseBits = encK basePrimes 0 := Nat.eq_of_beq_eq_true baseBits_eq
  have key : ∀ i, (i < 5000 ∧ (3 + 2 * i).Prime) ↔ ∃ d ∈ basePrimes, (d - 3) / 2 = i := by
    intro i
    rw [← hX i, heq, encK_testBit]; simp
  refine ⟨hsorted, ?_, ?_⟩
  · intro d hd
    obtain ⟨h1, h2, h3⟩ := hodd d hd
    obtain ⟨-, hp⟩ := (key ((d - 3) / 2)).mpr ⟨d, hd, rfl⟩
    rw [show 3 + 2 * ((d - 3) / 2) = d by omega] at hp
    exact ⟨hp, h1⟩
  · intro p hp ho hpp
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp5 : p ≤ 10001 := by
      by_contra h
      have : 10003 * 10003 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
      simp only [baseCover] at hpp
      exact absurd (le_trans this hpp) (by norm_num)
    obtain ⟨d, hd, hdi⟩ := (key ((p - 3) / 2)).mp ⟨by omega, by
      rw [show 3 + 2 * ((p - 3) / 2) = p by omega]; exact hp⟩
    obtain ⟨h1, h2, -⟩ := hodd d hd
    have : d = p := by omega
    exact this ▸ hd

end PsiFinite
end

namespace PsiFinite

noncomputable def checkSegKShared (num den lo w B : Nat) (s : St) : Option St :=
  let W := Nat.shiftLeft 1 w
  let L := Nat.mul W B
  let top := Nat.sub (Nat.add lo (Nat.mul 2 L)) 1
  let all := Nat.sub (Nat.shiftLeft 1 L) 1
  Bool.rec none
    (match sieveK lo L (Nat.sub top 1) top basePrimes 0 (powsK 64 2 4 2 lo top []) with
      | (marked, powers) =>
        let X := Nat.xor all (Nat.land marked all)
        blockLoopK num den (Nat.mul 2 W) W (Nat.sub (Nat.shiftLeft 1 W) 1) powers B
          (Nat.sub lo 1) (swarK L w X 0) s)
    (Bool.and (Bool.and (Nat.beq (Nat.mod lo 2) 1) (Nat.ble 3 lo)) (Nat.ble top baseCover))

theorem checkSegKShared_eq (num den lo w B : Nat) (s : St) :
    checkSegKShared num den lo w B s = checkSegK num den lo w B s := by
  simp only [checkSegKShared, checkSegK]

theorem checkSegK_eq_some_of_shared {num den lo w B : Nat} {s t : St}
    (h : checkSegKShared num den lo w B s = some t) : checkSegK num den lo w B s = some t :=
  (checkSegKShared_eq num den lo w B s).symm.trans h

end PsiFinite

namespace PsiFinite.GoldbachChebyshev

private theorem encl_two : Encl 2 ⟨693147180559900000000000000000, 693147180560000000000000000000, 693147180559900000000000000000, 693147180560000000000000000000⟩ := by
  have hpsi : Chebyshev.psi 2 = Real.log 2 := by
    have he : Finset.Ioc 0 2 = ({1, 2} : Finset ℕ) := by decide
    have h := psi_natCast 2
    rw [he] at h
    simpa [ArithmeticFunction.vonMangoldt_apply_one,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] using h
  have ⟨hlo, hhi⟩ := TernaryGoldbach.Prelim.RamPf.log_one_add_inv_bounds (a := 1) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at hlo hhi
  unfold Encl
  norm_num [hpsi, D]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem seedCheck0 : checkSegKShared 3 1 3 0
    63 ⟨693147180559900000000000000000, 693147180560000000000000000000, 693147180559900000000000000000, 693147180560000000000000000000⟩ = some ⟨124838529240075645240745917318467, 128306761189240683269584807176939, 4851882988568819927087393629155, 4852034207534705965413867676380⟩ := by
  decide +kernel

theorem seedEnclosure0 : Encl 128 ⟨124838529240075645240745917318467, 128306761189240683269584807176939, 4851882988568819927087393629155, 4852034207534705965413867676380⟩ := by
  have h := seedCheck0
  rw [checkSegKShared_eq] at h
  exact (seg_chain baseFacts h rfl rfl (by decide) encl_two).1

private theorem seedCheck1 : checkSegKShared 3 1 129 1
    224 ⟨124838529240075645240745917318467, 128306761189240683269584807176939, 4851882988568819927087393629155, 4852034207534705965413867676380⟩ = some ⟨1022229310902384215726360648648248, 1027142639648616114922900655862030, 6931324530248309924189725301111, 6931475749214541907726946159222⟩ := by
  decide +kernel

theorem seedEnclosure1 : Encl 1024 ⟨1022229310902384215726360648648248, 1027142639648616114922900655862030, 6931324530248309924189725301111, 6931475749214541907726946159222⟩ := by
  have h := seedCheck1
  rw [checkSegKShared_eq] at h
  exact (seg_chain baseFacts h rfl rfl (by decide) seedEnclosure0).1

private theorem seedCheck2 : checkSegKShared 3 1 1025 2
    384 ⟨1022229310902384215726360648648248, 1027142639648616114922900655862030, 6931324530248309924189725301111, 6931475749214541907726946159222⟩ = some ⟨4103005615974022234543813961323295, 4109437749890526492092882677907622, 8317618891368200458464701035623, 8317770110334432526561625484034⟩ := by
  decide +kernel

theorem seedEnclosure2 : Encl 4096 ⟨4103005615974022234543813961323295, 4109437749890526492092882677907622, 8317618891368200458464701035623, 8317770110334432526561625484034⟩ := by
  have h := seedCheck2
  rw [checkSegKShared_eq] at h
  exact (seg_chain baseFacts h rfl rfl (by decide) seedEnclosure1).1

private theorem seedCheck3 : checkSegKShared 3 1 4097 3
    369 ⟨4103005615974022234543813961323295, 4109437749890526492092882677907622, 8317618891368200458464701035623, 8317770110334432526561625484034⟩ = some ⟨10008860423181462117014233803893425, 10017021464199401209559321897841454, 9210193096625039480214461168513, 9210344315591271549626806685631⟩ := by
  decide +kernel

theorem initialEnclosure : Encl 10000 ⟨10008860423181462117014233803893425, 10017021464199401209559321897841454, 9210193096625039480214461168513, 9210344315591271549626806685631⟩ := by
  have h := seedCheck3
  rw [checkSegKShared_eq] at h
  exact (seg_chain baseFacts h rfl rfl (by decide) seedEnclosure2).1

end PsiFinite.GoldbachChebyshev

namespace PsiFinite.GoldbachChebyshev

set_option maxHeartbeats 40000000 in
private theorem chain0 : Step 10000 ⟨10008860423181462117014233803893425, 10017021464199401209559321897841454, 9210193096625039480214461168513, 9210344315591271549626806685631⟩ 15738640 ⟨15737992725870072653995524861619788994, 15738292773261758146287407192615750368, 16571482117803267966606943410195, 16571633336769500036423399836154⟩ := by
  have check0 : checkSegKShared 47 50 10001 4 512 ⟨10008860423181462117014233803893425, 10017021464199401209559321897841454, 9210193096625039480214461168513, 9210344315591271549626806685631⟩ = some ⟨26368298585724823151182909700039171, 26379911758669492801560518397335327, 10180365769448236883779413314143, 10180516988414468953590025763716⟩ := by
    decide +kernel
  have h0 : Step 10000 ⟨10008860423181462117014233803893425, 10017021464199401209559321897841454, 9210193096625039480214461168513, 9210344315591271549626806685631⟩ 26384 ⟨26368298585724823151182909700039171, 26379911758669492801560518397335327, 10180365769448236883779413314143, 10180516988414468953590025763716⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check0) rfl rfl (by decide)
  have check1 : checkSegKShared 47 50 26385 4 512 ⟨26368298585724823151182909700039171, 26379911758669492801560518397335327, 10180365769448236883779413314143, 10180516988414468953590025763716⟩ = some ⟨42865510214899643396991720857245194, 42878853970020503743523930201784132, 10663398163027556982450207910958, 10663549381993789052261939287832⟩ := by
    decide +kernel
  have h1 : Step 26384 ⟨26368298585724823151182909700039171, 26379911758669492801560518397335327, 10180365769448236883779413314143, 10180516988414468953590025763716⟩ 42768 ⟨42865510214899643396991720857245194, 42878853970020503743523930201784132, 10663398163027556982450207910958, 10663549381993789052261939287832⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check1) rfl rfl (by decide)
  have check2 : checkSegKShared 47 50 42769 5 256 ⟨42865510214899643396991720857245194, 42878853970020503743523930201784132, 10663398163027556982450207910958, 10663549381993789052261939287832⟩ = some ⟨59258377923664248166532767695737171, 59273864286502655747094745568361590, 10987718405825269895022536493599, 10987869624791501964837848747669⟩ := by
    decide +kernel
  have h2 : Step 42768 ⟨42865510214899643396991720857245194, 42878853970020503743523930201784132, 10663398163027556982450207910958, 10663549381993789052261939287832⟩ 59152 ⟨59258377923664248166532767695737171, 59273864286502655747094745568361590, 10987718405825269895022536493599, 10987869624791501964837848747669⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check2) rfl rfl (by decide)
  have check3 : checkSegKShared 47 50 59153 4 512 ⟨59258377923664248166532767695737171, 59273864286502655747094745568361590, 10987718405825269895022536493599, 10987869624791501964837848747669⟩ = some ⟨75507485684094796059900857371251764, 75523890950566501423107048465549372, 11232217367434924724109456638474, 11232368586401156793924776068910⟩ := by
    decide +kernel
  have h3 : Step 59152 ⟨59258377923664248166532767695737171, 59273864286502655747094745568361590, 10987718405825269895022536493599, 10987869624791501964837848747669⟩ 75536 ⟨75507485684094796059900857371251764, 75523890950566501423107048465549372, 11232217367434924724109456638474, 11232368586401156793924776068910⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check3) rfl rfl (by decide)
  have check4 : checkSegKShared 47 50 75537 5 512 ⟨75507485684094796059900857371251764, 75523890950566501423107048465549372, 11232217367434924724109456638474, 11232368586401156793924776068910⟩ = some ⟨108288185383030208715654715611689810, 108307046989511215772533421360625613, 11592550091397245612266066772577, 11592701310363477682081507997928⟩ := by
    decide +kernel
  have h4 : Step 75536 ⟨75507485684094796059900857371251764, 75523890950566501423107048465549372, 11232217367434924724109456638474, 11232368586401156793924776068910⟩ 108304 ⟨108288185383030208715654715611689810, 108307046989511215772533421360625613, 11592550091397245612266066772577, 11592701310363477682081507997928⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check4) rfl rfl (by decide)
  have check5 : checkSegKShared 47 50 108305 6 256 ⟨108288185383030208715654715611689810, 108307046989511215772533421360625613, 11592550091397245612266066772577, 11592701310363477682081507997928⟩ = some ⟨141137690943810010248458045359874498, 141159867712436072964504187034070636, 11856878401975665025711773563913, 11857029620941897095528021034509⟩ := by
    decide +kernel
  have h5 : Step 108304 ⟨108288185383030208715654715611689810, 108307046989511215772533421360625613, 11592550091397245612266066772577, 11592701310363477682081507997928⟩ 141072 ⟨141137690943810010248458045359874498, 141159867712436072964504187034070636, 11856878401975665025711773563913, 11857029620941897095528021034509⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check5) rfl rfl (by decide)
  have check6 : checkSegKShared 47 50 141073 6 512 ⟨141137690943810010248458045359874498, 141159867712436072964504187034070636, 11856878401975665025711773563913, 11857029620941897095528021034509⟩ = some ⟨206573246977713225040956976319142012, 206600291363706363231331471594262300, 12238431281735289588974912706373, 12238582500701521658791346723294⟩ := by
    decide +kernel
  have h6 : Step 141072 ⟨141137690943810010248458045359874498, 141159867712436072964504187034070636, 11856878401975665025711773563913, 11857029620941897095528021034509⟩ 206608 ⟨206573246977713225040956976319142012, 206600291363706363231331471594262300, 12238431281735289588974912706373, 12238582500701521658791346723294⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check6) rfl rfl (by decide)
  have check7 : checkSegKShared 47 50 206609 6 512 ⟨206573246977713225040956976319142012, 206600291363706363231331471594262300, 12238431281735289588974912706373, 12238582500701521658791346723294⟩ = some ⟨272195030670901121455611412727306440, 272225729865370654023250541635565028, 12513939341602729675801652236466, 12514090560568961745618103262894⟩ := by
    decide +kernel
  have h7 : Step 206608 ⟨206573246977713225040956976319142012, 206600291363706363231331471594262300, 12238431281735289588974912706373, 12238582500701521658791346723294⟩ 272144 ⟨272195030670901121455611412727306440, 272225729865370654023250541635565028, 12513939341602729675801652236466, 12514090560568961745618103262894⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check7) rfl rfl (by decide)
  have check8 : checkSegKShared 47 50 272145 5 2048 ⟨272195030670901121455611412727306440, 272225729865370654023250541635565028, 12513939341602729675801652236466, 12514090560568961745618103262894⟩ = some ⟨403094680199521024077862478128778766, 403128912474533016113704195879782159, 12907080402140504046825479596132, 12907231621106736116641930686706⟩ := by
    decide +kernel
  have h8 : Step 272144 ⟨272195030670901121455611412727306440, 272225729865370654023250541635565028, 12513939341602729675801652236466, 12514090560568961745618103262894⟩ 403216 ⟨403094680199521024077862478128778766, 403128912474533016113704195879782159, 12907080402140504046825479596132, 12907231621106736116641930686706⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check8) rfl rfl (by decide)
  have check9 : checkSegKShared 47 50 403217 6 1024 ⟨403094680199521024077862478128778766, 403128912474533016113704195879782159, 12907080402140504046825479596132, 12907231621106736116641930686706⟩ = some ⟨534462244023061812676936151772448705, 534500765198794706211660303063860744, 13188543023049973482412180915904, 13188694242016205552228632320443⟩ := by
    decide +kernel
  have h9 : Step 403216 ⟨403094680199521024077862478128778766, 403128912474533016113704195879782159, 12907080402140504046825479596132, 12907231621106736116641930686706⟩ 534288 ⟨534462244023061812676936151772448705, 534500765198794706211660303063860744, 13188543023049973482412180915904, 13188694242016205552228632320443⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check9) rfl rfl (by decide)
  have check10 : checkSegKShared 47 50 534289 7 1024 ⟨534462244023061812676936151772448705, 534500765198794706211660303063860744, 13188543023049973482412180915904, 13188694242016205552228632320443⟩ = some ⟨796500978286483388773683824268241254, 796550085195415597939503619199048312, 13587749755827469228198886846281, 13587900974793701298015342345601⟩ := by
    decide +kernel
  have h10 : Step 534288 ⟨534462244023061812676936151772448705, 534500765198794706211660303063860744, 13188543023049973482412180915904, 13188694242016205552228632320443⟩ 796432 ⟨796500978286483388773683824268241254, 796550085195415597939503619199048312, 13587749755827469228198886846281, 13587900974793701298015342345601⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check10) rfl rfl (by decide)
  have check11 : checkSegKShared 47 50 796433 7 1024 ⟨796500978286483388773683824268241254, 796550085195415597939503619199048312, 13587749755827469228198886846281, 13587900974793701298015342345601⟩ = some ⟨1058144439618124143477925084088935833, 1058201723489180650793871557891871184, 13872287891345017432265517564314, 13872439110311249502081973403109⟩ := by
    decide +kernel
  have h11 : Step 796432 ⟨796500978286483388773683824268241254, 796550085195415597939503619199048312, 13587749755827469228198886846281, 13587900974793701298015342345601⟩ 1058576 ⟨1058144439618124143477925084088935833, 1058201723489180650793871557891871184, 13872287891345017432265517564314, 13872439110311249502081973403109⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check11) rfl rfl (by decide)
  have check12 : checkSegKShared 47 50 1058577 7 2048 ⟨1058144439618124143477925084088935833, 1058201723489180650793871557891871184, 13872287891345017432265517564314, 13872439110311249502081973403109⟩ = some ⟨1582671783927952278830221687740536270, 1582742022898003226066747282470414743, 14274599146997535544414550514292, 14274750365963767614231006428011⟩ := by
    decide +kernel
  have h12 : Step 1058576 ⟨1058144439618124143477925084088935833, 1058201723489180650793871557891871184, 13872287891345017432265517564314, 13872439110311249502081973403109⟩ 1582864 ⟨1582671783927952278830221687740536270, 1582742022898003226066747282470414743, 14274599146997535544414550514292, 14274750365963767614231006428011⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check12) rfl rfl (by decide)
  have check13 : checkSegKShared 47 50 1582865 8 1024 ⟨1582671783927952278830221687740536270, 1582742022898003226066747282470414743, 14274599146997535544414550514292, 14274750365963767614231006428011⟩ = some ⟨2107413796614588031172900663148222707, 2107499705421913360029882294546466369, 14560700555317283862252018968746, 14560851774283515932068475235602⟩ := by
    decide +kernel
  have h13 : Step 1582864 ⟨1582671783927952278830221687740536270, 1582742022898003226066747282470414743, 14274599146997535544414550514292, 14274750365963767614231006428011⟩ 2107152 ⟨2107413796614588031172900663148222707, 2107499705421913360029882294546466369, 14560700555317283862252018968746, 14560851774283515932068475235602⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check13) rfl rfl (by decide)
  have check14 : checkSegKShared 47 50 2107153 8 2048 ⟨2107413796614588031172900663148222707, 2107499705421913360029882294546466369, 14560700555317283862252018968746, 14560851774283515932068475235602⟩ = some ⟨3155532317951410345671528067325618032, 3155642955204846720317087183882004337, 14964582496838254368146004475319, 14964733715804486437962460819117⟩ := by
    decide +kernel
  have h14 : Step 2107152 ⟨2107413796614588031172900663148222707, 2107499705421913360029882294546466369, 14560700555317283862252018968746, 14560851774283515932068475235602⟩ 3155728 ⟨3155532317951410345671528067325618032, 3155642955204846720317087183882004337, 14964582496838254368146004475319, 14964733715804486437962460819117⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check14) rfl rfl (by decide)
  have check15 : checkSegKShared 47 50 3155729 7 4096 ⟨3155532317951410345671528067325618032, 3155642955204846720317087183882004337, 14964582496838254368146004475319, 14964733715804486437962460819117⟩ = some ⟨4204330032391766944448473417656423928, 4204456025435598550169754718224792294, 15251472045097172628760370666070, 15251623264063404698576827026252⟩ := by
    decide +kernel
  have h15 : Step 3155728 ⟨3155532317951410345671528067325618032, 3155642955204846720317087183882004337, 14964582496838254368146004475319, 14964733715804486437962460819117⟩ 4204304 ⟨4204330032391766944448473417656423928, 4204456025435598550169754718224792294, 15251472045097172628760370666070, 15251623264063404698576827026252⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check15) rfl rfl (by decide)
  have check16 : checkSegKShared 47 50 4204305 8 2048 ⟨4204330032391766944448473417656423928, 4204456025435598550169754718224792294, 15251472045097172628760370666070, 15251623264063404698576827026252⟩ = some ⟨5253784894859505468666808554152247776, 5253928641630107251216964834558044506, 15474139780234933213711024136865, 15474290999201165283527480505239⟩ := by
    decide +kernel
  have h16 : Step 4204304 ⟨4204330032391766944448473417656423928, 4204456025435598550169754718224792294, 15251472045097172628760370666070, 15251623264063404698576827026252⟩ 5252880 ⟨5253784894859505468666808554152247776, 5253928641630107251216964834558044506, 15474139780234933213711024136865, 15474290999201165283527480505239⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check16) rfl rfl (by decide)
  have check17 : checkSegKShared 47 50 5252881 8 2048 ⟨5253784894859505468666808554152247776, 5253928641630107251216964834558044506, 15474139780234933213711024136865, 15474290999201165283527480505239⟩ = some ⟨6301556637937132609793703745140978968, 6301716543921256923392583187239055495, 15656144000419670139093605836583, 15656295219385902208910062213149⟩ := by
    decide +kernel
  have h17 : Step 5252880 ⟨5253784894859505468666808554152247776, 5253928641630107251216964834558044506, 15474139780234933213711024136865, 15474290999201165283527480505239⟩ 6301456 ⟨6301556637937132609793703745140978968, 6301716543921256923392583187239055495, 15656144000419670139093605836583, 15656295219385902208910062213149⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check17) rfl rfl (by decide)
  have check18 : checkSegKShared 47 50 6301457 8 2048 ⟨6301556637937132609793703745140978968, 6301716543921256923392583187239055495, 15656144000419670139093605836583, 15656295219385902208910062213149⟩ = some ⟨7350234292384876681204222862162750123, 7350409285998929571217740802979458764, 15810067949569895249655308440979, 15810219168536127319471764825737⟩ := by
    decide +kernel
  have h18 : Step 6301456 ⟨6301556637937132609793703745140978968, 6301716543921256923392583187239055495, 15656144000419670139093605836583, 15656295219385902208910062213149⟩ 7350032 ⟨7350234292384876681204222862162750123, 7350409285998929571217740802979458764, 15810067949569895249655308440979, 15810219168536127319471764825737⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check18) rfl rfl (by decide)
  have check19 : checkSegKShared 47 50 7350033 9 1024 ⟨7350234292384876681204222862162750123, 7350409285998929571217740802979458764, 15810067949569895249655308440979, 15810219168536127319471764825737⟩ = some ⟨8398266048237106864996335134210101304, 8398459620022525189805351146527541317, 15943429260444555154262727515454, 15943580479410787224079183905335⟩ := by
    decide +kernel
  have h19 : Step 7350032 ⟨7350234292384876681204222862162750123, 7350409285998929571217740802979458764, 15810067949569895249655308440979, 15810219168536127319471764825737⟩ 8398608 ⟨8398266048237106864996335134210101304, 8398459620022525189805351146527541317, 15943429260444555154262727515454, 15943580479410787224079183905335⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check19) rfl rfl (by decide)
  have check20 : checkSegKShared 47 50 8398609 9 1024 ⟨8398266048237106864996335134210101304, 8398459620022525189805351146527541317, 15943429260444555154262727515454, 15943580479410787224079183905335⟩ = some ⟨9446867244830245003494292710011150511, 9447078254323224342887592053033519507, 16061079990293123969507281801246, 16061231209259356039323738195223⟩ := by
    decide +kernel
  have h20 : Step 8398608 ⟨8398266048237106864996335134210101304, 8398459620022525189805351146527541317, 15943429260444555154262727515454, 15943580479410787224079183905335⟩ 9447184 ⟨9446867244830245003494292710011150511, 9447078254323224342887592053033519507, 16061079990293123969507281801246, 16061231209259356039323738195223⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check20) rfl rfl (by decide)
  have check21 : checkSegKShared 47 50 9447185 8 2048 ⟨9446867244830245003494292710011150511, 9447078254323224342887592053033519507, 16061079990293123969507281801246, 16061231209259356039323738195223⟩ = some ⟨10495024807389770395175984974233603881, 10495248995779702567014837224606713043, 16166334648699777921460126604894, 16166485867666009991276583007063⟩ := by
    decide +kernel
  have h21 : Step 9447184 ⟨9446867244830245003494292710011150511, 9447078254323224342887592053033519507, 16061079990293123969507281801246, 16061231209259356039323738195223⟩ 10495760 ⟨10495024807389770395175984974233603881, 10495248995779702567014837224606713043, 16166334648699777921460126604894, 16166485867666009991276583007063⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check21) rfl rfl (by decide)
  have check22 : checkSegKShared 47 50 10495761 9 1024 ⟨10495024807389770395175984974233603881, 10495248995779702567014837224606713043, 16166334648699777921460126604894, 16166485867666009991276583007063⟩ = some ⟨11544480071242442689245365867041917878, 11544720065940946412970168586952886357, 16261558209690234378790555043784, 16261709428656466448607011450049⟩ := by
    decide +kernel
  have h22 : Step 10495760 ⟨10495024807389770395175984974233603881, 10495248995779702567014837224606713043, 16166334648699777921460126604894, 16166485867666009991276583007063⟩ 11544336 ⟨11544480071242442689245365867041917878, 11544720065940946412970168586952886357, 16261558209690234378790555043784, 16261709428656466448607011450049⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check22) rfl rfl (by decide)
  have check23 : checkSegKShared 47 50 11544337 9 1024 ⟨11544480071242442689245365867041917878, 11544720065940946412970168586952886357, 16261558209690234378790555043784, 16261709428656466448607011450049⟩ = some ⟨12593342426740272694790130246936262095, 12593597610254408226318791287958870376, 16348497398603212487549858042218, 16348648617569444557366314452579⟩ := by
    decide +kernel
  have h23 : Step 11544336 ⟨11544480071242442689245365867041917878, 11544720065940946412970168586952886357, 16261558209690234378790555043784, 16261709428656466448607011450049⟩ 12592912 ⟨12593342426740272694790130246936262095, 12593597610254408226318791287958870376, 16348497398603212487549858042218, 16348648617569444557366314452579⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check23) rfl rfl (by decide)
  have check24 : checkSegKShared 47 50 12592913 8 2048 ⟨12593342426740272694790130246936262095, 12593597610254408226318791287958870376, 16348497398603212487549858042218, 16348648617569444557366314452579⟩ = some ⟨13640535694907944348256803953997677695, 13640803036288742879196616248967520609, 16428479019987557296507327481411, 16428630238953789366323783899964⟩ := by
    decide +kernel
  have h24 : Step 12592912 ⟨12593342426740272694790130246936262095, 12593597610254408226318791287958870376, 16348497398603212487549858042218, 16348648617569444557366314452579⟩ 13641488 ⟨13640535694907944348256803953997677695, 13640803036288742879196616248967520609, 16428479019987557296507327481411, 16428630238953789366323783899964⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check24) rfl rfl (by decide)
  have check25 : checkSegKShared 47 50 13641489 10 512 ⟨13640535694907944348256803953997677695, 13640803036288742879196616248967520609, 16428479019987557296507327481411, 16428630238953789366323783899964⟩ = some ⟨14689771862671061829106777445996002136, 14690058057212092776230272876840583603, 16502534629494668032723095180623, 16502685848460900102539551602486⟩ := by
    decide +kernel
  have h25 : Step 13641488 ⟨13640535694907944348256803953997677695, 13640803036288742879196616248967520609, 16428479019987557296507327481411, 16428630238953789366323783899964⟩ 14690064 ⟨14689771862671061829106777445996002136, 14690058057212092776230272876840583603, 16502534629494668032723095180623, 16502685848460900102539551602486⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check25) rfl rfl (by decide)
  have check26 : checkSegKShared 47 50 14690065 9 1024 ⟨14689771862671061829106777445996002136, 14690058057212092776230272876840583603, 16502534629494668032723095180623, 16502685848460900102539551602486⟩ = some ⟨15737992725870072653995524861619788994, 15738292773261758146287407192615750368, 16571482117803267966606943410195, 16571633336769500036423399836154⟩ := by
    decide +kernel
  have h26 : Step 14690064 ⟨14689771862671061829106777445996002136, 14690058057212092776230272876840583603, 16502534629494668032723095180623, 16502685848460900102539551602486⟩ 15738640 ⟨15737992725870072653995524861619788994, 15738292773261758146287407192615750368, 16571482117803267966606943410195, 16571633336769500036423399836154⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check26) rfl rfl (by decide)
  exact ((((h0.comp (h1.comp h2)).comp (h3.comp (h4.comp h5))).comp ((h6.comp (h7.comp h8)).comp ((h9.comp h10).comp (h11.comp h12)))).comp (((h13.comp (h14.comp h15)).comp ((h16.comp h17).comp (h18.comp h19))).comp ((h20.comp (h21.comp h22)).comp ((h23.comp h24).comp (h25.comp h26)))))

set_option maxHeartbeats 40000000 in
private theorem chain1 : Step 15738640 ⟨15737992725870072653995524861619788994, 15738292773261758146287407192615750368, 16571482117803267966606943410195, 16571633336769500036423399836154⟩ 44050192 ⟨44048828814906871391870933804868623084, 44049478843218467672452876406445692359, 17600692993669134745696857267872, 17600844212635366815513313772679⟩ := by
  have check27 : checkSegKShared 47 50 15738641 9 1024 ⟨15737992725870072653995524861619788994, 15738292773261758146287407192615750368, 16571482117803267966606943410195, 16571633336769500036423399836154⟩ = some ⟨16786286681541194499825878800209925175, 16786600252836747247984753947557005607, 16635980926970168675517416568377, 16636132145936400745333872998432⟩ := by
    decide +kernel
  have h27 : Step 15738640 ⟨15737992725870072653995524861619788994, 15738292773261758146287407192615750368, 16571482117803267966606943410195, 16571633336769500036423399836154⟩ 16787216 ⟨16786286681541194499825878800209925175, 16786600252836747247984753947557005607, 16635980926970168675517416568377, 16636132145936400745333872998432⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check27) rfl rfl (by decide)
  have check28 : checkSegKShared 47 50 16787217 9 1024 ⟨16786286681541194499825878800209925175, 16786600252836747247984753947557005607, 16635980926970168675517416568377, 16636132145936400745333872998432⟩ = some ⟨17836348899757480148502387753196944369, 17836675726602989801087593174218168520, 16696570507502781484386231261577, 16696721726469013554202687695728⟩ := by
    decide +kernel
  have h28 : Step 16787216 ⟨16786286681541194499825878800209925175, 16786600252836747247984753947557005607, 16635980926970168675517416568377, 16636132145936400745333872998432⟩ 17835792 ⟨17836348899757480148502387753196944369, 17836675726602989801087593174218168520, 16696570507502781484386231261577, 16696721726469013554202687695728⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check28) rfl rfl (by decide)
  have check29 : checkSegKShared 47 50 17835793 9 1024 ⟨17836348899757480148502387753196944369, 17836675726602989801087593174218168520, 16696570507502781484386231261577, 16696721726469013554202687695728⟩ = some ⟨18884959636308440185687945049983346821, 18885299441694176497273886967807442955, 16753697772504032287557466699309, 16753848991470264357373923137556⟩ := by
    decide +kernel
  have h29 : Step 17835792 ⟨17836348899757480148502387753196944369, 17836675726602989801087593174218168520, 16696570507502781484386231261577, 16696721726469013554202687695728⟩ 18884368 ⟨18884959636308440185687945049983346821, 18885299441694176497273886967807442955, 16753697772504032287557466699309, 16753848991470264357373923137556⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check29) rfl rfl (by decide)
  have check30 : checkSegKShared 47 50 18884369 10 512 ⟨18884959636308440185687945049983346821, 18885299441694176497273886967807442955, 16753697772504032287557466699309, 16753848991470264357373923137556⟩ = some ⟨19933059062841820075119263550372266751, 19933414905109887016345824767335926548, 16807737122938284404146186508385, 16807888341904516473962642948680⟩ := by
    decide +kernel
  have h30 : Step 18884368 ⟨18884959636308440185687945049983346821, 18885299441694176497273886967807442955, 16753697772504032287557466699309, 16753848991470264357373923137556⟩ 19932944 ⟨19933059062841820075119263550372266751, 19933414905109887016345824767335926548, 16807737122938284404146186508385, 16807888341904516473962642948680⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check30) rfl rfl (by decide)
  have check31 : checkSegKShared 47 50 19932945 10 512 ⟨19933059062841820075119263550372266751, 19933414905109887016345824767335926548, 16807737122938284404146186508385, 16807888341904516473962642948680⟩ = some ⟨20980953329122986913835567031465673993, 20981324818297007841245605695509171081, 16859005332909246481549755586955, 16859156551875478551366212029298⟩ := by
    decide +kernel
  have h31 : Step 19932944 ⟨19933059062841820075119263550372266751, 19933414905109887016345824767335926548, 16807737122938284404146186508385, 16807888341904516473962642948680⟩ 20981520 ⟨20980953329122986913835567031465673993, 20981324818297007841245605695509171081, 16859005332909246481549755586955, 16859156551875478551366212029298⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check31) rfl rfl (by decide)
  have check32 : checkSegKShared 47 50 20981521 10 512 ⟨20980953329122986913835567031465673993, 20981324818297007841245605695509171081, 16859005332909246481549755586955, 16859156551875478551366212029298⟩ = some ⟨22031310058424098838225669128214505936, 22031696880746407576336055497757607105, 16907772801111941445497008323876, 16907924020078173515313464768267⟩ := by
    decide +kernel
  have h32 : Step 20981520 ⟨20980953329122986913835567031465673993, 20981324818297007841245605695509171081, 16859005332909246481549755586955, 16859156551875478551366212029298⟩ 22030096 ⟨22031310058424098838225669128214505936, 22031696880746407576336055497757607105, 16907772801111941445497008323876, 16907924020078173515313464768267⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check32) rfl rfl (by decide)
  have check33 : checkSegKShared 47 50 22030097 9 1024 ⟨22031310058424098838225669128214505936, 22031696880746407576336055497757607105, 16907772801111941445497008323876, 16907924020078173515313464768267⟩ = some ⟨23078882040839182903062931900155496536, 23079281028848868037895651314186908636, 16954272183602797503997337292316, 16954423402569029573813793740803⟩ := by
    decide +kernel
  have h33 : Step 22030096 ⟨22031310058424098838225669128214505936, 22031696880746407576336055497757607105, 16907772801111941445497008323876, 16907924020078173515313464768267⟩ 23078672 ⟨23078882040839182903062931900155496536, 23079281028848868037895651314186908636, 16954272183602797503997337292316, 16954423402569029573813793740803⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check33) rfl rfl (by decide)
  have check34 : checkSegKShared 47 50 23078673 10 512 ⟨23078882040839182903062931900155496536, 23079281028848868037895651314186908636, 16954272183602797503997337292316, 16954423402569029573813793740803⟩ = some ⟨24125650604692676215033201468716552011, 24126064267848393060076450543892106853, 16998705106844218673834150309517, 16998856325810450743650606760052⟩ := by
    decide +kernel
  have h34 : Step 23078672 ⟨23078882040839182903062931900155496536, 23079281028848868037895651314186908636, 16954272183602797503997337292316, 16954423402569029573813793740803⟩ 24127248 ⟨24125650604692676215033201468716552011, 24126064267848393060076450543892106853, 16998705106844218673834150309517, 16998856325810450743650606760052⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check34) rfl rfl (by decide)
  have check35 : checkSegKShared 47 50 24127249 10 512 ⟨24125650604692676215033201468716552011, 24126064267848393060076450543892106853, 16998705106844218673834150309517, 16998856325810450743650606760052⟩ = some ⟨25175557254328188279746244271797636103, 25175985371453850330360081916896612636, 17041247451565926456428346743333, 17041398670532158526244803195916⟩ := by
    decide +kernel
  have h35 : Step 24127248 ⟨24125650604692676215033201468716552011, 24126064267848393060076450543892106853, 16998705106844218673834150309517, 16998856325810450743650606760052⟩ 25175824 ⟨25175557254328188279746244271797636103, 25175985371453850330360081916896612636, 17041247451565926456428346743333, 17041398670532158526244803195916⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check35) rfl rfl (by decide)
  have check36 : checkSegKShared 47 50 25175825 10 512 ⟨25175557254328188279746244271797636103, 25175985371453850330360081916896612636, 17041247451565926456428346743333, 17041398670532158526244803195916⟩ = some ⟨26223248047374250108672538557638734390, 26223690344114357950138844716967219389, 17082053557701448464186526061150, 17082204776667680534002982515781⟩ := by
    decide +kernel
  have h36 : Step 25175824 ⟨25175557254328188279746244271797636103, 25175985371453850330360081916896612636, 17041247451565926456428346743333, 17041398670532158526244803195916⟩ 26224400 ⟨26223248047374250108672538557638734390, 26223690344114357950138844716967219389, 17082053557701448464186526061150, 17082204776667680534002982515781⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check36) rfl rfl (by decide)
  have check37 : checkSegKShared 47 50 26224401 10 512 ⟨26223248047374250108672538557638734390, 26223690344114357950138844716967219389, 17082053557701448464186526061150, 17082204776667680534002982515781⟩ = some ⟨27272353734173056786193670035485319122, 27272810004963464917218215973450540355, 17121259604429374416064064488374, 17121410823395606485880520945053⟩ := by
    decide +kernel
  have h37 : Step 26224400 ⟨26223248047374250108672538557638734390, 26223690344114357950138844716967219389, 17082053557701448464186526061150, 17082204776667680534002982515781⟩ 27272976 ⟨27272353734173056786193670035485319122, 27272810004963464917218215973450540355, 17121259604429374416064064488374, 17121410823395606485880520945053⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check37) rfl rfl (by decide)
  have check38 : checkSegKShared 47 50 27272977 10 512 ⟨27272353734173056786193670035485319122, 27272810004963464917218215973450540355, 17121259604429374416064064488374, 17121410823395606485880520945053⟩ = some ⟨28322320444003321670501859453972906266, 28322790491806495761472959435802974318, 17158986352196947880841480092434, 17159137571163179950657936551161⟩ := by
    decide +kernel
  have h38 : Step 27272976 ⟨27272353734173056786193670035485319122, 27272810004963464917218215973450540355, 17121259604429374416064064488374, 17121410823395606485880520945053⟩ 28321552 ⟨28322320444003321670501859453972906266, 28322790491806495761472959435802974318, 17158986352196947880841480092434, 17159137571163179950657936551161⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check38) rfl rfl (by decide)
  have check39 : checkSegKShared 47 50 28321553 10 512 ⟨28322320444003321670501859453972906266, 28322790491806495761472959435802974318, 17158986352196947880841480092434, 17159137571163179950657936551161⟩ = some ⟨29369734071313350582333391124322828902, 29370217669613657069681230967935142110, 17195341386002790528669363412418, 17195492604969022598485819873193⟩ := by
    decide +kernel
  have h39 : Step 28321552 ⟨28322320444003321670501859453972906266, 28322790491806495761472959435802974318, 17158986352196947880841480092434, 17159137571163179950657936551161⟩ 29370128 ⟨29369734071313350582333391124322828902, 29370217669613657069681230967935142110, 17195341386002790528669363412418, 17195492604969022598485819873193⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check39) rfl rfl (by decide)
  have check40 : checkSegKShared 47 50 29370129 9 1024 ⟨29369734071313350582333391124322828902, 29370217669613657069681230967935142110, 17195341386002790528669363412418, 17195492604969022598485819873193⟩ = some ⟨30421075177611064841831714224981847190, 30421570104436985155421904790469391161, 17230420964986424760371918730669, 17230572183952656830188375195540⟩ := by
    decide +kernel
  have h40 : Step 29370128 ⟨29369734071313350582333391124322828902, 29370217669613657069681230967935142110, 17195341386002790528669363412418, 17195492604969022598485819873193⟩ 30418704 ⟨30421075177611064841831714224981847190, 30421570104436985155421904790469391161, 17230420964986424760371918730669, 17230572183952656830188375195540⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check40) rfl rfl (by decide)
  have check41 : checkSegKShared 47 50 30418705 9 1024 ⟨30421075177611064841831714224981847190, 30421570104436985155421904790469391161, 17230420964986424760371918730669, 17230572183952656830188375195540⟩ = some ⟨31467706688693840982358545440966318502, 31468212800415390274305107277068210605, 17264311558431942576227560009139, 17264462777398174646044016478106⟩ := by
    decide +kernel
  have h41 : Step 30418704 ⟨30421075177611064841831714224981847190, 30421570104436985155421904790469391161, 17230420964986424760371918730669, 17230572183952656830188375195540⟩ 31467280 ⟨31467706688693840982358545440966318502, 31468212800415390274305107277068210605, 17264311558431942576227560009139, 17264462777398174646044016478106⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check41) rfl rfl (by decide)
  have check42 : checkSegKShared 47 50 31467281 10 512 ⟨31467706688693840982358545440966318502, 31468212800415390274305107277068210605, 17264311558431942576227560009139, 17264462777398174646044016478106⟩ = some ⟨32516819162372038741369018688325168783, 32517338341342251526343050963016313982, 17297091129898648166367401935898, 17297242348864880236183858406913⟩ := by
    decide +kernel
  have h42 : Step 31467280 ⟨31467706688693840982358545440966318502, 31468212800415390274305107277068210605, 17264311558431942576227560009139, 17264462777398174646044016478106⟩ 32515856 ⟨32516819162372038741369018688325168783, 32517338341342251526343050963016313982, 17297091129898648166367401935898, 17297242348864880236183858406913⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check42) rfl rfl (by decide)
  have check43 : checkSegKShared 47 50 32515857 10 512 ⟨32516819162372038741369018688325168783, 32517338341342251526343050963016313982, 17297091129898648166367401935898, 17297242348864880236183858406913⟩ = some ⟨33566551356062548455481654864619286114, 33567083462446029669494197795476472258, 17328830217471266735472976325795, 17328981436437498805289432798858⟩ := by
    decide +kernel
  have h43 : Step 32515856 ⟨32516819162372038741369018688325168783, 32517338341342251526343050963016313982, 17297091129898648166367401935898, 17297242348864880236183858406913⟩ 33564432 ⟨33566551356062548455481654864619286114, 33567083462446029669494197795476472258, 17328830217471266735472976325795, 17328981436437498805289432798858⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check43) rfl rfl (by decide)
  have check44 : checkSegKShared 47 50 33564433 10 512 ⟨33566551356062548455481654864619286114, 33567083462446029669494197795476472258, 17328830217471266735472976325795, 17328981436437498805289432798858⟩ = some ⟨34611308511649553803358521354491172249, 34611853346163048898016839044591262631, 17359592847781128663429807975572, 17359744066747360733246264450683⟩ := by
    decide +kernel
  have h44 : Step 33564432 ⟨33566551356062548455481654864619286114, 33567083462446029669494197795476472258, 17328830217471266735472976325795, 17328981436437498805289432798858⟩ 34613008 ⟨34611308511649553803358521354491172249, 34611853346163048898016839044591262631, 17359592847781128663429807975572, 17359744066747360733246264450683⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check44) rfl rfl (by decide)
  have check45 : checkSegKShared 47 50 34613009 9 1024 ⟨34611308511649553803358521354491172249, 34611853346163048898016839044591262631, 17359592847781128663429807975572, 17359744066747360733246264450683⟩ = some ⟨35659169876530173405379451431023055804, 35659725588771314705127784492908289749, 17389437313579274489846998250186, 17389588532545506559663454729393⟩ := by
    decide +kernel
  have h45 : Step 34613008 ⟨34611308511649553803358521354491172249, 34611853346163048898016839044591262631, 17359592847781128663429807975572, 17359744066747360733246264450683⟩ 35661584 ⟨35659169876530173405379451431023055804, 35659725588771314705127784492908289749, 17389437313579274489846998250186, 17389588532545506559663454729393⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check45) rfl rfl (by decide)
  have check46 : checkSegKShared 47 50 35661585 9 1024 ⟨35659169876530173405379451431023055804, 35659725588771314705127784492908289749, 17389437313579274489846998250186, 17389588532545506559663454729393⟩ = some ⟨36707269139450825360515505784683527752, 36707835662686239648481979547065130627, 17418416838597801917159448706628, 17418568057564033986975905189931⟩ := by
    decide +kernel
  have h46 : Step 35661584 ⟨35659169876530173405379451431023055804, 35659725588771314705127784492908289749, 17389437313579274489846998250186, 17389588532545506559663454729393⟩ 36710160 ⟨36707269139450825360515505784683527752, 36707835662686239648481979547065130627, 17418416838597801917159448706628, 17418568057564033986975905189931⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check46) rfl rfl (by decide)
  have check47 : checkSegKShared 47 50 36710161 8 2048 ⟨36707269139450825360515505784683527752, 36707835662686239648481979547065130627, 17418416838597801917159448706628, 17418568057564033986975905189931⟩ = some ⟨37756055536076757452160157169418637865, 37756631984352845016802354594509058110, 17446580148753873468625926727532, 17446731367720105538442383219027⟩ := by
    decide +kernel
  have h47 : Step 36710160 ⟨36707269139450825360515505784683527752, 36707835662686239648481979547065130627, 17418416838597801917159448706628, 17418568057564033986975905189931⟩ 37758736 ⟨37756055536076757452160157169418637865, 37756631984352845016802354594509058110, 17446580148753873468625926727532, 17446731367720105538442383219027⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check47) rfl rfl (by decide)
  have check48 : checkSegKShared 47 50 37758737 9 1024 ⟨37756055536076757452160157169418637865, 37756631984352845016802354594509058110, 17446580148753873468625926727532, 17446731367720105538442383219027⟩ = some ⟨38806597468338546192974887435218141012, 38807184624502519452991217299901081863, 17473971965095455443156993159393, 17474123184061687512973449654984⟩ := by
    decide +kernel
  have h48 : Step 37758736 ⟨37756055536076757452160157169418637865, 37756631984352845016802354594509058110, 17446580148753873468625926727532, 17446731367720105538442383219027⟩ 38807312 ⟨38806597468338546192974887435218141012, 38807184624502519452991217299901081863, 17473971965095455443156993159393, 17474123184061687512973449654984⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check48) rfl rfl (by decide)
  have check49 : checkSegKShared 47 50 38807313 10 512 ⟨38806597468338546192974887435218141012, 38807184624502519452991217299901081863, 17473971965095455443156993159393, 17474123184061687512973449654984⟩ = some ⟨39857852635867471957495706780795894709, 39858452013010099598048695544403062965, 17500633431012587961093636417665, 17500784649978820030910092915304⟩ := by
    decide +kernel
  have h49 : Step 38807312 ⟨38806597468338546192974887435218141012, 38807184624502519452991217299901081863, 17473971965095455443156993159393, 17474123184061687512973449654984⟩ 39855888 ⟨39857852635867471957495706780795894709, 39858452013010099598048695544403062965, 17500633431012587961093636417665, 17500784649978820030910092915304⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check49) rfl rfl (by decide)
  have check50 : checkSegKShared 47 50 39855889 10 512 ⟨39857852635867471957495706780795894709, 39858452013010099598048695544403062965, 17500633431012587961093636417665, 17500784649978820030910092915304⟩ = some ⟨40906222050118460093274754297897559704, 40906833515375271187821123726147207690, 17526602483960364874132342622787, 17526753702926596943948799122474⟩ := by
    decide +kernel
  have h50 : Step 39855888 ⟨39857852635867471957495706780795894709, 39858452013010099598048695544403062965, 17500633431012587961093636417665, 17500784649978820030910092915304⟩ 40904464 ⟨40906222050118460093274754297897559704, 40906833515375271187821123726147207690, 17526602483960364874132342622787, 17526753702926596943948799122474⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check50) rfl rfl (by decide)
  have check51 : checkSegKShared 47 50 40904465 10 512 ⟨40906222050118460093274754297897559704, 40906833515375271187821123726147207690, 17526602483960364874132342622787, 17526753702926596943948799122474⟩ = some ⟨41952612708159386330128746222785467886, 41953236144526010444432493787897022358, 17551914180123608068443975128310, 17552065399089840138260431630045⟩ := by
    decide +kernel
  have h51 : Step 40904464 ⟨40906222050118460093274754297897559704, 40906833515375271187821123726147207690, 17526602483960364874132342622787, 17526753702926596943948799122474⟩ 41953040 ⟨41952612708159386330128746222785467886, 41953236144526010444432493787897022358, 17551914180123608068443975128310, 17552065399089840138260431630045⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check51) rfl rfl (by decide)
  have check52 : checkSegKShared 47 50 41953041 11 256 ⟨41952612708159386330128746222785467886, 41953236144526010444432493787897022358, 17551914180123608068443975128310, 17552065399089840138260431630045⟩ = some ⟨43000246674346524836956789870274718413, 43000884882202439171875917564976526689, 17576600978995879162682834770220, 17576752197962111232499291272979⟩ := by
    decide +kernel
  have h52 : Step 41953040 ⟨41952612708159386330128746222785467886, 41953236144526010444432493787897022358, 17551914180123608068443975128310, 17552065399089840138260431630045⟩ 43001616 ⟨43000246674346524836956789870274718413, 43000884882202439171875917564976526689, 17576600978995879162682834770220, 17576752197962111232499291272979⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check52) rfl rfl (by decide)
  have check53 : checkSegKShared 47 50 43001617 10 512 ⟨43000246674346524836956789870274718413, 43000884882202439171875917564976526689, 17576600978995879162682834770220, 17576752197962111232499291272979⟩ = some ⟨44048828814906871391870933804868623084, 44049478843218467672452876406445692359, 17600692993669134745696857267872, 17600844212635366815513313772679⟩ := by
    decide +kernel
  have h53 : Step 43001616 ⟨43000246674346524836956789870274718413, 43000884882202439171875917564976526689, 17576600978995879162682834770220, 17576752197962111232499291272979⟩ 44050192 ⟨44048828814906871391870933804868623084, 44049478843218467672452876406445692359, 17600692993669134745696857267872, 17600844212635366815513313772679⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check53) rfl rfl (by decide)
  exact ((((h27.comp (h28.comp h29)).comp (h30.comp (h31.comp h32))).comp ((h33.comp (h34.comp h35)).comp ((h36.comp h37).comp (h38.comp h39)))).comp (((h40.comp (h41.comp h42)).comp ((h43.comp h44).comp (h45.comp h46))).comp ((h47.comp (h48.comp h49)).comp ((h50.comp h51).comp (h52.comp h53)))))

set_option maxHeartbeats 40000000 in
private theorem chain2 : Step 44050192 ⟨44048828814906871391870933804868623084, 44049478843218467672452876406445692359, 17600692993669134745696857267872, 17600844212635366815513313772679⟩ 72361744 ⟨72364539598786079096802138206661923285, 72365514162727039198657021836960997602, 18097041044563437551183339832866, 18097192263529669620999796378633⟩ := by
  have check54 : checkSegKShared 47 50 44050193 10 512 ⟨44048828814906871391870933804868623084, 44049478843218467672452876406445692359, 17600692993669134745696857267872, 17600844212635366815513313772679⟩ = some ⟨45098198636610546500864811645140339281, 45098860412275362491618306479913184445, 17624218211675474741731538901120, 17624369430641706811547995407975⟩ := by
    decide +kernel
  have h54 : Step 44050192 ⟨44048828814906871391870933804868623084, 44049478843218467672452876406445692359, 17600692993669134745696857267872, 17600844212635366815513313772679⟩ 45098768 ⟨45098198636610546500864811645140339281, 45098860412275362491618306479913184445, 17624218211675474741731538901120, 17624369430641706811547995407975⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check54) rfl rfl (by decide)
  have check55 : checkSegKShared 47 50 45098769 10 512 ⟨45098198636610546500864811645140339281, 45098860412275362491618306479913184445, 17624218211675474741731538901120, 17624369430641706811547995407975⟩ = some ⟨46148678741481995959928889731206863451, 46149352198617233547272114089903110135, 17647202690443221158842799172507, 17647353909409453228659255681410⟩ := by
    decide +kernel
  have h55 : Step 45098768 ⟨45098198636610546500864811645140339281, 45098860412275362491618306479913184445, 17624218211675474741731538901120, 17624369430641706811547995407975⟩ 46147344 ⟨46148678741481995959928889731206863451, 46149352198617233547272114089903110135, 17647202690443221158842799172507, 17647353909409453228659255681410⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check55) rfl rfl (by decide)
  have check56 : checkSegKShared 47 50 46147345 10 512 ⟨46148678741481995959928889731206863451, 46149352198617233547272114089903110135, 17647202690443221158842799172507, 17647353909409453228659255681410⟩ = some ⟨47197520668959000696158007291593414149, 47198205714354271965022471024354836469, 17669670730790463728772518870700, 17669821949756695798588975381651⟩ := by
    decide +kernel
  have h56 : Step 46147344 ⟨46148678741481995959928889731206863451, 46149352198617233547272114089903110135, 17647202690443221158842799172507, 17647353909409453228659255681410⟩ 47195920 ⟨47197520668959000696158007291593414149, 47198205714354271965022471024354836469, 17669670730790463728772518870700, 17669821949756695798588975381651⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check56) rfl rfl (by decide)
  have check57 : checkSegKShared 47 50 47195921 10 512 ⟨47197520668959000696158007291593414149, 47198205714354271965022471024354836469, 17669670730790463728772518870700, 17669821949756695798588975381651⟩ = some ⟨48242717608304344904899559269151821530, 48243414130216953376710782318345323062, 17691645031352498782594483386393, 17691796250318730852410939899392⟩ := by
    decide +kernel
  have h57 : Step 47195920 ⟨47197520668959000696158007291593414149, 47198205714354271965022471024354836469, 17669670730790463728772518870700, 17669821949756695798588975381651⟩ 48244496 ⟨48242717608304344904899559269151821530, 48243414130216953376710782318345323062, 17691645031352498782594483386393, 17691796250318730852410939899392⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check57) rfl rfl (by decide)
  have check58 : checkSegKShared 47 50 48244497 10 512 ⟨48242717608304344904899559269151821530, 48243414130216953376710782318345323062, 17691645031352498782594483386393, 17691796250318730852410939899392⟩ = some ⟨49291224243589935442719696977364049988, 49291932209530904069625723098592957525, 17713146826403510253419647621833, 17713298045369742323236104136880⟩ := by
    decide +kernel
  have h58 : Step 48244496 ⟨48242717608304344904899559269151821530, 48243414130216953376710782318345323062, 17691645031352498782594483386393, 17691796250318730852410939899392⟩ 49293072 ⟨49291224243589935442719696977364049988, 49291932209530904069625723098592957525, 17713146826403510253419647621833, 17713298045369742323236104136880⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check58) rfl rfl (by decide)
  have check59 : checkSegKShared 47 50 49293073 11 256 ⟨49291224243589935442719696977364049988, 49291932209530904069625723098592957525, 17713146826403510253419647621833, 17713298045369742323236104136880⟩ = some ⟨50342065638905960026758761386712721625, 50342787445782031593019812936443766843, 17734196009170220857393084265058, 17734347228136452927209540781129⟩ := by
    decide +kernel
  have h59 : Step 49293072 ⟨49291224243589935442719696977364049988, 49291932209530904069625723098592957525, 17713146826403510253419647621833, 17713298045369742323236104136880⟩ 50341648 ⟨50342065638905960026758761386712721625, 50342787445782031593019812936443766843, 17734196009170220857393084265058, 17734347228136452927209540781129⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check59) rfl rfl (by decide)
  have check60 : checkSegKShared 47 50 50341649 11 256 ⟨50342065638905960026758761386712721625, 50342787445782031593019812936443766843, 17734196009170220857393084265058, 17734347228136452927209540781129⟩ = some ⟨51390756964838781026849754815123544378, 51391492467834089940931688162589875496, 17754811242432443491767445434823, 17754962461398675561583901951918⟩ := by
    decide +kernel
  have h60 : Step 50341648 ⟨50342065638905960026758761386712721625, 50342787445782031593019812936443766843, 17734196009170220857393084265058, 17734347228136452927209540781129⟩ 51390224 ⟨51390756964838781026849754815123544378, 51391492467834089940931688162589875496, 17754811242432443491767445434823, 17754962461398675561583901951918⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check60) rfl rfl (by decide)
  have check61 : checkSegKShared 47 50 51390225 11 256 ⟨51390756964838781026849754815123544378, 51391492467834089940931688162589875496, 17754811242432443491767445434823, 17754962461398675561583901951918⟩ = some ⟨52438971971236026381972283658619573297, 52439721052479057215033464066180411115, 17775010057951608839056082906242, 17775161276917840908872539424361⟩ := by
    decide +kernel
  have h61 : Step 51390224 ⟨51390756964838781026849754815123544378, 51391492467834089940931688162589875496, 17754811242432443491767445434823, 17754962461398675561583901951918⟩ 52438800 ⟨52438971971236026381972283658619573297, 52439721052479057215033464066180411115, 17775010057951608839056082906242, 17775161276917840908872539424361⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check61) rfl rfl (by decide)
  have check62 : checkSegKShared 47 50 52438801 11 256 ⟨52438971971236026381972283658619573297, 52439721052479057215033464066180411115, 17775010057951608839056082906242, 17775161276917840908872539424361⟩ = some ⟨53487062452479734639556995756145147800, 53487825003053576996965541622671107883, 17794808946054710900913339656794, 17794960165020942970729796175937⟩ := by
    decide +kernel
  have h62 : Step 52438800 ⟨52438971971236026381972283658619573297, 52439721052479057215033464066180411115, 17775010057951608839056082906242, 17775161276917840908872539424361⟩ 53487376 ⟨53487062452479734639556995756145147800, 53487825003053576996965541622671107883, 17794808946054710900913339656794, 17794960165020942970729796175937⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check62) rfl rfl (by decide)
  have check63 : checkSegKShared 47 50 53487377 10 512 ⟨53487062452479734639556995756145147800, 53487825003053576996965541622671107883, 17794808946054710900913339656794, 17794960165020942970729796175937⟩ = some ⟨54533689670187124313992477353539721321, 54534463339110789557130493645029716007, 17814223436520667878624734220465, 17814374655486899948441190741656⟩ := by
    decide +kernel
  have h63 : Step 53487376 ⟨53487062452479734639556995756145147800, 53487825003053576996965541622671107883, 17794808946054710900913339656794, 17794960165020942970729796175937⟩ 54535952 ⟨54533689670187124313992477353539721321, 54534463339110789557130493645029716007, 17814223436520667878624734220465, 17814374655486899948441190741656⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check63) rfl rfl (by decide)
  have check64 : checkSegKShared 47 50 54535953 10 512 ⟨54533689670187124313992477353539721321, 54534463339110789557130493645029716007, 17814223436520667878624734220465, 17814374655486899948441190741656⟩ = some ⟨55581236108090830870991144367024813042, 55582020850689910024627664863143420769, 17833268171763150908285920555582, 17833419390729382978102377078821⟩ := by
    decide +kernel
  have h64 : Step 54535952 ⟨54533689670187124313992477353539721321, 54534463339110789557130493645029716007, 17814223436520667878624734220465, 17814374655486899948441190741656⟩ 55584528 ⟨55581236108090830870991144367024813042, 55582020850689910024627664863143420769, 17833268171763150908285920555582, 17833419390729382978102377078821⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check64) rfl rfl (by decide)
  have check65 : checkSegKShared 47 50 55584529 10 512 ⟨55581236108090830870991144367024813042, 55582020850689910024627664863143420769, 17833268171763150908285920555582, 17833419390729382978102377078821⟩ = some ⟨56630940351220271064688333446670378126, 56631736137708059180383622036762813576, 17851956973173860930940492881863, 17852108192140093000756949407150⟩ := by
    decide +kernel
  have h65 : Step 55584528 ⟨55581236108090830870991144367024813042, 55582020850689910024627664863143420769, 17833268171763150908285920555582, 17833419390729382978102377078821⟩ 56633104 ⟨56630940351220271064688333446670378126, 56631736137708059180383622036762813576, 17851956973173860930940492881863, 17852108192140093000756949407150⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check65) rfl rfl (by decide)
  have check66 : checkSegKShared 47 50 56633105 11 256 ⟨56630940351220271064688333446670378126, 56631736137708059180383622036762813576, 17851956973173860930940492881863, 17852108192140093000756949407150⟩ = some ⟨57681905494227709131921394944544671832, 57682714395441488320007176287418929451, 17870302901379256793930540909405, 17870454120345488863746997435716⟩ := by
    decide +kernel
  have h66 : Step 56633104 ⟨56630940351220271064688333446670378126, 56631736137708059180383622036762813576, 17851956973173860930940492881863, 17852108192140093000756949407150⟩ 57681680 ⟨57681905494227709131921394944544671832, 57682714395441488320007176287418929451, 17870302901379256793930540909405, 17870454120345488863746997435716⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check66) rfl rfl (by decide)
  have check67 : checkSegKShared 47 50 57681681 11 256 ⟨57681905494227709131921394944544671832, 57682714395441488320007176287418929451, 17870302901379256793930540909405, 17870454120345488863746997435716⟩ = some ⟨58729686910637546953694815784590614441, 58730508797741318486506429464869596936, 17888318311068758664007716781064, 17888469530034990733824173308399⟩ := by
    decide +kernel
  have h67 : Step 57681680 ⟨57681905494227709131921394944544671832, 57682714395441488320007176287418929451, 17870302901379256793930540909405, 17870454120345488863746997435716⟩ 58730256 ⟨58729686910637546953694815784590614441, 58730508797741318486506429464869596936, 17888318311068758664007716781064, 17888469530034990733824173308399⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check67) rfl rfl (by decide)
  have check68 : checkSegKShared 47 50 58730257 11 256 ⟨58729686910637546953694815784590614441, 58730508797741318486506429464869596936, 17888318311068758664007716781064, 17888469530034990733824173308399⟩ = some ⟨59777320667721157346981842158124914647, 59778155453105641457207769742487597778, 17906014900970921310115670730764, 17906166119937153379932127259123⟩ := by
    decide +kernel
  have h68 : Step 58730256 ⟨58729686910637546953694815784590614441, 58730508797741318486506429464869596936, 17888318311068758664007716781064, 17888469530034990733824173308399⟩ 59778832 ⟨59777320667721157346981842158124914647, 59778155453105641457207769742487597778, 17906014900970921310115670730764, 17906166119937153379932127259123⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check68) rfl rfl (by decide)
  have check69 : checkSegKShared 47 50 59778833 11 256 ⟨59777320667721157346981842158124914647, 59778155453105641457207769742487597778, 17906014900970921310115670730764, 17906166119937153379932127259123⟩ = some ⟨60827534676945625034476930198500537501, 60828382309185136094854753749889864934, 17923403759483886418290886004022, 17923554978450118488107342533405⟩ := by
    decide +kernel
  have h69 : Step 59778832 ⟨59777320667721157346981842158124914647, 59778155453105641457207769742487597778, 17906014900970921310115670730764, 17906166119937153379932127259123⟩ 60827408 ⟨60827534676945625034476930198500537501, 60828382309185136094854753749889864934, 17923403759483886418290886004022, 17923554978450118488107342533405⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check69) rfl rfl (by decide)
  have check70 : checkSegKShared 47 50 60827409 10 512 ⟨60827534676945625034476930198500537501, 60828382309185136094854753749889864934, 17923403759483886418290886004022, 17923554978450118488107342533405⟩ = some ⟨61873245681791875615152555162955322445, 61874104079137847702502264289600153319, 17940495406405836405584557371190, 17940646625372068475401013902621⟩ := by
    decide +kernel
  have h70 : Step 60827408 ⟨60827534676945625034476930198500537501, 60828382309185136094854753749889864934, 17923403759483886418290886004022, 17923554978450118488107342533405⟩ 61875984 ⟨61873245681791875615152555162955322445, 61874104079137847702502264289600153319, 17940495406405836405584557371190, 17940646625372068475401013902621⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check70) rfl rfl (by decide)
  have check71 : checkSegKShared 47 50 61875985 10 512 ⟨61873245681791875615152555162955322445, 61874104079137847702502264289600153319, 17940495406405836405584557371190, 17940646625372068475401013902621⟩ = some ⟨62922255404215649358405411292866107490, 62923124557647515125606499940765533667, 17957299831158732162279550878107, 17957451050124964232096007411586⟩ := by
    decide +kernel
  have h71 : Step 61875984 ⟨61873245681791875615152555162955322445, 61874104079137847702502264289600153319, 17940495406405836405584557371190, 17940646625372068475401013902621⟩ 62924560 ⟨62922255404215649358405411292866107490, 62923124557647515125606499940765533667, 17957299831158732162279550878107, 17957451050124964232096007411586⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check71) rfl rfl (by decide)
  have check72 : checkSegKShared 47 50 62924561 10 512 ⟨62922255404215649358405411292866107490, 62923124557647515125606499940765533667, 17957299831158732162279550878107, 17957451050124964232096007411586⟩ = some ⟨63972685004762927915290076929597216193, 63973564887097508747969290787598835842, 17973826527853111764763436936757, 17973977746819343834579893472284⟩ := by
    decide +kernel
  have h72 : Step 62924560 ⟨62922255404215649358405411292866107490, 62923124557647515125606499940765533667, 17957299831158732162279550878107, 17957451050124964232096007411586⟩ 63973136 ⟨63972685004762927915290076929597216193, 63973564887097508747969290787598835842, 17973826527853111764763436936757, 17973977746819343834579893472284⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check72) rfl rfl (by decide)
  have check73 : checkSegKShared 47 50 63973137 10 512 ⟨63972685004762927915290076929597216193, 63973564887097508747969290787598835842, 17973826527853111764763436936757, 17973977746819343834579893472284⟩ = some ⟨65018989251629599553278721138577525959, 65019879780490104195608139379472256750, 17990084527502141553923074377082, 17990235746468373623739530914657⟩ := by
    decide +kernel
  have h73 : Step 63973136 ⟨63972685004762927915290076929597216193, 63973564887097508747969290787598835842, 17973826527853111764763436936757, 17973977746819343834579893472284⟩ 65021712 ⟨65018989251629599553278721138577525959, 65019879780490104195608139379472256750, 17990084527502141553923074377082, 17990235746468373623739530914657⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check73) rfl rfl (by decide)
  have check74 : checkSegKShared 47 50 65021713 10 512 ⟨65018989251629599553278721138577525959, 65019879780490104195608139379472256750, 17990084527502141553923074377082, 17990235746468373623739530914657⟩ = some ⟨66068107570894380256260707917763159487, 66069008735701191932448032401723419670, 18006082427658592557100502008612, 18006233646624824626916958548235⟩ := by
    decide +kernel
  have h74 : Step 65021712 ⟨65018989251629599553278721138577525959, 65019879780490104195608139379472256750, 17990084527502141553923074377082, 17990235746468373623739530914657⟩ 66070288 ⟨66068107570894380256260707917763159487, 66069008735701191932448032401723419670, 18006082427658592557100502008612, 18006233646624824626916958548235⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check74) rfl rfl (by decide)
  have check75 : checkSegKShared 47 50 66070289 11 256 ⟨66068107570894380256260707917763159487, 66069008735701191932448032401723419670, 18006082427658592557100502008612, 18006233646624824626916958548235⟩ = some ⟨67118086392548353170785916031351382292, 67118999956610501854386740486370772548, 18021828419718245803135933847696, 18021979638684477872952390388343⟩ := by
    decide +kernel
  have h75 : Step 66070288 ⟨66068107570894380256260707917763159487, 66069008735701191932448032401723419670, 18006082427658592557100502008612, 18006233646624824626916958548235⟩ 67118864 ⟨67118086392548353170785916031351382292, 67118999956610501854386740486370772548, 18021828419718245803135933847696, 18021979638684477872952390388343⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check75) rfl rfl (by decide)
  have check76 : checkSegKShared 47 50 67118865 11 256 ⟨67118086392548353170785916031351382292, 67118999956610501854386740486370772548, 18021828419718245803135933847696, 18021979638684477872952390388343⟩ = some ⟨68168227092582250092501486529668198280, 68169152991517051512953293793345868196, 18037330314106802763061015481661, 18037481533073034832877472023332⟩ := by
    decide +kernel
  have h76 : Step 67118864 ⟨67118086392548353170785916031351382292, 67118999956610501854386740486370772548, 18021828419718245803135933847696, 18021979638684477872952390388343⟩ 68167440 ⟨68168227092582250092501486529668198280, 68169152991517051512953293793345868196, 18037330314106802763061015481661, 18037481533073034832877472023332⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check76) rfl rfl (by decide)
  have check77 : checkSegKShared 47 50 68167441 11 256 ⟨68168227092582250092501486529668198280, 68169152991517051512953293793345868196, 18037330314106802763061015481661, 18037481533073034832877472023332⟩ = some ⟨69215119835679033973205242996415544551, 69216057967198292904196676934230683105, 18052595563544177727763333436313, 18052746782510409797579789979008⟩ := by
    decide +kernel
  have h77 : Step 68167440 ⟨68168227092582250092501486529668198280, 68169152991517051512953293793345868196, 18037330314106802763061015481661, 18037481533073034832877472023332⟩ 69216016 ⟨69215119835679033973205242996415544551, 69216057967198292904196676934230683105, 18052595563544177727763333436313, 18052746782510409797579789979008⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check77) rfl rfl (by decide)
  have check78 : checkSegKShared 47 50 69216017 11 256 ⟨69215119835679033973205242996415544551, 69216057967198292904196676934230683105, 18052595563544177727763333436313, 18052746782510409797579789979008⟩ = some ⟨70264731049697917448909939090305030180, 70265681383184273426620727263233660651, 18067631284559640524558284094035, 18067782503525872594374740637754⟩ := by
    decide +kernel
  have h78 : Step 69216016 ⟨69215119835679033973205242996415544551, 69216057967198292904196676934230683105, 18052595563544177727763333436313, 18052746782510409797579789979008⟩ 70264592 ⟨70264731049697917448909939090305030180, 70265681383184273426620727263233660651, 18067631284559640524558284094035, 18067782503525872594374740637754⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check78) rfl rfl (by decide)
  have check79 : checkSegKShared 47 50 70264593 11 256 ⟨70264731049697917448909939090305030180, 70265681383184273426620727263233660651, 18067631284559640524558284094035, 18067782503525872594374740637754⟩ = some ⟨71312784079948921565887325280599155192, 71313746536771903520689134794696717284, 18082444277413288421696403209219, 18082595496379520491512859753962⟩ := by
    decide +kernel
  have h79 : Step 70264592 ⟨70264731049697917448909939090305030180, 70265681383184273426620727263233660651, 18067631284559640524558284094035, 18067782503525872594374740637754⟩ 71313168 ⟨71312784079948921565887325280599155192, 71313746536771903520689134794696717284, 18082444277413288421696403209219, 18082595496379520491512859753962⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check79) rfl rfl (by decide)
  have check80 : checkSegKShared 47 50 71313169 11 256 ⟨71312784079948921565887325280599155192, 71313746536771903520689134794696717284, 18082444277413288421696403209219, 18082595496379520491512859753962⟩ = some ⟨72364539598786079096802138206661923285, 72365514162727039198657021836960997602, 18097041044563437551183339832866, 18097192263529669620999796378633⟩ := by
    decide +kernel
  have h80 : Step 71313168 ⟨71312784079948921565887325280599155192, 71313746536771903520689134794696717284, 18082444277413288421696403209219, 18082595496379520491512859753962⟩ 72361744 ⟨72364539598786079096802138206661923285, 72365514162727039198657021836960997602, 18097041044563437551183339832866, 18097192263529669620999796378633⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check80) rfl rfl (by decide)
  exact ((((h54.comp (h55.comp h56)).comp (h57.comp (h58.comp h59))).comp ((h60.comp (h61.comp h62)).comp ((h63.comp h64).comp (h65.comp h66)))).comp (((h67.comp (h68.comp h69)).comp ((h70.comp h71).comp (h72.comp h73))).comp ((h74.comp (h75.comp h76)).comp ((h77.comp h78).comp (h79.comp h80)))))

set_option maxHeartbeats 40000000 in
private theorem chain3 : Step 72361744 ⟨72364539598786079096802138206661923285, 72365514162727039198657021836960997602, 18097041044563437551183339832866, 18097192263529669620999796378633⟩ 100005648 ⟨100003181077789994559604768423138405034, 100004451275860312302229440807516500539, 18420589947006287070224352188558, 18420741165972519140040808765417⟩ := by
  have check81 : checkSegKShared 47 50 72361745 10 512 ⟨72364539598786079096802138206661923285, 72365514162727039198657021836960997602, 18097041044563437551183339832866, 18097192263529669620999796378633⟩ = some ⟨73411697865033813228322426901537128072, 73412682800820982805544653156941765648, 18111427807805464606585774696104, 18111579026771696676402231243919⟩ := by
    decide +kernel
  have h81 : Step 72361744 ⟨72364539598786079096802138206661923285, 72365514162727039198657021836960997602, 18097041044563437551183339832866, 18097192263529669620999796378633⟩ 73410320 ⟨73411697865033813228322426901537128072, 73412682800820982805544653156941765648, 18111427807805464606585774696104, 18111579026771696676402231243919⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check81) rfl rfl (by decide)
  have check82 : checkSegKShared 47 50 73410321 11 256 ⟨73411697865033813228322426901537128072, 73412682800820982805544653156941765648, 18111427807805464606585774696104, 18111579026771696676402231243919⟩ = some ⟨74459252386902603447012024399313039673, 74460249268829368337335777484711542607, 18125610524195165451112708042100, 18125761743161397520929164590939⟩ := by
    decide +kernel
  have h82 : Step 73410320 ⟨73411697865033813228322426901537128072, 73412682800820982805544653156941765648, 18111427807805464606585774696104, 18111579026771696676402231243919⟩ 74458896 ⟨74459252386902603447012024399313039673, 74460249268829368337335777484711542607, 18125610524195165451112708042100, 18125761743161397520929164590939⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check82) rfl rfl (by decide)
  have check83 : checkSegKShared 47 50 74458897 11 256 ⟨74459252386902603447012024399313039673, 74460249268829368337335777484711542607, 18125610524195165451112708042100, 18125761743161397520929164590939⟩ = some ⟨75509444486935298855132571574126382555, 75510453290840314290162607729059224840, 18139594900858627767833402224817, 18139746119824859837649858774680⟩ := by
    decide +kernel
  have h83 : Step 74458896 ⟨74459252386902603447012024399313039673, 74460249268829368337335777484711542607, 18125610524195165451112708042100, 18125761743161397520929164590939⟩ 75507472 ⟨75509444486935298855132571574126382555, 75510453290840314290162607729059224840, 18139594900858627767833402224817, 18139746119824859837649858774680⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check83) rfl rfl (by decide)
  have check84 : checkSegKShared 47 50 75507473 10 512 ⟨75509444486935298855132571574126382555, 75510453290840314290162607729059224840, 18139594900858627767833402224817, 18139746119824859837649858774680⟩ = some ⟨76557431434320585986777149681691017870, 76558450526979845151091010432231828378, 18153386408780766866902131253116, 18153537627746998936718587805027⟩ := by
    decide +kernel
  have h84 : Step 75507472 ⟨75509444486935298855132571574126382555, 75510453290840314290162607729059224840, 18139594900858627767833402224817, 18139746119824859837649858774680⟩ 76556048 ⟨76557431434320585986777149681691017870, 76558450526979845151091010432231828378, 18153386408780766866902131253116, 18153537627746998936718587805027⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check84) rfl rfl (by decide)
  have check85 : checkSegKShared 47 50 76556049 11 256 ⟨76557431434320585986777149681691017870, 76558450526979845151091010432231828378, 18153386408780766866902131253116, 18153537627746998936718587805027⟩ = some ⟨77604620214538289527301710878698837344, 77605651091346358700523195619503547583, 18166990295655897659135202013527, 18167141514622129728951658566462⟩ := by
    decide +kernel
  have h85 : Step 76556048 ⟨76557431434320585986777149681691017870, 76558450526979845151091010432231828378, 18153386408780766866902131253116, 18153537627746998936718587805027⟩ 77604624 ⟨77604620214538289527301710878698837344, 77605651091346358700523195619503547583, 18166990295655897659135202013527, 18167141514622129728951658566462⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check85) rfl rfl (by decide)
  have check86 : checkSegKShared 47 50 77604625 11 256 ⟨77604620214538289527301710878698837344, 77605651091346358700523195619503547583, 18166990295655897659135202013527, 18167141514622129728951658566462⟩ = some ⟨78651288273309604923097752595617266596, 78652330878604571668697275792910744264, 18180411597875882114424303046640, 18180562816842114184240759600599⟩ := by
    decide +kernel
  have h86 : Step 77604624 ⟨77604620214538289527301710878698837344, 77605651091346358700523195619503547583, 18166990295655897659135202013527, 18167141514622129728951658566462⟩ 78653200 ⟨78651288273309604923097752595617266596, 78652330878604571668697275792910744264, 18180411597875882114424303046640, 18180562816842114184240759600599⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check86) rfl rfl (by decide)
  have check87 : checkSegKShared 47 50 78653201 11 256 ⟨78651288273309604923097752595617266596, 78652330878604571668697275792910744264, 18180411597875882114424303046640, 18180562816842114184240759600599⟩ = some ⟨79699542599022852592168977981133134372, 79700596901948961123240567408446325480, 18193655151724387903155353165606, 18193806370690619972971809720589⟩ := by
    decide +kernel
  have h87 : Step 78653200 ⟨78651288273309604923097752595617266596, 78652330878604571668697275792910744264, 18180411597875882114424303046640, 18180562816842114184240759600599⟩ 79701776 ⟨79699542599022852592168977981133134372, 79700596901948961123240567408446325480, 18193655151724387903155353165606, 18193806370690619972971809720589⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check87) rfl rfl (by decide)
  have check88 : checkSegKShared 47 50 79701777 11 256 ⟨79699542599022852592168977981133134372, 79700596901948961123240567408446325480, 18193655151724387903155353165606, 18193806370690619972971809720589⟩ = some ⟨80747724401067983337943853726842922743, 80748790353400147689379920367140563630, 18206725603839522711056499738187, 18206876822805754780872956294194⟩ := by
    decide +kernel
  have h88 : Step 79701776 ⟨79699542599022852592168977981133134372, 79700596901948961123240567408446325480, 18193655151724387903155353165606, 18193806370690619972971809720589⟩ 80750352 ⟨80747724401067983337943853726842922743, 80748790353400147689379920367140563630, 18206725603839522711056499738187, 18206876822805754780872956294194⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check88) rfl rfl (by decide)
  have check89 : checkSegKShared 47 50 80750353 11 256 ⟨80747724401067983337943853726842922743, 80748790353400147689379920367140563630, 18206725603839522711056499738187, 18206876822805754780872956294194⟩ = some ⟨81799047887585289480605192582883020844, 81800125477961184085996120826440765396, 18219627421001484866283115811396, 18219778639967716936099572368427⟩ := by
    decide +kernel
  have h89 : Step 80750352 ⟨80747724401067983337943853726842922743, 80748790353400147689379920367140563630, 18206725603839522711056499738187, 18206876822805754780872956294194⟩ 81798928 ⟨81799047887585289480605192582883020844, 81800125477961184085996120826440765396, 18219627421001484866283115811396, 18219778639967716936099572368427⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check89) rfl rfl (by decide)
  have check90 : checkSegKShared 47 50 81798929 11 256 ⟨81799047887585289480605192582883020844, 81800125477961184085996120826440765396, 18219627421001484866283115811396, 18219778639967716936099572368427⟩ = some ⟨82848828295262245813474974104370321642, 82849917461374619551209559890000062189, 18232364899296820201244744298345, 18232516118263052271061200856400⟩ := by
    decide +kernel
  have h90 : Step 81798928 ⟨81799047887585289480605192582883020844, 81800125477961184085996120826440765396, 18219627421001484866283115811396, 18219778639967716936099572368427⟩ 82847504 ⟨82848828295262245813474974104370321642, 82849917461374619551209559890000062189, 18232364899296820201244744298345, 18232516118263052271061200856400⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check90) rfl rfl (by decide)
  have check91 : checkSegKShared 47 50 82847505 11 256 ⟨82848828295262245813474974104370321642, 82849917461374619551209559890000062189, 18232364899296820201244744298345, 18232516118263052271061200856400⟩ = some ⟨83896264848462778031168862030933716074, 83897365520492406129726767589868799105, 18244942172706332606150932304814, 18245093391672564675967388863893⟩ := by
    decide +kernel
  have h91 : Step 82847504 ⟨82848828295262245813474974104370321642, 82849917461374619551209559890000062189, 18232364899296820201244744298345, 18232516118263052271061200856400⟩ 83896080 ⟨83896264848462778031168862030933716074, 83897365520492406129726767589868799105, 18244942172706332606150932304814, 18245093391672564675967388863893⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check91) rfl rfl (by decide)
  have check92 : checkSegKShared 47 50 83896081 11 256 ⟨83896264848462778031168862030933716074, 83897365520492406129726767589868799105, 18244942172706332606150932304814, 18245093391672564675967388863893⟩ = some ⟨84942581095961183063709904099483594170, 84943693218795623996911972704331562410, 18257363221159604692415276254844, 18257514440125836762231732814947⟩ := by
    decide +kernel
  have h92 : Step 83896080 ⟨83896264848462778031168862030933716074, 83897365520492406129726767589868799105, 18244942172706332606150932304814, 18245093391672564675967388863893⟩ 84944656 ⟨84942581095961183063709904099483594170, 84943693218795623996911972704331562410, 18257363221159604692415276254844, 18257514440125836762231732814947⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check92) rfl rfl (by decide)
  have check93 : checkSegKShared 47 50 84944657 11 256 ⟨84942581095961183063709904099483594170, 84943693218795623996911972704331562410, 18257363221159604692415276254844, 18257514440125836762231732814947⟩ = some ⟨85991791222344648281676621880358313391, 85992914785657449902530648923340967005, 18269631878095395520316146835647, 18269783097061627590132603396774⟩ := by
    decide +kernel
  have h93 : Step 84944656 ⟨84942581095961183063709904099483594170, 84943693218795623996911972704331562410, 18257363221159604692415276254844, 18257514440125836762231732814947⟩ 85993232 ⟨85991791222344648281676621880358313391, 85992914785657449902530648923340967005, 18269631878095395520316146835647, 18269783097061627590132603396774⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check93) rfl rfl (by decide)
  have check94 : checkSegKShared 47 50 85993233 11 256 ⟨85991791222344648281676621880358313391, 85992914785657449902530648923340967005, 18269631878095395520316146835647, 18269783097061627590132603396774⟩ = some ⟨87040245881001043239079181713518445334, 87041380835606924763063360327933182787, 18281751837563850647861207418607, 18281903056530082717677663980758⟩ := by
    decide +kernel
  have h94 : Step 85993232 ⟨85991791222344648281676621880358313391, 85992914785657449902530648923340967005, 18269631878095395520316146835647, 18269783097061627590132603396774⟩ 87041808 ⟨87040245881001043239079181713518445334, 87041380835606924763063360327933182787, 18281751837563850647861207418607, 18281903056530082717677663980758⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check94) rfl rfl (by decide)
  have check95 : checkSegKShared 47 50 87041809 11 256 ⟨87040245881001043239079181713518445334, 87041380835606924763063360327933182787, 18281751837563850647861207418607, 18281903056530082717677663980758⟩ = some ⟨88089139197089863804458123963728037661, 88090285507702417397638724037292732360, 18293726660903447264532865036147, 18293877879869679334349321599322⟩ := by
    decide +kernel
  have h95 : Step 87041808 ⟨87040245881001043239079181713518445334, 87041380835606924763063360327933182787, 18281751837563850647861207418607, 18281903056530082717677663980758⟩ 88090384 ⟨88089139197089863804458123963728037661, 88090285507702417397638724037292732360, 18293726660903447264532865036147, 18293877879869679334349321599322⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check95) rfl rfl (by decide)
  have check96 : checkSegKShared 47 50 88090385 11 256 ⟨88089139197089863804458123963728037661, 88090285507702417397638724037292732360, 18293726660903447264532865036147, 18293877879869679334349321599322⟩ = some ⟨89137218651185961893438265851283629131, 89138376269946086023332766257992970903, 18305559783022869886066602357551, 18305711001989101955883058921750⟩ := by
    decide +kernel
  have h96 : Step 88090384 ⟨88089139197089863804458123963728037661, 88090285507702417397638724037292732360, 18293726660903447264532865036147, 18293877879869679334349321599322⟩ 89138960 ⟨89137218651185961893438265851283629131, 89138376269946086023332766257992970903, 18305559783022869886066602357551, 18305711001989101955883058921750⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check96) rfl rfl (by decide)
  have check97 : checkSegKShared 47 50 89138961 10 512 ⟨89137218651185961893438265851283629131, 89138376269946086023332766257992970903, 18305559783022869886066602357551, 18305711001989101955883058921750⟩ = some ⟨90184411693359528920120532098933910960, 90185579266270404351116563542693367879, 18317254518315539982709154840345, 18317405737281772052525611406592⟩ := by
    decide +kernel
  have h97 : Step 89138960 ⟨89137218651185961893438265851283629131, 89138376269946086023332766257992970903, 18305559783022869886066602357551, 18305711001989101955883058921750⟩ 90187536 ⟨90184411693359528920120532098933910960, 90185579266270404351116563542693367879, 18317254518315539982709154840345, 18317405737281772052525611406592⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check97) rfl rfl (by decide)
  have check98 : checkSegKShared 47 50 90187537 11 256 ⟨90184411693359528920120532098933910960, 90185579266270404351116563542693367879, 18317254518315539982709154840345, 18317405737281772052525611406592⟩ = some ⟨91233969793460567240139011406269808405, 91235148614802632479608666288252370356, 18328814066232279442406028506345, 18328965285198511512222485073616⟩ := by
    decide +kernel
  have h98 : Step 90187536 ⟨90184411693359528920120532098933910960, 90185579266270404351116563542693367879, 18317254518315539982709154840345, 18317405737281772052525611406592⟩ 91236112 ⟨91233969793460567240139011406269808405, 91235148614802632479608666288252370356, 18328814066232279442406028506345, 18328965285198511512222485073616⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check98) rfl rfl (by decide)
  have check99 : checkSegKShared 47 50 91236113 11 256 ⟨91233969793460567240139011406269808405, 91235148614802632479608666288252370356, 18328814066232279442406028506345, 18328965285198511512222485073616⟩ = some ⟨92282117246620579920819839761192729966, 92283307264748952984631227672719770348, 18340241516535549415433119219509, 18340392735501781485249575787804⟩ := by
    decide +kernel
  have h99 : Step 91236112 ⟨91233969793460567240139011406269808405, 91235148614802632479608666288252370356, 18328814066232279442406028506345, 18328965285198511512222485073616⟩ 92284688 ⟨92282117246620579920819839761192729966, 92283307264748952984631227672719770348, 18340241516535549415433119219509, 18340392735501781485249575787804⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check99) rfl rfl (by decide)
  have check100 : checkSegKShared 47 50 92284689 11 256 ⟨92282117246620579920819839761192729966, 92283307264748952984631227672719770348, 18340241516535549415433119219509, 18340392735501781485249575787804⟩ = some ⟨93329217412336749279075262153221857140, 93330418580343758679930924452362879727, 18351539854256851988762047119940, 18351691073223084058578503689259⟩ := by
    decide +kernel
  have h100 : Step 92284688 ⟨92282117246620579920819839761192729966, 92283307264748952984631227672719770348, 18340241516535549415433119219509, 18340392735501781485249575787804⟩ 93333264 ⟨93329217412336749279075262153221857140, 93330418580343758679930924452362879727, 18351539854256851988762047119940, 18351691073223084058578503689259⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check100) rfl rfl (by decide)
  have check101 : checkSegKShared 47 50 93333265 10 512 ⟨93329217412336749279075262153221857140, 93330418580343758679930924452362879727, 18351539854256851988762047119940, 18351691073223084058578503689259⟩ = some ⟨94377932435743866920634262316823595785, 94379143489237925127454312181933629834, 18362711964377193768268547113053, 18362863183343425838085003684420⟩ := by
    decide +kernel
  have h101 : Step 93333264 ⟨93329217412336749279075262153221857140, 93330418580343758679930924452362879727, 18351539854256851988762047119940, 18351691073223084058578503689259⟩ 94381840 ⟨94377932435743866920634262316823595785, 94379143489237925127454312181933629834, 18362711964377193768268547113053, 18362863183343425838085003684420⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check101) rfl rfl (by decide)
  have check102 : checkSegKShared 47 50 94381841 11 256 ⟨94377932435743866920634262316823595785, 94379143489237925127454312181933629834, 18362711964377193768268547113053, 18362863183343425838085003684420⟩ = some ⟨95428953078762405403411359597397830718, 95430175254459359892524027873400984552, 18373760636248971323486461247442, 18373911855215203393302917819833⟩ := by
    decide +kernel
  have h102 : Step 94381840 ⟨94377932435743866920634262316823595785, 94379143489237925127454312181933629834, 18362711964377193768268547113053, 18362863183343425838085003684420⟩ 95430416 ⟨95428953078762405403411359597397830718, 95430175254459359892524027873400984552, 18373760636248971323486461247442, 18373911855215203393302917819833⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check102) rfl rfl (by decide)
  have check103 : checkSegKShared 47 50 95430417 11 256 ⟨95428953078762405403411359597397830718, 95430175254459359892524027873400984552, 18373760636248971323486461247442, 18373911855215203393302917819833⟩ = some ⟨96476564914285583729020601687089648956, 96477798142614409563162943206523242086, 18384688567776233892958100844422, 18384839786742465962774557417837⟩ := by
    decide +kernel
  have h103 : Step 95430416 ⟨95428953078762405403411359597397830718, 95430175254459359892524027873400984552, 18373760636248971323486461247442, 18373911855215203393302917819833⟩ 96478992 ⟨96476564914285583729020601687089648956, 96477798142614409563162943206523242086, 18384688567776233892958100844422, 18384839786742465962774557417837⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check103) rfl rfl (by decide)
  have check104 : checkSegKShared 47 50 96478993 11 256 ⟨96476564914285583729020601687089648956, 96477798142614409563162943206523242086, 18384688567776233892958100844422, 18384839786742465962774557417837⟩ = some ⟨97526666272867850085573044214779715749, 97527910547178690848788414448353309406, 18395498369368995665361843930754, 18395649588335227735178300505193⟩ := by
    decide +kernel
  have h104 : Step 96478992 ⟨96476564914285583729020601687089648956, 96477798142614409563162943206523242086, 18384688567776233892958100844422, 18384839786742465962774557417837⟩ 97527568 ⟨97526666272867850085573044214779715749, 97527910547178690848788414448353309406, 18395498369368995665361843930754, 18395649588335227735178300505193⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check104) rfl rfl (by decide)
  have check105 : checkSegKShared 47 50 97527569 11 256 ⟨97526666272867850085573044214779715749, 97527910547178690848788414448353309406, 18395498369368995665361843930754, 18395649588335227735178300505193⟩ = some ⟨98576154748313732198603405629294212092, 98577410029959687478086968957612614060, 18406192567686096649867095375869, 18406343786652328719683551951332⟩ := by
    decide +kernel
  have h105 : Step 97527568 ⟨97526666272867850085573044214779715749, 97527910547178690848788414448353309406, 18395498369368995665361843930754, 18395649588335227735178300505193⟩ 98576144 ⟨98576154748313732198603405629294212092, 98577410029959687478086968957612614060, 18406192567686096649867095375869, 18406343786652328719683551951332⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check105) rfl rfl (by decide)
  have check106 : checkSegKShared 47 50 98576145 11 256 ⟨98576154748313732198603405629294212092, 98577410029959687478086968957612614060, 18406192567686096649867095375869, 18406343786652328719683551951332⟩ = some ⟨99623001270379610646578169597894342409, 99624267500125442046503854823774451817, 18416773609180037173258502703244, 18416924828146269243074959279731⟩ := by
    decide +kernel
  have h106 : Step 98576144 ⟨98576154748313732198603405629294212092, 98577410029959687478086968957612614060, 18406192567686096649867095375869, 18406343786652328719683551951332⟩ 99624720 ⟨99623001270379610646578169597894342409, 99624267500125442046503854823774451817, 18416773609180037173258502703244, 18416924828146269243074959279731⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check106) rfl rfl (by decide)
  have check107 : checkSegKShared 47 50 99624721 11 93 ⟨99623001270379610646578169597894342409, 99624267500125442046503854823774451817, 18416773609180037173258502703244, 18416924828146269243074959279731⟩ = some ⟨100003181077789994559604768423138405034, 100004451275860312302229440807516500539, 18420589947006287070224352188558, 18420741165972519140040808765417⟩ := by
    decide +kernel
  have h107 : Step 99624720 ⟨99623001270379610646578169597894342409, 99624267500125442046503854823774451817, 18416773609180037173258502703244, 18416924828146269243074959279731⟩ 100005648 ⟨100003181077789994559604768423138405034, 100004451275860312302229440807516500539, 18420589947006287070224352188558, 18420741165972519140040808765417⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared check107) rfl rfl (by decide)
  exact ((((h81.comp (h82.comp h83)).comp (h84.comp (h85.comp h86))).comp ((h87.comp (h88.comp h89)).comp ((h90.comp h91).comp (h92.comp h93)))).comp (((h94.comp (h95.comp h96)).comp ((h97.comp h98).comp (h99.comp h100))).comp ((h101.comp (h102.comp h103)).comp ((h104.comp h105).comp (h106.comp h107)))))

theorem lowerRange : BoundOn 47 50 10000 100005648 :=
  (((chain0.comp chain1).comp (chain2.comp chain3)) initialEnclosure).2

end PsiFinite.GoldbachChebyshev

theorem Conjectures.Cuts.Task7297637066adea8289a754b2 : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hxLower hxUpper
  have hLower : (10000 : ℝ) ≤ x := (by norm_num : (10000 : ℝ) ≤ 10 ^ (6 : ℕ)).trans hxLower
  have hUpper : x ≤ (100005648 : ℝ) := hxUpper.trans (by norm_num)
  have h := PsiFinite.GoldbachChebyshev.lowerRange x (by simpa using hLower) (by simpa using hUpper)
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x))
