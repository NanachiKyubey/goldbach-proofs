import Conjectures.Cuts.Task631e1ebb2bd6e16879a2a3f8
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt


namespace Gold17Mask

private def pp (i : ℕ) : ℕ :=
  ((2^128:ℕ)^128)^(i/16384) * (2^128)^((i % 16384)/128) * 2^((i % 16384) % 128)

private theorem pp_eq (i : ℕ) : pp i = 2 ^ i := by
  simp only [pp, ← pow_mul, ← pow_add]
  apply congrArg (fun j : ℕ => 2^j)
  have h := Nat.div_add_mod i 16384
  have g := Nat.div_add_mod (i % 16384) 128
  omega

private def prepMask (w d : ℕ) : ℕ :=
  (pp (d * (2 + w/d)) - 1) / (pp d - 1) * (pp d - 2)

private def digits (d n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range n, (2 ^ d : ℕ)^k) * (2^d - 2)

private theorem prep_eq (w d : ℕ) (hd : 2 ≤ d) :
    prepMask w d = digits d (2 + w/d) := by
  have hb : 1 < (2 : ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  simp only [prepMask, pp_eq, pow_mul, digits]
  rw [← geom_sum_mul_of_one_le hb.le, Nat.mul_div_cancel _ (by omega)]

private theorem digits_succ (d n : ℕ) :
    digits d (n + 1) = 2 ^ d * digits d n + (2 ^ d - 2) := by
  simp only [digits, geom_sum_succ]
  ring

private theorem zero_at_multiple (d n j : ℕ) (hd : 2 ≤ d) (hm : d ∣ j) :
    (digits d n).testBit j = false := by
  have hb : 1 < (2 : ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  induction n generalizing j with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits_succ, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with h
    · have hj : j = 0 := by
        by_contra hn
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hm
        omega
      rw [hj, show (2 : ℕ) = 1 + 1 by decide, Nat.testBit_two_pow_sub_succ hb]
      simp
    · exact ih (j-d) (Nat.dvd_sub hm (dvd_refl d))

private def factorial100 : ℕ := 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000
private theorem factorial100_eq : factorial100 = Nat.factorial 100 := by decide +kernel

private def keep (n : ℕ) : Bool :=
  if n ≤ 100 then decide n.Prime else Nat.gcd n factorial100 == 1

private theorem prime_kept {d : ℕ} (h : d.Prime) : keep d = true := by
  unfold keep
  split_ifs with hd
  · exact decide_eq_true h
  · rw [factorial100_eq, beq_iff_eq]
    exact h.coprime_factorial_of_lt (by omega)

private def primeBlock (lo n : ℕ) : List ℕ :=
  ((List.range n).map (lo + ·)).filter keep

private theorem mem_primeBlock {d n : ℕ} (hd : d.Prime) (h : d < n) : d ∈ primeBlock 0 n := by
  simp [primeBlock, prime_kept hd, h]

private theorem primeBlock_append (lo m n : ℕ) :
    primeBlock lo m ++ primeBlock (lo+m) n = primeBlock lo (m+n) := by
  simp only [primeBlock, List.range_add, List.map_append, List.map_map,
    List.filter_append, Function.comp_def, Nat.add_assoc]

private theorem append_blocks {x y : List ℕ} (lo m n : ℕ)
    (hx : x = primeBlock lo m) (hy : y = primeBlock (lo+m) n) :
    x ++ y = primeBlock lo (m+n) := (congrArg₂ List.append hx hy).trans (primeBlock_append lo m n)

private def primePart0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
private theorem primePart0_eq : primePart0 = primeBlock 0 128 := by decide +kernel

private def primePart128 : List ℕ := [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]
private theorem primePart128_eq : primePart128 = primeBlock 128 128 := by decide +kernel

private def primePart256 : List ℕ := [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383]
private theorem primePart256_eq : primePart256 = primeBlock 256 128 := by decide +kernel

private def primePart384 : List ℕ := [389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]
private theorem primePart384_eq : primePart384 = primeBlock 384 128 := by decide +kernel

private def primePart512 : List ℕ := [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631]
private theorem primePart512_eq : primePart512 = primeBlock 512 128 := by decide +kernel

private def primePart640 : List ℕ := [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761]
private theorem primePart640_eq : primePart640 = primeBlock 640 128 := by decide +kernel

private def primePart768 : List ℕ := [769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887]
private theorem primePart768_eq : primePart768 = primeBlock 768 128 := by decide +kernel

private def primePart896 : List ℕ := [907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
private theorem primePart896_eq : primePart896 = primeBlock 896 128 := by decide +kernel

private def primePart1024 : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151]
private theorem primePart1024_eq : primePart1024 = primeBlock 1024 128 := by decide +kernel

private def primePart1152 : List ℕ := [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279]
private theorem primePart1152_eq : primePart1152 = primeBlock 1152 128 := by decide +kernel

private def primePart1280 : List ℕ := [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399]
private theorem primePart1280_eq : primePart1280 = primeBlock 1280 128 := by decide +kernel

private def primePart1408 : List ℕ := [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]
private theorem primePart1408_eq : primePart1408 = primeBlock 1408 128 := by decide +kernel

private def primePart1536 : List ℕ := [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663]
private theorem primePart1536_eq : primePart1536 = primeBlock 1536 128 := by decide +kernel

private def primePart1664 : List ℕ := [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789]
private theorem primePart1664_eq : primePart1664 = primeBlock 1664 128 := by decide +kernel

private def primePart1792 : List ℕ := [1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913]
private theorem primePart1792_eq : primePart1792 = primeBlock 1792 128 := by decide +kernel

private def primePart1920 : List ℕ := [1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]
private theorem primePart1920_eq : primePart1920 = primeBlock 1920 128 := by decide +kernel

private def primePart2048 : List ℕ := [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]
private theorem primePart2048_eq : primePart2048 = primeBlock 2048 128 := by decide +kernel

private def primePart2176 : List ℕ := [2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]
private theorem primePart2176_eq : primePart2176 = primeBlock 2176 128 := by decide +kernel

private def primePart2304 : List ℕ := [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423]
private theorem primePart2304_eq : primePart2304 = primeBlock 2304 128 := by decide +kernel

private def primePart2432 : List ℕ := [2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]
private theorem primePart2432_eq : primePart2432 = primeBlock 2432 128 := by decide +kernel

private def primePart2560 : List ℕ := [2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687]
private theorem primePart2560_eq : primePart2560 = primeBlock 2560 128 := by decide +kernel

private def primePart2688 : List ℕ := [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803]
private theorem primePart2688_eq : primePart2688 = primeBlock 2688 128 := by decide +kernel

private def primePart2816 : List ℕ := [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939]
private theorem primePart2816_eq : primePart2816 = primeBlock 2816 128 := by decide +kernel

private def primePart2944 : List ℕ := [2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]
private theorem primePart2944_eq : primePart2944 = primeBlock 2944 128 := by decide +kernel

private def primePart3072 : List ℕ := [3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]
private theorem primePart3072_eq : primePart3072 = primeBlock 3072 128 := by decide +kernel

private def primePart3200 : List ℕ := [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323]
private theorem primePart3200_eq : primePart3200 = primeBlock 3200 128 := by decide +kernel

private def primePart3328 : List ℕ := [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449]
private theorem primePart3328_eq : primePart3328 = primeBlock 3328 128 := by decide +kernel

private def primePart3456 : List ℕ := [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583]
private theorem primePart3456_eq : primePart3456 = primeBlock 3456 128 := by decide +kernel

private def primePart3584 : List ℕ := [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]
private theorem primePart3584_eq : primePart3584 = primeBlock 3584 128 := by decide +kernel

private def primePart3712 : List ℕ := [3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833]
private theorem primePart3712_eq : primePart3712 = primeBlock 3712 128 := by decide +kernel

private def primePart3840 : List ℕ := [3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967]
private theorem primePart3840_eq : primePart3840 = primeBlock 3840 128 := by decide +kernel

private def primePart3968 : List ℕ := [3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093]
private theorem primePart3968_eq : primePart3968 = primeBlock 3968 128 := by decide +kernel

private def primePart4096 : List ℕ := [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219]
private theorem primePart4096_eq : primePart4096 = primeBlock 4096 128 := by decide +kernel

private def primePart4224 : List ℕ := [4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349]
private theorem primePart4224_eq : primePart4224 = primeBlock 4224 128 := by decide +kernel

private def primePart4352 : List ℕ := [4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463]
private theorem primePart4352_eq : primePart4352 = primeBlock 4352 128 := by decide +kernel

private def primePart4480 : List ℕ := [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603]
private theorem primePart4480_eq : primePart4480 = primeBlock 4480 128 := by decide +kernel

private def primePart4608 : List ℕ := [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733]
private theorem primePart4608_eq : primePart4608 = primeBlock 4608 128 := by decide +kernel

private def primePart4736 : List ℕ := [4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861]
private theorem primePart4736_eq : primePart4736 = primeBlock 4736 128 := by decide +kernel

private def primePart4864 : List ℕ := [4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987]
private theorem primePart4864_eq : primePart4864 = primeBlock 4864 128 := by decide +kernel

private def primePart4992 : List ℕ := [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]
private theorem primePart4992_eq : primePart4992 = primeBlock 4992 128 := by decide +kernel

private def primePart5120 : List ℕ := [5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237]
private theorem primePart5120_eq : primePart5120 = primeBlock 5120 128 := by decide +kernel

private def primePart5248 : List ℕ := [5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351]
private theorem primePart5248_eq : primePart5248 = primeBlock 5248 128 := by decide +kernel

private def primePart5376 : List ℕ := [5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503]
private theorem primePart5376_eq : primePart5376 = primeBlock 5376 128 := by decide +kernel

private def primePart5504 : List ℕ := [5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623]
private theorem primePart5504_eq : primePart5504 = primeBlock 5504 128 := by decide +kernel

private def primePart5632 : List ℕ := [5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749]
private theorem primePart5632_eq : primePart5632 = primeBlock 5632 128 := by decide +kernel

private def primePart5760 : List ℕ := [5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881]
private theorem primePart5760_eq : primePart5760 = primeBlock 5760 128 := by decide +kernel

private def primePart5888 : List ℕ := [5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011]
private theorem primePart5888_eq : primePart5888 = primeBlock 5888 128 := by decide +kernel

private def primePart6016 : List ℕ := [6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]
private theorem primePart6016_eq : primePart6016 = primeBlock 6016 128 := by decide +kernel

private def primePart6144 : List ℕ := [6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271]
private theorem primePart6144_eq : primePart6144 = primeBlock 6144 128 := by decide +kernel

private def primePart6272 : List ℕ := [6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397]
private theorem primePart6272_eq : primePart6272 = primeBlock 6272 128 := by decide +kernel

private def primePart6400 : List ℕ := [6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521]
private theorem primePart6400_eq : primePart6400 = primeBlock 6400 128 := by decide +kernel

private def primePart6528 : List ℕ := [6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653]
private theorem primePart6528_eq : primePart6528 = primeBlock 6528 128 := by decide +kernel

private def primePart6656 : List ℕ := [6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781]
private theorem primePart6656_eq : primePart6656 = primeBlock 6656 128 := by decide +kernel

private def primePart6784 : List ℕ := [6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911]
private theorem primePart6784_eq : primePart6784 = primeBlock 6784 128 := by decide +kernel

private def primePart6912 : List ℕ := [6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039]
private theorem primePart6912_eq : primePart6912 = primeBlock 6912 128 := by decide +kernel

private def primePart7040 : List ℕ := [7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159]
private theorem primePart7040_eq : primePart7040 = primeBlock 7040 128 := by decide +kernel

private def primePart7168 : List ℕ := [7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283]
private theorem primePart7168_eq : primePart7168 = primeBlock 7168 128 := by decide +kernel

private def primePart7296 : List ℕ := [7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417]
private theorem primePart7296_eq : primePart7296 = primeBlock 7296 128 := by decide +kernel

private def primePart7424 : List ℕ := [7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549]
private theorem primePart7424_eq : primePart7424 = primeBlock 7424 128 := by decide +kernel

private def primePart7552 : List ℕ := [7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673]
private theorem primePart7552_eq : primePart7552 = primeBlock 7552 128 := by decide +kernel

private def primePart7680 : List ℕ := [7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793]
private theorem primePart7680_eq : primePart7680 = primeBlock 7680 128 := by decide +kernel

private def primePart7808 : List ℕ := [7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933]
private theorem primePart7808_eq : primePart7808 = primeBlock 7808 128 := by decide +kernel

private def primePart7936 : List ℕ := [7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059]
private theorem primePart7936_eq : primePart7936 = primeBlock 7936 128 := by decide +kernel

private def primePart8064 : List ℕ := [8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191]
private theorem primePart8064_eq : primePart8064 = primeBlock 8064 128 := by decide +kernel

private def primePart8192 : List ℕ := [8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317]
private theorem primePart8192_eq : primePart8192 = primeBlock 8192 128 := by decide +kernel

private def primePart8320 : List ℕ := [8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447]
private theorem primePart8320_eq : primePart8320 = primeBlock 8320 128 := by decide +kernel

private def primePart8448 : List ℕ := [8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573]
private theorem primePart8448_eq : primePart8448 = primeBlock 8448 128 := by decide +kernel

private def primePart8576 : List ℕ := [8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699]
private theorem primePart8576_eq : primePart8576 = primeBlock 8576 128 := by decide +kernel

private def primePart8704 : List ℕ := [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831]
private theorem primePart8704_eq : primePart8704 = primeBlock 8704 128 := by decide +kernel

private def primePart8832 : List ℕ := [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951]
private theorem primePart8832_eq : primePart8832 = primeBlock 8832 128 := by decide +kernel

private def primePart8960 : List ℕ := [8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067]
private theorem primePart8960_eq : primePart8960 = primeBlock 8960 128 := by decide +kernel

private def primePart9088 : List ℕ := [9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209]
private theorem primePart9088_eq : primePart9088 = primeBlock 9088 128 := by decide +kernel

private def primePart9216 : List ℕ := [9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343]
private theorem primePart9216_eq : primePart9216 = primeBlock 9216 128 := by decide +kernel

private def primePart9344 : List ℕ := [9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467]
private theorem primePart9344_eq : primePart9344 = primeBlock 9344 128 := by decide +kernel

private def primePart9472 : List ℕ := [9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587]
private theorem primePart9472_eq : primePart9472 = primeBlock 9472 128 := by decide +kernel

private def primePart9600 : List ℕ := [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721]
private theorem primePart9600_eq : primePart9600 = primeBlock 9600 128 := by decide +kernel

private def primePart9728 : List ℕ := [9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851]
private theorem primePart9728_eq : primePart9728 = primeBlock 9728 128 := by decide +kernel

private def primePart9856 : List ℕ := [9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]
private theorem primePart9856_eq : primePart9856 = primeBlock 9856 128 := by decide +kernel

private def primePart9984 : List ℕ := [10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099]
private theorem primePart9984_eq : primePart9984 = primeBlock 9984 117 := by decide +kernel

private def primeRange0to256 : List ℕ := primePart0 ++ primePart128
private theorem primeRange0to256_eq : primeRange0to256 = primeBlock 0 256 := append_blocks 0 128 128 primePart0_eq primePart128_eq

private def primeRange256to512 : List ℕ := primePart256 ++ primePart384
private theorem primeRange256to512_eq : primeRange256to512 = primeBlock 256 256 := append_blocks 256 128 128 primePart256_eq primePart384_eq

private def primeRange512to768 : List ℕ := primePart512 ++ primePart640
private theorem primeRange512to768_eq : primeRange512to768 = primeBlock 512 256 := append_blocks 512 128 128 primePart512_eq primePart640_eq

private def primeRange768to1024 : List ℕ := primePart768 ++ primePart896
private theorem primeRange768to1024_eq : primeRange768to1024 = primeBlock 768 256 := append_blocks 768 128 128 primePart768_eq primePart896_eq

private def primeRange1024to1280 : List ℕ := primePart1024 ++ primePart1152
private theorem primeRange1024to1280_eq : primeRange1024to1280 = primeBlock 1024 256 := append_blocks 1024 128 128 primePart1024_eq primePart1152_eq

private def primeRange1280to1536 : List ℕ := primePart1280 ++ primePart1408
private theorem primeRange1280to1536_eq : primeRange1280to1536 = primeBlock 1280 256 := append_blocks 1280 128 128 primePart1280_eq primePart1408_eq

private def primeRange1536to1792 : List ℕ := primePart1536 ++ primePart1664
private theorem primeRange1536to1792_eq : primeRange1536to1792 = primeBlock 1536 256 := append_blocks 1536 128 128 primePart1536_eq primePart1664_eq

private def primeRange1792to2048 : List ℕ := primePart1792 ++ primePart1920
private theorem primeRange1792to2048_eq : primeRange1792to2048 = primeBlock 1792 256 := append_blocks 1792 128 128 primePart1792_eq primePart1920_eq

private def primeRange2048to2304 : List ℕ := primePart2048 ++ primePart2176
private theorem primeRange2048to2304_eq : primeRange2048to2304 = primeBlock 2048 256 := append_blocks 2048 128 128 primePart2048_eq primePart2176_eq

private def primeRange2304to2560 : List ℕ := primePart2304 ++ primePart2432
private theorem primeRange2304to2560_eq : primeRange2304to2560 = primeBlock 2304 256 := append_blocks 2304 128 128 primePart2304_eq primePart2432_eq

private def primeRange2560to2816 : List ℕ := primePart2560 ++ primePart2688
private theorem primeRange2560to2816_eq : primeRange2560to2816 = primeBlock 2560 256 := append_blocks 2560 128 128 primePart2560_eq primePart2688_eq

private def primeRange2816to3072 : List ℕ := primePart2816 ++ primePart2944
private theorem primeRange2816to3072_eq : primeRange2816to3072 = primeBlock 2816 256 := append_blocks 2816 128 128 primePart2816_eq primePart2944_eq

private def primeRange3072to3328 : List ℕ := primePart3072 ++ primePart3200
private theorem primeRange3072to3328_eq : primeRange3072to3328 = primeBlock 3072 256 := append_blocks 3072 128 128 primePart3072_eq primePart3200_eq

private def primeRange3328to3584 : List ℕ := primePart3328 ++ primePart3456
private theorem primeRange3328to3584_eq : primeRange3328to3584 = primeBlock 3328 256 := append_blocks 3328 128 128 primePart3328_eq primePart3456_eq

private def primeRange3584to3840 : List ℕ := primePart3584 ++ primePart3712
private theorem primeRange3584to3840_eq : primeRange3584to3840 = primeBlock 3584 256 := append_blocks 3584 128 128 primePart3584_eq primePart3712_eq

private def primeRange3840to4096 : List ℕ := primePart3840 ++ primePart3968
private theorem primeRange3840to4096_eq : primeRange3840to4096 = primeBlock 3840 256 := append_blocks 3840 128 128 primePart3840_eq primePart3968_eq

private def primeRange4096to4352 : List ℕ := primePart4096 ++ primePart4224
private theorem primeRange4096to4352_eq : primeRange4096to4352 = primeBlock 4096 256 := append_blocks 4096 128 128 primePart4096_eq primePart4224_eq

private def primeRange4352to4608 : List ℕ := primePart4352 ++ primePart4480
private theorem primeRange4352to4608_eq : primeRange4352to4608 = primeBlock 4352 256 := append_blocks 4352 128 128 primePart4352_eq primePart4480_eq

private def primeRange4608to4864 : List ℕ := primePart4608 ++ primePart4736
private theorem primeRange4608to4864_eq : primeRange4608to4864 = primeBlock 4608 256 := append_blocks 4608 128 128 primePart4608_eq primePart4736_eq

private def primeRange4864to5120 : List ℕ := primePart4864 ++ primePart4992
private theorem primeRange4864to5120_eq : primeRange4864to5120 = primeBlock 4864 256 := append_blocks 4864 128 128 primePart4864_eq primePart4992_eq

private def primeRange5120to5376 : List ℕ := primePart5120 ++ primePart5248
private theorem primeRange5120to5376_eq : primeRange5120to5376 = primeBlock 5120 256 := append_blocks 5120 128 128 primePart5120_eq primePart5248_eq

private def primeRange5376to5632 : List ℕ := primePart5376 ++ primePart5504
private theorem primeRange5376to5632_eq : primeRange5376to5632 = primeBlock 5376 256 := append_blocks 5376 128 128 primePart5376_eq primePart5504_eq

private def primeRange5632to5888 : List ℕ := primePart5632 ++ primePart5760
private theorem primeRange5632to5888_eq : primeRange5632to5888 = primeBlock 5632 256 := append_blocks 5632 128 128 primePart5632_eq primePart5760_eq

private def primeRange5888to6144 : List ℕ := primePart5888 ++ primePart6016
private theorem primeRange5888to6144_eq : primeRange5888to6144 = primeBlock 5888 256 := append_blocks 5888 128 128 primePart5888_eq primePart6016_eq

private def primeRange6144to6400 : List ℕ := primePart6144 ++ primePart6272
private theorem primeRange6144to6400_eq : primeRange6144to6400 = primeBlock 6144 256 := append_blocks 6144 128 128 primePart6144_eq primePart6272_eq

private def primeRange6400to6656 : List ℕ := primePart6400 ++ primePart6528
private theorem primeRange6400to6656_eq : primeRange6400to6656 = primeBlock 6400 256 := append_blocks 6400 128 128 primePart6400_eq primePart6528_eq

private def primeRange6656to6912 : List ℕ := primePart6656 ++ primePart6784
private theorem primeRange6656to6912_eq : primeRange6656to6912 = primeBlock 6656 256 := append_blocks 6656 128 128 primePart6656_eq primePart6784_eq

private def primeRange6912to7168 : List ℕ := primePart6912 ++ primePart7040
private theorem primeRange6912to7168_eq : primeRange6912to7168 = primeBlock 6912 256 := append_blocks 6912 128 128 primePart6912_eq primePart7040_eq

private def primeRange7168to7424 : List ℕ := primePart7168 ++ primePart7296
private theorem primeRange7168to7424_eq : primeRange7168to7424 = primeBlock 7168 256 := append_blocks 7168 128 128 primePart7168_eq primePart7296_eq

private def primeRange7424to7680 : List ℕ := primePart7424 ++ primePart7552
private theorem primeRange7424to7680_eq : primeRange7424to7680 = primeBlock 7424 256 := append_blocks 7424 128 128 primePart7424_eq primePart7552_eq

private def primeRange7680to7936 : List ℕ := primePart7680 ++ primePart7808
private theorem primeRange7680to7936_eq : primeRange7680to7936 = primeBlock 7680 256 := append_blocks 7680 128 128 primePart7680_eq primePart7808_eq

private def primeRange7936to8192 : List ℕ := primePart7936 ++ primePart8064
private theorem primeRange7936to8192_eq : primeRange7936to8192 = primeBlock 7936 256 := append_blocks 7936 128 128 primePart7936_eq primePart8064_eq

private def primeRange8192to8448 : List ℕ := primePart8192 ++ primePart8320
private theorem primeRange8192to8448_eq : primeRange8192to8448 = primeBlock 8192 256 := append_blocks 8192 128 128 primePart8192_eq primePart8320_eq

private def primeRange8448to8704 : List ℕ := primePart8448 ++ primePart8576
private theorem primeRange8448to8704_eq : primeRange8448to8704 = primeBlock 8448 256 := append_blocks 8448 128 128 primePart8448_eq primePart8576_eq

private def primeRange8704to8960 : List ℕ := primePart8704 ++ primePart8832
private theorem primeRange8704to8960_eq : primeRange8704to8960 = primeBlock 8704 256 := append_blocks 8704 128 128 primePart8704_eq primePart8832_eq

private def primeRange8960to9216 : List ℕ := primePart8960 ++ primePart9088
private theorem primeRange8960to9216_eq : primeRange8960to9216 = primeBlock 8960 256 := append_blocks 8960 128 128 primePart8960_eq primePart9088_eq

private def primeRange9216to9472 : List ℕ := primePart9216 ++ primePart9344
private theorem primeRange9216to9472_eq : primeRange9216to9472 = primeBlock 9216 256 := append_blocks 9216 128 128 primePart9216_eq primePart9344_eq

private def primeRange9472to9728 : List ℕ := primePart9472 ++ primePart9600
private theorem primeRange9472to9728_eq : primeRange9472to9728 = primeBlock 9472 256 := append_blocks 9472 128 128 primePart9472_eq primePart9600_eq

private def primeRange9728to9984 : List ℕ := primePart9728 ++ primePart9856
private theorem primeRange9728to9984_eq : primeRange9728to9984 = primeBlock 9728 256 := append_blocks 9728 128 128 primePart9728_eq primePart9856_eq

private def primeRange0to512 : List ℕ := primeRange0to256 ++ primeRange256to512
private theorem primeRange0to512_eq : primeRange0to512 = primeBlock 0 512 := append_blocks 0 256 256 primeRange0to256_eq primeRange256to512_eq

private def primeRange512to1024 : List ℕ := primeRange512to768 ++ primeRange768to1024
private theorem primeRange512to1024_eq : primeRange512to1024 = primeBlock 512 512 := append_blocks 512 256 256 primeRange512to768_eq primeRange768to1024_eq

private def primeRange1024to1536 : List ℕ := primeRange1024to1280 ++ primeRange1280to1536
private theorem primeRange1024to1536_eq : primeRange1024to1536 = primeBlock 1024 512 := append_blocks 1024 256 256 primeRange1024to1280_eq primeRange1280to1536_eq

private def primeRange1536to2048 : List ℕ := primeRange1536to1792 ++ primeRange1792to2048
private theorem primeRange1536to2048_eq : primeRange1536to2048 = primeBlock 1536 512 := append_blocks 1536 256 256 primeRange1536to1792_eq primeRange1792to2048_eq

private def primeRange2048to2560 : List ℕ := primeRange2048to2304 ++ primeRange2304to2560
private theorem primeRange2048to2560_eq : primeRange2048to2560 = primeBlock 2048 512 := append_blocks 2048 256 256 primeRange2048to2304_eq primeRange2304to2560_eq

private def primeRange2560to3072 : List ℕ := primeRange2560to2816 ++ primeRange2816to3072
private theorem primeRange2560to3072_eq : primeRange2560to3072 = primeBlock 2560 512 := append_blocks 2560 256 256 primeRange2560to2816_eq primeRange2816to3072_eq

private def primeRange3072to3584 : List ℕ := primeRange3072to3328 ++ primeRange3328to3584
private theorem primeRange3072to3584_eq : primeRange3072to3584 = primeBlock 3072 512 := append_blocks 3072 256 256 primeRange3072to3328_eq primeRange3328to3584_eq

private def primeRange3584to4096 : List ℕ := primeRange3584to3840 ++ primeRange3840to4096
private theorem primeRange3584to4096_eq : primeRange3584to4096 = primeBlock 3584 512 := append_blocks 3584 256 256 primeRange3584to3840_eq primeRange3840to4096_eq

private def primeRange4096to4608 : List ℕ := primeRange4096to4352 ++ primeRange4352to4608
private theorem primeRange4096to4608_eq : primeRange4096to4608 = primeBlock 4096 512 := append_blocks 4096 256 256 primeRange4096to4352_eq primeRange4352to4608_eq

private def primeRange4608to5120 : List ℕ := primeRange4608to4864 ++ primeRange4864to5120
private theorem primeRange4608to5120_eq : primeRange4608to5120 = primeBlock 4608 512 := append_blocks 4608 256 256 primeRange4608to4864_eq primeRange4864to5120_eq

private def primeRange5120to5632 : List ℕ := primeRange5120to5376 ++ primeRange5376to5632
private theorem primeRange5120to5632_eq : primeRange5120to5632 = primeBlock 5120 512 := append_blocks 5120 256 256 primeRange5120to5376_eq primeRange5376to5632_eq

private def primeRange5632to6144 : List ℕ := primeRange5632to5888 ++ primeRange5888to6144
private theorem primeRange5632to6144_eq : primeRange5632to6144 = primeBlock 5632 512 := append_blocks 5632 256 256 primeRange5632to5888_eq primeRange5888to6144_eq

private def primeRange6144to6656 : List ℕ := primeRange6144to6400 ++ primeRange6400to6656
private theorem primeRange6144to6656_eq : primeRange6144to6656 = primeBlock 6144 512 := append_blocks 6144 256 256 primeRange6144to6400_eq primeRange6400to6656_eq

private def primeRange6656to7168 : List ℕ := primeRange6656to6912 ++ primeRange6912to7168
private theorem primeRange6656to7168_eq : primeRange6656to7168 = primeBlock 6656 512 := append_blocks 6656 256 256 primeRange6656to6912_eq primeRange6912to7168_eq

private def primeRange7168to7680 : List ℕ := primeRange7168to7424 ++ primeRange7424to7680
private theorem primeRange7168to7680_eq : primeRange7168to7680 = primeBlock 7168 512 := append_blocks 7168 256 256 primeRange7168to7424_eq primeRange7424to7680_eq

private def primeRange7680to8192 : List ℕ := primeRange7680to7936 ++ primeRange7936to8192
private theorem primeRange7680to8192_eq : primeRange7680to8192 = primeBlock 7680 512 := append_blocks 7680 256 256 primeRange7680to7936_eq primeRange7936to8192_eq

private def primeRange8192to8704 : List ℕ := primeRange8192to8448 ++ primeRange8448to8704
private theorem primeRange8192to8704_eq : primeRange8192to8704 = primeBlock 8192 512 := append_blocks 8192 256 256 primeRange8192to8448_eq primeRange8448to8704_eq

private def primeRange8704to9216 : List ℕ := primeRange8704to8960 ++ primeRange8960to9216
private theorem primeRange8704to9216_eq : primeRange8704to9216 = primeBlock 8704 512 := append_blocks 8704 256 256 primeRange8704to8960_eq primeRange8960to9216_eq

private def primeRange9216to9728 : List ℕ := primeRange9216to9472 ++ primeRange9472to9728
private theorem primeRange9216to9728_eq : primeRange9216to9728 = primeBlock 9216 512 := append_blocks 9216 256 256 primeRange9216to9472_eq primeRange9472to9728_eq

private def primeRange9728to10101 : List ℕ := primeRange9728to9984 ++ primePart9984
private theorem primeRange9728to10101_eq : primeRange9728to10101 = primeBlock 9728 373 := append_blocks 9728 256 117 primeRange9728to9984_eq primePart9984_eq

private def primeRange0to1024 : List ℕ := primeRange0to512 ++ primeRange512to1024
private theorem primeRange0to1024_eq : primeRange0to1024 = primeBlock 0 1024 := append_blocks 0 512 512 primeRange0to512_eq primeRange512to1024_eq

private def primeRange1024to2048 : List ℕ := primeRange1024to1536 ++ primeRange1536to2048
private theorem primeRange1024to2048_eq : primeRange1024to2048 = primeBlock 1024 1024 := append_blocks 1024 512 512 primeRange1024to1536_eq primeRange1536to2048_eq

private def primeRange2048to3072 : List ℕ := primeRange2048to2560 ++ primeRange2560to3072
private theorem primeRange2048to3072_eq : primeRange2048to3072 = primeBlock 2048 1024 := append_blocks 2048 512 512 primeRange2048to2560_eq primeRange2560to3072_eq

private def primeRange3072to4096 : List ℕ := primeRange3072to3584 ++ primeRange3584to4096
private theorem primeRange3072to4096_eq : primeRange3072to4096 = primeBlock 3072 1024 := append_blocks 3072 512 512 primeRange3072to3584_eq primeRange3584to4096_eq

private def primeRange4096to5120 : List ℕ := primeRange4096to4608 ++ primeRange4608to5120
private theorem primeRange4096to5120_eq : primeRange4096to5120 = primeBlock 4096 1024 := append_blocks 4096 512 512 primeRange4096to4608_eq primeRange4608to5120_eq

private def primeRange5120to6144 : List ℕ := primeRange5120to5632 ++ primeRange5632to6144
private theorem primeRange5120to6144_eq : primeRange5120to6144 = primeBlock 5120 1024 := append_blocks 5120 512 512 primeRange5120to5632_eq primeRange5632to6144_eq

private def primeRange6144to7168 : List ℕ := primeRange6144to6656 ++ primeRange6656to7168
private theorem primeRange6144to7168_eq : primeRange6144to7168 = primeBlock 6144 1024 := append_blocks 6144 512 512 primeRange6144to6656_eq primeRange6656to7168_eq

private def primeRange7168to8192 : List ℕ := primeRange7168to7680 ++ primeRange7680to8192
private theorem primeRange7168to8192_eq : primeRange7168to8192 = primeBlock 7168 1024 := append_blocks 7168 512 512 primeRange7168to7680_eq primeRange7680to8192_eq

private def primeRange8192to9216 : List ℕ := primeRange8192to8704 ++ primeRange8704to9216
private theorem primeRange8192to9216_eq : primeRange8192to9216 = primeBlock 8192 1024 := append_blocks 8192 512 512 primeRange8192to8704_eq primeRange8704to9216_eq

private def primeRange9216to10101 : List ℕ := primeRange9216to9728 ++ primeRange9728to10101
private theorem primeRange9216to10101_eq : primeRange9216to10101 = primeBlock 9216 885 := append_blocks 9216 512 373 primeRange9216to9728_eq primeRange9728to10101_eq

private def primeRange0to2048 : List ℕ := primeRange0to1024 ++ primeRange1024to2048
private theorem primeRange0to2048_eq : primeRange0to2048 = primeBlock 0 2048 := append_blocks 0 1024 1024 primeRange0to1024_eq primeRange1024to2048_eq

private def primeRange2048to4096 : List ℕ := primeRange2048to3072 ++ primeRange3072to4096
private theorem primeRange2048to4096_eq : primeRange2048to4096 = primeBlock 2048 2048 := append_blocks 2048 1024 1024 primeRange2048to3072_eq primeRange3072to4096_eq

private def primeRange4096to6144 : List ℕ := primeRange4096to5120 ++ primeRange5120to6144
private theorem primeRange4096to6144_eq : primeRange4096to6144 = primeBlock 4096 2048 := append_blocks 4096 1024 1024 primeRange4096to5120_eq primeRange5120to6144_eq

private def primeRange6144to8192 : List ℕ := primeRange6144to7168 ++ primeRange7168to8192
private theorem primeRange6144to8192_eq : primeRange6144to8192 = primeBlock 6144 2048 := append_blocks 6144 1024 1024 primeRange6144to7168_eq primeRange7168to8192_eq

private def primeRange8192to10101 : List ℕ := primeRange8192to9216 ++ primeRange9216to10101
private theorem primeRange8192to10101_eq : primeRange8192to10101 = primeBlock 8192 1909 := append_blocks 8192 1024 885 primeRange8192to9216_eq primeRange9216to10101_eq

private def primeRange0to4096 : List ℕ := primeRange0to2048 ++ primeRange2048to4096
private theorem primeRange0to4096_eq : primeRange0to4096 = primeBlock 0 4096 := append_blocks 0 2048 2048 primeRange0to2048_eq primeRange2048to4096_eq

private def primeRange4096to8192 : List ℕ := primeRange4096to6144 ++ primeRange6144to8192
private theorem primeRange4096to8192_eq : primeRange4096to8192 = primeBlock 4096 4096 := append_blocks 4096 2048 2048 primeRange4096to6144_eq primeRange6144to8192_eq

private def primeRange0to8192 : List ℕ := primeRange0to4096 ++ primeRange4096to8192
private theorem primeRange0to8192_eq : primeRange0to8192 = primeBlock 0 8192 := append_blocks 0 4096 4096 primeRange0to4096_eq primeRange4096to8192_eq

private def primeRange0to10101 : List ℕ := primeRange0to8192 ++ primeRange8192to10101
private theorem primeRange0to10101_eq : primeRange0to10101 = primeBlock 0 10101 := append_blocks 0 8192 1909 primeRange0to8192_eq primeRange8192to10101_eq

private def smallPrimes : List ℕ := primeRange0to10101

private theorem smallPrimes_eq : smallPrimes = primeBlock 0 10101 := primeRange0to10101_eq

private def prepared (w : ℕ) : List (ℕ × ℕ) := smallPrimes.map (fun d => (d,prepMask w d))
private def useMask (a acc : ℕ) (p : ℕ × ℕ) : ℕ := acc &&& (p.2 >>> (a % p.1))

def seg (a w : ℕ) : ℕ :=
  ((prepared w).filter (fun p => p.1 * p.1 ≤ a+w)).foldl (useMask a) (pp w-1)

private theorem acc_required (a i : ℕ) (l : List (ℕ × ℕ)) (acc : ℕ)
    (h : (l.foldl (useMask a) acc).testBit i = true) : acc.testBit i = true := by
  induction l generalizing acc with
  | nil => exact h
  | cons p ps ih =>
    have hh := ih _ h
    simp only [useMask, Nat.testBit_and, Bool.and_eq_true] at hh
    exact hh.1

private theorem mask_required (a i : ℕ) (l : List (ℕ × ℕ)) (acc : ℕ)
    (p : ℕ × ℕ) (hp : p ∈ l) (h : (l.foldl (useMask a) acc).testBit i = true) :
    (p.2 >>> (a % p.1)).testBit i = true := by
  induction l generalizing acc with
  | nil => cases hp
  | cons b bs ih =>
    rcases List.mem_cons.mp hp with e|e
    · subst p
      have hb := acc_required a i bs (useMask a acc b) h
      simp only [useMask, Nat.testBit_and, Bool.and_eq_true] at hb
      exact hb.2
    · exact ih _ e h

theorem prime_of_bit {a w i : ℕ} (ha : 1000000 ≤ a) (hb : a+w ≤ 101000000)
    (hi : i < w) (h : (seg a w).testBit i = true) : (a+i).Prime := by
  by_contra hnp
  let d := (a+i).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega : a+i ≠ 1)
  have hc : d^2 ≤ a+i := Nat.minFac_sq_le_self (by omega) hnp
  have hmax : d < 10101 := by
    by_contra hn
    have ht : 10101*10101 ≤ d*d := Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hc
    omega
  have hdlist : d ∈ smallPrimes := by
    rw [smallPrimes_eq]
    exact mem_primeBlock hd hmax
  have hp : (d,prepMask w d) ∈ (prepared w).filter (fun p => p.1*p.1 ≤ a+w) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨d, hdlist, rfl⟩, ?_⟩
    simp only [decide_eq_true_eq]
    simpa [sq] using (le_trans hc (by omega : a+i ≤ a+w))
  unfold seg at h
  have hv := mask_required a i ((prepared w).filter (fun p => p.1*p.1 ≤ a+w)) (pp w-1) (d,prepMask w d) hp h
  simp only [Nat.testBit_shiftRight, prep_eq w d hd.two_le] at hv
  have hm := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd (a+i))
  have hm' : d ∣ (Nat.mod a d)+i := Nat.dvd_of_mod_eq_zero (by
    change ((a % d) + i) % d = 0
    rwa [Nat.mod_add_mod])
  exact Bool.noConfusion ((zero_at_multiple _ _ _ hd.two_le hm').symm.trans hv)

end Gold17Mask


open scoped BigOperators

namespace Gold17Cell

noncomputable def T (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, Real.log (p : ℝ)

theorem theta_eq_T (x : ℝ) : Chebyshev.theta x = T (⌊x⌋₊ + 1) := by
  rw [Chebyshev.theta_eq_sum_Icc, T]
  congr 2
  ext p
  simp

theorem T_mono : Monotone T := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono hab)
  · intro k hk _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hk).2.one_le)

def pop (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pop v n + (v.testBit n).toNat

theorem pop_eq_card (v n : ℕ) :
    pop v n = ((Finset.range n).filter (fun i => v.testBit i = true)).card := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    cases h : v.testBit n <;> simp [pop, ih, Finset.range_add_one, Finset.filter_insert, h]

theorem T_cell (a n v c : ℕ) (L : ℝ) (ha : 0 < a) (hL : 0 ≤ L)
    (hla : L ≤ Real.log (a : ℝ)) (hcnt : c ≤ pop v n)
    (hp : ∀ i < n, v.testBit i = true → (a + i).Prime) :
    T a + (c : ℝ) * L ≤ T (a + n) := by
  let w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0
  have hsum (k : ℕ) : T k = ∑ i ∈ Finset.range k, w i := by
    simp [T, w, Finset.sum_filter]
  rw [hsum, hsum, Finset.sum_range_add]
  apply add_le_add_right
  have hc : (c : ℝ) ≤ ↑(((Finset.range n).filter (fun i => v.testBit i = true)).card) := by
    exact_mod_cast (pop_eq_card v n ▸ hcnt)
  calc
    (c : ℝ) * L ≤ ↑(((Finset.range n).filter (fun i => v.testBit i = true)).card) * L :=
      mul_le_mul_of_nonneg_right hc hL
    _ = ∑ i ∈ Finset.range n, (if v.testBit i = true then L else 0) := by
      rw [← Finset.sum_filter]; simp
    _ ≤ ∑ i ∈ Finset.range n, w (a + i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hlog : Real.log (a : ℝ) ≤ Real.log ((a+i : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast Nat.le_add_right a i)
      by_cases hbit : v.testBit i = true
      · rw [if_pos hbit]
        change L ≤ (if Nat.Prime (a+i) then _ else 0)
        rw [if_pos (hp i (Finset.mem_range.mp hi) hbit)]
        exact hla.trans hlog
      · rw [if_neg hbit]
        dsimp only [w]
        split
        · exact hL.trans (hla.trans hlog)
        · exact le_rfl

end Gold17Cell


namespace Gold17Packed
open Finset
private def mask (w h : ℕ) : ℕ := ((2^w)^h-1)/(2^w-1)
private def bit (v i : ℕ) : ℕ := (v.testBit i).toNat
private def countSpec (v w h : ℕ) := ∑ j ∈ range h, bit v (w*j)

private theorem mask_sum {w : ℕ} (hw : 0 < w) (h : ℕ) :
    mask w h = ∑ j ∈ range h, (2^w)^j := by
  exact (Nat.geomSum_eq (by exact Nat.one_lt_two_pow hw.ne' : 1 < 2^w) h).symm

private theorem mask_lt {w : ℕ} (hw : 0 < w) (h : ℕ) : mask w h < 2^(w*h) := by
  rw [mask_sum hw, pow_mul]
  exact Nat.geomSum_lt (Nat.one_lt_two_pow hw.ne') (fun _ hj => mem_range.mp hj)

private theorem packed_add {w : ℕ} (hw : 0 < w) (h v : ℕ) :
    (v &&& mask w (h+1)) = (v &&& mask w h) + 2^(w*h) * bit v (w*h) := by
  let d := 2^(w*h)
  have hd : 0 < d := by dsimp [d]; positivity
  have sm : mask w (h+1) = mask w h + d := by
    rw [mask_sum hw, mask_sum hw, sum_range_succ, ←pow_mul]
  have hm : mask w h < d := mask_lt hw h
  have hlow : HMod.hMod (v &&& mask w (h+1)) d = v &&& mask w h := by
    dsimp [d]
    rw [Nat.and_mod_two_pow, sm]
    change (HMod.hMod v d &&& HMod.hMod (mask w h+d) d) = _
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt hm]
    have re := Nat.and_mod_two_pow (a:=v) (b:=mask w h) (n:=w*h)
    have lt : v &&& mask w h < d := Nat.and_le_right.trans_lt hm
    change HMod.hMod (v &&& mask w h) d = (HMod.hMod v d &&& HMod.hMod (mask w h) d) at re
    rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt lt] at re
    exact re.symm
  have hhigh : (v &&& mask w (h+1)) / d = bit v (w*h) := by
    dsimp [d]
    rw [Nat.and_div_two_pow, sm]
    change (v / d &&& ((mask w h + d)/d)) = _
    rw [Nat.add_div_right _ hd,Nat.div_eq_of_lt hm]
    simp [bit, Nat.toNat_testBit, d]
  calc
    _ = HMod.hMod (v &&& mask w (h+1)) d + d*((v &&& mask w (h+1))/d) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [hlow,hhigh]

private theorem range_grid (f : ℕ → ℕ) (w h : ℕ) :
    ∑ i ∈ range (w*h), f i = ∑ r ∈ range w, ∑ j ∈ range h, f (w*j+r) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]


private theorem count_le (v w k : ℕ) : countSpec v w k ≤ k := by
  calc
    _ ≤ ∑ _ ∈ range k, 1 := by
      apply sum_le_sum
      intro j _
      dsimp only [bit]
      cases v.testBit (w*j) <;> decide
    _ = _ := by simp

private theorem packed_mod (v w k : ℕ) (hw : 0 < w) :
    (v &&& mask w k) ≡ countSpec v w k [MOD 2^w-1] := by
  have hbase : 2^w ≡ 1 [MOD 2^w-1] := by
    let u := 2^w-1
    have h : 2^w = u+1 := by
      dsimp only [u]
      have := Nat.one_lt_two_pow hw.ne'
      omega
    change 2^w ≡ 1 [MOD u]
    rw [h]
    change (u + 1) % u = 1 % u
    rw [Nat.add_mod_left]
  induction k with
  | zero => simp [mask,countSpec, Nat.ModEq]
  | succ k ih =>
    rw [packed_add hw, pow_mul]
    dsimp only [countSpec] at ih ⊢
    rw [sum_range_succ]
    simpa using ih.add ((hbase.pow k).mul_right (bit v (w*k)))

private def sumLanes (v w k : ℕ) : ℕ :=
  let lanes := ((1 <<< (w*k)) - 1) / ((1 <<< w)-1)
  let u := (1 <<< w)-1
  (List.range w).foldl (fun s r => s + ((v >>> r) &&& lanes) % u) 0

private theorem fold_sum (f : ℕ → ℕ) (s n : ℕ) :
    (List.range n).foldl (fun x i => x + f i) s = s + ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, List.foldl_append, ih, sum_range_succ, Nat.add_assoc]

private theorem sumLanes_spec (v w k : ℕ) (hw : 0 < w) (hk : k < 2^w-1) :
    sumLanes v w k = ∑ i ∈ range (w*k), bit v i := by
  unfold sumLanes
  simp only [Nat.one_shiftLeft, pow_mul, fold_sum, zero_add]
  rw [range_grid (fun i => bit v i) w k]
  apply sum_congr rfl
  intro r _
  change (v >>> r &&& mask w k) % (2^w-1) = _
  have e := packed_mod (v >>> r) w k hw
  change _ = (countSpec (v >>> r) w k) % (2^w-1) at e
  rw [e, Nat.mod_eq_of_lt ((count_le _ _ _).trans_lt hk)]
  simp [countSpec,bit,Nat.testBit_shiftRight,Nat.add_comm]

private theorem pop_spec (v t : ℕ) :
    Gold17Cell.pop v t = ∑ i ∈ range t, bit v i := by
  induction t with
  | zero => simp [Gold17Cell.pop]
  | succ t ih => simp only [Gold17Cell.pop, sum_range_succ, ih, bit]

def fastPop (v h : ℕ) : ℕ :=
  let k := h/16
  if k < 65535 then
    sumLanes v 16 k + Gold17Cell.pop (v >>> (16*k)) ((Nat.mod h 16))
  else Gold17Cell.pop v h

theorem fastPop_eq (v h : ℕ) : fastPop v h = Gold17Cell.pop v h := by
  unfold fastPop
  dsimp only
  split
  next hk =>
    rw [sumLanes_spec v 16 (h/16) (by decide) (by exact hk), pop_spec, pop_spec]
    have he : 16*(h/16)+(Nat.mod h 16) = h := Nat.div_add_mod h 16
    conv_rhs => rw [← he]
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [bit, Nat.testBit_shiftRight]
  next => rfl

end Gold17Packed


namespace Gold17Log

def scale : ℕ := 10000000000

def term (u v k : ℕ) : ℕ :=
  let j := 2*k+1
  (scale*2*u^j)/(j*v^j)

def low (a : ℕ) : ℕ :=
  let e := a.log2
  let b := 2^e
  e * 6931471803 + ∑ k ∈ Finset.range 7, term (a-b) (a+b) k

private theorem term_le (u v k : ℕ) (hv : 0 < v) :
    (term u v k : ℝ)/scale ≤
      2 * (1 / (2*(k:ℝ)+1)) * ((u:ℝ)/v)^(2*k+1) := by
  let j := 2*k+1
  have hj : 0 < j := by dsimp [j]; omega
  let D := j*v^j
  let U := scale*2*u^j
  have hD : 0 < D := Nat.mul_pos hj (pow_pos hv _)
  have hn : (U/D)*D ≤ U := Nat.div_mul_le_self _ _
  have hr : (↑(U/D) : ℝ)*(D:ℝ) ≤ (U:ℝ) := by exact_mod_cast hn
  have he : (term u v k : ℝ) ≤ (U:ℝ)/(D:ℝ) :=
    (le_div_iff₀ (by exact_mod_cast hD)).mpr hr
  apply (div_le_div_of_nonneg_right he (by positivity : (0:ℝ) ≤ (scale:ℝ))).trans
  apply le_of_eq
  dsimp [U,D,j]
  push_cast
  rw [div_pow]
  field_simp [scale]

theorem low_le {a : ℕ} (ha : 0 < a) : (low a : ℝ)/scale ≤ Real.log a := by
  let b : ℕ := 2^a.log2
  have hb : 0 < b := pow_pos (by decide) _
  have hba : b ≤ a := (Nat.le_log2 ha.ne').mp le_rfl
  let r : ℝ := ((a:ℝ)-(b:ℝ))/(b:ℝ)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hba)) (by positivity)
  have hz : r/(r+2) = ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ) := by
    rw [Nat.cast_sub hba, Nat.cast_add]
    have hab : (a:ℝ) + b ≠ 0 := by positivity
    apply (div_eq_div_iff (by positivity : r+2 ≠ 0) hab).mpr
    dsimp [r]
    field_simp
    ring
  let f : ℕ → ℝ := fun k => 2*(1/(2*(k:ℝ)+1))*(r/(r+2))^(2*k+1)
  have hs : HasSum f (Real.log (1 + r)) := Real.hasSum_log_one_add hr
  have hf (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hsum : (∑ k ∈ Finset.range 7, f k) ≤ Real.log (1+r) := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun i _ => hf i)
  have ht : ∀ k : ℕ, (term (a-b) (a+b) k : ℝ)/scale ≤ f k := by
    intro k
    dsimp [f]; rw [hz]
    exact term_le _ _ _ (by omega)
  have hlog : Real.log (a:ℝ) = (a.log2:ℝ)*Real.log 2 + Real.log (1+r) := by
    have hmul : (b:ℝ)*(1+r) = a := by dsimp [r]; field_simp; ring
    calc
      Real.log (a:ℝ) = Real.log ((b:ℝ)*(1+r)) := congrArg _ hmul.symm
      _ = Real.log (b:ℝ) + Real.log (1+r) := Real.log_mul (by positivity) (by positivity)
      _ = _ := by dsimp [b]; push_cast; rw [Real.log_pow]
  have h2 : (6931471803:ℝ)/scale ≤ Real.log 2 := by
    convert Real.log_two_gt_d9.le using 1
    norm_num [scale]
  rw [hlog]
  change ((a.log2 * 6931471803 + ∑ k ∈ Finset.range 7, term (a-b) (a+b) k : ℕ) : ℝ)/scale ≤ _
  push_cast
  rw [add_div,mul_div_assoc,div_eq_mul_inv (∑ x ∈ Finset.range 7, (term (a-b) (a+b) x : ℝ)),Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
    ((Finset.sum_le_sum (fun i _ => by simpa only [div_eq_mul_inv] using ht i)).trans hsum)

end Gold17Log


namespace Gold17Grid

def step (base w scale k : ℕ) (L : ℕ → ℕ) (count : ℕ → ℕ → ℕ)
    (h : ℕ) (st : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if st.1 + h ≤ base + w ∧
      100 * scale * (st.1 + h) ≤ 100 * st.2 + k * scale * st.1.sqrt then
    some (st.1 + h, st.2 + count (st.1 - base) h * L st.1)
  else none

def walk (base w scale k : ℕ) (L : ℕ → ℕ) (count : ℕ → ℕ → ℕ)
    (h : ℕ) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, st => some st
  | n + 1, st =>
    match step base w scale k L count h st with
    | some next => walk base w scale k L count h n next
    | none => none

def run (base w scale k : ℕ) (L : ℕ → ℕ) (count : ℕ → ℕ → ℕ) :
    List (ℕ × ℕ) → ℕ × ℕ → Option (ℕ × ℕ)
  | [], st => some st
  | (h, n) :: tail, st =>
    match walk base w scale k L count h n st with
    | some next => run base w scale k L count tail next
    | none => none

private def Inv (base scale k : ℕ) (T : ℕ → ℝ) (st : ℕ × ℕ) : Prop :=
  base ≤ st.1 ∧ (st.2 : ℝ) ≤ scale * T st.1 ∧
    ∀ x : ℝ, (base : ℝ) ≤ x → x < (st.1 : ℝ) →
      x ≤ T (⌊x⌋₊ + 1) + (k : ℝ) / 100 * Real.sqrt x

private theorem step_inv {base w scale k h : ℕ} {L : ℕ → ℕ} {count : ℕ → ℕ → ℕ}
    {T : ℕ → ℝ} (hs : 0 < scale) (hm : Monotone T)
    (hi : ∀ a h, base ≤ a → a + h ≤ base + w →
      T a + (count (a - base) h : ℝ) * ((L a : ℝ) / scale) ≤ T (a + h))
    {st out : ℕ × ℕ} (hold : Inv base scale k T st)
    (he : step base w scale k L count h st = some out) : Inv base scale k T out := by
  obtain ⟨a,q⟩ := st
  obtain ⟨hbase,hq,hprev⟩ := hold
  simp only [step] at he
  split at he
  next hc =>
    cases he
    obtain ⟨hend,hcheck⟩ := hc
    have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
    have hchecked : (100 : ℝ) * scale * (a + h) ≤
        100 * q + k * scale * (a.sqrt : ℝ) := by exact_mod_cast hcheck
    have hu : (a : ℝ) + h ≤ T a + (k : ℝ)/100 * (a.sqrt : ℝ) := by
      by_contra! hbad
      have hlt := mul_lt_mul_of_pos_left hbad (show (0 : ℝ) < 100 * scale by positivity)
      have hbound := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 100 by norm_num)
      dsimp at hbound
      linarith only [hlt, hchecked, hbound]
    refine ⟨by dsimp at hbase ⊢; omega, ?_, ?_⟩
    · dsimp at hq ⊢
      push_cast
      calc
        (q : ℝ) + count (a - base) h * L a ≤ scale * T a + count (a - base) h * L a := by
          exact add_le_add_left hq _
        _ = scale * (T a + (count (a - base) h : ℝ) * ((L a : ℝ) / scale)) := by
          field_simp
        _ ≤ scale * T (a + h) := mul_le_mul_of_nonneg_left (hi a h hbase hend) hs'.le
    · intro x hx hxend
      by_cases hxa : x < (a : ℝ)
      · exact hprev x hx hxa
      · have hax : (a : ℝ) ≤ x := le_of_not_gt hxa
        have hfloor : a ≤ ⌊x⌋₊ + 1 := (Nat.le_floor hax).trans (Nat.le_succ _)
        have hroot : (a.sqrt : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le
          ((show (a.sqrt : ℝ)^2 ≤ a by exact_mod_cast Nat.sqrt_le' a).trans hax)
        dsimp at hxend
        rw [Nat.cast_add] at hxend
        exact hxend.le.trans (hu.trans (add_le_add (hm hfloor)
          (mul_le_mul_of_nonneg_left hroot (by positivity))))
  next => contradiction

private theorem walk_inv {base w scale k h : ℕ} {L : ℕ → ℕ} {count : ℕ → ℕ → ℕ}
    {T : ℕ → ℝ} (hs : 0 < scale) (hm : Monotone T)
    (hi : ∀ a h, base ≤ a → a + h ≤ base + w →
      T a + (count (a - base) h : ℝ) * ((L a : ℝ) / scale) ≤ T (a + h))
    (n : ℕ) {st out : ℕ × ℕ} (hold : Inv base scale k T st)
    (he : walk base w scale k L count h n st = some out) : Inv base scale k T out := by
  induction n generalizing st with
  | zero => cases he; exact hold
  | succ n ih =>
    simp only [walk] at he
    split at he
    next next hnext => exact ih (step_inv hs hm hi hold hnext) he
    next => contradiction

private theorem run_inv {base w scale k : ℕ} {L : ℕ → ℕ} {count : ℕ → ℕ → ℕ}
    {T : ℕ → ℝ} (hs : 0 < scale) (hm : Monotone T)
    (hi : ∀ a h, base ≤ a → a + h ≤ base + w →
      T a + (count (a - base) h : ℝ) * ((L a : ℝ) / scale) ≤ T (a + h))
    (runs : List (ℕ × ℕ)) {st out : ℕ × ℕ} (hold : Inv base scale k T st)
    (he : run base w scale k L count runs st = some out) : Inv base scale k T out := by
  induction runs generalizing st with
  | nil => cases he; exact hold
  | cons pair tail ih =>
    obtain ⟨h,n⟩ := pair
    simp only [run] at he
    split at he
    next next hnext => exact ih (walk_inv hs hm hi n hold hnext) he
    next => contradiction

theorem run_sound {base w scale k q0 finish q1 : ℕ}
    {L : ℕ → ℕ} {count : ℕ → ℕ → ℕ} {T : ℕ → ℝ} (hs : 0 < scale) (hm : Monotone T)
    (hi : ∀ a h, base ≤ a → a + h ≤ base + w →
      T a + (count (a - base) h : ℝ) * ((L a : ℝ) / scale) ≤ T (a + h))
    (seed : (q0 : ℝ) ≤ scale * T base) {runs : List (ℕ × ℕ)}
    (he : run base w scale k L count runs (base,q0) = some (finish,q1)) :
    (q1 : ℝ) ≤ scale * T finish ∧
      ∀ x : ℝ, (base : ℝ) ≤ x → x < (finish : ℝ) →
        x ≤ T (⌊x⌋₊ + 1) + (k : ℝ)/100 * Real.sqrt x := by
  have hstart : Inv base scale k T (base,q0) :=
    ⟨le_rfl, seed, fun _ hx hx' => (not_lt_of_ge hx hx').elim⟩
  exact (run_inv hs hm hi runs hstart he).2

def Link (T : ℕ → ℝ) (scale k lo hi q0 q1 : ℕ) : Prop :=
  (q0 : ℝ) ≤ scale * T lo →
    (q1 : ℝ) ≤ scale * T hi ∧
      ∀ x : ℝ, (lo : ℝ) ≤ x → x < (hi : ℝ) →
        x ≤ T (⌊x⌋₊ + 1) + (k : ℝ)/100 * Real.sqrt x

theorem link_of_run {base w scale k q0 finish q1 : ℕ} {T : ℕ → ℝ}
    {L : ℕ → ℕ} {count : ℕ → ℕ → ℕ} (hs : 0 < scale) (hm : Monotone T)
    (hi : ∀ a h, base ≤ a → a + h ≤ base + w →
      T a + (count (a - base) h : ℝ) * ((L a : ℝ) / scale) ≤ T (a + h))
    {runs : List (ℕ × ℕ)}
    (he : run base w scale k L count runs (base,q0) = some (finish,q1)) :
    Link T scale k base finish q0 q1 := fun seed => run_sound hs hm hi seed he

theorem Link.trans {T : ℕ → ℝ} {scale k a b c qa qb qc : ℕ}
    (hab : Link T scale k a b qa qb) (hbc : Link T scale k b c qb qc) :
    Link T scale k a c qa qc := by
  intro seed
  obtain ⟨hm, hfirst⟩ := hab seed
  obtain ⟨hend, hlast⟩ := hbc hm
  refine ⟨hend, fun x hlo hhi => ?_⟩
  by_cases h : x < (b : ℝ)
  · exact hfirst x hlo h
  · exact hlast x (le_of_not_gt h) hhi

end Gold17Grid


namespace Gold17Glue

def window (mask s h : ℕ) : ℕ := (mask >>> s) % (1 <<< h)

def count (mask s h : ℕ) : ℕ := Gold17Packed.fastPop (window mask s h) h

private theorem increment_of_mask (base w v : ℕ) (hb : 1000000 ≤ base)
    (cert : ∀ i < w, v.testBit i = true → (base+i).Prime) :
    ∀ a h, base ≤ a → a + h ≤ base + w →
      Gold17Cell.T a + (count v (a-base) h : ℝ) *
        ((Gold17Log.low a : ℝ) / Gold17Log.scale) ≤ Gold17Cell.T (a+h) := by
  intro a h hba hend
  have ha : 0 < a := by omega
  refine Gold17Cell.T_cell a h (window v (a-base) h) (count v (a-base) h)
    ((Gold17Log.low a : ℝ) / Gold17Log.scale) ha
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Gold17Log.low_le ha)
    (le_of_eq (Gold17Packed.fastPop_eq (window v (a-base) h) h)) ?_
  intro i hi hbit
  have idx : a-base+i < w := by omega
  have hbit' : v.testBit (a-base+i) = true := by
    simpa only [window, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, hi, decide_true,
      Bool.true_and, Nat.testBit_shiftRight] using hbit
  have hp := cert (a-base+i) idx hbit'
  rwa [show base+(a-base+i) = a+i by omega] at hp

theorem increment {base w : ℕ} (hb : 1000000 ≤ base) (hmax : base+w ≤ 101000000) :
    ∀ a h, base ≤ a → a + h ≤ base + w →
      Gold17Cell.T a + (count (Gold17Mask.seg base w) (a-base) h : ℝ) *
        ((Gold17Log.low a : ℝ) / Gold17Log.scale) ≤ Gold17Cell.T (a+h) :=
  increment_of_mask base w (Gold17Mask.seg base w) hb
    (fun i hi hbit => @Gold17Mask.prime_of_bit base w i hb hmax hi hbit)

def run (base w k q0 : ℕ) (runs : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  let mask := Gold17Mask.seg base w
  Gold17Grid.run base w Gold17Log.scale k Gold17Log.low (count mask) runs (base,q0)

theorem link_of_run {base w k q0 finish q1 : ℕ} {runs : List (ℕ × ℕ)}
    (hb : 1000000 ≤ base) (hmax : base+w ≤ 101000000)
    (h : run base w k q0 runs = some (finish,q1)) :
    Gold17Grid.Link Gold17Cell.T Gold17Log.scale k base finish q0 q1 :=
  @Gold17Grid.link_of_run base w Gold17Log.scale k q0 finish q1 Gold17Cell.T
    Gold17Log.low (count (Gold17Mask.seg base w)) (by decide : 0 < Gold17Log.scale)
    Gold17Cell.T_mono (@increment base w hb hmax) runs h

end Gold17Glue


open Finset
namespace Gold17Powers

theorem psi_sqrt_le (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi (Real.sqrt x) ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have h := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hx
  rw [show x ^ (2 : ℝ)⁻¹ = Real.sqrt x by simp [Real.sqrt_eq_rpow, one_div]] at h
  linarith [Chebyshev.psi_nonneg (x ^ (3 : ℝ)⁻¹), Chebyshev.psi_nonneg (x ^ (7 : ℝ)⁻¹)]

private theorem chunk (l u k : ℕ) (s : List ℕ) (hlu : l ≤ u)
    (hs : s.all (fun p => decide (l < p ∧ p ≤ u ∧ 2 ≤ p ∧ p.minFac = p)) = true)
    (hn : s.Nodup) (hk : 2^k ≤ s.prod) :
    primorial l * 2^k ≤ primorial u := by
  have hset : s.toFinset ⊆ (Ico (l+1) (u+1)).filter Nat.Prime := by
    intro p hp
    have hh := List.all_eq_true.mp hs p (List.mem_toFinset.mp hp)
    have hh' := of_decide_eq_true hh
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, Nat.prime_def_minFac.mpr hh'.2.2⟩
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => p) hset
    (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
  have heq : (∏ p ∈ s.toFinset, p) = s.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) hn
  rw [heq] at hprod
  calc
    primorial l * 2^k ≤ primorial l * (∏ p ∈ (Ico (l+1) (u+1)).filter Nat.Prime, p) :=
      Nat.mul_le_mul_left _ (hk.trans hprod)
    _ = primorial u := by
      have h := primorial_add l (u-l)
      rw [Nat.add_sub_of_le hlu] at h
      exact h.symm

private theorem endpoint (a k l u v : ℕ) (hv : a + k = v) (h₁ : 2^a ≤ primorial l)
    (h₂ : primorial l * 2^k ≤ primorial u) : 2^v ≤ primorial u := by
  rw [← hv, pow_add]
  exact (Nat.mul_le_mul_right _ h₁).trans h₂

private theorem at_point (l k : ℕ) (y : ℝ) (hl : (l : ℝ) ≤ y)
    (hk : 2^k ≤ primorial l) :
    (693/1000:ℝ) * k ≤ Chebyshev.theta y := by
  have hk' : (2:ℝ)^k ≤ (primorial ⌊y⌋₊ : ℝ) := by
    exact_mod_cast hk.trans (primorial_mono (Nat.le_floor hl))
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^k) hk'
  rw [Real.log_pow, ← Chebyshev.theta_eq_log_primorial] at hlog
  calc
    _ ≤ (k : ℝ) * Real.log 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
    _ ≤ _ := hlog


private theorem part1000 : primorial 0 * 2^1379 ≤ primorial 1000 := by
  exact chunk 0 1000 1379 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1000 : 2^1379 ≤ primorial 1000 :=
  by simpa only [primorial_zero, one_mul] using part1000

private theorem part1016 : primorial 1000 * 2^19 ≤ primorial 1016 := by
  exact chunk 1000 1016 19 [1009, 1013] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1016 : 2^1398 ≤ primorial 1016 :=
  endpoint 1379 19 1000 1016 1398 (by decide) point1000 part1016

private theorem part1030 : primorial 1016 * 2^19 ≤ primorial 1030 := by
  exact chunk 1016 1030 19 [1019, 1021] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1030 : 2^1417 ≤ primorial 1030 :=
  endpoint 1398 19 1016 1030 1417 (by decide) point1016 part1030

private theorem part1044 : primorial 1030 * 2^30 ≤ primorial 1044 := by
  exact chunk 1030 1044 30 [1031, 1033, 1039] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1044 : 2^1447 ≤ primorial 1044 :=
  endpoint 1417 30 1030 1044 1447 (by decide) point1030 part1044

private theorem part1066 : primorial 1044 * 2^40 ≤ primorial 1066 := by
  exact chunk 1044 1066 40 [1049, 1051, 1061, 1063] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1066 : 2^1487 ≤ primorial 1066 :=
  endpoint 1447 40 1044 1066 1487 (by decide) point1044 part1066

private theorem part1096 : primorial 1066 * 2^40 ≤ primorial 1096 := by
  exact chunk 1066 1096 40 [1069, 1087, 1091, 1093] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1096 : 2^1527 ≤ primorial 1096 :=
  endpoint 1487 40 1066 1096 1527 (by decide) point1066 part1096

private theorem part1125 : primorial 1096 * 2^50 ≤ primorial 1125 := by
  exact chunk 1096 1125 50 [1097, 1103, 1109, 1117, 1123] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1125 : 2^1577 ≤ primorial 1125 :=
  endpoint 1527 50 1096 1125 1577 (by decide) point1096 part1125

private theorem part1162 : primorial 1125 * 2^30 ≤ primorial 1162 := by
  exact chunk 1125 1162 30 [1129, 1151, 1153] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1162 : 2^1607 ≤ primorial 1162 :=
  endpoint 1577 30 1125 1162 1607 (by decide) point1125 part1162

private theorem part1184 : primorial 1162 * 2^30 ≤ primorial 1184 := by
  exact chunk 1162 1184 30 [1163, 1171, 1181] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1184 : 2^1637 ≤ primorial 1184 :=
  endpoint 1607 30 1162 1184 1637 (by decide) point1162 part1184

private theorem part1206 : primorial 1184 * 2^30 ≤ primorial 1206 := by
  exact chunk 1184 1206 30 [1187, 1193, 1201] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1206 : 2^1667 ≤ primorial 1206 :=
  endpoint 1637 30 1184 1206 1667 (by decide) point1184 part1206

private theorem part1228 : primorial 1206 * 2^30 ≤ primorial 1228 := by
  exact chunk 1206 1228 30 [1213, 1217, 1223] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1228 : 2^1697 ≤ primorial 1228 :=
  endpoint 1667 30 1206 1228 1697 (by decide) point1206 part1228

private theorem part1251 : primorial 1228 * 2^41 ≤ primorial 1251 := by
  exact chunk 1228 1251 41 [1229, 1231, 1237, 1249] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1251 : 2^1738 ≤ primorial 1251 :=
  endpoint 1697 41 1228 1251 1738 (by decide) point1228 part1251

private theorem part1281 : primorial 1251 * 2^30 ≤ primorial 1281 := by
  exact chunk 1251 1281 30 [1259, 1277, 1279] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1281 : 2^1768 ≤ primorial 1281 :=
  endpoint 1738 30 1251 1281 1768 (by decide) point1251 part1281

private theorem part1303 : primorial 1281 * 2^62 ≤ primorial 1303 := by
  exact chunk 1281 1303 62 [1283, 1289, 1291, 1297, 1301, 1303] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1303 : 2^1830 ≤ primorial 1303 :=
  endpoint 1768 62 1281 1303 1830 (by decide) point1281 part1303

private theorem part1349 : primorial 1303 * 2^41 ≤ primorial 1349 := by
  exact chunk 1303 1349 41 [1307, 1319, 1321, 1327] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1349 : 2^1871 ≤ primorial 1349 :=
  endpoint 1830 41 1303 1349 1871 (by decide) point1303 part1349

private theorem part1379 : primorial 1349 * 2^31 ≤ primorial 1379 := by
  exact chunk 1349 1379 31 [1361, 1367, 1373] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1379 : 2^1902 ≤ primorial 1379 :=
  endpoint 1871 31 1349 1379 1902 (by decide) point1349 part1379

private theorem part1402 : primorial 1379 * 2^20 ≤ primorial 1402 := by
  exact chunk 1379 1402 20 [1381, 1399] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1402 : 2^1922 ≤ primorial 1402 :=
  endpoint 1902 20 1379 1402 1922 (by decide) point1379 part1402

private theorem part1416 : primorial 1402 * 2^10 ≤ primorial 1416 := by
  exact chunk 1402 1416 10 [1409] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1416 : 2^1932 ≤ primorial 1416 :=
  endpoint 1922 10 1402 1416 1932 (by decide) point1402 part1416

private theorem part1424 : primorial 1416 * 2^10 ≤ primorial 1424 := by
  exact chunk 1416 1424 10 [1423] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1424 : 2^1942 ≤ primorial 1424 :=
  endpoint 1932 10 1416 1424 1942 (by decide) point1416 part1424

private theorem part1431 : primorial 1424 * 2^20 ≤ primorial 1431 := by
  exact chunk 1424 1431 20 [1427, 1429] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1431 : 2^1962 ≤ primorial 1431 :=
  endpoint 1942 20 1424 1431 1962 (by decide) point1424 part1431

private theorem part1446 : primorial 1431 * 2^20 ≤ primorial 1446 := by
  exact chunk 1431 1446 20 [1433, 1439] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1446 : 2^1982 ≤ primorial 1446 :=
  endpoint 1962 20 1431 1446 1982 (by decide) point1431 part1446

private theorem part1461 : primorial 1446 * 2^42 ≤ primorial 1461 := by
  exact chunk 1446 1461 42 [1447, 1451, 1453, 1459] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1461 : 2^2024 ≤ primorial 1461 :=
  endpoint 1982 42 1446 1461 2024 (by decide) point1446 part1461

private theorem part1492 : primorial 1461 * 2^52 ≤ primorial 1492 := by
  exact chunk 1461 1492 52 [1471, 1481, 1483, 1487, 1489] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1492 : 2^2076 ≤ primorial 1492 :=
  endpoint 2024 52 1461 1492 2076 (by decide) point1461 part1492

private theorem part1530 : primorial 1492 * 2^42 ≤ primorial 1530 := by
  exact chunk 1492 1530 42 [1493, 1499, 1511, 1523] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1530 : 2^2118 ≤ primorial 1530 :=
  endpoint 2076 42 1492 1530 2118 (by decide) point1492 part1530

private theorem part1561 : primorial 1530 * 2^52 ≤ primorial 1561 := by
  exact chunk 1530 1561 52 [1531, 1543, 1549, 1553, 1559] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1561 : 2^2170 ≤ primorial 1561 :=
  endpoint 2118 52 1530 1561 2170 (by decide) point1530 part1561

private theorem part1599 : primorial 1561 * 2^53 ≤ primorial 1599 := by
  exact chunk 1561 1599 53 [1567, 1571, 1579, 1583, 1597] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1599 : 2^2223 ≤ primorial 1599 :=
  endpoint 2170 53 1561 1599 2223 (by decide) point1561 part1599

private theorem part1638 : primorial 1599 * 2^85 ≤ primorial 1638 := by
  exact chunk 1599 1638 85 [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1638 : 2^2308 ≤ primorial 1638 :=
  endpoint 2223 85 1599 1638 2308 (by decide) point1599 part1638

private theorem part1701 : primorial 1638 * 2^74 ≤ primorial 1701 := by
  exact chunk 1638 1701 74 [1657, 1663, 1667, 1669, 1693, 1697, 1699] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1701 : 2^2382 ≤ primorial 1701 :=
  endpoint 2308 74 1638 1701 2382 (by decide) point1638 part1701

private theorem part1756 : primorial 1701 * 2^75 ≤ primorial 1756 := by
  exact chunk 1701 1756 75 [1709, 1721, 1723, 1733, 1741, 1747, 1753] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1756 : 2^2457 ≤ primorial 1756 :=
  endpoint 2382 75 1701 1756 2457 (by decide) point1701 part1756

private theorem part1811 : primorial 1756 * 2^75 ≤ primorial 1811 := by
  exact chunk 1756 1811 75 [1759, 1777, 1783, 1787, 1789, 1801, 1811] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1811 : 2^2532 ≤ primorial 1811 :=
  endpoint 2457 75 1756 1811 2532 (by decide) point1756 part1811

private theorem part1866 : primorial 1811 * 2^43 ≤ primorial 1866 := by
  exact chunk 1811 1866 43 [1823, 1831, 1847, 1861] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1866 : 2^2575 ≤ primorial 1866 :=
  endpoint 2532 43 1811 1866 2575 (by decide) point1811 part1866

private theorem part1898 : primorial 1866 * 2^65 ≤ primorial 1898 := by
  exact chunk 1866 1898 65 [1867, 1871, 1873, 1877, 1879, 1889] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1898 : 2^2640 ≤ primorial 1898 :=
  endpoint 2575 65 1866 1898 2640 (by decide) point1866 part1898

private theorem part1946 : primorial 1898 * 2^54 ≤ primorial 1946 := by
  exact chunk 1898 1946 54 [1901, 1907, 1913, 1931, 1933] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1946 : 2^2694 ≤ primorial 1946 :=
  endpoint 2640 54 1898 1946 2694 (by decide) point1898 part1946

private theorem part1986 : primorial 1946 * 2^43 ≤ primorial 1986 := by
  exact chunk 1946 1986 43 [1949, 1951, 1973, 1979] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point1986 : 2^2737 ≤ primorial 1986 :=
  endpoint 2694 43 1946 1986 2737 (by decide) point1946 part1986

private theorem part2017 : primorial 1986 * 2^76 ≤ primorial 2017 := by
  exact chunk 1986 2017 76 [1987, 1993, 1997, 1999, 2003, 2011, 2017] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2017 : 2^2813 ≤ primorial 2017 :=
  endpoint 2737 76 1986 2017 2813 (by decide) point1986 part2017

private theorem part2073 : primorial 2017 * 2^65 ≤ primorial 2073 := by
  exact chunk 2017 2073 65 [2027, 2029, 2039, 2053, 2063, 2069] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2073 : 2^2878 ≤ primorial 2073 :=
  endpoint 2813 65 2017 2073 2878 (by decide) point2017 part2073

private theorem part2121 : primorial 2073 * 2^77 ≤ primorial 2121 := by
  exact chunk 2073 2121 77 [2081, 2083, 2087, 2089, 2099, 2111, 2113] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2121 : 2^2955 ≤ primorial 2121 :=
  endpoint 2878 77 2073 2121 2955 (by decide) point2073 part2121

private theorem part2178 : primorial 2121 * 2^77 ≤ primorial 2178 := by
  exact chunk 2121 2178 77 [2129, 2131, 2137, 2141, 2143, 2153, 2161] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2178 : 2^3032 ≤ primorial 2178 :=
  endpoint 2955 77 2121 2178 3032 (by decide) point2121 part2178

private theorem part2235 : primorial 2178 * 2^55 ≤ primorial 2235 := by
  exact chunk 2178 2235 55 [2179, 2203, 2207, 2213, 2221] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2235 : 2^3087 ≤ primorial 2235 :=
  endpoint 3032 55 2178 2235 3087 (by decide) point2178 part2235

private theorem part2275 : primorial 2235 * 2^77 ≤ primorial 2275 := by
  exact chunk 2235 2275 77 [2237, 2239, 2243, 2251, 2267, 2269, 2273] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2275 : 2^3164 ≤ primorial 2275 :=
  endpoint 3087 77 2235 2275 3164 (by decide) point2235 part2275

private theorem part2332 : primorial 2275 * 2^66 ≤ primorial 2332 := by
  exact chunk 2275 2332 66 [2281, 2287, 2293, 2297, 2309, 2311] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2332 : 2^3230 ≤ primorial 2332 :=
  endpoint 3164 66 2275 2332 3230 (by decide) point2275 part2332

private theorem part2381 : primorial 2332 * 2^100 ≤ primorial 2381 := by
  exact chunk 2332 2381 100 [2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2381 : 2^3330 ≤ primorial 2381 :=
  endpoint 3230 100 2332 2381 3330 (by decide) point2332 part2381

private theorem part2454 : primorial 2381 * 2^112 ≤ primorial 2454 := by
  exact chunk 2381 2454 112 [2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2454 : 2^3442 ≤ primorial 2454 :=
  endpoint 3330 112 2381 2454 3442 (by decide) point2381 part2454

private theorem part2537 : primorial 2454 * 2^78 ≤ primorial 2537 := by
  exact chunk 2454 2537 78 [2459, 2467, 2473, 2477, 2503, 2521, 2531] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2537 : 2^3520 ≤ primorial 2537 :=
  endpoint 3442 78 2454 2537 3520 (by decide) point2454 part2537

private theorem part2595 : primorial 2537 * 2^90 ≤ primorial 2595 := by
  exact chunk 2537 2595 90 [2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2595 : 2^3610 ≤ primorial 2595 :=
  endpoint 3520 90 2537 2595 3610 (by decide) point2537 part2595

private theorem part2661 : primorial 2595 * 2^79 ≤ primorial 2661 := by
  exact chunk 2595 2661 79 [2609, 2617, 2621, 2633, 2647, 2657, 2659] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2661 : 2^3689 ≤ primorial 2661 :=
  endpoint 3610 79 2595 2661 3689 (by decide) point2595 part2661

private theorem part2719 : primorial 2661 * 2^136 ≤ primorial 2719 := by
  exact chunk 2661 2719 136 [2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2719 : 2^3825 ≤ primorial 2719 :=
  endpoint 3689 136 2661 2719 3825 (by decide) point2661 part2719

private theorem part2819 : primorial 2719 * 2^148 ≤ primorial 2819 := by
  exact chunk 2719 2819 148 [2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2819 : 2^3973 ≤ primorial 2819 :=
  endpoint 3825 148 2719 2819 3973 (by decide) point2719 part2819

private theorem part2929 : primorial 2819 * 2^149 ≤ primorial 2929 := by
  exact chunk 2819 2929 149 [2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point2929 : 2^4122 ≤ primorial 2929 :=
  endpoint 3973 149 2819 2929 4122 (by decide) point2819 part2929

private theorem part3038 : primorial 2929 * 2^138 ≤ primorial 3038 := by
  exact chunk 2929 3038 138 [2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point3038 : 2^4260 ≤ primorial 3038 :=
  endpoint 4122 138 2929 3038 4260 (by decide) point2929 part3038

private theorem part3140 : primorial 3038 * 2^127 ≤ primorial 3140 := by
  exact chunk 3038 3140 127 [3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point3140 : 2^4387 ≤ primorial 3140 :=
  endpoint 4260 127 3038 3140 4387 (by decide) point3038 part3140

private theorem part3234 : primorial 3140 * 2^128 ≤ primorial 3234 := by
  exact chunk 3140 3234 128 [3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point3234 : 2^4515 ≤ primorial 3234 :=
  endpoint 4387 128 3140 3234 4515 (by decide) point3140 part3234

private theorem part3328 : primorial 3234 * 2^128 ≤ primorial 3328 := by
  exact chunk 3234 3328 128 [3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point3328 : 2^4643 ≤ primorial 3328 :=
  endpoint 4515 128 3234 3328 4643 (by decide) point3234 part3328

private theorem part3422 : primorial 3328 * 2^140 ≤ primorial 3422 := by
  exact chunk 3328 3422 140 [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point3422 : 2^4783 ≤ primorial 3422 :=
  endpoint 4643 140 3328 3422 4783 (by decide) point3328 part3422

private theorem part3526 : primorial 3422 * 2^129 ≤ primorial 3526 := by
  exact chunk 3422 3526 129 [3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point3526 : 2^4912 ≤ primorial 3526 :=
  endpoint 4783 129 3422 3526 4912 (by decide) point3422 part3526

private theorem part3621 : primorial 3526 * 2^177 ≤ primorial 3621 := by
  exact chunk 3526 3621 177 [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point3621 : 2^5089 ≤ primorial 3621 :=
  endpoint 4912 177 3526 3621 5089 (by decide) point3526 part3621

private theorem part3751 : primorial 3621 * 2^189 ≤ primorial 3751 := by
  exact chunk 3621 3751 189 [3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point3751 : 2^5278 ≤ primorial 3751 :=
  endpoint 5089 189 3621 3751 5278 (by decide) point3621 part3751

private theorem part3891 : primorial 3751 * 2^202 ≤ primorial 3891 := by
  exact chunk 3751 3891 202 [3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point3891 : 2^5480 ≤ primorial 3891 :=
  endpoint 5278 202 3751 3891 5480 (by decide) point3751 part3891

private theorem part4040 : primorial 3891 * 2^215 ≤ primorial 4040 := by
  exact chunk 3891 4040 215 [3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point4040 : 2^5695 ≤ primorial 4040 :=
  endpoint 5480 215 3891 4040 5695 (by decide) point3891 part4040

private theorem part4198 : primorial 4040 * 2^204 ≤ primorial 4198 := by
  exact chunk 4040 4198 204 [4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point4198 : 2^5899 ≤ primorial 4198 :=
  endpoint 5695 204 4040 4198 5899 (by decide) point4040 part4198

private theorem part4348 : primorial 4198 * 2^229 ≤ primorial 4348 := by
  exact chunk 4198 4348 229 [4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point4348 : 2^6128 ≤ primorial 4348 :=
  endpoint 5899 229 4198 4348 6128 (by decide) point4198 part4348

private theorem part4517 : primorial 4348 * 2^242 ≤ primorial 4517 := by
  exact chunk 4348 4517 242 [4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point4517 : 2^6370 ≤ primorial 4517 :=
  endpoint 6128 242 4348 4517 6370 (by decide) point4348 part4517

private theorem part4696 : primorial 4517 * 2^255 ≤ primorial 4696 := by
  exact chunk 4517 4696 255 [4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point4696 : 2^6625 ≤ primorial 4696 :=
  endpoint 6370 255 4517 4696 6625 (by decide) point4517 part4696

private theorem part4884 : primorial 4696 * 2^232 ≤ primorial 4884 := by
  exact chunk 4696 4884 232 [4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point4884 : 2^6857 ≤ primorial 4884 :=
  endpoint 6625 232 4696 4884 6857 (by decide) point4696 part4884

private theorem part5055 : primorial 4884 * 2^282 ≤ primorial 5055 := by
  exact chunk 4884 5055 282 [4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point5055 : 2^7139 ≤ primorial 5055 :=
  endpoint 6857 282 4884 5055 7139 (by decide) point4884 part5055

private theorem part5263 : primorial 5055 * 2^271 ≤ primorial 5263 := by
  exact chunk 5055 5263 271 [5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point5263 : 2^7410 ≤ primorial 5263 :=
  endpoint 7139 271 5055 5263 7410 (by decide) point5055 part5263

private theorem part5462 : primorial 5263 * 2^284 ≤ primorial 5462 := by
  exact chunk 5263 5462 284 [5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point5462 : 2^7694 ≤ primorial 5462 :=
  endpoint 7410 284 5263 5462 7694 (by decide) point5263 part5462

private theorem part5672 : primorial 5462 * 2^323 ≤ primorial 5672 := by
  exact chunk 5462 5672 323 [5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point5672 : 2^8017 ≤ primorial 5672 :=
  endpoint 7694 323 5462 5672 8017 (by decide) point5462 part5672

private theorem part5910 : primorial 5672 * 2^375 ≤ primorial 5910 := by
  exact chunk 5672 5910 375 [5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point5910 : 2^8392 ≤ primorial 5910 :=
  endpoint 8017 375 5672 5910 8392 (by decide) point5672 part5910

private theorem part6186 : primorial 5910 * 2^339 ≤ primorial 6186 := by
  exact chunk 5910 6186 339 [5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point6186 : 2^8731 ≤ primorial 6186 :=
  endpoint 8392 339 5910 6186 8731 (by decide) point5910 part6186

private theorem part6436 : primorial 6186 * 2^403 ≤ primorial 6436 := by
  exact chunk 6186 6436 403 [6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point6436 : 2^9134 ≤ primorial 6436 :=
  endpoint 8731 403 6186 6436 9134 (by decide) point6186 part6436

private theorem part6733 : primorial 6436 * 2^406 ≤ primorial 6733 := by
  exact chunk 6436 6733 406 [6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point6733 : 2^9540 ≤ primorial 6733 :=
  endpoint 9134 406 6436 6733 9540 (by decide) point6436 part6733

private theorem part7033 : primorial 6733 * 2^459 ≤ primorial 7033 := by
  exact chunk 6733 7033 459 [6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point7033 : 2^9999 ≤ primorial 7033 :=
  endpoint 9540 459 6733 7033 9999 (by decide) point6733 part7033

private theorem part7371 : primorial 7033 * 2^435 ≤ primorial 7371 := by
  exact chunk 7033 7371 435 [7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point7371 : 2^10434 ≤ primorial 7371 :=
  endpoint 9999 435 7033 7371 10434 (by decide) point7033 part7371

private theorem part7692 : primorial 7371 * 2^489 ≤ primorial 7692 := by
  exact chunk 7371 7692 489 [7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point7692 : 2^10923 ≤ primorial 7692 :=
  endpoint 10434 489 7371 7692 10923 (by decide) point7371 part7692

private theorem part8052 : primorial 7692 * 2^452 ≤ primorial 8052 := by
  exact chunk 7692 8052 452 [7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point8052 : 2^11375 ≤ primorial 8052 :=
  endpoint 10923 452 7692 8052 11375 (by decide) point7692 part8052

private theorem part8386 : primorial 8052 * 2^494 ≤ primorial 8386 := by
  exact chunk 8052 8386 494 [8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point8386 : 2^11869 ≤ primorial 8386 :=
  endpoint 11375 494 8052 8386 11869 (by decide) point8052 part8386

private theorem part8750 : primorial 8386 * 2^548 ≤ primorial 8750 := by
  exact chunk 8386 8750 548 [8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point8750 : 2^12417 ≤ primorial 8750 :=
  endpoint 11869 548 8386 8750 12417 (by decide) point8386 part8750

private theorem part9154 : primorial 8750 * 2^564 ≤ primorial 9154 := by
  exact chunk 8750 9154 564 [8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point9154 : 2^12981 ≤ primorial 9154 :=
  endpoint 12417 564 8750 9154 12981 (by decide) point8750 part9154

private theorem part9570 : primorial 9154 * 2^646 ≤ primorial 9570 := by
  exact chunk 9154 9570 646 [9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point9570 : 2^13627 ≤ primorial 9570 :=
  endpoint 12981 646 9154 9570 13627 (by decide) point9154 part9570

private theorem part10046 : primorial 9570 * 2^662 ≤ primorial 10046 := by
  exact chunk 9570 10046 662 [9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point10046 : 2^14289 ≤ primorial 10046 :=
  endpoint 13627 662 9570 10046 14289 (by decide) point9570 part10046

private theorem part10100 : primorial 10046 * 2^93 ≤ primorial 10100 := by
  exact chunk 10046 10100 93 [10061, 10067, 10069, 10079, 10091, 10093, 10099] (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem point10100 : 2^14382 ≤ primorial 10100 :=
  endpoint 14289 93 10046 10100 14382 (by decide) point10046 part10100

theorem theta_lower (y : ℝ) (hy : 1000 ≤ y) (hymax : y ≤ 10100) :
    (0.94 : ℝ)*y ≤ Chebyshev.theta y := by
  by_cases h0 : y ≤ 1016
  · have z := at_point 1000 1379 y hy point1000
    linarith only [z, h0]
  by_cases h1 : y ≤ 1030
  · have z := at_point 1016 1398 y (le_of_lt (lt_of_not_ge h0)) point1016
    linarith only [z, h1]
  by_cases h2 : y ≤ 1044
  · have z := at_point 1030 1417 y (le_of_lt (lt_of_not_ge h1)) point1030
    linarith only [z, h2]
  by_cases h3 : y ≤ 1066
  · have z := at_point 1044 1447 y (le_of_lt (lt_of_not_ge h2)) point1044
    linarith only [z, h3]
  by_cases h4 : y ≤ 1096
  · have z := at_point 1066 1487 y (le_of_lt (lt_of_not_ge h3)) point1066
    linarith only [z, h4]
  by_cases h5 : y ≤ 1125
  · have z := at_point 1096 1527 y (le_of_lt (lt_of_not_ge h4)) point1096
    linarith only [z, h5]
  by_cases h6 : y ≤ 1162
  · have z := at_point 1125 1577 y (le_of_lt (lt_of_not_ge h5)) point1125
    linarith only [z, h6]
  by_cases h7 : y ≤ 1184
  · have z := at_point 1162 1607 y (le_of_lt (lt_of_not_ge h6)) point1162
    linarith only [z, h7]
  by_cases h8 : y ≤ 1206
  · have z := at_point 1184 1637 y (le_of_lt (lt_of_not_ge h7)) point1184
    linarith only [z, h8]
  by_cases h9 : y ≤ 1228
  · have z := at_point 1206 1667 y (le_of_lt (lt_of_not_ge h8)) point1206
    linarith only [z, h9]
  by_cases h10 : y ≤ 1251
  · have z := at_point 1228 1697 y (le_of_lt (lt_of_not_ge h9)) point1228
    linarith only [z, h10]
  by_cases h11 : y ≤ 1281
  · have z := at_point 1251 1738 y (le_of_lt (lt_of_not_ge h10)) point1251
    linarith only [z, h11]
  by_cases h12 : y ≤ 1303
  · have z := at_point 1281 1768 y (le_of_lt (lt_of_not_ge h11)) point1281
    linarith only [z, h12]
  by_cases h13 : y ≤ 1349
  · have z := at_point 1303 1830 y (le_of_lt (lt_of_not_ge h12)) point1303
    linarith only [z, h13]
  by_cases h14 : y ≤ 1379
  · have z := at_point 1349 1871 y (le_of_lt (lt_of_not_ge h13)) point1349
    linarith only [z, h14]
  by_cases h15 : y ≤ 1402
  · have z := at_point 1379 1902 y (le_of_lt (lt_of_not_ge h14)) point1379
    linarith only [z, h15]
  by_cases h16 : y ≤ 1416
  · have z := at_point 1402 1922 y (le_of_lt (lt_of_not_ge h15)) point1402
    linarith only [z, h16]
  by_cases h17 : y ≤ 1424
  · have z := at_point 1416 1932 y (le_of_lt (lt_of_not_ge h16)) point1416
    linarith only [z, h17]
  by_cases h18 : y ≤ 1431
  · have z := at_point 1424 1942 y (le_of_lt (lt_of_not_ge h17)) point1424
    linarith only [z, h18]
  by_cases h19 : y ≤ 1446
  · have z := at_point 1431 1962 y (le_of_lt (lt_of_not_ge h18)) point1431
    linarith only [z, h19]
  by_cases h20 : y ≤ 1461
  · have z := at_point 1446 1982 y (le_of_lt (lt_of_not_ge h19)) point1446
    linarith only [z, h20]
  by_cases h21 : y ≤ 1492
  · have z := at_point 1461 2024 y (le_of_lt (lt_of_not_ge h20)) point1461
    linarith only [z, h21]
  by_cases h22 : y ≤ 1530
  · have z := at_point 1492 2076 y (le_of_lt (lt_of_not_ge h21)) point1492
    linarith only [z, h22]
  by_cases h23 : y ≤ 1561
  · have z := at_point 1530 2118 y (le_of_lt (lt_of_not_ge h22)) point1530
    linarith only [z, h23]
  by_cases h24 : y ≤ 1599
  · have z := at_point 1561 2170 y (le_of_lt (lt_of_not_ge h23)) point1561
    linarith only [z, h24]
  by_cases h25 : y ≤ 1638
  · have z := at_point 1599 2223 y (le_of_lt (lt_of_not_ge h24)) point1599
    linarith only [z, h25]
  by_cases h26 : y ≤ 1701
  · have z := at_point 1638 2308 y (le_of_lt (lt_of_not_ge h25)) point1638
    linarith only [z, h26]
  by_cases h27 : y ≤ 1756
  · have z := at_point 1701 2382 y (le_of_lt (lt_of_not_ge h26)) point1701
    linarith only [z, h27]
  by_cases h28 : y ≤ 1811
  · have z := at_point 1756 2457 y (le_of_lt (lt_of_not_ge h27)) point1756
    linarith only [z, h28]
  by_cases h29 : y ≤ 1866
  · have z := at_point 1811 2532 y (le_of_lt (lt_of_not_ge h28)) point1811
    linarith only [z, h29]
  by_cases h30 : y ≤ 1898
  · have z := at_point 1866 2575 y (le_of_lt (lt_of_not_ge h29)) point1866
    linarith only [z, h30]
  by_cases h31 : y ≤ 1946
  · have z := at_point 1898 2640 y (le_of_lt (lt_of_not_ge h30)) point1898
    linarith only [z, h31]
  by_cases h32 : y ≤ 1986
  · have z := at_point 1946 2694 y (le_of_lt (lt_of_not_ge h31)) point1946
    linarith only [z, h32]
  by_cases h33 : y ≤ 2017
  · have z := at_point 1986 2737 y (le_of_lt (lt_of_not_ge h32)) point1986
    linarith only [z, h33]
  by_cases h34 : y ≤ 2073
  · have z := at_point 2017 2813 y (le_of_lt (lt_of_not_ge h33)) point2017
    linarith only [z, h34]
  by_cases h35 : y ≤ 2121
  · have z := at_point 2073 2878 y (le_of_lt (lt_of_not_ge h34)) point2073
    linarith only [z, h35]
  by_cases h36 : y ≤ 2178
  · have z := at_point 2121 2955 y (le_of_lt (lt_of_not_ge h35)) point2121
    linarith only [z, h36]
  by_cases h37 : y ≤ 2235
  · have z := at_point 2178 3032 y (le_of_lt (lt_of_not_ge h36)) point2178
    linarith only [z, h37]
  by_cases h38 : y ≤ 2275
  · have z := at_point 2235 3087 y (le_of_lt (lt_of_not_ge h37)) point2235
    linarith only [z, h38]
  by_cases h39 : y ≤ 2332
  · have z := at_point 2275 3164 y (le_of_lt (lt_of_not_ge h38)) point2275
    linarith only [z, h39]
  by_cases h40 : y ≤ 2381
  · have z := at_point 2332 3230 y (le_of_lt (lt_of_not_ge h39)) point2332
    linarith only [z, h40]
  by_cases h41 : y ≤ 2454
  · have z := at_point 2381 3330 y (le_of_lt (lt_of_not_ge h40)) point2381
    linarith only [z, h41]
  by_cases h42 : y ≤ 2537
  · have z := at_point 2454 3442 y (le_of_lt (lt_of_not_ge h41)) point2454
    linarith only [z, h42]
  by_cases h43 : y ≤ 2595
  · have z := at_point 2537 3520 y (le_of_lt (lt_of_not_ge h42)) point2537
    linarith only [z, h43]
  by_cases h44 : y ≤ 2661
  · have z := at_point 2595 3610 y (le_of_lt (lt_of_not_ge h43)) point2595
    linarith only [z, h44]
  by_cases h45 : y ≤ 2719
  · have z := at_point 2661 3689 y (le_of_lt (lt_of_not_ge h44)) point2661
    linarith only [z, h45]
  by_cases h46 : y ≤ 2819
  · have z := at_point 2719 3825 y (le_of_lt (lt_of_not_ge h45)) point2719
    linarith only [z, h46]
  by_cases h47 : y ≤ 2929
  · have z := at_point 2819 3973 y (le_of_lt (lt_of_not_ge h46)) point2819
    linarith only [z, h47]
  by_cases h48 : y ≤ 3038
  · have z := at_point 2929 4122 y (le_of_lt (lt_of_not_ge h47)) point2929
    linarith only [z, h48]
  by_cases h49 : y ≤ 3140
  · have z := at_point 3038 4260 y (le_of_lt (lt_of_not_ge h48)) point3038
    linarith only [z, h49]
  by_cases h50 : y ≤ 3234
  · have z := at_point 3140 4387 y (le_of_lt (lt_of_not_ge h49)) point3140
    linarith only [z, h50]
  by_cases h51 : y ≤ 3328
  · have z := at_point 3234 4515 y (le_of_lt (lt_of_not_ge h50)) point3234
    linarith only [z, h51]
  by_cases h52 : y ≤ 3422
  · have z := at_point 3328 4643 y (le_of_lt (lt_of_not_ge h51)) point3328
    linarith only [z, h52]
  by_cases h53 : y ≤ 3526
  · have z := at_point 3422 4783 y (le_of_lt (lt_of_not_ge h52)) point3422
    linarith only [z, h53]
  by_cases h54 : y ≤ 3621
  · have z := at_point 3526 4912 y (le_of_lt (lt_of_not_ge h53)) point3526
    linarith only [z, h54]
  by_cases h55 : y ≤ 3751
  · have z := at_point 3621 5089 y (le_of_lt (lt_of_not_ge h54)) point3621
    linarith only [z, h55]
  by_cases h56 : y ≤ 3891
  · have z := at_point 3751 5278 y (le_of_lt (lt_of_not_ge h55)) point3751
    linarith only [z, h56]
  by_cases h57 : y ≤ 4040
  · have z := at_point 3891 5480 y (le_of_lt (lt_of_not_ge h56)) point3891
    linarith only [z, h57]
  by_cases h58 : y ≤ 4198
  · have z := at_point 4040 5695 y (le_of_lt (lt_of_not_ge h57)) point4040
    linarith only [z, h58]
  by_cases h59 : y ≤ 4348
  · have z := at_point 4198 5899 y (le_of_lt (lt_of_not_ge h58)) point4198
    linarith only [z, h59]
  by_cases h60 : y ≤ 4517
  · have z := at_point 4348 6128 y (le_of_lt (lt_of_not_ge h59)) point4348
    linarith only [z, h60]
  by_cases h61 : y ≤ 4696
  · have z := at_point 4517 6370 y (le_of_lt (lt_of_not_ge h60)) point4517
    linarith only [z, h61]
  by_cases h62 : y ≤ 4884
  · have z := at_point 4696 6625 y (le_of_lt (lt_of_not_ge h61)) point4696
    linarith only [z, h62]
  by_cases h63 : y ≤ 5055
  · have z := at_point 4884 6857 y (le_of_lt (lt_of_not_ge h62)) point4884
    linarith only [z, h63]
  by_cases h64 : y ≤ 5263
  · have z := at_point 5055 7139 y (le_of_lt (lt_of_not_ge h63)) point5055
    linarith only [z, h64]
  by_cases h65 : y ≤ 5462
  · have z := at_point 5263 7410 y (le_of_lt (lt_of_not_ge h64)) point5263
    linarith only [z, h65]
  by_cases h66 : y ≤ 5672
  · have z := at_point 5462 7694 y (le_of_lt (lt_of_not_ge h65)) point5462
    linarith only [z, h66]
  by_cases h67 : y ≤ 5910
  · have z := at_point 5672 8017 y (le_of_lt (lt_of_not_ge h66)) point5672
    linarith only [z, h67]
  by_cases h68 : y ≤ 6186
  · have z := at_point 5910 8392 y (le_of_lt (lt_of_not_ge h67)) point5910
    linarith only [z, h68]
  by_cases h69 : y ≤ 6436
  · have z := at_point 6186 8731 y (le_of_lt (lt_of_not_ge h68)) point6186
    linarith only [z, h69]
  by_cases h70 : y ≤ 6733
  · have z := at_point 6436 9134 y (le_of_lt (lt_of_not_ge h69)) point6436
    linarith only [z, h70]
  by_cases h71 : y ≤ 7033
  · have z := at_point 6733 9540 y (le_of_lt (lt_of_not_ge h70)) point6733
    linarith only [z, h71]
  by_cases h72 : y ≤ 7371
  · have z := at_point 7033 9999 y (le_of_lt (lt_of_not_ge h71)) point7033
    linarith only [z, h72]
  by_cases h73 : y ≤ 7692
  · have z := at_point 7371 10434 y (le_of_lt (lt_of_not_ge h72)) point7371
    linarith only [z, h73]
  by_cases h74 : y ≤ 8052
  · have z := at_point 7692 10923 y (le_of_lt (lt_of_not_ge h73)) point7692
    linarith only [z, h74]
  by_cases h75 : y ≤ 8386
  · have z := at_point 8052 11375 y (le_of_lt (lt_of_not_ge h74)) point8052
    linarith only [z, h75]
  by_cases h76 : y ≤ 8750
  · have z := at_point 8386 11869 y (le_of_lt (lt_of_not_ge h75)) point8386
    linarith only [z, h76]
  by_cases h77 : y ≤ 9154
  · have z := at_point 8750 12417 y (le_of_lt (lt_of_not_ge h76)) point8750
    linarith only [z, h77]
  by_cases h78 : y ≤ 9570
  · have z := at_point 9154 12981 y (le_of_lt (lt_of_not_ge h77)) point9154
    linarith only [z, h78]
  by_cases h79 : y ≤ 10046
  · have z := at_point 9570 13627 y (le_of_lt (lt_of_not_ge h78)) point9570
    linarith only [z, h79]
  have z := at_point 10046 14289 y (le_of_lt (lt_of_not_ge h79)) point10046
  linarith only [z, hymax]

theorem psi_ge (x : ℝ) (hx : 1000000 ≤ x) (hu : x ≤ 100000000) :
    Chebyshev.theta x + 0.94 * Real.sqrt x ≤ Chebyshev.psi x := by
  have hlow : (1000:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hhi : Real.sqrt x ≤ 10100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
  linarith [theta_lower (Real.sqrt x) hlow hhi, Chebyshev.theta_le_psi (Real.sqrt x),
    psi_sqrt_le x (by linarith)]

end Gold17Powers


namespace Gold17Seed

private theorem psi_root_bound (n b k : ℕ) (hn : 0 < n)
    (hb : (1000000 : ℕ) ≤ b^n) (hk : Nat.lcmUpto b ≤ 2^k) :
    Chebyshev.psi (1000000 ^ (n : ℝ)⁻¹) ≤ k * Real.log 2 := by
  have hb' : (1000000 : ℝ) ≤ (b : ℝ)^n := by exact_mod_cast hb
  have hh : (1000000 : ℝ) ^ (n : ℝ)⁻¹ ≤ b :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg _) (by exact_mod_cast hn)).2
      (by simpa only [Real.rpow_natCast] using hb')
  refine (Chebyshev.psi_mono hh).trans ?_
  rw [Chebyshev.psi_eq_log_lcmUpto, ← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos b)
  exact_mod_cast hk

private theorem boundedLcm {n c k : ℕ} (hc : 0 < c) (hk : c ≤ 2^k)
    (h : (List.range n).all (fun i => c % (i+1) == 0) = true) :
    Nat.lcmUpto n ≤ 2^k := by
  apply (Nat.le_of_dvd hc ?_).trans hk
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hi
  have hi' : i-1 ∈ List.range n := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h (i-1) hi'
  simpa only [id, Nat.sub_add_cancel h1, beq_iff_eq, Nat.dvd_iff_mod_eq_zero] using hh

set_option maxRecDepth 5000 in
private theorem lcm1000 : Nat.lcmUpto 1000 ≤ 2^1438 := by
  apply boundedLcm (c := 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000) (by decide) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 5000 in
private theorem lcm100 : Nat.lcmUpto 100 ≤ 2^136 := by
  apply boundedLcm (c := 69720375229712477164533808935312303556800) (by decide) (by decide +kernel)
  decide +kernel

set_option maxRecDepth 5000 in
private theorem lcm16 : Nat.lcmUpto 16 ≤ 2^20 := by
  apply boundedLcm (c := 720720) (by decide) (by decide +kernel)
  decide +kernel

theorem theta_seed_of_psi (hp : (999586 : ℝ) ≤ Chebyshev.psi 1000000) :
    (998481 : ℝ) ≤ Chebyshev.theta 999999 := by
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi 1000000
  have h2 := psi_root_bound 2 1000 1438 (by decide) (by decide) lcm1000
  have h3 := psi_root_bound 3 100 136 (by decide) (by decide) lcm100
  have h5 := psi_root_bound 5 16 20 (by decide) (by decide) lcm16
  norm_num only [Nat.cast_ofNat] at h2 h3 h5
  have hθ : Chebyshev.theta 1000000 = Chebyshev.theta 999999 := by
    simp only [Chebyshev.theta_eq_log_primorial, Nat.floor_ofNat]
    rw [show primorial 1000000 = primorial 999999 from
      primorial_succ (n := 999999) (by decide) (by decide)]
  rw [hθ] at h
  linarith only [hp, h, h2, h3, h5, Real.log_two_lt_d9]

end Gold17Seed


namespace Gold17Final

theorem assemble {k : ℕ} {c : ℝ}
    (hk : (k : ℝ) / 100 ≤ c + 0.94)
    (grid : ∀ x : ℝ, 1000000 ≤ x → x ≤ 100000000 →
      x ≤ Chebyshev.theta x + ((k : ℝ) / 100) * Real.sqrt x)
    (tail : ∀ x : ℝ, 1000000 ≤ x → x ≤ 100000000 →
      Chebyshev.theta x + c * Real.sqrt x ≤ Chebyshev.psi x) :
    ∀ x : ℝ, (10 : ℝ) ^ (6 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (8 : ℕ) →
      -(0.94 * √x) ≤ Chebyshev.psi x - x := by
  intro x hlo hhi
  norm_num at hlo hhi
  have hk' := mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg x)
  linarith only [grid x hlo hhi, tail x hlo hhi, hk']

end Gold17Final

namespace Gold17Interval

private structure Checked (b w q0 : ℕ) (runs : List (ℕ × ℕ)) (finish q1 : ℕ) : Type where
  verified : Gold17Glue.run b w 187 q0 runs = some (finish, q1)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert0 : Checked 1000000 262144 9984800000000000 [(256, 244), (128, 10), (256, 14), (128, 3), (256, 2), (128, 1), (256, 17), (128, 2), (256, 5), (128, 4), (256, 16), (128, 1), (256, 43), (128, 10), (256, 667), (128, 1)] 1262144 12609481996616613 := ⟨by decide +kernel⟩
private theorem link0 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 1000000 1262144 9984800000000000 12609481996616613 :=
  @Gold17Glue.link_of_run 1000000 262144 187 9984800000000000 1262144 12609481996616613 [(256, 244), (128, 10), (256, 14), (128, 3), (256, 2), (128, 1), (256, 17), (128, 2), (256, 5), (128, 4), (256, 16), (128, 1), (256, 43), (128, 10), (256, 667), (128, 1)] (by decide) (by decide) cert0.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert1 : Checked 1262144 262144 12609481996616613 [(256, 1024)] 1524288 15233751152638375 := ⟨by decide +kernel⟩
private theorem link1 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 1262144 1524288 12609481996616613 15233751152638375 :=
  @Gold17Glue.link_of_run 1262144 262144 187 12609481996616613 1524288 15233751152638375 [(256, 1024)] (by decide) (by decide) cert1.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert2 : Checked 1524288 262144 15233751152638375 [(256, 1024)] 1786432 17844701145879720 := ⟨by decide +kernel⟩
private theorem link2 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 1524288 1786432 15233751152638375 17844701145879720 :=
  @Gold17Glue.link_of_run 1524288 262144 187 15233751152638375 1786432 17844701145879720 [(256, 1024)] (by decide) (by decide) cert2.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert3 : Checked 1786432 262144 17844701145879720 [(256, 835), (1024, 47), (256, 1)] 2048576 20473222229266799 := ⟨by decide +kernel⟩
private theorem link3 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 1786432 2048576 17844701145879720 20473222229266799 :=
  @Gold17Glue.link_of_run 1786432 262144 187 17844701145879720 2048576 20473222229266799 [(256, 835), (1024, 47), (256, 1)] (by decide) (by decide) cert3.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert4 : Checked 2048576 262144 20473222229266799 [(1024, 169), (512, 2), (1024, 28), (512, 5), (1024, 55), (512, 1)] 2310720 23094122781658431 := ⟨by decide +kernel⟩
private theorem link4 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 2048576 2310720 20473222229266799 23094122781658431 :=
  @Gold17Glue.link_of_run 2048576 262144 187 20473222229266799 2310720 23094122781658431 [(1024, 169), (512, 2), (1024, 28), (512, 5), (1024, 55), (512, 1)] (by decide) (by decide) cert4.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert5 : Checked 2310720 262144 23094122781658431 [(1024, 14), (512, 4), (1024, 4), (512, 6), (1024, 5), (512, 3), (1024, 1), (512, 1), (1024, 3), (512, 41), (1024, 1), (512, 2), (1024, 3), (512, 3), (1024, 1), (512, 31), (1024, 5), (512, 6), (1024, 3), (512, 6), (1024, 2), (512, 32), (1024, 1), (512, 72), (1024, 1), (512, 6), (1024, 2), (512, 115), (1024, 1), (512, 7), (1024, 4), (512, 2), (1024, 1), (512, 6), (1024, 1), (512, 63)] 2572864 25707387431651589 := ⟨by decide +kernel⟩
private theorem link5 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 2310720 2572864 23094122781658431 25707387431651589 :=
  @Gold17Glue.link_of_run 2310720 262144 187 23094122781658431 2572864 25707387431651589 [(1024, 14), (512, 4), (1024, 4), (512, 6), (1024, 5), (512, 3), (1024, 1), (512, 1), (1024, 3), (512, 41), (1024, 1), (512, 2), (1024, 3), (512, 3), (1024, 1), (512, 31), (1024, 5), (512, 6), (1024, 3), (512, 6), (1024, 2), (512, 32), (1024, 1), (512, 72), (1024, 1), (512, 6), (1024, 2), (512, 115), (1024, 1), (512, 7), (1024, 4), (512, 2), (1024, 1), (512, 6), (1024, 1), (512, 63)] (by decide) (by decide) cert5.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert6 : Checked 2572864 262144 25707387431651589 [(512, 10), (1024, 2), (512, 2), (1024, 25), (512, 16), (1024, 5), (512, 1), (1024, 1), (512, 7), (1024, 1), (512, 11), (1024, 6), (512, 8), (1024, 1), (512, 2), (1024, 38), (512, 2), (1024, 53), (512, 3), (1024, 10), (512, 3), (1024, 3), (512, 13), (1024, 9), (512, 1), (1024, 8), (512, 2), (1024, 1), (512, 6), (1024, 4), (512, 29), (1024, 31)] 2835008 28337140076521222 := ⟨by decide +kernel⟩
private theorem link6 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 2572864 2835008 25707387431651589 28337140076521222 :=
  @Gold17Glue.link_of_run 2572864 262144 187 25707387431651589 2835008 28337140076521222 [(512, 10), (1024, 2), (512, 2), (1024, 25), (512, 16), (1024, 5), (512, 1), (1024, 1), (512, 7), (1024, 1), (512, 11), (1024, 6), (512, 8), (1024, 1), (512, 2), (1024, 38), (512, 2), (1024, 53), (512, 3), (1024, 10), (512, 3), (1024, 3), (512, 13), (1024, 9), (512, 1), (1024, 8), (512, 2), (1024, 1), (512, 6), (1024, 4), (512, 29), (1024, 31)] (by decide) (by decide) cert6.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert7 : Checked 2835008 262144 28337140076521222 [(1024, 120), (512, 6), (1024, 1), (512, 1), (1024, 16), (512, 1), (1024, 55), (512, 5), (1024, 1), (512, 8), (1024, 2), (512, 39), (256, 1), (512, 2), (256, 1), (512, 17), (1024, 1), (512, 2), (1024, 1), (512, 1), (1024, 1), (512, 2), (1024, 3), (512, 2), (1024, 2), (512, 1), (1024, 9)] 3097152 30951902628582801 := ⟨by decide +kernel⟩
private theorem link7 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 2835008 3097152 28337140076521222 30951902628582801 :=
  @Gold17Glue.link_of_run 2835008 262144 187 28337140076521222 3097152 30951902628582801 [(1024, 120), (512, 6), (1024, 1), (512, 1), (1024, 16), (512, 1), (1024, 55), (512, 5), (1024, 1), (512, 8), (1024, 2), (512, 39), (256, 1), (512, 2), (256, 1), (512, 17), (1024, 1), (512, 2), (1024, 1), (512, 1), (1024, 1), (512, 2), (1024, 3), (512, 2), (1024, 2), (512, 1), (1024, 9)] (by decide) (by decide) cert7.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert8 : Checked 3097152 262144 30951902628582801 [(1024, 4), (512, 4), (1024, 1), (512, 1), (1024, 39), (512, 1), (1024, 4), (512, 2), (1024, 12), (512, 2), (1024, 191)] 3359296 33572805591164660 := ⟨by decide +kernel⟩
private theorem link8 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 3097152 3359296 30951902628582801 33572805591164660 :=
  @Gold17Glue.link_of_run 3097152 262144 187 30951902628582801 3359296 33572805591164660 [(1024, 4), (512, 4), (1024, 1), (512, 1), (1024, 39), (512, 1), (1024, 4), (512, 2), (1024, 12), (512, 2), (1024, 191)] (by decide) (by decide) cert8.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert9 : Checked 3359296 262144 33572805591164660 [(1024, 161), (512, 40), (256, 3), (512, 10), (256, 1), (512, 1), (256, 3), (512, 1), (256, 2), (512, 2), (256, 4), (512, 1), (256, 3), (512, 11), (256, 4), (512, 3), (256, 1), (512, 29), (256, 18), (512, 1), (256, 8), (512, 5), (256, 3), (512, 4), (256, 20), (512, 25), (1024, 1), (512, 3), (1024, 8), (512, 1)] 3621440 36190517410793642 := ⟨by decide +kernel⟩
private theorem link9 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 3359296 3621440 33572805591164660 36190517410793642 :=
  @Gold17Glue.link_of_run 3359296 262144 187 33572805591164660 3621440 36190517410793642 [(1024, 161), (512, 40), (256, 3), (512, 10), (256, 1), (512, 1), (256, 3), (512, 1), (256, 2), (512, 2), (256, 4), (512, 1), (256, 3), (512, 11), (256, 4), (512, 3), (256, 1), (512, 29), (256, 18), (512, 1), (256, 8), (512, 5), (256, 3), (512, 4), (256, 20), (512, 25), (1024, 1), (512, 3), (1024, 8), (512, 1)] (by decide) (by decide) cert9.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert10 : Checked 3621440 262144 36190517410793642 [(1024, 28), (512, 1), (1024, 1), (512, 42), (1024, 1), (512, 4), (1024, 117), (512, 1), (1024, 85)] 3883584 38813855849863641 := ⟨by decide +kernel⟩
private theorem link10 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 3621440 3883584 36190517410793642 38813855849863641 :=
  @Gold17Glue.link_of_run 3621440 262144 187 36190517410793642 3883584 38813855849863641 [(1024, 28), (512, 1), (1024, 1), (512, 42), (1024, 1), (512, 4), (1024, 117), (512, 1), (1024, 85)] (by decide) (by decide) cert10.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert11 : Checked 3883584 262144 38813855849863641 [(1024, 112), (512, 1), (1024, 2), (512, 1), (1024, 4), (512, 3), (1024, 135), (512, 1)] 4145728 41430953531032859 := ⟨by decide +kernel⟩
private theorem link11 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 3883584 4145728 38813855849863641 41430953531032859 :=
  @Gold17Glue.link_of_run 3883584 262144 187 38813855849863641 4145728 41430953531032859 [(1024, 112), (512, 1), (1024, 2), (512, 1), (1024, 4), (512, 3), (1024, 135), (512, 1)] (by decide) (by decide) cert11.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert12 : Checked 4145728 262144 41430953531032859 [(1024, 147), (512, 7), (1024, 11), (512, 1), (1024, 4), (512, 1), (1024, 6), (512, 9), (1024, 8), (512, 4), (1024, 8), (512, 110), (256, 3), (512, 10), (256, 1)] 4407872 44044280952468252 := ⟨by decide +kernel⟩
private theorem link12 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 4145728 4407872 41430953531032859 44044280952468252 :=
  @Gold17Glue.link_of_run 4145728 262144 187 41430953531032859 4407872 44044280952468252 [(1024, 147), (512, 7), (1024, 11), (512, 1), (1024, 4), (512, 1), (1024, 6), (512, 9), (1024, 8), (512, 4), (1024, 8), (512, 110), (256, 3), (512, 10), (256, 1)] (by decide) (by decide) cert12.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert13 : Checked 4407872 262144 44044280952468252 [(256, 13), (512, 2), (256, 4), (512, 25), (1024, 238), (256, 1)] 4670016 46672386916517349 := ⟨by decide +kernel⟩
private theorem link13 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 4407872 4670016 44044280952468252 46672386916517349 :=
  @Gold17Glue.link_of_run 4407872 262144 187 44044280952468252 4670016 46672386916517349 [(256, 13), (512, 2), (256, 4), (512, 25), (1024, 238), (256, 1)] (by decide) (by decide) cert13.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert14 : Checked 4670016 262144 46672386916517349 [(1024, 158), (512, 1), (1024, 97), (512, 1)] 4932160 49300609794141622 := ⟨by decide +kernel⟩
private theorem link14 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 4670016 4932160 46672386916517349 49300609794141622 :=
  @Gold17Glue.link_of_run 4670016 262144 187 46672386916517349 4932160 49300609794141622 [(1024, 158), (512, 1), (1024, 97), (512, 1)] (by decide) (by decide) cert14.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert15 : Checked 4932160 262144 49300609794141622 [(1024, 256)] 5194304 51918605584725243 := ⟨by decide +kernel⟩
private theorem link15 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 4932160 5194304 49300609794141622 51918605584725243 :=
  @Gold17Glue.link_of_run 4932160 262144 187 49300609794141622 5194304 51918605584725243 [(1024, 256)] (by decide) (by decide) cert15.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert16 : Checked 5194304 262144 51918605584725243 [(1024, 256)] 5456448 54545789315884576 := ⟨by decide +kernel⟩
private theorem link16 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 5194304 5456448 51918605584725243 54545789315884576 :=
  @Gold17Glue.link_of_run 5194304 262144 187 51918605584725243 5456448 54545789315884576 [(1024, 256)] (by decide) (by decide) cert16.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert17 : Checked 5456448 262144 54545789315884576 [(1024, 221), (512, 3), (1024, 4), (512, 1), (1024, 1), (512, 2), (1024, 27)] 5718592 57159083540711781 := ⟨by decide +kernel⟩
private theorem link17 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 5456448 5718592 54545789315884576 57159083540711781 :=
  @Gold17Glue.link_of_run 5456448 262144 187 54545789315884576 5718592 57159083540711781 [(1024, 221), (512, 3), (1024, 4), (512, 1), (1024, 1), (512, 2), (1024, 27)] (by decide) (by decide) cert17.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert18 : Checked 5718592 262144 57159083540711781 [(1024, 66), (512, 1), (1024, 1), (512, 2), (1024, 1), (512, 5), (1024, 4), (512, 2), (1024, 3), (512, 7), (1024, 16), (512, 1), (1024, 4), (512, 15), (1024, 1), (512, 27), (1024, 3), (512, 2), (1024, 6), (512, 48), (1024, 96)] 5980736 59778380802429103 := ⟨by decide +kernel⟩
private theorem link18 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 5718592 5980736 57159083540711781 59778380802429103 :=
  @Gold17Glue.link_of_run 5718592 262144 187 57159083540711781 5980736 59778380802429103 [(1024, 66), (512, 1), (1024, 1), (512, 2), (1024, 1), (512, 5), (1024, 4), (512, 2), (1024, 3), (512, 7), (1024, 16), (512, 1), (1024, 4), (512, 15), (1024, 1), (512, 27), (1024, 3), (512, 2), (1024, 6), (512, 48), (1024, 96)] (by decide) (by decide) cert18.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert19 : Checked 5980736 262144 59778380802429103 [(1024, 256)] 6242880 62394410025058476 := ⟨by decide +kernel⟩
private theorem link19 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 5980736 6242880 59778380802429103 62394410025058476 :=
  @Gold17Glue.link_of_run 5980736 262144 187 59778380802429103 6242880 62394410025058476 [(1024, 256)] (by decide) (by decide) cert19.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert20 : Checked 6242880 262144 62394410025058476 [(1024, 190), (512, 2), (1024, 1), (512, 4), (1024, 2), (512, 1), (1024, 3), (512, 8), (1024, 22), (512, 3), (1024, 1), (512, 1), (1024, 2), (512, 7), (1024, 1), (512, 1), (1024, 2), (512, 1), (1024, 1), (512, 7), (1024, 2), (512, 11), (1024, 6)] 6505024 65015430913261932 := ⟨by decide +kernel⟩
private theorem link20 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 6242880 6505024 62394410025058476 65015430913261932 :=
  @Gold17Glue.link_of_run 6242880 262144 187 62394410025058476 6505024 65015430913261932 [(1024, 190), (512, 2), (1024, 1), (512, 4), (1024, 2), (512, 1), (1024, 3), (512, 8), (1024, 22), (512, 3), (1024, 1), (512, 1), (1024, 2), (512, 7), (1024, 1), (512, 1), (1024, 2), (512, 1), (1024, 1), (512, 7), (1024, 2), (512, 11), (1024, 6)] (by decide) (by decide) cert20.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert21 : Checked 6505024 262144 65015430913261932 [(1024, 23), (512, 1), (1024, 7), (512, 1), (1024, 17), (512, 1), (1024, 3), (512, 2), (1024, 124), (512, 14), (1024, 2), (512, 5), (1024, 68)] 6767168 67640221691778848 := ⟨by decide +kernel⟩
private theorem link21 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 6505024 6767168 65015430913261932 67640221691778848 :=
  @Gold17Glue.link_of_run 6505024 262144 187 65015430913261932 6767168 67640221691778848 [(1024, 23), (512, 1), (1024, 7), (512, 1), (1024, 17), (512, 1), (1024, 3), (512, 2), (1024, 124), (512, 14), (1024, 2), (512, 5), (1024, 68)] (by decide) (by decide) cert21.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert22 : Checked 6767168 262144 67640221691778848 [(1024, 256)] 7029312 70272275638779102 := ⟨by decide +kernel⟩
private theorem link22 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 6767168 7029312 67640221691778848 70272275638779102 :=
  @Gold17Glue.link_of_run 6767168 262144 187 67640221691778848 7029312 70272275638779102 [(1024, 256)] (by decide) (by decide) cert22.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert23 : Checked 7029312 262144 70272275638779102 [(1024, 256)] 7291456 72893357300915312 := ⟨by decide +kernel⟩
private theorem link23 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 7029312 7291456 70272275638779102 72893357300915312 :=
  @Gold17Glue.link_of_run 7029312 262144 187 70272275638779102 7291456 72893357300915312 [(1024, 256)] (by decide) (by decide) cert23.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert24 : Checked 7291456 262144 72893357300915312 [(1024, 256)] 7553600 75507282460716296 := ⟨by decide +kernel⟩
private theorem link24 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 7291456 7553600 72893357300915312 75507282460716296 :=
  @Gold17Glue.link_of_run 7291456 262144 187 72893357300915312 7553600 75507282460716296 [(1024, 256)] (by decide) (by decide) cert24.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert25 : Checked 7553600 262144 75507282460716296 [(1024, 256)] 7815744 78125830159378467 := ⟨by decide +kernel⟩
private theorem link25 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 7553600 7815744 75507282460716296 78125830159378467 :=
  @Gold17Glue.link_of_run 7553600 262144 187 75507282460716296 7815744 78125830159378467 [(1024, 256)] (by decide) (by decide) cert25.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert26 : Checked 7815744 262144 78125830159378467 [(1024, 180), (2048, 10), (1024, 1), (2048, 6), (1024, 11), (2048, 2), (1024, 7), (2048, 10), (1024, 1)] 8077888 80746576207116033 := ⟨by decide +kernel⟩
private theorem link26 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 7815744 8077888 78125830159378467 80746576207116033 :=
  @Gold17Glue.link_of_run 7815744 262144 187 78125830159378467 8077888 80746576207116033 [(1024, 180), (2048, 10), (1024, 1), (2048, 6), (1024, 11), (2048, 2), (1024, 7), (2048, 10), (1024, 1)] (by decide) (by decide) cert26.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert27 : Checked 8077888 262144 80746576207116033 [(2048, 3), (1024, 5), (2048, 1), (1024, 36), (2048, 1), (1024, 53), (2048, 1), (1024, 24), (2048, 5), (1024, 1), (2048, 1), (1024, 4), (2048, 1), (1024, 1), (2048, 13), (1024, 1), (2048, 1), (1024, 23), (2048, 3), (1024, 1), (2048, 1), (1024, 3), (2048, 1), (1024, 2), (2048, 4), (1024, 3), (2048, 3), (1024, 1), (2048, 3), (1024, 4), (2048, 1), (1024, 8)] 8340032 83365199352008125 := ⟨by decide +kernel⟩
private theorem link27 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 8077888 8340032 80746576207116033 83365199352008125 :=
  @Gold17Glue.link_of_run 8077888 262144 187 80746576207116033 8340032 83365199352008125 [(2048, 3), (1024, 5), (2048, 1), (1024, 36), (2048, 1), (1024, 53), (2048, 1), (1024, 24), (2048, 5), (1024, 1), (2048, 1), (1024, 4), (2048, 1), (1024, 1), (2048, 13), (1024, 1), (2048, 1), (1024, 23), (2048, 3), (1024, 1), (2048, 1), (1024, 3), (2048, 1), (1024, 2), (2048, 4), (1024, 3), (2048, 3), (1024, 1), (2048, 3), (1024, 4), (2048, 1), (1024, 8)] (by decide) (by decide) cert27.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert28 : Checked 8340032 262144 83365199352008125 [(1024, 2), (2048, 11), (1024, 14), (2048, 1), (1024, 4), (2048, 4), (1024, 1), (2048, 1), (1024, 1), (2048, 1), (1024, 2), (2048, 2), (1024, 10), (2048, 1), (1024, 1), (2048, 3), (1024, 98), (2048, 4), (1024, 1), (2048, 8), (1024, 1), (2048, 8), (1024, 1), (2048, 16)] 8602176 85992185789628277 := ⟨by decide +kernel⟩
private theorem link28 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 8340032 8602176 83365199352008125 85992185789628277 :=
  @Gold17Glue.link_of_run 8340032 262144 187 83365199352008125 8602176 85992185789628277 [(1024, 2), (2048, 11), (1024, 14), (2048, 1), (1024, 4), (2048, 4), (1024, 1), (2048, 1), (1024, 1), (2048, 1), (1024, 2), (2048, 2), (1024, 10), (2048, 1), (1024, 1), (2048, 3), (1024, 98), (2048, 4), (1024, 1), (2048, 8), (1024, 1), (2048, 8), (1024, 1), (2048, 16)] (by decide) (by decide) cert28.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert29 : Checked 8602176 262144 85992185789628277 [(2048, 128)] 8864320 88615065711450032 := ⟨by decide +kernel⟩
private theorem link29 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 8602176 8864320 85992185789628277 88615065711450032 :=
  @Gold17Glue.link_of_run 8602176 262144 187 85992185789628277 8864320 88615065711450032 [(2048, 128)] (by decide) (by decide) cert29.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert30 : Checked 8864320 262144 88615065711450032 [(2048, 93), (1024, 2), (2048, 1), (1024, 5), (2048, 1), (1024, 2), (2048, 3), (1024, 4), (2048, 1), (1024, 3), (2048, 16), (1024, 4), (2048, 1), (1024, 4)] 9126464 91226791011471701 := ⟨by decide +kernel⟩
private theorem link30 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 8864320 9126464 88615065711450032 91226791011471701 :=
  @Gold17Glue.link_of_run 8864320 262144 187 88615065711450032 9126464 91226791011471701 [(2048, 93), (1024, 2), (2048, 1), (1024, 5), (2048, 1), (1024, 2), (2048, 3), (1024, 4), (2048, 1), (1024, 3), (2048, 16), (1024, 4), (2048, 1), (1024, 4)] (by decide) (by decide) cert30.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert31 : Checked 9126464 262144 91226791011471701 [(1024, 12), (2048, 9), (1024, 10), (2048, 2), (1024, 6), (2048, 103)] 9388608 93857480276296307 := ⟨by decide +kernel⟩
private theorem link31 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 9126464 9388608 91226791011471701 93857480276296307 :=
  @Gold17Glue.link_of_run 9126464 262144 187 91226791011471701 9388608 93857480276296307 [(1024, 12), (2048, 9), (1024, 10), (2048, 2), (1024, 6), (2048, 103)] (by decide) (by decide) cert31.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert32 : Checked 9388608 262144 93857480276296307 [(2048, 35), (1024, 1), (2048, 2), (1024, 1), (2048, 1), (1024, 1), (2048, 7), (1024, 4), (2048, 6), (1024, 2), (2048, 13), (1024, 3), (2048, 16), (1024, 5), (2048, 1), (1024, 1), (2048, 38)] 9650752 96477816491048829 := ⟨by decide +kernel⟩
private theorem link32 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 9388608 9650752 93857480276296307 96477816491048829 :=
  @Gold17Glue.link_of_run 9388608 262144 187 93857480276296307 9650752 96477816491048829 [(2048, 35), (1024, 1), (2048, 2), (1024, 1), (2048, 1), (1024, 1), (2048, 7), (1024, 4), (2048, 6), (1024, 2), (2048, 13), (1024, 3), (2048, 16), (1024, 5), (2048, 1), (1024, 1), (2048, 38)] (by decide) (by decide) cert32.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert33 : Checked 9650752 262144 96477816491048829 [(2048, 114), (1024, 1), (2048, 1), (1024, 1), (2048, 9), (1024, 6)] 9912896 99088728959061501 := ⟨by decide +kernel⟩
private theorem link33 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 9650752 9912896 96477816491048829 99088728959061501 :=
  @Gold17Glue.link_of_run 9650752 262144 187 96477816491048829 9912896 99088728959061501 [(2048, 114), (1024, 1), (2048, 1), (1024, 1), (2048, 9), (1024, 6)] (by decide) (by decide) cert33.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert34 : Checked 9912896 262144 99088728959061501 [(1024, 22), (2048, 1), (1024, 5), (2048, 1), (1024, 45), (512, 1), (1024, 2), (512, 1), (1024, 6), (512, 5), (1024, 1), (512, 5), (1024, 1), (512, 15), (1024, 3), (512, 1), (1024, 1), (512, 2), (1024, 151)] 10175040 101706848620009260 := ⟨by decide +kernel⟩
private theorem link34 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 9912896 10175040 99088728959061501 101706848620009260 :=
  @Gold17Glue.link_of_run 9912896 262144 187 99088728959061501 10175040 101706848620009260 [(1024, 22), (2048, 1), (1024, 5), (2048, 1), (1024, 45), (512, 1), (1024, 2), (512, 1), (1024, 6), (512, 5), (1024, 1), (512, 5), (1024, 1), (512, 15), (1024, 3), (512, 1), (1024, 1), (512, 2), (1024, 151)] (by decide) (by decide) cert34.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert35 : Checked 10175040 262144 101706848620009260 [(1024, 19), (512, 2), (1024, 2), (512, 1), (1024, 1), (512, 4), (1024, 1), (512, 1), (1024, 7), (512, 37), (1024, 12), (512, 25), (1024, 3), (512, 3), (1024, 43), (512, 4), (1024, 2), (512, 2), (1024, 2), (512, 1), (1024, 1), (512, 13), (1024, 1), (512, 2), (1024, 1), (512, 6), (1024, 1), (512, 3), (1024, 2), (512, 2), (1024, 17), (512, 6), (1024, 1), (512, 2), (1024, 1), (512, 1), (1024, 1), (512, 9), (1024, 7), (512, 4), (1024, 10), (512, 6), (1024, 1), (512, 4), (1024, 51)] 10437184 104328512339488288 := ⟨by decide +kernel⟩
private theorem link35 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 10175040 10437184 101706848620009260 104328512339488288 :=
  @Gold17Glue.link_of_run 10175040 262144 187 101706848620009260 10437184 104328512339488288 [(1024, 19), (512, 2), (1024, 2), (512, 1), (1024, 1), (512, 4), (1024, 1), (512, 1), (1024, 7), (512, 37), (1024, 12), (512, 25), (1024, 3), (512, 3), (1024, 43), (512, 4), (1024, 2), (512, 2), (1024, 2), (512, 1), (1024, 1), (512, 13), (1024, 1), (512, 2), (1024, 1), (512, 6), (1024, 1), (512, 3), (1024, 2), (512, 2), (1024, 17), (512, 6), (1024, 1), (512, 2), (1024, 1), (512, 1), (1024, 1), (512, 9), (1024, 7), (512, 4), (1024, 10), (512, 6), (1024, 1), (512, 4), (1024, 51)] (by decide) (by decide) cert35.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert36 : Checked 10437184 262144 104328512339488288 [(1024, 53), (2048, 2), (1024, 1), (2048, 2), (1024, 2), (2048, 9), (1024, 2), (2048, 3), (1024, 18), (2048, 3), (1024, 1), (2048, 11), (1024, 3), (2048, 1), (1024, 3), (2048, 1), (1024, 1), (2048, 1), (1024, 3), (2048, 2), (1024, 1), (2048, 1), (1024, 15), (2048, 1), (1024, 9), (2048, 1), (1024, 1), (2048, 1), (1024, 2), (2048, 1), (1024, 10), (2048, 3), (1024, 2), (2048, 1), (1024, 2), (2048, 4), (1024, 3), (2048, 14)] 10699328 106958934366345787 := ⟨by decide +kernel⟩
private theorem link36 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 10437184 10699328 104328512339488288 106958934366345787 :=
  @Gold17Glue.link_of_run 10437184 262144 187 104328512339488288 10699328 106958934366345787 [(1024, 53), (2048, 2), (1024, 1), (2048, 2), (1024, 2), (2048, 9), (1024, 2), (2048, 3), (1024, 18), (2048, 3), (1024, 1), (2048, 11), (1024, 3), (2048, 1), (1024, 3), (2048, 1), (1024, 1), (2048, 1), (1024, 3), (2048, 2), (1024, 1), (2048, 1), (1024, 15), (2048, 1), (1024, 9), (2048, 1), (1024, 1), (2048, 1), (1024, 2), (2048, 1), (1024, 10), (2048, 3), (1024, 2), (2048, 1), (1024, 2), (2048, 4), (1024, 3), (2048, 14)] (by decide) (by decide) cert36.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert37 : Checked 10699328 262144 106958934366345787 [(2048, 44), (1024, 1), (2048, 20), (1024, 3), (2048, 62)] 10961472 109580218071323297 := ⟨by decide +kernel⟩
private theorem link37 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 10699328 10961472 106958934366345787 109580218071323297 :=
  @Gold17Glue.link_of_run 10699328 262144 187 106958934366345787 10961472 109580218071323297 [(2048, 44), (1024, 1), (2048, 20), (1024, 3), (2048, 62)] (by decide) (by decide) cert37.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert38 : Checked 10961472 262144 109580218071323297 [(2048, 128)] 11223616 112202450874031527 := ⟨by decide +kernel⟩
private theorem link38 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 10961472 11223616 109580218071323297 112202450874031527 :=
  @Gold17Glue.link_of_run 10961472 262144 187 109580218071323297 11223616 112202450874031527 [(2048, 128)] (by decide) (by decide) cert38.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert39 : Checked 11223616 262144 112202450874031527 [(2048, 82), (1024, 1), (2048, 10), (1024, 1), (2048, 1), (1024, 1), (2048, 8), (1024, 11), (2048, 1), (1024, 8), (2048, 15)] 11485760 114817577585833507 := ⟨by decide +kernel⟩
private theorem link39 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 11223616 11485760 112202450874031527 114817577585833507 :=
  @Gold17Glue.link_of_run 11223616 262144 187 112202450874031527 11485760 114817577585833507 [(2048, 82), (1024, 1), (2048, 10), (1024, 1), (2048, 1), (1024, 1), (2048, 8), (1024, 11), (2048, 1), (1024, 8), (2048, 15)] (by decide) (by decide) cert39.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert40 : Checked 11485760 262144 114817577585833507 [(2048, 15), (1024, 3), (2048, 1), (1024, 2), (2048, 109), (1024, 1)] 11747904 117445971787374276 := ⟨by decide +kernel⟩
private theorem link40 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 11485760 11747904 114817577585833507 117445971787374276 :=
  @Gold17Glue.link_of_run 11485760 262144 187 114817577585833507 11747904 117445971787374276 [(2048, 15), (1024, 3), (2048, 1), (1024, 2), (2048, 109), (1024, 1)] (by decide) (by decide) cert40.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert41 : Checked 11747904 262144 117445971787374276 [(2048, 128)] 12010048 120067385386506672 := ⟨by decide +kernel⟩
private theorem link41 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 11747904 12010048 117445971787374276 120067385386506672 :=
  @Gold17Glue.link_of_run 11747904 262144 187 117445971787374276 12010048 120067385386506672 [(2048, 128)] (by decide) (by decide) cert41.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert42 : Checked 12010048 262144 120067385386506672 [(2048, 128)] 12272192 122686929790212378 := ⟨by decide +kernel⟩
private theorem link42 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 12010048 12272192 120067385386506672 122686929790212378 :=
  @Gold17Glue.link_of_run 12010048 262144 187 120067385386506672 12272192 122686929790212378 [(2048, 128)] (by decide) (by decide) cert42.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert43 : Checked 12272192 262144 122686929790212378 [(2048, 128)] 12534336 125315127417341830 := ⟨by decide +kernel⟩
private theorem link43 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 12272192 12534336 122686929790212378 125315127417341830 :=
  @Gold17Glue.link_of_run 12272192 262144 187 122686929790212378 12534336 125315127417341830 [(2048, 128)] (by decide) (by decide) cert43.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert44 : Checked 12534336 262144 125315127417341830 [(2048, 128)] 12796480 127942283908467159 := ⟨by decide +kernel⟩
private theorem link44 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 12534336 12796480 125315127417341830 127942283908467159 :=
  @Gold17Glue.link_of_run 12534336 262144 187 125315127417341830 12796480 127942283908467159 [(2048, 128)] (by decide) (by decide) cert44.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert45 : Checked 12796480 262144 127942283908467159 [(2048, 128)] 13058624 130550618533082716 := ⟨by decide +kernel⟩
private theorem link45 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 12796480 13058624 127942283908467159 130550618533082716 :=
  @Gold17Glue.link_of_run 12796480 262144 187 127942283908467159 13058624 130550618533082716 [(2048, 128)] (by decide) (by decide) cert45.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert46 : Checked 13058624 262144 130550618533082716 [(2048, 128)] 13320768 133168717663363426 := ⟨by decide +kernel⟩
private theorem link46 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 13058624 13320768 130550618533082716 133168717663363426 :=
  @Gold17Glue.link_of_run 13058624 262144 187 130550618533082716 13320768 133168717663363426 [(2048, 128)] (by decide) (by decide) cert46.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert47 : Checked 13320768 262144 133168717663363426 [(2048, 67), (1024, 1), (2048, 3), (1024, 4), (2048, 3), (1024, 2), (2048, 2), (1024, 1), (2048, 4), (1024, 2), (2048, 3), (1024, 1), (2048, 3), (1024, 75)] 13582912 135776496465073399 := ⟨by decide +kernel⟩
private theorem link47 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 13320768 13582912 133168717663363426 135776496465073399 :=
  @Gold17Glue.link_of_run 13320768 262144 187 133168717663363426 13582912 135776496465073399 [(2048, 67), (1024, 1), (2048, 3), (1024, 4), (2048, 3), (1024, 2), (2048, 2), (1024, 1), (2048, 4), (1024, 2), (2048, 3), (1024, 1), (2048, 3), (1024, 75)] (by decide) (by decide) cert47.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert48 : Checked 13582912 262144 135776496465073399 [(1024, 7), (2048, 1), (1024, 16), (2048, 8), (1024, 4), (2048, 10), (1024, 3), (2048, 94)] 13845056 138409030968023477 := ⟨by decide +kernel⟩
private theorem link48 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 13582912 13845056 135776496465073399 138409030968023477 :=
  @Gold17Glue.link_of_run 13582912 262144 187 135776496465073399 13845056 138409030968023477 [(1024, 7), (2048, 1), (1024, 16), (2048, 8), (1024, 4), (2048, 10), (1024, 3), (2048, 94)] (by decide) (by decide) cert48.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert49 : Checked 13845056 262144 138409030968023477 [(2048, 104), (1024, 1), (2048, 23), (1024, 1)] 14107200 141026170962365404 := ⟨by decide +kernel⟩
private theorem link49 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 13845056 14107200 138409030968023477 141026170962365404 :=
  @Gold17Glue.link_of_run 13845056 262144 187 138409030968023477 14107200 141026170962365404 [(2048, 104), (1024, 1), (2048, 23), (1024, 1)] (by decide) (by decide) cert49.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert50 : Checked 14107200 262144 141026170962365404 [(2048, 42), (1024, 3), (2048, 2), (1024, 13), (2048, 1), (1024, 4), (2048, 1), (1024, 2), (2048, 2), (1024, 7), (2048, 65), (1024, 1)] 14369344 143654674443688281 := ⟨by decide +kernel⟩
private theorem link50 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 14107200 14369344 141026170962365404 143654674443688281 :=
  @Gold17Glue.link_of_run 14107200 262144 187 141026170962365404 14369344 143654674443688281 [(2048, 42), (1024, 3), (2048, 2), (1024, 13), (2048, 1), (1024, 4), (2048, 1), (1024, 2), (2048, 2), (1024, 7), (2048, 65), (1024, 1)] (by decide) (by decide) cert50.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert51 : Checked 14369344 262144 143654674443688281 [(2048, 128)] 14631488 146271076389298596 := ⟨by decide +kernel⟩
private theorem link51 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 14369344 14631488 143654674443688281 146271076389298596 :=
  @Gold17Glue.link_of_run 14369344 262144 187 143654674443688281 14631488 146271076389298596 [(2048, 128)] (by decide) (by decide) cert51.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert52 : Checked 14631488 262144 146271076389298596 [(2048, 128)] 14893632 148895274987989633 := ⟨by decide +kernel⟩
private theorem link52 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 14631488 14893632 146271076389298596 148895274987989633 :=
  @Gold17Glue.link_of_run 14631488 262144 187 146271076389298596 14893632 148895274987989633 [(2048, 128)] (by decide) (by decide) cert52.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert53 : Checked 14893632 262144 148895274987989633 [(2048, 128)] 15155776 151506410458525738 := ⟨by decide +kernel⟩
private theorem link53 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 14893632 15155776 148895274987989633 151506410458525738 :=
  @Gold17Glue.link_of_run 14893632 262144 187 148895274987989633 15155776 151506410458525738 [(2048, 128)] (by decide) (by decide) cert53.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert54 : Checked 15155776 262144 151506410458525738 [(2048, 20), (1024, 35), (2048, 1), (1024, 1), (2048, 2), (1024, 1), (2048, 69), (1024, 6), (2048, 1), (1024, 1), (2048, 1), (1024, 24)] 15417920 154122095681266295 := ⟨by decide +kernel⟩
private theorem link54 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 15155776 15417920 151506410458525738 154122095681266295 :=
  @Gold17Glue.link_of_run 15155776 262144 187 151506410458525738 15417920 154122095681266295 [(2048, 20), (1024, 35), (2048, 1), (1024, 1), (2048, 2), (1024, 1), (2048, 69), (1024, 6), (2048, 1), (1024, 1), (2048, 1), (1024, 24)] (by decide) (by decide) cert54.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert55 : Checked 15417920 262144 154122095681266295 [(1024, 31), (512, 1), (1024, 75), (2048, 1), (1024, 6), (2048, 3), (1024, 5), (2048, 1), (1024, 3), (2048, 62), (1024, 1), (512, 1)] 15680064 156754386339219030 := ⟨by decide +kernel⟩
private theorem link55 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 15417920 15680064 154122095681266295 156754386339219030 :=
  @Gold17Glue.link_of_run 15417920 262144 187 154122095681266295 15680064 156754386339219030 [(1024, 31), (512, 1), (1024, 75), (2048, 1), (1024, 6), (2048, 3), (1024, 5), (2048, 1), (1024, 3), (2048, 62), (1024, 1), (512, 1)] (by decide) (by decide) cert55.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert56 : Checked 15680064 262144 156754386339219030 [(2048, 59), (1024, 7), (2048, 2), (1024, 1), (2048, 2), (1024, 9), (2048, 3), (1024, 1), (2048, 53)] 15942208 159378559634483148 := ⟨by decide +kernel⟩
private theorem link56 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 15680064 15942208 156754386339219030 159378559634483148 :=
  @Gold17Glue.link_of_run 15680064 262144 187 156754386339219030 15942208 159378559634483148 [(2048, 59), (1024, 7), (2048, 2), (1024, 1), (2048, 2), (1024, 9), (2048, 3), (1024, 1), (2048, 53)] (by decide) (by decide) cert56.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert57 : Checked 15942208 262144 159378559634483148 [(2048, 114), (1024, 1), (2048, 1), (1024, 4), (2048, 1), (1024, 10), (2048, 4), (1024, 1)] 16204352 161988906883673592 := ⟨by decide +kernel⟩
private theorem link57 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 15942208 16204352 159378559634483148 161988906883673592 :=
  @Gold17Glue.link_of_run 15942208 262144 187 159378559634483148 16204352 161988906883673592 [(2048, 114), (1024, 1), (2048, 1), (1024, 4), (2048, 1), (1024, 10), (2048, 4), (1024, 1)] (by decide) (by decide) cert57.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert58 : Checked 16204352 262144 161988906883673592 [(2048, 66), (1024, 82), (2048, 4), (1024, 2), (2048, 9), (1024, 2), (2048, 1), (1024, 10)] 16466496 164608109720760633 := ⟨by decide +kernel⟩
private theorem link58 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 16204352 16466496 161988906883673592 164608109720760633 :=
  @Gold17Glue.link_of_run 16204352 262144 187 161988906883673592 16466496 164608109720760633 [(2048, 66), (1024, 82), (2048, 4), (1024, 2), (2048, 9), (1024, 2), (2048, 1), (1024, 10)] (by decide) (by decide) cert58.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert59 : Checked 16466496 262144 164608109720760633 [(1024, 10), (2048, 3), (1024, 2), (2048, 1), (1024, 2), (2048, 24), (1024, 2), (2048, 1), (1024, 2), (2048, 1), (1024, 61), (2048, 9), (1024, 5), (2048, 1), (1024, 1), (2048, 1), (1024, 4), (2048, 13), (1024, 1), (2048, 15), (1024, 4), (2048, 1), (1024, 5), (2048, 1), (1024, 1), (2048, 1), (1024, 1), (2048, 1), (1024, 2), (2048, 2), (1024, 3)] 16728640 167230989313534099 := ⟨by decide +kernel⟩
private theorem link59 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 16466496 16728640 164608109720760633 167230989313534099 :=
  @Gold17Glue.link_of_run 16466496 262144 187 164608109720760633 16728640 167230989313534099 [(1024, 10), (2048, 3), (1024, 2), (2048, 1), (1024, 2), (2048, 24), (1024, 2), (2048, 1), (1024, 2), (2048, 1), (1024, 61), (2048, 9), (1024, 5), (2048, 1), (1024, 1), (2048, 1), (1024, 4), (2048, 13), (1024, 1), (2048, 15), (1024, 4), (2048, 1), (1024, 5), (2048, 1), (1024, 1), (2048, 1), (1024, 1), (2048, 1), (1024, 2), (2048, 2), (1024, 3)] (by decide) (by decide) cert59.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert60 : Checked 16728640 262144 167230989313534099 [(2048, 128)] 16990784 169864992982105956 := ⟨by decide +kernel⟩
private theorem link60 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 16728640 16990784 167230989313534099 169864992982105956 :=
  @Gold17Glue.link_of_run 16728640 262144 187 167230989313534099 16990784 169864992982105956 [(2048, 128)] (by decide) (by decide) cert60.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert61 : Checked 16990784 262144 169864992982105956 [(2048, 128)] 17252928 172476450609478401 := ⟨by decide +kernel⟩
private theorem link61 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 16990784 17252928 169864992982105956 172476450609478401 :=
  @Gold17Glue.link_of_run 16990784 262144 187 169864992982105956 17252928 172476450609478401 [(2048, 128)] (by decide) (by decide) cert61.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert62 : Checked 17252928 262144 172476450609478401 [(2048, 128)] 17515072 175121470171109102 := ⟨by decide +kernel⟩
private theorem link62 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 17252928 17515072 172476450609478401 175121470171109102 :=
  @Gold17Glue.link_of_run 17252928 262144 187 172476450609478401 17515072 175121470171109102 [(2048, 128)] (by decide) (by decide) cert62.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert63 : Checked 17515072 262144 175121470171109102 [(2048, 128)] 17777216 177732820461910065 := ⟨by decide +kernel⟩
private theorem link63 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 17515072 17777216 175121470171109102 177732820461910065 :=
  @Gold17Glue.link_of_run 17515072 262144 187 175121470171109102 17777216 177732820461910065 [(2048, 128)] (by decide) (by decide) cert63.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert64 : Checked 17777216 262144 177732820461910065 [(2048, 128)] 18039360 180361845450874954 := ⟨by decide +kernel⟩
private theorem link64 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 17777216 18039360 177732820461910065 180361845450874954 :=
  @Gold17Glue.link_of_run 17777216 262144 187 177732820461910065 18039360 180361845450874954 [(2048, 128)] (by decide) (by decide) cert64.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert65 : Checked 18039360 262144 180361845450874954 [(2048, 128)] 18301504 182978454273429237 := ⟨by decide +kernel⟩
private theorem link65 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 18039360 18301504 180361845450874954 182978454273429237 :=
  @Gold17Glue.link_of_run 18039360 262144 187 180361845450874954 18301504 182978454273429237 [(2048, 128)] (by decide) (by decide) cert65.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert66 : Checked 18301504 262144 182978454273429237 [(2048, 128)] 18563648 185586590416079902 := ⟨by decide +kernel⟩
private theorem link66 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 18301504 18563648 182978454273429237 185586590416079902 :=
  @Gold17Glue.link_of_run 18301504 262144 187 182978454273429237 18563648 185586590416079902 [(2048, 128)] (by decide) (by decide) cert66.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert67 : Checked 18563648 262144 185586590416079902 [(2048, 128)] 18825792 188215177353503917 := ⟨by decide +kernel⟩
private theorem link67 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 18563648 18825792 185586590416079902 188215177353503917 :=
  @Gold17Glue.link_of_run 18563648 262144 187 185586590416079902 18825792 188215177353503917 [(2048, 128)] (by decide) (by decide) cert67.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert68 : Checked 18825792 262144 188215177353503917 [(2048, 128)] 19087936 190837575982343611 := ⟨by decide +kernel⟩
private theorem link68 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 18825792 19087936 188215177353503917 190837575982343611 :=
  @Gold17Glue.link_of_run 18825792 262144 187 188215177353503917 19087936 190837575982343611 [(2048, 128)] (by decide) (by decide) cert68.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert69 : Checked 19087936 262144 190837575982343611 [(2048, 128)] 19350080 193450385317151096 := ⟨by decide +kernel⟩
private theorem link69 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 19087936 19350080 190837575982343611 193450385317151096 :=
  @Gold17Glue.link_of_run 19087936 262144 187 190837575982343611 19350080 193450385317151096 [(2048, 128)] (by decide) (by decide) cert69.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert70 : Checked 19350080 262144 193450385317151096 [(2048, 128)] 19612224 196067648318017853 := ⟨by decide +kernel⟩
private theorem link70 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 19350080 19612224 193450385317151096 196067648318017853 :=
  @Gold17Glue.link_of_run 19350080 262144 187 193450385317151096 19612224 196067648318017853 [(2048, 128)] (by decide) (by decide) cert70.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert71 : Checked 19612224 262144 196067648318017853 [(2048, 128)] 19874368 198696744819963614 := ⟨by decide +kernel⟩
private theorem link71 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 19612224 19874368 196067648318017853 198696744819963614 :=
  @Gold17Glue.link_of_run 19612224 262144 187 196067648318017853 19874368 198696744819963614 [(2048, 128)] (by decide) (by decide) cert71.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert72 : Checked 19874368 262144 198696744819963614 [(2048, 128)] 20136512 201324205856052089 := ⟨by decide +kernel⟩
private theorem link72 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 19874368 20136512 198696744819963614 201324205856052089 :=
  @Gold17Glue.link_of_run 19874368 262144 187 198696744819963614 20136512 201324205856052089 [(2048, 128)] (by decide) (by decide) cert72.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert73 : Checked 20136512 262144 201324205856052089 [(2048, 128)] 20398656 203939571436048493 := ⟨by decide +kernel⟩
private theorem link73 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 20136512 20398656 201324205856052089 203939571436048493 :=
  @Gold17Glue.link_of_run 20136512 262144 187 201324205856052089 20398656 203939571436048493 [(2048, 128)] (by decide) (by decide) cert73.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert74 : Checked 20398656 262144 203939571436048493 [(2048, 128)] 20660800 206554074244536355 := ⟨by decide +kernel⟩
private theorem link74 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 20398656 20660800 203939571436048493 206554074244536355 :=
  @Gold17Glue.link_of_run 20398656 262144 187 203939571436048493 20660800 206554074244536355 [(2048, 128)] (by decide) (by decide) cert74.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert75 : Checked 20660800 262144 206554074244536355 [(2048, 128)] 20922944 209179977494610075 := ⟨by decide +kernel⟩
private theorem link75 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 20660800 20922944 206554074244536355 209179977494610075 :=
  @Gold17Glue.link_of_run 20660800 262144 187 206554074244536355 20922944 209179977494610075 [(2048, 128)] (by decide) (by decide) cert75.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert76 : Checked 20922944 262144 209179977494610075 [(2048, 128)] 21185088 211795019287852130 := ⟨by decide +kernel⟩
private theorem link76 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 20922944 21185088 209179977494610075 211795019287852130 :=
  @Gold17Glue.link_of_run 20922944 262144 187 209179977494610075 21185088 211795019287852130 [(2048, 128)] (by decide) (by decide) cert76.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert77 : Checked 21185088 262144 211795019287852130 [(2048, 128)] 21447232 214418900941636400 := ⟨by decide +kernel⟩
private theorem link77 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 21185088 21447232 211795019287852130 214418900941636400 :=
  @Gold17Glue.link_of_run 21185088 262144 187 211795019287852130 21447232 214418900941636400 [(2048, 128)] (by decide) (by decide) cert77.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert78 : Checked 21447232 262144 214418900941636400 [(2048, 128)] 21709376 217044683186009377 := ⟨by decide +kernel⟩
private theorem link78 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 21447232 21709376 214418900941636400 217044683186009377 :=
  @Gold17Glue.link_of_run 21447232 262144 187 214418900941636400 21709376 217044683186009377 [(2048, 128)] (by decide) (by decide) cert78.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert79 : Checked 21709376 262144 217044683186009377 [(2048, 128)] 21971520 219678597242923361 := ⟨by decide +kernel⟩
private theorem link79 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 21709376 21971520 217044683186009377 219678597242923361 :=
  @Gold17Glue.link_of_run 21709376 262144 187 217044683186009377 21971520 219678597242923361 [(2048, 128)] (by decide) (by decide) cert79.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert80 : Checked 21971520 262144 219678597242923361 [(2048, 128)] 22233664 222278683279048900 := ⟨by decide +kernel⟩
private theorem link80 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 21971520 22233664 219678597242923361 222278683279048900 :=
  @Gold17Glue.link_of_run 21971520 262144 187 219678597242923361 22233664 222278683279048900 [(2048, 128)] (by decide) (by decide) cert80.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert81 : Checked 22233664 262144 222278683279048900 [(2048, 102), (1024, 6), (2048, 1), (1024, 7), (2048, 1), (1024, 2), (2048, 1), (1024, 2), (2048, 5), (1024, 3), (2048, 6), (1024, 1), (2048, 1), (1024, 1)] 22495808 224890400686965710 := ⟨by decide +kernel⟩
private theorem link81 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 22233664 22495808 222278683279048900 224890400686965710 :=
  @Gold17Glue.link_of_run 22233664 262144 187 222278683279048900 22495808 224890400686965710 [(2048, 102), (1024, 6), (2048, 1), (1024, 7), (2048, 1), (1024, 2), (2048, 1), (1024, 2), (2048, 5), (1024, 3), (2048, 6), (1024, 1), (2048, 1), (1024, 1)] (by decide) (by decide) cert81.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert82 : Checked 22495808 262144 224890400686965710 [(2048, 7), (1024, 5), (2048, 118), (1024, 1)] 22757952 227525762161897743 := ⟨by decide +kernel⟩
private theorem link82 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 22495808 22757952 224890400686965710 227525762161897743 :=
  @Gold17Glue.link_of_run 22495808 262144 187 224890400686965710 22757952 227525762161897743 [(2048, 7), (1024, 5), (2048, 118), (1024, 1)] (by decide) (by decide) cert82.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert83 : Checked 22757952 262144 227525762161897743 [(2048, 128)] 23020096 230151057776442971 := ⟨by decide +kernel⟩
private theorem link83 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 22757952 23020096 227525762161897743 230151057776442971 :=
  @Gold17Glue.link_of_run 22757952 262144 187 227525762161897743 23020096 230151057776442971 [(2048, 128)] (by decide) (by decide) cert83.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert84 : Checked 23020096 262144 230151057776442971 [(2048, 128)] 23282240 232770824602113903 := ⟨by decide +kernel⟩
private theorem link84 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 23020096 23282240 230151057776442971 232770824602113903 :=
  @Gold17Glue.link_of_run 23020096 262144 187 230151057776442971 23282240 232770824602113903 [(2048, 128)] (by decide) (by decide) cert84.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert85 : Checked 23282240 262144 232770824602113903 [(2048, 128)] 23544384 235391311198370888 := ⟨by decide +kernel⟩
private theorem link85 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 23282240 23544384 232770824602113903 235391311198370888 :=
  @Gold17Glue.link_of_run 23282240 262144 187 232770824602113903 23544384 235391311198370888 [(2048, 128)] (by decide) (by decide) cert85.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert86 : Checked 23544384 262144 235391311198370888 [(2048, 128)] 23806528 238005875998109814 := ⟨by decide +kernel⟩
private theorem link86 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 23544384 23806528 235391311198370888 238005875998109814 :=
  @Gold17Glue.link_of_run 23544384 262144 187 235391311198370888 23806528 238005875998109814 [(2048, 128)] (by decide) (by decide) cert86.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert87 : Checked 23806528 262144 238005875998109814 [(2048, 128)] 24068672 240629784353130649 := ⟨by decide +kernel⟩
private theorem link87 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 23806528 24068672 238005875998109814 240629784353130649 :=
  @Gold17Glue.link_of_run 23806528 262144 187 238005875998109814 24068672 240629784353130649 [(2048, 128)] (by decide) (by decide) cert87.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert88 : Checked 24068672 262144 240629784353130649 [(2048, 128)] 24330816 243259966062479172 := ⟨by decide +kernel⟩
private theorem link88 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 24068672 24330816 240629784353130649 243259966062479172 :=
  @Gold17Glue.link_of_run 24068672 262144 187 240629784353130649 24330816 243259966062479172 [(2048, 128)] (by decide) (by decide) cert88.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert89 : Checked 24330816 262144 243259966062479172 [(2048, 128)] 24592960 245879563124233040 := ⟨by decide +kernel⟩
private theorem link89 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 24330816 24592960 243259966062479172 245879563124233040 :=
  @Gold17Glue.link_of_run 24330816 262144 187 243259966062479172 24592960 245879563124233040 [(2048, 128)] (by decide) (by decide) cert89.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert90 : Checked 24592960 262144 245879563124233040 [(2048, 128)] 24855104 248499267455981977 := ⟨by decide +kernel⟩
private theorem link90 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 24592960 24855104 245879563124233040 248499267455981977 :=
  @Gold17Glue.link_of_run 24592960 262144 187 245879563124233040 24855104 248499267455981977 [(2048, 128)] (by decide) (by decide) cert90.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert91 : Checked 24855104 262144 248499267455981977 [(2048, 128)] 25117248 251127753199130504 := ⟨by decide +kernel⟩
private theorem link91 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 24855104 25117248 248499267455981977 251127753199130504 :=
  @Gold17Glue.link_of_run 24855104 262144 187 248499267455981977 25117248 251127753199130504 [(2048, 128)] (by decide) (by decide) cert91.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert92 : Checked 25117248 262144 251127753199130504 [(2048, 123), (1024, 2), (2048, 4)] 25379392 253722057298308482 := ⟨by decide +kernel⟩
private theorem link92 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 25117248 25379392 251127753199130504 253722057298308482 :=
  @Gold17Glue.link_of_run 25117248 262144 187 251127753199130504 25379392 253722057298308482 [(2048, 123), (1024, 2), (2048, 4)] (by decide) (by decide) cert92.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert93 : Checked 25379392 262144 253722057298308482 [(2048, 22), (1024, 1), (2048, 2), (1024, 2), (2048, 1), (1024, 2), (2048, 1), (1024, 8), (2048, 1), (1024, 2), (2048, 33), (1024, 6), (2048, 57), (1024, 1)] 25641536 256347947582365507 := ⟨by decide +kernel⟩
private theorem link93 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 25379392 25641536 253722057298308482 256347947582365507 :=
  @Gold17Glue.link_of_run 25379392 262144 187 253722057298308482 25641536 256347947582365507 [(2048, 22), (1024, 1), (2048, 2), (1024, 2), (2048, 1), (1024, 2), (2048, 1), (1024, 8), (2048, 1), (1024, 2), (2048, 33), (1024, 6), (2048, 57), (1024, 1)] (by decide) (by decide) cert93.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert94 : Checked 25641536 262144 256347947582365507 [(2048, 15), (1024, 10), (2048, 5), (1024, 2), (2048, 1), (1024, 1), (2048, 18), (1024, 1), (2048, 82)] 25903680 258972852750342634 := ⟨by decide +kernel⟩
private theorem link94 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 25641536 25903680 256347947582365507 258972852750342634 :=
  @Gold17Glue.link_of_run 25641536 262144 187 256347947582365507 25903680 258972852750342634 [(2048, 15), (1024, 10), (2048, 5), (1024, 2), (2048, 1), (1024, 1), (2048, 18), (1024, 1), (2048, 82)] (by decide) (by decide) cert94.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert95 : Checked 25903680 262144 258972852750342634 [(2048, 128)] 26165824 261597776931052706 := ⟨by decide +kernel⟩
private theorem link95 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 25903680 26165824 258972852750342634 261597776931052706 :=
  @Gold17Glue.link_of_run 25903680 262144 187 258972852750342634 26165824 261597776931052706 [(2048, 128)] (by decide) (by decide) cert95.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert96 : Checked 26165824 262144 261597776931052706 [(2048, 128)] 26427968 264224246639315786 := ⟨by decide +kernel⟩
private theorem link96 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 26165824 26427968 261597776931052706 264224246639315786 :=
  @Gold17Glue.link_of_run 26165824 262144 187 261597776931052706 26427968 264224246639315786 [(2048, 128)] (by decide) (by decide) cert96.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert97 : Checked 26427968 262144 264224246639315786 [(2048, 128)] 26690112 266845741462442794 := ⟨by decide +kernel⟩
private theorem link97 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 26427968 26690112 264224246639315786 266845741462442794 :=
  @Gold17Glue.link_of_run 26427968 262144 187 264224246639315786 26690112 266845741462442794 [(2048, 128)] (by decide) (by decide) cert97.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert98 : Checked 26690112 262144 266845741462442794 [(2048, 128)] 26952256 269463954053212717 := ⟨by decide +kernel⟩
private theorem link98 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 26690112 26952256 266845741462442794 269463954053212717 :=
  @Gold17Glue.link_of_run 26690112 262144 187 266845741462442794 26952256 269463954053212717 [(2048, 128)] (by decide) (by decide) cert98.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert99 : Checked 26952256 262144 269463954053212717 [(2048, 128)] 27214400 272089299281141168 := ⟨by decide +kernel⟩
private theorem link99 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 26952256 27214400 269463954053212717 272089299281141168 :=
  @Gold17Glue.link_of_run 26952256 262144 187 269463954053212717 27214400 272089299281141168 [(2048, 128)] (by decide) (by decide) cert99.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert100 : Checked 27214400 262144 272089299281141168 [(2048, 128)] 27476544 274706364999812338 := ⟨by decide +kernel⟩
private theorem link100 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 27214400 27476544 272089299281141168 274706364999812338 :=
  @Gold17Glue.link_of_run 27214400 262144 187 272089299281141168 27476544 274706364999812338 [(2048, 128)] (by decide) (by decide) cert100.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert101 : Checked 27476544 262144 274706364999812338 [(2048, 128)] 27738688 277337910876608417 := ⟨by decide +kernel⟩
private theorem link101 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 27476544 27738688 274706364999812338 277337910876608417 :=
  @Gold17Glue.link_of_run 27476544 262144 187 274706364999812338 27738688 277337910876608417 [(2048, 128)] (by decide) (by decide) cert101.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert102 : Checked 27738688 262144 277337910876608417 [(2048, 128)] 28000832 279949821926626475 := ⟨by decide +kernel⟩
private theorem link102 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 27738688 28000832 277337910876608417 279949821926626475 :=
  @Gold17Glue.link_of_run 27738688 262144 187 277337910876608417 28000832 279949821926626475 [(2048, 128)] (by decide) (by decide) cert102.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert103 : Checked 28000832 262144 279949821926626475 [(2048, 128)] 28262976 282573276825461982 := ⟨by decide +kernel⟩
private theorem link103 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 28000832 28262976 279949821926626475 282573276825461982 :=
  @Gold17Glue.link_of_run 28000832 262144 187 279949821926626475 28262976 282573276825461982 [(2048, 128)] (by decide) (by decide) cert103.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert104 : Checked 28262976 262144 282573276825461982 [(2048, 128)] 28525120 285202785014205976 := ⟨by decide +kernel⟩
private theorem link104 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 28262976 28525120 282573276825461982 285202785014205976 :=
  @Gold17Glue.link_of_run 28262976 262144 187 282573276825461982 28525120 285202785014205976 [(2048, 128)] (by decide) (by decide) cert104.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert105 : Checked 28525120 262144 285202785014205976 [(2048, 128)] 28787264 287814640661672245 := ⟨by decide +kernel⟩
private theorem link105 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 28525120 28787264 285202785014205976 287814640661672245 :=
  @Gold17Glue.link_of_run 28525120 262144 187 285202785014205976 28787264 287814640661672245 [(2048, 128)] (by decide) (by decide) cert105.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert106 : Checked 28787264 262144 287814640661672245 [(2048, 128)] 29049408 290435957697211408 := ⟨by decide +kernel⟩
private theorem link106 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 28787264 29049408 287814640661672245 290435957697211408 :=
  @Gold17Glue.link_of_run 28787264 262144 187 287814640661672245 29049408 290435957697211408 [(2048, 128)] (by decide) (by decide) cert106.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert107 : Checked 29049408 262144 290435957697211408 [(2048, 128)] 29311552 293051091145544543 := ⟨by decide +kernel⟩
private theorem link107 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 29049408 29311552 290435957697211408 293051091145544543 :=
  @Gold17Glue.link_of_run 29049408 262144 187 290435957697211408 29311552 293051091145544543 [(2048, 128)] (by decide) (by decide) cert107.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert108 : Checked 29311552 262144 293051091145544543 [(2048, 128)] 29573696 295663452933351152 := ⟨by decide +kernel⟩
private theorem link108 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 29311552 29573696 293051091145544543 295663452933351152 :=
  @Gold17Glue.link_of_run 29311552 262144 187 293051091145544543 29573696 295663452933351152 [(2048, 128)] (by decide) (by decide) cert108.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert109 : Checked 29573696 262144 295663452933351152 [(2048, 128)] 29835840 298284042584301664 := ⟨by decide +kernel⟩
private theorem link109 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 29573696 29835840 295663452933351152 298284042584301664 :=
  @Gold17Glue.link_of_run 29573696 262144 187 295663452933351152 29835840 298284042584301664 [(2048, 128)] (by decide) (by decide) cert109.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert110 : Checked 29835840 262144 298284042584301664 [(2048, 128)] 30097984 300936615685584694 := ⟨by decide +kernel⟩
private theorem link110 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 29835840 30097984 298284042584301664 300936615685584694 :=
  @Gold17Glue.link_of_run 29835840 262144 187 298284042584301664 30097984 300936615685584694 [(2048, 128)] (by decide) (by decide) cert110.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert111 : Checked 30097984 262144 300936615685584694 [(2048, 128)] 30360128 303568658752301648 := ⟨by decide +kernel⟩
private theorem link111 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 30097984 30360128 300936615685584694 303568658752301648 :=
  @Gold17Glue.link_of_run 30097984 262144 187 300936615685584694 30360128 303568658752301648 [(2048, 128)] (by decide) (by decide) cert111.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert112 : Checked 30360128 262144 303568658752301648 [(2048, 128)] 30622272 306186513304489155 := ⟨by decide +kernel⟩
private theorem link112 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 30360128 30622272 303568658752301648 306186513304489155 :=
  @Gold17Glue.link_of_run 30360128 262144 187 303568658752301648 30622272 306186513304489155 [(2048, 128)] (by decide) (by decide) cert112.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert113 : Checked 30622272 262144 306186513304489155 [(2048, 128)] 30884416 308818768626613220 := ⟨by decide +kernel⟩
private theorem link113 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 30622272 30884416 306186513304489155 308818768626613220 :=
  @Gold17Glue.link_of_run 30622272 262144 187 306186513304489155 30884416 308818768626613220 [(2048, 128)] (by decide) (by decide) cert113.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert114 : Checked 30884416 262144 308818768626613220 [(2048, 128)] 31146560 311424031253710253 := ⟨by decide +kernel⟩
private theorem link114 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 30884416 31146560 308818768626613220 311424031253710253 :=
  @Gold17Glue.link_of_run 30884416 262144 187 308818768626613220 31146560 311424031253710253 [(2048, 128)] (by decide) (by decide) cert114.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert115 : Checked 31146560 262144 311424031253710253 [(2048, 128)] 31408704 314040230341586712 := ⟨by decide +kernel⟩
private theorem link115 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 31146560 31408704 311424031253710253 314040230341586712 :=
  @Gold17Glue.link_of_run 31146560 262144 187 311424031253710253 31408704 314040230341586712 [(2048, 128)] (by decide) (by decide) cert115.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert116 : Checked 31408704 262144 314040230341586712 [(2048, 128)] 31670848 316650960777627866 := ⟨by decide +kernel⟩
private theorem link116 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 31408704 31670848 314040230341586712 316650960777627866 :=
  @Gold17Glue.link_of_run 31408704 262144 187 314040230341586712 31670848 316650960777627866 [(2048, 128)] (by decide) (by decide) cert116.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert117 : Checked 31670848 262144 316650960777627866 [(2048, 128)] 31932992 319274687345958223 := ⟨by decide +kernel⟩
private theorem link117 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 31670848 31932992 316650960777627866 319274687345958223 :=
  @Gold17Glue.link_of_run 31670848 262144 187 316650960777627866 31932992 319274687345958223 [(2048, 128)] (by decide) (by decide) cert117.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert118 : Checked 31932992 262144 319274687345958223 [(2048, 128)] 32195136 321895685356553922 := ⟨by decide +kernel⟩
private theorem link118 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 31932992 32195136 319274687345958223 321895685356553922 :=
  @Gold17Glue.link_of_run 31932992 262144 187 319274687345958223 32195136 321895685356553922 [(2048, 128)] (by decide) (by decide) cert118.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert119 : Checked 32195136 262144 321895685356553922 [(2048, 128)] 32457280 324521377805426678 := ⟨by decide +kernel⟩
private theorem link119 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 32195136 32457280 321895685356553922 324521377805426678 :=
  @Gold17Glue.link_of_run 32195136 262144 187 321895685356553922 32457280 324521377805426678 [(2048, 128)] (by decide) (by decide) cert119.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert120 : Checked 32457280 262144 324521377805426678 [(2048, 128)] 32719424 327149160558255034 := ⟨by decide +kernel⟩
private theorem link120 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 32457280 32719424 324521377805426678 327149160558255034 :=
  @Gold17Glue.link_of_run 32457280 262144 187 324521377805426678 32719424 327149160558255034 [(2048, 128)] (by decide) (by decide) cert120.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert121 : Checked 32719424 262144 327149160558255034 [(2048, 128)] 32981568 329771932400702973 := ⟨by decide +kernel⟩
private theorem link121 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 32719424 32981568 327149160558255034 329771932400702973 :=
  @Gold17Glue.link_of_run 32719424 262144 187 327149160558255034 32981568 329771932400702973 [(2048, 128)] (by decide) (by decide) cert121.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert122 : Checked 32981568 262144 329771932400702973 [(2048, 128)] 33243712 332387077031901024 := ⟨by decide +kernel⟩
private theorem link122 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 32981568 33243712 329771932400702973 332387077031901024 :=
  @Gold17Glue.link_of_run 32981568 262144 187 329771932400702973 33243712 332387077031901024 [(2048, 128)] (by decide) (by decide) cert122.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert123 : Checked 33243712 262144 332387077031901024 [(2048, 128)] 33505856 335021772661948101 := ⟨by decide +kernel⟩
private theorem link123 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 33243712 33505856 332387077031901024 335021772661948101 :=
  @Gold17Glue.link_of_run 33243712 262144 187 332387077031901024 33505856 335021772661948101 [(2048, 128)] (by decide) (by decide) cert123.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert124 : Checked 33505856 262144 335021772661948101 [(2048, 128)] 33768000 337639290712467044 := ⟨by decide +kernel⟩
private theorem link124 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 33505856 33768000 335021772661948101 337639290712467044 :=
  @Gold17Glue.link_of_run 33505856 262144 187 335021772661948101 33768000 337639290712467044 [(2048, 128)] (by decide) (by decide) cert124.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert125 : Checked 33768000 262144 337639290712467044 [(2048, 128)] 34030144 340252428496452311 := ⟨by decide +kernel⟩
private theorem link125 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 33768000 34030144 337639290712467044 340252428496452311 :=
  @Gold17Glue.link_of_run 33768000 262144 187 337639290712467044 34030144 340252428496452311 [(2048, 128)] (by decide) (by decide) cert125.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert126 : Checked 34030144 262144 340252428496452311 [(2048, 128)] 34292288 342855107949726013 := ⟨by decide +kernel⟩
private theorem link126 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 34030144 34292288 340252428496452311 342855107949726013 :=
  @Gold17Glue.link_of_run 34030144 262144 187 340252428496452311 34292288 342855107949726013 [(2048, 128)] (by decide) (by decide) cert126.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert127 : Checked 34292288 262144 342855107949726013 [(2048, 128)] 34554432 345469696494933941 := ⟨by decide +kernel⟩
private theorem link127 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 34292288 34554432 342855107949726013 345469696494933941 :=
  @Gold17Glue.link_of_run 34292288 262144 187 342855107949726013 34554432 345469696494933941 [(2048, 128)] (by decide) (by decide) cert127.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert128 : Checked 34554432 262144 345469696494933941 [(2048, 93), (1024, 2), (2048, 1), (1024, 41), (2048, 12), (1024, 1)] 34816576 348078482022464099 := ⟨by decide +kernel⟩
private theorem link128 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 34554432 34816576 345469696494933941 348078482022464099 :=
  @Gold17Glue.link_of_run 34554432 262144 187 345469696494933941 34816576 348078482022464099 [(2048, 93), (1024, 2), (2048, 1), (1024, 41), (2048, 12), (1024, 1)] (by decide) (by decide) cert128.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert129 : Checked 34816576 262144 348078482022464099 [(2048, 5), (1024, 38), (2048, 94), (1024, 1), (2048, 1), (1024, 1), (2048, 1), (1024, 5), (2048, 1), (1024, 7)] 35078720 350697255041104771 := ⟨by decide +kernel⟩
private theorem link129 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 34816576 35078720 348078482022464099 350697255041104771 :=
  @Gold17Glue.link_of_run 34816576 262144 187 348078482022464099 35078720 350697255041104771 [(2048, 5), (1024, 38), (2048, 94), (1024, 1), (2048, 1), (1024, 1), (2048, 1), (1024, 5), (2048, 1), (1024, 7)] (by decide) (by decide) cert129.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert130 : Checked 35078720 262144 350697255041104771 [(2048, 1), (1024, 8), (2048, 1), (1024, 14), (2048, 7), (1024, 5), (2048, 1), (1024, 24), (2048, 13), (1024, 6), (2048, 2), (1024, 20), (2048, 1), (1024, 3), (2048, 1), (1024, 2), (2048, 43), (1024, 1), (2048, 16), (1024, 1)] 35340864 353323586501718171 := ⟨by decide +kernel⟩
private theorem link130 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 35078720 35340864 350697255041104771 353323586501718171 :=
  @Gold17Glue.link_of_run 35078720 262144 187 350697255041104771 35340864 353323586501718171 [(2048, 1), (1024, 8), (2048, 1), (1024, 14), (2048, 7), (1024, 5), (2048, 1), (1024, 24), (2048, 13), (1024, 6), (2048, 2), (1024, 20), (2048, 1), (1024, 3), (2048, 1), (1024, 2), (2048, 43), (1024, 1), (2048, 16), (1024, 1)] (by decide) (by decide) cert130.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert131 : Checked 35340864 262144 353323586501718171 [(2048, 14), (1024, 1), (2048, 2), (1024, 4), (2048, 1), (1024, 1), (2048, 108)] 35603008 355942171280587563 := ⟨by decide +kernel⟩
private theorem link131 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 35340864 35603008 353323586501718171 355942171280587563 :=
  @Gold17Glue.link_of_run 35340864 262144 187 353323586501718171 35603008 355942171280587563 [(2048, 14), (1024, 1), (2048, 2), (1024, 4), (2048, 1), (1024, 1), (2048, 108)] (by decide) (by decide) cert131.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert132 : Checked 35603008 262144 355942171280587563 [(2048, 14), (1024, 1), (2048, 42), (1024, 1), (2048, 71)] 35865152 358566734701410523 := ⟨by decide +kernel⟩
private theorem link132 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 35603008 35865152 355942171280587563 358566734701410523 :=
  @Gold17Glue.link_of_run 35603008 262144 187 355942171280587563 35865152 358566734701410523 [(2048, 14), (1024, 1), (2048, 42), (1024, 1), (2048, 71)] (by decide) (by decide) cert132.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert133 : Checked 35865152 262144 358566734701410523 [(2048, 19), (1024, 23), (2048, 2), (1024, 1), (2048, 8), (1024, 3), (2048, 1), (1024, 37), (2048, 1), (1024, 1), (2048, 64), (1024, 1)] 36127296 361188054265760659 := ⟨by decide +kernel⟩
private theorem link133 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 35865152 36127296 358566734701410523 361188054265760659 :=
  @Gold17Glue.link_of_run 35865152 262144 187 358566734701410523 36127296 361188054265760659 [(2048, 19), (1024, 23), (2048, 2), (1024, 1), (2048, 8), (1024, 3), (2048, 1), (1024, 37), (2048, 1), (1024, 1), (2048, 64), (1024, 1)] (by decide) (by decide) cert133.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert134 : Checked 36127296 262144 361188054265760659 [(2048, 29), (1024, 8), (2048, 1), (1024, 1), (2048, 1), (1024, 27), (2048, 1), (1024, 1), (2048, 3), (1024, 6), (2048, 1), (1024, 3), (2048, 69)] 36389440 363814992434721551 := ⟨by decide +kernel⟩
private theorem link134 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 36127296 36389440 361188054265760659 363814992434721551 :=
  @Gold17Glue.link_of_run 36127296 262144 187 361188054265760659 36389440 363814992434721551 [(2048, 29), (1024, 8), (2048, 1), (1024, 1), (2048, 1), (1024, 27), (2048, 1), (1024, 1), (2048, 3), (1024, 6), (2048, 1), (1024, 3), (2048, 69)] (by decide) (by decide) cert134.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert135 : Checked 36389440 262144 363814992434721551 [(2048, 128)] 36651584 366431697399998533 := ⟨by decide +kernel⟩
private theorem link135 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 36389440 36651584 363814992434721551 366431697399998533 :=
  @Gold17Glue.link_of_run 36389440 262144 187 363814992434721551 36651584 366431697399998533 [(2048, 128)] (by decide) (by decide) cert135.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert136 : Checked 36651584 262144 366431697399998533 [(2048, 32), (1024, 2), (2048, 2), (1024, 1), (2048, 1), (1024, 6), (2048, 2), (1024, 16), (2048, 41), (1024, 8), (2048, 15), (1024, 2), (2048, 5), (1024, 18), (512, 12), (256, 4)] 36913728 369027524962094905 := ⟨by decide +kernel⟩
private theorem link136 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 36651584 36913728 366431697399998533 369027524962094905 :=
  @Gold17Glue.link_of_run 36651584 262144 187 366431697399998533 36913728 369027524962094905 [(2048, 32), (1024, 2), (2048, 2), (1024, 1), (2048, 1), (1024, 6), (2048, 2), (1024, 16), (2048, 41), (1024, 8), (2048, 15), (1024, 2), (2048, 5), (1024, 18), (512, 12), (256, 4)] (by decide) (by decide) cert136.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert137 : Checked 36913728 262144 369027524962094905 [(256, 5), (512, 1), (256, 6), (128, 1), (256, 4), (512, 53), (1024, 4), (512, 6), (1024, 1), (512, 32), (1024, 124), (2048, 1), (1024, 5), (2048, 35), (128, 1)] 37175872 371674082588188107 := ⟨by decide +kernel⟩
private theorem link137 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 36913728 37175872 369027524962094905 371674082588188107 :=
  @Gold17Glue.link_of_run 36913728 262144 187 369027524962094905 37175872 371674082588188107 [(256, 5), (512, 1), (256, 6), (128, 1), (256, 4), (512, 53), (1024, 4), (512, 6), (1024, 1), (512, 32), (1024, 124), (2048, 1), (1024, 5), (2048, 35), (128, 1)] (by decide) (by decide) cert137.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert138 : Checked 37175872 262144 371674082588188107 [(2048, 41), (1024, 1), (2048, 2), (1024, 1), (2048, 3), (1024, 5), (2048, 7), (1024, 1), (2048, 1), (1024, 15), (2048, 4), (1024, 2), (2048, 1), (1024, 16), (2048, 1), (1024, 15), (2048, 7), (1024, 1), (2048, 5), (1024, 1), (2048, 27)] 37438016 374285969956054321 := ⟨by decide +kernel⟩
private theorem link138 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 37175872 37438016 371674082588188107 374285969956054321 :=
  @Gold17Glue.link_of_run 37175872 262144 187 371674082588188107 37438016 374285969956054321 [(2048, 41), (1024, 1), (2048, 2), (1024, 1), (2048, 3), (1024, 5), (2048, 7), (1024, 1), (2048, 1), (1024, 15), (2048, 4), (1024, 2), (2048, 1), (1024, 16), (2048, 1), (1024, 15), (2048, 7), (1024, 1), (2048, 5), (1024, 1), (2048, 27)] (by decide) (by decide) cert138.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert139 : Checked 37438016 262144 374285969956054321 [(1024, 44), (2048, 106)] 37700160 376913207279674284 := ⟨by decide +kernel⟩
private theorem link139 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 37438016 37700160 374285969956054321 376913207279674284 :=
  @Gold17Glue.link_of_run 37438016 262144 187 374285969956054321 37700160 376913207279674284 [(1024, 44), (2048, 106)] (by decide) (by decide) cert139.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert140 : Checked 37700160 262144 376913207279674284 [(2048, 58), (1024, 7), (2048, 1), (1024, 3), (2048, 18), (1024, 1), (2048, 4), (1024, 27), (2048, 2), (1024, 1), (2048, 2), (1024, 13), (2048, 1), (1024, 6), (2048, 2), (1024, 22)] 37962304 379525614450088634 := ⟨by decide +kernel⟩
private theorem link140 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 37700160 37962304 376913207279674284 379525614450088634 :=
  @Gold17Glue.link_of_run 37700160 262144 187 376913207279674284 37962304 379525614450088634 [(2048, 58), (1024, 7), (2048, 1), (1024, 3), (2048, 18), (1024, 1), (2048, 4), (1024, 27), (2048, 2), (1024, 1), (2048, 2), (1024, 13), (2048, 1), (1024, 6), (2048, 2), (1024, 22)] (by decide) (by decide) cert140.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert141 : Checked 37962304 262144 379525614450088634 [(1024, 98), (2048, 1), (1024, 1), (2048, 1), (1024, 2), (2048, 14), (1024, 2), (2048, 6), (1024, 1), (2048, 54)] 38224448 382157908309161200 := ⟨by decide +kernel⟩
private theorem link141 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 37962304 38224448 379525614450088634 382157908309161200 :=
  @Gold17Glue.link_of_run 37962304 262144 187 379525614450088634 38224448 382157908309161200 [(1024, 98), (2048, 1), (1024, 1), (2048, 1), (1024, 2), (2048, 14), (1024, 2), (2048, 6), (1024, 1), (2048, 54)] (by decide) (by decide) cert141.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert142 : Checked 38224448 262144 382157908309161200 [(2048, 128)] 38486592 384787217002022788 := ⟨by decide +kernel⟩
private theorem link142 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 38224448 38486592 382157908309161200 384787217002022788 :=
  @Gold17Glue.link_of_run 38224448 262144 187 382157908309161200 38486592 384787217002022788 [(2048, 128)] (by decide) (by decide) cert142.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert143 : Checked 38486592 262144 384787217002022788 [(2048, 128)] 38748736 387412139248481335 := ⟨by decide +kernel⟩
private theorem link143 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 38486592 38748736 384787217002022788 387412139248481335 :=
  @Gold17Glue.link_of_run 38486592 262144 187 384787217002022788 38748736 387412139248481335 [(2048, 128)] (by decide) (by decide) cert143.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert144 : Checked 38748736 262144 387412139248481335 [(2048, 128)] 39010880 390039298173971477 := ⟨by decide +kernel⟩
private theorem link144 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 38748736 39010880 387412139248481335 390039298173971477 :=
  @Gold17Glue.link_of_run 38748736 262144 187 387412139248481335 39010880 390039298173971477 [(2048, 128)] (by decide) (by decide) cert144.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert145 : Checked 39010880 262144 390039298173971477 [(2048, 128)] 39273024 392662748547694130 := ⟨by decide +kernel⟩
private theorem link145 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 39010880 39273024 390039298173971477 392662748547694130 :=
  @Gold17Glue.link_of_run 39010880 262144 187 390039298173971477 39273024 392662748547694130 [(2048, 128)] (by decide) (by decide) cert145.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert146 : Checked 39273024 262144 392662748547694130 [(2048, 128)] 39535168 395305387762309837 := ⟨by decide +kernel⟩
private theorem link146 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 39273024 39535168 392662748547694130 395305387762309837 :=
  @Gold17Glue.link_of_run 39273024 262144 187 392662748547694130 39535168 395305387762309837 [(2048, 128)] (by decide) (by decide) cert146.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert147 : Checked 39535168 262144 395305387762309837 [(2048, 128)] 39797312 397933108754584055 := ⟨by decide +kernel⟩
private theorem link147 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 39535168 39797312 395305387762309837 397933108754584055 :=
  @Gold17Glue.link_of_run 39535168 262144 187 395305387762309837 39797312 397933108754584055 [(2048, 128)] (by decide) (by decide) cert147.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert148 : Checked 39797312 262144 397933108754584055 [(2048, 99), (4096, 14), (2048, 1)] 40059456 400536089982321948 := ⟨by decide +kernel⟩
private theorem link148 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 39797312 40059456 397933108754584055 400536089982321948 :=
  @Gold17Glue.link_of_run 39797312 262144 187 397933108754584055 40059456 400536089982321948 [(2048, 99), (4096, 14), (2048, 1)] (by decide) (by decide) cert148.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert149 : Checked 40059456 262144 400536089982321948 [(4096, 64)] 40321600 403171383995226068 := ⟨by decide +kernel⟩
private theorem link149 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 40059456 40321600 400536089982321948 403171383995226068 :=
  @Gold17Glue.link_of_run 40059456 262144 187 400536089982321948 40321600 403171383995226068 [(4096, 64)] (by decide) (by decide) cert149.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert150 : Checked 40321600 262144 403171383995226068 [(4096, 64)] 40583744 405781380403120431 := ⟨by decide +kernel⟩
private theorem link150 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 40321600 40583744 403171383995226068 405781380403120431 :=
  @Gold17Glue.link_of_run 40321600 262144 187 403171383995226068 40583744 405781380403120431 [(4096, 64)] (by decide) (by decide) cert150.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert151 : Checked 40583744 262144 405781380403120431 [(4096, 64)] 40845888 408421955109000430 := ⟨by decide +kernel⟩
private theorem link151 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 40583744 40845888 405781380403120431 408421955109000430 :=
  @Gold17Glue.link_of_run 40583744 262144 187 405781380403120431 40845888 408421955109000430 [(4096, 64)] (by decide) (by decide) cert151.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert152 : Checked 40845888 262144 408421955109000430 [(4096, 64)] 41108032 411030719242605676 := ⟨by decide +kernel⟩
private theorem link152 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 40845888 41108032 408421955109000430 411030719242605676 :=
  @Gold17Glue.link_of_run 40845888 262144 187 408421955109000430 41108032 411030719242605676 [(4096, 64)] (by decide) (by decide) cert152.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert153 : Checked 41108032 262144 411030719242605676 [(4096, 64)] 41370176 413648320459483729 := ⟨by decide +kernel⟩
private theorem link153 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 41108032 41370176 411030719242605676 413648320459483729 :=
  @Gold17Glue.link_of_run 41108032 262144 187 411030719242605676 41370176 413648320459483729 [(4096, 64)] (by decide) (by decide) cert153.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert154 : Checked 41370176 262144 413648320459483729 [(4096, 64)] 41632320 416250202382995386 := ⟨by decide +kernel⟩
private theorem link154 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 41370176 41632320 413648320459483729 416250202382995386 :=
  @Gold17Glue.link_of_run 41370176 262144 187 413648320459483729 41632320 416250202382995386 [(4096, 64)] (by decide) (by decide) cert154.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert155 : Checked 41632320 262144 416250202382995386 [(4096, 64)] 41894464 418884605472647459 := ⟨by decide +kernel⟩
private theorem link155 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 41632320 41894464 416250202382995386 418884605472647459 :=
  @Gold17Glue.link_of_run 41632320 262144 187 416250202382995386 41894464 418884605472647459 [(4096, 64)] (by decide) (by decide) cert155.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert156 : Checked 41894464 262144 418884605472647459 [(4096, 33), (2048, 2), (4096, 8), (2048, 3), (4096, 1), (2048, 2), (4096, 8), (2048, 1), (4096, 2), (2048, 6), (4096, 5)] 42156608 421491865183632700 := ⟨by decide +kernel⟩
private theorem link156 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 41894464 42156608 418884605472647459 421491865183632700 :=
  @Gold17Glue.link_of_run 41894464 262144 187 418884605472647459 42156608 421491865183632700 [(4096, 33), (2048, 2), (4096, 8), (2048, 3), (4096, 1), (2048, 2), (4096, 8), (2048, 1), (4096, 2), (2048, 6), (4096, 5)] (by decide) (by decide) cert156.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert157 : Checked 42156608 262144 421491865183632700 [(4096, 64)] 42418752 424123750330497732 := ⟨by decide +kernel⟩
private theorem link157 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 42156608 42418752 421491865183632700 424123750330497732 :=
  @Gold17Glue.link_of_run 42156608 262144 187 421491865183632700 42418752 424123750330497732 [(4096, 64)] (by decide) (by decide) cert157.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert158 : Checked 42418752 262144 424123750330497732 [(4096, 64)] 42680896 426745671809679057 := ⟨by decide +kernel⟩
private theorem link158 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 42418752 42680896 424123750330497732 426745671809679057 :=
  @Gold17Glue.link_of_run 42418752 262144 187 424123750330497732 42680896 426745671809679057 [(4096, 64)] (by decide) (by decide) cert158.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert159 : Checked 42680896 262144 426745671809679057 [(4096, 64)] 42943040 429355857687678262 := ⟨by decide +kernel⟩
private theorem link159 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 42680896 42943040 426745671809679057 429355857687678262 :=
  @Gold17Glue.link_of_run 42680896 262144 187 426745671809679057 42943040 429355857687678262 [(4096, 64)] (by decide) (by decide) cert159.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert160 : Checked 42943040 262144 429355857687678262 [(4096, 8), (2048, 1), (4096, 2), (2048, 1), (4096, 5), (2048, 37), (4096, 9), (2048, 2), (4096, 5), (2048, 1), (4096, 1), (2048, 4), (4096, 11)] 43205184 431972930230477033 := ⟨by decide +kernel⟩
private theorem link160 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 42943040 43205184 429355857687678262 431972930230477033 :=
  @Gold17Glue.link_of_run 42943040 262144 187 429355857687678262 43205184 431972930230477033 [(4096, 8), (2048, 1), (4096, 2), (2048, 1), (4096, 5), (2048, 37), (4096, 9), (2048, 2), (4096, 5), (2048, 1), (4096, 1), (2048, 4), (4096, 11)] (by decide) (by decide) cert160.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert161 : Checked 43205184 262144 431972930230477033 [(4096, 15), (2048, 20), (4096, 1), (2048, 19), (4096, 5), (2048, 2), (4096, 9), (2048, 1), (4096, 5), (2048, 1), (4096, 1), (2048, 1), (4096, 6)] 43467328 434595125734667578 := ⟨by decide +kernel⟩
private theorem link161 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 43205184 43467328 431972930230477033 434595125734667578 :=
  @Gold17Glue.link_of_run 43205184 262144 187 431972930230477033 43467328 434595125734667578 [(4096, 15), (2048, 20), (4096, 1), (2048, 19), (4096, 5), (2048, 2), (4096, 9), (2048, 1), (4096, 5), (2048, 1), (4096, 1), (2048, 1), (4096, 6)] (by decide) (by decide) cert161.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert162 : Checked 43467328 262144 434595125734667578 [(4096, 48), (2048, 11), (4096, 1), (2048, 19)] 43729472 437208190784730671 := ⟨by decide +kernel⟩
private theorem link162 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 43467328 43729472 434595125734667578 437208190784730671 :=
  @Gold17Glue.link_of_run 43467328 262144 187 434595125734667578 43729472 437208190784730671 [(4096, 48), (2048, 11), (4096, 1), (2048, 19)] (by decide) (by decide) cert162.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert163 : Checked 43729472 262144 437208190784730671 [(2048, 115), (4096, 6), (2048, 1)] 43991616 439837109443277110 := ⟨by decide +kernel⟩
private theorem link163 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 43729472 43991616 437208190784730671 439837109443277110 :=
  @Gold17Glue.link_of_run 43729472 262144 187 437208190784730671 43991616 439837109443277110 [(2048, 115), (4096, 6), (2048, 1)] (by decide) (by decide) cert163.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert164 : Checked 43991616 262144 439837109443277110 [(4096, 9), (2048, 6), (4096, 12), (2048, 80)] 44253760 442445617055978970 := ⟨by decide +kernel⟩
private theorem link164 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 43991616 44253760 439837109443277110 442445617055978970 :=
  @Gold17Glue.link_of_run 43991616 262144 187 439837109443277110 44253760 442445617055978970 [(4096, 9), (2048, 6), (4096, 12), (2048, 80)] (by decide) (by decide) cert164.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert165 : Checked 44253760 262144 442445617055978970 [(2048, 15), (4096, 8), (2048, 97)] 44515904 445067151224239016 := ⟨by decide +kernel⟩
private theorem link165 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 44253760 44515904 442445617055978970 445067151224239016 :=
  @Gold17Glue.link_of_run 44253760 262144 187 442445617055978970 44515904 445067151224239016 [(2048, 15), (4096, 8), (2048, 97)] (by decide) (by decide) cert165.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert166 : Checked 44515904 262144 445067151224239016 [(2048, 37), (4096, 11), (2048, 1), (4096, 8), (2048, 5), (4096, 23), (2048, 1)] 44778048 447708761465777812 := ⟨by decide +kernel⟩
private theorem link166 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 44515904 44778048 445067151224239016 447708761465777812 :=
  @Gold17Glue.link_of_run 44515904 262144 187 445067151224239016 44778048 447708761465777812 [(2048, 37), (4096, 11), (2048, 1), (4096, 8), (2048, 5), (4096, 23), (2048, 1)] (by decide) (by decide) cert166.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert167 : Checked 44778048 262144 447708761465777812 [(4096, 64)] 45040192 450318475552471102 := ⟨by decide +kernel⟩
private theorem link167 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 44778048 45040192 447708761465777812 450318475552471102 :=
  @Gold17Glue.link_of_run 44778048 262144 187 447708761465777812 45040192 450318475552471102 [(4096, 64)] (by decide) (by decide) cert167.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert168 : Checked 45040192 262144 450318475552471102 [(4096, 64)] 45302336 452953903359686583 := ⟨by decide +kernel⟩
private theorem link168 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 45040192 45302336 450318475552471102 452953903359686583 :=
  @Gold17Glue.link_of_run 45040192 262144 187 450318475552471102 45302336 452953903359686583 [(4096, 64)] (by decide) (by decide) cert168.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert169 : Checked 45302336 262144 452953903359686583 [(4096, 64)] 45564480 455591429739007144 := ⟨by decide +kernel⟩
private theorem link169 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 45302336 45564480 452953903359686583 455591429739007144 :=
  @Gold17Glue.link_of_run 45302336 262144 187 452953903359686583 45564480 455591429739007144 [(4096, 64)] (by decide) (by decide) cert169.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert170 : Checked 45564480 262144 455591429739007144 [(4096, 64)] 45826624 458211650049571706 := ⟨by decide +kernel⟩
private theorem link170 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 45564480 45826624 455591429739007144 458211650049571706 :=
  @Gold17Glue.link_of_run 45564480 262144 187 455591429739007144 45826624 458211650049571706 [(4096, 64)] (by decide) (by decide) cert170.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert171 : Checked 45826624 262144 458211650049571706 [(4096, 64)] 46088768 460840484155680473 := ⟨by decide +kernel⟩
private theorem link171 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 45826624 46088768 458211650049571706 460840484155680473 :=
  @Gold17Glue.link_of_run 45826624 262144 187 458211650049571706 46088768 460840484155680473 [(4096, 64)] (by decide) (by decide) cert171.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert172 : Checked 46088768 262144 460840484155680473 [(4096, 64)] 46350912 463448988472637604 := ⟨by decide +kernel⟩
private theorem link172 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 46088768 46350912 460840484155680473 463448988472637604 :=
  @Gold17Glue.link_of_run 46088768 262144 187 460840484155680473 46350912 463448988472637604 [(4096, 64)] (by decide) (by decide) cert172.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert173 : Checked 46350912 262144 463448988472637604 [(4096, 64)] 46613056 466072628468338896 := ⟨by decide +kernel⟩
private theorem link173 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 46350912 46613056 463448988472637604 466072628468338896 :=
  @Gold17Glue.link_of_run 46350912 262144 187 463448988472637604 46613056 466072628468338896 [(4096, 64)] (by decide) (by decide) cert173.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert174 : Checked 46613056 262144 466072628468338896 [(4096, 64)] 46875200 468697633124866463 := ⟨by decide +kernel⟩
private theorem link174 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 46613056 46875200 466072628468338896 468697633124866463 :=
  @Gold17Glue.link_of_run 46613056 262144 187 466072628468338896 46875200 468697633124866463 [(4096, 64)] (by decide) (by decide) cert174.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert175 : Checked 46875200 262144 468697633124866463 [(4096, 64)] 47137344 471315166420641782 := ⟨by decide +kernel⟩
private theorem link175 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 46875200 47137344 468697633124866463 471315166420641782 :=
  @Gold17Glue.link_of_run 46875200 262144 187 468697633124866463 47137344 471315166420641782 [(4096, 64)] (by decide) (by decide) cert175.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert176 : Checked 47137344 262144 471315166420641782 [(4096, 64)] 47399488 473937941513149737 := ⟨by decide +kernel⟩
private theorem link176 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 47137344 47399488 471315166420641782 473937941513149737 :=
  @Gold17Glue.link_of_run 47137344 262144 187 471315166420641782 47399488 473937941513149737 [(4096, 64)] (by decide) (by decide) cert176.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert177 : Checked 47399488 262144 473937941513149737 [(4096, 64)] 47661632 476548986343907437 := ⟨by decide +kernel⟩
private theorem link177 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 47399488 47661632 473937941513149737 476548986343907437 :=
  @Gold17Glue.link_of_run 47399488 262144 187 473937941513149737 47661632 476548986343907437 [(4096, 64)] (by decide) (by decide) cert177.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert178 : Checked 47661632 262144 476548986343907437 [(4096, 64)] 47923776 479174814398561187 := ⟨by decide +kernel⟩
private theorem link178 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 47661632 47923776 476548986343907437 479174814398561187 :=
  @Gold17Glue.link_of_run 47661632 262144 187 476548986343907437 47923776 479174814398561187 [(4096, 64)] (by decide) (by decide) cert178.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert179 : Checked 47923776 262144 479174814398561187 [(4096, 64)] 48185920 481778991505590602 := ⟨by decide +kernel⟩
private theorem link179 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 47923776 48185920 479174814398561187 481778991505590602 :=
  @Gold17Glue.link_of_run 47923776 262144 187 479174814398561187 48185920 481778991505590602 [(4096, 64)] (by decide) (by decide) cert179.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert180 : Checked 48185920 262144 481778991505590602 [(4096, 16), (2048, 2), (4096, 47)] 48448064 484392461180357131 := ⟨by decide +kernel⟩
private theorem link180 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 48185920 48448064 481778991505590602 484392461180357131 :=
  @Gold17Glue.link_of_run 48185920 262144 187 481778991505590602 48448064 484392461180357131 [(4096, 16), (2048, 2), (4096, 47)] (by decide) (by decide) cert180.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert181 : Checked 48448064 262144 484392461180357131 [(4096, 2), (2048, 3), (4096, 27), (2048, 2), (4096, 17), (2048, 6), (4096, 12), (2048, 1)] 48710208 487013809160995266 := ⟨by decide +kernel⟩
private theorem link181 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 48448064 48710208 484392461180357131 487013809160995266 :=
  @Gold17Glue.link_of_run 48448064 262144 187 484392461180357131 48710208 487013809160995266 [(4096, 2), (2048, 3), (4096, 27), (2048, 2), (4096, 17), (2048, 6), (4096, 12), (2048, 1)] (by decide) (by decide) cert181.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert182 : Checked 48710208 262144 487013809160995266 [(4096, 3), (2048, 47), (4096, 7), (2048, 16), (4096, 4), (2048, 1), (4096, 1), (2048, 17), (4096, 1), (2048, 2), (4096, 2), (2048, 4), (4096, 2), (2048, 1)] 48972352 489632594163022729 := ⟨by decide +kernel⟩
private theorem link182 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 48710208 48972352 487013809160995266 489632594163022729 :=
  @Gold17Glue.link_of_run 48710208 262144 187 487013809160995266 48972352 489632594163022729 [(4096, 3), (2048, 47), (4096, 7), (2048, 16), (4096, 4), (2048, 1), (4096, 1), (2048, 17), (4096, 1), (2048, 2), (4096, 2), (2048, 4), (4096, 2), (2048, 1)] (by decide) (by decide) cert182.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert183 : Checked 48972352 262144 489632594163022729 [(2048, 7), (4096, 1), (2048, 2), (4096, 1), (2048, 100), (4096, 7), (2048, 1)] 49234496 492258016045767902 := ⟨by decide +kernel⟩
private theorem link183 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 48972352 49234496 489632594163022729 492258016045767902 :=
  @Gold17Glue.link_of_run 48972352 262144 187 489632594163022729 49234496 492258016045767902 [(2048, 7), (4096, 1), (2048, 2), (4096, 1), (2048, 100), (4096, 7), (2048, 1)] (by decide) (by decide) cert183.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert184 : Checked 49234496 262144 492258016045767902 [(4096, 17), (2048, 11), (4096, 2), (2048, 1), (4096, 1), (2048, 4), (4096, 36)] 49496640 494891134055027612 := ⟨by decide +kernel⟩
private theorem link184 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 49234496 49496640 492258016045767902 494891134055027612 :=
  @Gold17Glue.link_of_run 49234496 262144 187 492258016045767902 49496640 494891134055027612 [(4096, 17), (2048, 11), (4096, 2), (2048, 1), (4096, 1), (2048, 4), (4096, 36)] (by decide) (by decide) cert184.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert185 : Checked 49496640 262144 494891134055027612 [(4096, 64)] 49758784 497521316077931207 := ⟨by decide +kernel⟩
private theorem link185 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 49496640 49758784 494891134055027612 497521316077931207 :=
  @Gold17Glue.link_of_run 49496640 262144 187 494891134055027612 49758784 497521316077931207 [(4096, 64)] (by decide) (by decide) cert185.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert186 : Checked 49758784 262144 497521316077931207 [(4096, 64)] 50020928 500140226893067607 := ⟨by decide +kernel⟩
private theorem link186 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 49758784 50020928 497521316077931207 500140226893067607 :=
  @Gold17Glue.link_of_run 49758784 262144 187 497521316077931207 50020928 500140226893067607 [(4096, 64)] (by decide) (by decide) cert186.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert187 : Checked 50020928 262144 500140226893067607 [(4096, 64)] 50283072 502757429932222926 := ⟨by decide +kernel⟩
private theorem link187 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 50020928 50283072 500140226893067607 502757429932222926 :=
  @Gold17Glue.link_of_run 50020928 262144 187 500140226893067607 50283072 502757429932222926 [(4096, 64)] (by decide) (by decide) cert187.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert188 : Checked 50283072 262144 502757429932222926 [(4096, 64)] 50545216 505382496844359826 := ⟨by decide +kernel⟩
private theorem link188 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 50283072 50545216 502757429932222926 505382496844359826 :=
  @Gold17Glue.link_of_run 50283072 262144 187 502757429932222926 50545216 505382496844359826 [(4096, 64)] (by decide) (by decide) cert188.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert189 : Checked 50545216 262144 505382496844359826 [(4096, 64)] 50807360 508006556679003717 := ⟨by decide +kernel⟩
private theorem link189 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 50545216 50807360 505382496844359826 508006556679003717 :=
  @Gold17Glue.link_of_run 50545216 262144 187 505382496844359826 50807360 508006556679003717 [(4096, 64)] (by decide) (by decide) cert189.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert190 : Checked 50807360 262144 508006556679003717 [(4096, 64)] 51069504 510617359204245896 := ⟨by decide +kernel⟩
private theorem link190 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 50807360 51069504 508006556679003717 510617359204245896 :=
  @Gold17Glue.link_of_run 50807360 262144 187 508006556679003717 51069504 510617359204245896 [(4096, 64)] (by decide) (by decide) cert190.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert191 : Checked 51069504 262144 510617359204245896 [(4096, 64)] 51331648 513238326434445430 := ⟨by decide +kernel⟩
private theorem link191 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 51069504 51331648 510617359204245896 513238326434445430 :=
  @Gold17Glue.link_of_run 51069504 262144 187 510617359204245896 51331648 513238326434445430 [(4096, 64)] (by decide) (by decide) cert191.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert192 : Checked 51331648 262144 513238326434445430 [(4096, 64)] 51593792 515871056821498956 := ⟨by decide +kernel⟩
private theorem link192 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 51331648 51593792 513238326434445430 515871056821498956 :=
  @Gold17Glue.link_of_run 51331648 262144 187 513238326434445430 51593792 515871056821498956 [(4096, 64)] (by decide) (by decide) cert192.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert193 : Checked 51593792 262144 515871056821498956 [(4096, 64)] 51855936 518500635071282668 := ⟨by decide +kernel⟩
private theorem link193 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 51593792 51855936 515871056821498956 518500635071282668 :=
  @Gold17Glue.link_of_run 51593792 262144 187 515871056821498956 51855936 518500635071282668 [(4096, 64)] (by decide) (by decide) cert193.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert194 : Checked 51855936 262144 518500635071282668 [(4096, 64)] 52118080 521119412158808842 := ⟨by decide +kernel⟩
private theorem link194 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 51855936 52118080 518500635071282668 521119412158808842 :=
  @Gold17Glue.link_of_run 51855936 262144 187 518500635071282668 52118080 521119412158808842 [(4096, 64)] (by decide) (by decide) cert194.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert195 : Checked 52118080 262144 521119412158808842 [(4096, 64)] 52380224 523731822290432466 := ⟨by decide +kernel⟩
private theorem link195 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 52118080 52380224 521119412158808842 523731822290432466 :=
  @Gold17Glue.link_of_run 52118080 262144 187 521119412158808842 52380224 523731822290432466 [(4096, 64)] (by decide) (by decide) cert195.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert196 : Checked 52380224 262144 523731822290432466 [(4096, 64)] 52642368 526359545590937463 := ⟨by decide +kernel⟩
private theorem link196 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 52380224 52642368 523731822290432466 526359545590937463 :=
  @Gold17Glue.link_of_run 52380224 262144 187 523731822290432466 52642368 526359545590937463 [(4096, 64)] (by decide) (by decide) cert196.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert197 : Checked 52642368 262144 526359545590937463 [(4096, 64)] 52904512 528976268992461772 := ⟨by decide +kernel⟩
private theorem link197 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 52642368 52904512 526359545590937463 528976268992461772 :=
  @Gold17Glue.link_of_run 52642368 262144 187 526359545590937463 52904512 528976268992461772 [(4096, 64)] (by decide) (by decide) cert197.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert198 : Checked 52904512 262144 528976268992461772 [(4096, 64)] 53166656 531602792579516464 := ⟨by decide +kernel⟩
private theorem link198 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 52904512 53166656 528976268992461772 531602792579516464 :=
  @Gold17Glue.link_of_run 52904512 262144 187 528976268992461772 53166656 531602792579516464 [(4096, 64)] (by decide) (by decide) cert198.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert199 : Checked 53166656 262144 531602792579516464 [(4096, 64)] 53428800 534223104912286347 := ⟨by decide +kernel⟩
private theorem link199 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 53166656 53428800 531602792579516464 534223104912286347 :=
  @Gold17Glue.link_of_run 53166656 262144 187 531602792579516464 53428800 534223104912286347 [(4096, 64)] (by decide) (by decide) cert199.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert200 : Checked 53428800 262144 534223104912286347 [(4096, 64)] 53690944 536828124507580068 := ⟨by decide +kernel⟩
private theorem link200 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 53428800 53690944 534223104912286347 536828124507580068 :=
  @Gold17Glue.link_of_run 53428800 262144 187 534223104912286347 53690944 536828124507580068 [(4096, 64)] (by decide) (by decide) cert200.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert201 : Checked 53690944 262144 536828124507580068 [(4096, 64)] 53953088 539449166828591890 := ⟨by decide +kernel⟩
private theorem link201 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 53690944 53953088 536828124507580068 539449166828591890 :=
  @Gold17Glue.link_of_run 53690944 262144 187 536828124507580068 53953088 539449166828591890 [(4096, 64)] (by decide) (by decide) cert201.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert202 : Checked 53953088 262144 539449166828591890 [(4096, 64)] 54215232 542064156655919496 := ⟨by decide +kernel⟩
private theorem link202 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 53953088 54215232 539449166828591890 542064156655919496 :=
  @Gold17Glue.link_of_run 53953088 262144 187 539449166828591890 54215232 542064156655919496 [(4096, 64)] (by decide) (by decide) cert202.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert203 : Checked 54215232 262144 542064156655919496 [(4096, 42), (2048, 5), (4096, 2), (2048, 17), (4096, 1), (2048, 16)] 54477376 544672912213227867 := ⟨by decide +kernel⟩
private theorem link203 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 54215232 54477376 542064156655919496 544672912213227867 :=
  @Gold17Glue.link_of_run 54215232 262144 187 542064156655919496 54477376 544672912213227867 [(4096, 42), (2048, 5), (4096, 2), (2048, 17), (4096, 1), (2048, 16)] (by decide) (by decide) cert203.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert204 : Checked 54477376 262144 544672912213227867 [(2048, 27), (4096, 4), (2048, 1), (4096, 1), (2048, 1), (4096, 2), (2048, 13), (4096, 5), (2048, 1), (4096, 26), (2048, 1), (4096, 2), (2048, 1), (4096, 1), (2048, 1)] 54739520 547301435369593735 := ⟨by decide +kernel⟩
private theorem link204 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 54477376 54739520 544672912213227867 547301435369593735 :=
  @Gold17Glue.link_of_run 54477376 262144 187 544672912213227867 54739520 547301435369593735 [(2048, 27), (4096, 4), (2048, 1), (4096, 1), (2048, 1), (4096, 2), (2048, 13), (4096, 5), (2048, 1), (4096, 26), (2048, 1), (4096, 2), (2048, 1), (4096, 1), (2048, 1)] (by decide) (by decide) cert204.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert205 : Checked 54739520 262144 547301435369593735 [(4096, 3), (2048, 11), (4096, 5), (2048, 4), (4096, 6), (2048, 51), (1024, 4), (2048, 32)] 55001664 549911778172988118 := ⟨by decide +kernel⟩
private theorem link205 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 54739520 55001664 547301435369593735 549911778172988118 :=
  @Gold17Glue.link_of_run 54739520 262144 187 547301435369593735 55001664 549911778172988118 [(4096, 3), (2048, 11), (4096, 5), (2048, 4), (4096, 6), (2048, 51), (1024, 4), (2048, 32)] (by decide) (by decide) cert205.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert206 : Checked 55001664 262144 549911778172988118 [(2048, 30), (4096, 30), (2048, 1), (4096, 2), (2048, 1), (4096, 1), (2048, 1), (4096, 4), (2048, 1), (4096, 10)] 55263808 552539035908492628 := ⟨by decide +kernel⟩
private theorem link206 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 55001664 55263808 549911778172988118 552539035908492628 :=
  @Gold17Glue.link_of_run 55001664 262144 187 549911778172988118 55263808 552539035908492628 [(2048, 30), (4096, 30), (2048, 1), (4096, 2), (2048, 1), (4096, 1), (2048, 1), (4096, 4), (2048, 1), (4096, 10)] (by decide) (by decide) cert206.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert207 : Checked 55263808 262144 552539035908492628 [(2048, 3), (4096, 3), (2048, 15), (4096, 1), (2048, 3), (4096, 3), (2048, 8), (4096, 1), (2048, 15), (4096, 2), (2048, 11), (4096, 1), (2048, 1), (4096, 10), (2048, 3), (4096, 1), (2048, 4), (4096, 4), (2048, 13)] 55525952 555155048513968681 := ⟨by decide +kernel⟩
private theorem link207 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 55263808 55525952 552539035908492628 555155048513968681 :=
  @Gold17Glue.link_of_run 55263808 262144 187 552539035908492628 55525952 555155048513968681 [(2048, 3), (4096, 3), (2048, 15), (4096, 1), (2048, 3), (4096, 3), (2048, 8), (4096, 1), (2048, 15), (4096, 2), (2048, 11), (4096, 1), (2048, 1), (4096, 10), (2048, 3), (4096, 1), (2048, 4), (4096, 4), (2048, 13)] (by decide) (by decide) cert207.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert208 : Checked 55525952 262144 555155048513968681 [(2048, 77), (4096, 1), (2048, 8), (4096, 20), (2048, 1)] 55788096 557790838783034175 := ⟨by decide +kernel⟩
private theorem link208 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 55525952 55788096 555155048513968681 557790838783034175 :=
  @Gold17Glue.link_of_run 55525952 262144 187 555155048513968681 55788096 557790838783034175 [(2048, 77), (4096, 1), (2048, 8), (4096, 20), (2048, 1)] (by decide) (by decide) cert208.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert209 : Checked 55788096 262144 557790838783034175 [(4096, 38), (2048, 2), (4096, 2), (2048, 8), (4096, 3), (2048, 1), (4096, 15), (2048, 1)] 56050240 560404665243661586 := ⟨by decide +kernel⟩
private theorem link209 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 55788096 56050240 557790838783034175 560404665243661586 :=
  @Gold17Glue.link_of_run 55788096 262144 187 557790838783034175 56050240 560404665243661586 [(4096, 38), (2048, 2), (4096, 2), (2048, 8), (4096, 3), (2048, 1), (4096, 15), (2048, 1)] (by decide) (by decide) cert209.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert210 : Checked 56050240 262144 560404665243661586 [(4096, 64)] 56312384 563043085919288987 := ⟨by decide +kernel⟩
private theorem link210 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 56050240 56312384 560404665243661586 563043085919288987 :=
  @Gold17Glue.link_of_run 56050240 262144 187 560404665243661586 56312384 563043085919288987 [(4096, 64)] (by decide) (by decide) cert210.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert211 : Checked 56312384 262144 563043085919288987 [(4096, 37), (2048, 2), (4096, 2), (2048, 1), (4096, 10), (2048, 1), (4096, 13)] 56574528 565647927907556901 := ⟨by decide +kernel⟩
private theorem link211 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 56312384 56574528 563043085919288987 565647927907556901 :=
  @Gold17Glue.link_of_run 56312384 262144 187 563043085919288987 56574528 565647927907556901 [(4096, 37), (2048, 2), (4096, 2), (2048, 1), (4096, 10), (2048, 1), (4096, 13)] (by decide) (by decide) cert211.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert212 : Checked 56574528 262144 565647927907556901 [(4096, 64)] 56836672 568296292989816936 := ⟨by decide +kernel⟩
private theorem link212 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 56574528 56836672 565647927907556901 568296292989816936 :=
  @Gold17Glue.link_of_run 56574528 262144 187 565647927907556901 56836672 568296292989816936 [(4096, 64)] (by decide) (by decide) cert212.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert213 : Checked 56836672 262144 568296292989816936 [(4096, 64)] 57098816 570910341909229758 := ⟨by decide +kernel⟩
private theorem link213 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 56836672 57098816 568296292989816936 570910341909229758 :=
  @Gold17Glue.link_of_run 56836672 262144 187 568296292989816936 57098816 570910341909229758 [(4096, 64)] (by decide) (by decide) cert213.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert214 : Checked 57098816 262144 570910341909229758 [(4096, 64)] 57360960 573547391217408975 := ⟨by decide +kernel⟩
private theorem link214 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 57098816 57360960 570910341909229758 573547391217408975 :=
  @Gold17Glue.link_of_run 57098816 262144 187 570910341909229758 57360960 573547391217408975 [(4096, 64)] (by decide) (by decide) cert214.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert215 : Checked 57360960 262144 573547391217408975 [(4096, 64)] 57623104 576157241530154570 := ⟨by decide +kernel⟩
private theorem link215 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 57360960 57623104 573547391217408975 576157241530154570 :=
  @Gold17Glue.link_of_run 57360960 262144 187 573547391217408975 57623104 576157241530154570 [(4096, 64)] (by decide) (by decide) cert215.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert216 : Checked 57623104 262144 576157241530154570 [(4096, 64)] 57885248 578770079878165861 := ⟨by decide +kernel⟩
private theorem link216 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 57623104 57885248 576157241530154570 578770079878165861 :=
  @Gold17Glue.link_of_run 57623104 262144 187 576157241530154570 57885248 578770079878165861 [(4096, 64)] (by decide) (by decide) cert216.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert217 : Checked 57885248 262144 578770079878165861 [(4096, 64)] 58147392 581387513291755493 := ⟨by decide +kernel⟩
private theorem link217 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 57885248 58147392 578770079878165861 581387513291755493 :=
  @Gold17Glue.link_of_run 57885248 262144 187 578770079878165861 58147392 581387513291755493 [(4096, 64)] (by decide) (by decide) cert217.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert218 : Checked 58147392 262144 581387513291755493 [(4096, 64)] 58409536 584008646212774798 := ⟨by decide +kernel⟩
private theorem link218 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 58147392 58409536 581387513291755493 584008646212774798 :=
  @Gold17Glue.link_of_run 58147392 262144 187 581387513291755493 58409536 584008646212774798 [(4096, 64)] (by decide) (by decide) cert218.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert219 : Checked 58409536 262144 584008646212774798 [(4096, 64)] 58671680 586632761998462460 := ⟨by decide +kernel⟩
private theorem link219 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 58409536 58671680 584008646212774798 586632761998462460 :=
  @Gold17Glue.link_of_run 58409536 262144 187 584008646212774798 58671680 586632761998462460 [(4096, 64)] (by decide) (by decide) cert219.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert220 : Checked 58671680 262144 586632761998462460 [(4096, 64)] 58933824 589271845145504275 := ⟨by decide +kernel⟩
private theorem link220 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 58671680 58933824 586632761998462460 589271845145504275 :=
  @Gold17Glue.link_of_run 58671680 262144 187 586632761998462460 58933824 589271845145504275 [(4096, 64)] (by decide) (by decide) cert220.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert221 : Checked 58933824 262144 589271845145504275 [(4096, 64)] 59195968 591877228817741162 := ⟨by decide +kernel⟩
private theorem link221 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 58933824 59195968 589271845145504275 591877228817741162 :=
  @Gold17Glue.link_of_run 58933824 262144 187 589271845145504275 59195968 591877228817741162 [(4096, 64)] (by decide) (by decide) cert221.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert222 : Checked 59195968 262144 591877228817741162 [(4096, 64)] 59458112 594486836744901790 := ⟨by decide +kernel⟩
private theorem link222 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 59195968 59458112 591877228817741162 594486836744901790 :=
  @Gold17Glue.link_of_run 59195968 262144 187 591877228817741162 59458112 594486836744901790 [(4096, 64)] (by decide) (by decide) cert222.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert223 : Checked 59458112 262144 594486836744901790 [(4096, 64)] 59720256 597109797653722889 := ⟨by decide +kernel⟩
private theorem link223 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 59458112 59720256 594486836744901790 597109797653722889 :=
  @Gold17Glue.link_of_run 59458112 262144 187 594486836744901790 59720256 597109797653722889 [(4096, 64)] (by decide) (by decide) cert223.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert224 : Checked 59720256 262144 597109797653722889 [(4096, 64)] 59982400 599726416856607142 := ⟨by decide +kernel⟩
private theorem link224 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 59720256 59982400 597109797653722889 599726416856607142 :=
  @Gold17Glue.link_of_run 59720256 262144 187 597109797653722889 59982400 599726416856607142 [(4096, 64)] (by decide) (by decide) cert224.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert225 : Checked 59982400 262144 599726416856607142 [(4096, 64)] 60244544 602356751892296200 := ⟨by decide +kernel⟩
private theorem link225 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 59982400 60244544 599726416856607142 602356751892296200 :=
  @Gold17Glue.link_of_run 59982400 262144 187 599726416856607142 60244544 602356751892296200 [(4096, 64)] (by decide) (by decide) cert225.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert226 : Checked 60244544 262144 602356751892296200 [(4096, 64)] 60506688 604979842849687170 := ⟨by decide +kernel⟩
private theorem link226 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 60244544 60506688 602356751892296200 604979842849687170 :=
  @Gold17Glue.link_of_run 60244544 262144 187 602356751892296200 60506688 604979842849687170 [(4096, 64)] (by decide) (by decide) cert226.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert227 : Checked 60506688 262144 604979842849687170 [(4096, 64)] 60768832 607610378813598180 := ⟨by decide +kernel⟩
private theorem link227 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 60506688 60768832 604979842849687170 607610378813598180 :=
  @Gold17Glue.link_of_run 60506688 262144 187 604979842849687170 60768832 607610378813598180 [(4096, 64)] (by decide) (by decide) cert227.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert228 : Checked 60768832 262144 607610378813598180 [(4096, 64)] 61030976 610243877481492817 := ⟨by decide +kernel⟩
private theorem link228 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 60768832 61030976 607610378813598180 610243877481492817 :=
  @Gold17Glue.link_of_run 60768832 262144 187 607610378813598180 61030976 610243877481492817 [(4096, 64)] (by decide) (by decide) cert228.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert229 : Checked 61030976 262144 610243877481492817 [(4096, 64)] 61293120 612844301153452350 := ⟨by decide +kernel⟩
private theorem link229 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 61030976 61293120 610243877481492817 612844301153452350 :=
  @Gold17Glue.link_of_run 61030976 262144 187 610243877481492817 61293120 612844301153452350 [(4096, 64)] (by decide) (by decide) cert229.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert230 : Checked 61293120 262144 612844301153452350 [(4096, 64)] 61555264 615453415037741383 := ⟨by decide +kernel⟩
private theorem link230 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 61293120 61555264 612844301153452350 615453415037741383 :=
  @Gold17Glue.link_of_run 61293120 262144 187 612844301153452350 61555264 615453415037741383 [(4096, 64)] (by decide) (by decide) cert230.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert231 : Checked 61555264 262144 615453415037741383 [(4096, 21), (2048, 11), (4096, 7), (2048, 1), (4096, 1), (2048, 1), (4096, 1), (2048, 1), (4096, 1), (2048, 10), (4096, 10), (2048, 1), (4096, 1), (2048, 19)] 61817408 618065121849611933 := ⟨by decide +kernel⟩
private theorem link231 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 61555264 61817408 615453415037741383 618065121849611933 :=
  @Gold17Glue.link_of_run 61555264 262144 187 615453415037741383 61817408 618065121849611933 [(4096, 21), (2048, 11), (4096, 7), (2048, 1), (4096, 1), (2048, 1), (4096, 1), (2048, 1), (4096, 1), (2048, 10), (4096, 10), (2048, 1), (4096, 1), (2048, 19)] (by decide) (by decide) cert231.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert232 : Checked 61817408 262144 618065121849611933 [(2048, 6), (4096, 1), (2048, 1), (4096, 2), (2048, 3), (4096, 2), (2048, 1), (4096, 10), (2048, 15), (4096, 6), (2048, 1), (4096, 5), (2048, 7), (4096, 13), (2048, 3), (4096, 2), (2048, 1), (4096, 4)] 62079552 620692337192303951 := ⟨by decide +kernel⟩
private theorem link232 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 61817408 62079552 618065121849611933 620692337192303951 :=
  @Gold17Glue.link_of_run 61817408 262144 187 618065121849611933 62079552 620692337192303951 [(2048, 6), (4096, 1), (2048, 1), (4096, 2), (2048, 3), (4096, 2), (2048, 1), (4096, 10), (2048, 15), (4096, 6), (2048, 1), (4096, 5), (2048, 7), (4096, 13), (2048, 3), (4096, 2), (2048, 1), (4096, 4)] (by decide) (by decide) cert232.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert233 : Checked 62079552 262144 620692337192303951 [(4096, 64)] 62341696 623322144501843849 := ⟨by decide +kernel⟩
private theorem link233 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 62079552 62341696 620692337192303951 623322144501843849 :=
  @Gold17Glue.link_of_run 62079552 262144 187 620692337192303951 62341696 623322144501843849 [(4096, 64)] (by decide) (by decide) cert233.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert234 : Checked 62341696 262144 623322144501843849 [(4096, 55), (2048, 18)] 62603840 625930309506621716 := ⟨by decide +kernel⟩
private theorem link234 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 62341696 62603840 623322144501843849 625930309506621716 :=
  @Gold17Glue.link_of_run 62341696 262144 187 623322144501843849 62603840 625930309506621716 [(4096, 55), (2048, 18)] (by decide) (by decide) cert234.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert235 : Checked 62603840 262144 625930309506621716 [(2048, 3), (4096, 1), (2048, 48), (4096, 1), (2048, 7), (4096, 1), (2048, 16), (4096, 24)] 62865984 628556859882315970 := ⟨by decide +kernel⟩
private theorem link235 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 62603840 62865984 625930309506621716 628556859882315970 :=
  @Gold17Glue.link_of_run 62603840 262144 187 625930309506621716 62865984 628556859882315970 [(2048, 3), (4096, 1), (2048, 48), (4096, 1), (2048, 7), (4096, 1), (2048, 16), (4096, 24)] (by decide) (by decide) cert235.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert236 : Checked 62865984 262144 628556859882315970 [(4096, 6), (2048, 3), (4096, 35), (2048, 3), (4096, 1), (2048, 9), (4096, 11), (2048, 2), (4096, 1), (2048, 3)] 63128128 631172345401536787 := ⟨by decide +kernel⟩
private theorem link236 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 62865984 63128128 628556859882315970 631172345401536787 :=
  @Gold17Glue.link_of_run 62865984 262144 187 628556859882315970 63128128 631172345401536787 [(4096, 6), (2048, 3), (4096, 35), (2048, 3), (4096, 1), (2048, 9), (4096, 11), (2048, 2), (4096, 1), (2048, 3)] (by decide) (by decide) cert236.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert237 : Checked 63128128 262144 631172345401536787 [(2048, 1), (4096, 1), (2048, 32), (4096, 30), (2048, 4), (4096, 1), (2048, 21), (4096, 3)] 63390272 633795980943651951 := ⟨by decide +kernel⟩
private theorem link237 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 63128128 63390272 631172345401536787 633795980943651951 :=
  @Gold17Glue.link_of_run 63128128 262144 187 631172345401536787 63390272 633795980943651951 [(2048, 1), (4096, 1), (2048, 32), (4096, 30), (2048, 4), (4096, 1), (2048, 21), (4096, 3)] (by decide) (by decide) cert237.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert238 : Checked 63390272 262144 633795980943651951 [(4096, 64)] 63652416 636423093573232299 := ⟨by decide +kernel⟩
private theorem link238 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 63390272 63652416 633795980943651951 636423093573232299 :=
  @Gold17Glue.link_of_run 63390272 262144 187 633795980943651951 63652416 636423093573232299 [(4096, 64)] (by decide) (by decide) cert238.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert239 : Checked 63652416 262144 636423093573232299 [(4096, 64)] 63914560 639060154587325269 := ⟨by decide +kernel⟩
private theorem link239 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 63652416 63914560 636423093573232299 639060154587325269 :=
  @Gold17Glue.link_of_run 63652416 262144 187 636423093573232299 63914560 639060154587325269 [(4096, 64)] (by decide) (by decide) cert239.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert240 : Checked 63914560 262144 639060154587325269 [(4096, 64)] 64176704 641676605708034870 := ⟨by decide +kernel⟩
private theorem link240 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 63914560 64176704 639060154587325269 641676605708034870 :=
  @Gold17Glue.link_of_run 63914560 262144 187 639060154587325269 64176704 641676605708034870 [(4096, 64)] (by decide) (by decide) cert240.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert241 : Checked 64176704 262144 641676605708034870 [(4096, 64)] 64438848 644307855287719960 := ⟨by decide +kernel⟩
private theorem link241 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 64176704 64438848 641676605708034870 644307855287719960 :=
  @Gold17Glue.link_of_run 64176704 262144 187 641676605708034870 64438848 644307855287719960 [(4096, 64)] (by decide) (by decide) cert241.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert242 : Checked 64438848 262144 644307855287719960 [(4096, 64)] 64700992 646911107541445548 := ⟨by decide +kernel⟩
private theorem link242 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 64438848 64700992 644307855287719960 646911107541445548 :=
  @Gold17Glue.link_of_run 64438848 262144 187 644307855287719960 64700992 646911107541445548 [(4096, 64)] (by decide) (by decide) cert242.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert243 : Checked 64700992 262144 646911107541445548 [(4096, 17), (2048, 1), (4096, 1), (2048, 7), (4096, 2), (2048, 14), (4096, 1), (2048, 1), (4096, 4), (2048, 24), (4096, 5), (2048, 14), (4096, 1), (2048, 3), (4096, 1)] 64963136 649518365409103923 := ⟨by decide +kernel⟩
private theorem link243 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 64700992 64963136 646911107541445548 649518365409103923 :=
  @Gold17Glue.link_of_run 64700992 262144 187 646911107541445548 64963136 649518365409103923 [(4096, 17), (2048, 1), (4096, 1), (2048, 7), (4096, 2), (2048, 14), (4096, 1), (2048, 1), (4096, 4), (2048, 24), (4096, 5), (2048, 14), (4096, 1), (2048, 3), (4096, 1)] (by decide) (by decide) cert243.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert244 : Checked 64963136 262144 649518365409103923 [(2048, 5), (4096, 4), (2048, 5), (4096, 2), (2048, 5), (4096, 23), (2048, 2), (4096, 1), (2048, 3), (4096, 1), (2048, 1), (4096, 1), (2048, 43)] 65225280 652133942565196842 := ⟨by decide +kernel⟩
private theorem link244 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 64963136 65225280 649518365409103923 652133942565196842 :=
  @Gold17Glue.link_of_run 64963136 262144 187 649518365409103923 65225280 652133942565196842 [(2048, 5), (4096, 4), (2048, 5), (4096, 2), (2048, 5), (4096, 23), (2048, 2), (4096, 1), (2048, 3), (4096, 1), (2048, 1), (4096, 1), (2048, 43)] (by decide) (by decide) cert244.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert245 : Checked 65225280 262144 652133942565196842 [(2048, 116), (4096, 6)] 65487424 654773861349905219 := ⟨by decide +kernel⟩
private theorem link245 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 65225280 65487424 652133942565196842 654773861349905219 :=
  @Gold17Glue.link_of_run 65225280 262144 187 652133942565196842 65487424 654773861349905219 [(2048, 116), (4096, 6)] (by decide) (by decide) cert245.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert246 : Checked 65487424 262144 654773861349905219 [(4096, 20), (2048, 1), (4096, 6), (2048, 7), (4096, 1), (2048, 11), (4096, 1), (2048, 53)] 65749568 657379807244969240 := ⟨by decide +kernel⟩
private theorem link246 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 65487424 65749568 654773861349905219 657379807244969240 :=
  @Gold17Glue.link_of_run 65487424 262144 187 654773861349905219 65749568 657379807244969240 [(4096, 20), (2048, 1), (4096, 6), (2048, 7), (4096, 1), (2048, 11), (4096, 1), (2048, 53)] (by decide) (by decide) cert246.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert247 : Checked 65749568 262144 657379807244969240 [(2048, 113), (4096, 7), (2048, 1)] 66011712 660013696905706158 := ⟨by decide +kernel⟩
private theorem link247 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 65749568 66011712 657379807244969240 660013696905706158 :=
  @Gold17Glue.link_of_run 65749568 262144 187 657379807244969240 66011712 660013696905706158 [(2048, 113), (4096, 7), (2048, 1)] (by decide) (by decide) cert247.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert248 : Checked 66011712 262144 660013696905706158 [(4096, 64)] 66273856 662640421049181957 := ⟨by decide +kernel⟩
private theorem link248 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 66011712 66273856 660013696905706158 662640421049181957 :=
  @Gold17Glue.link_of_run 66011712 262144 187 660013696905706158 66273856 662640421049181957 [(4096, 64)] (by decide) (by decide) cert248.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert249 : Checked 66273856 262144 662640421049181957 [(4096, 64)] 66536000 665277987731208238 := ⟨by decide +kernel⟩
private theorem link249 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 66273856 66536000 662640421049181957 665277987731208238 :=
  @Gold17Glue.link_of_run 66273856 262144 187 662640421049181957 66536000 665277987731208238 [(4096, 64)] (by decide) (by decide) cert249.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert250 : Checked 66536000 262144 665277987731208238 [(4096, 64)] 66798144 667899017627050867 := ⟨by decide +kernel⟩
private theorem link250 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 66536000 66798144 665277987731208238 667899017627050867 :=
  @Gold17Glue.link_of_run 66536000 262144 187 665277987731208238 66798144 667899017627050867 [(4096, 64)] (by decide) (by decide) cert250.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert251 : Checked 66798144 262144 667899017627050867 [(4096, 64)] 67060288 670513591214238746 := ⟨by decide +kernel⟩
private theorem link251 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 66798144 67060288 667899017627050867 670513591214238746 :=
  @Gold17Glue.link_of_run 66798144 262144 187 667899017627050867 67060288 670513591214238746 [(4096, 64)] (by decide) (by decide) cert251.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert252 : Checked 67060288 262144 670513591214238746 [(4096, 64)] 67322432 673145674706751053 := ⟨by decide +kernel⟩
private theorem link252 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 67060288 67322432 670513591214238746 673145674706751053 :=
  @Gold17Glue.link_of_run 67060288 262144 187 670513591214238746 67322432 673145674706751053 [(4096, 64)] (by decide) (by decide) cert252.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert253 : Checked 67322432 262144 673145674706751053 [(4096, 64)] 67584576 675777244573440540 := ⟨by decide +kernel⟩
private theorem link253 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 67322432 67584576 673145674706751053 675777244573440540 :=
  @Gold17Glue.link_of_run 67322432 262144 187 673145674706751053 67584576 675777244573440540 [(4096, 64)] (by decide) (by decide) cert253.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert254 : Checked 67584576 262144 675777244573440540 [(4096, 64)] 67846720 678393332845664412 := ⟨by decide +kernel⟩
private theorem link254 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 67584576 67846720 675777244573440540 678393332845664412 :=
  @Gold17Glue.link_of_run 67584576 262144 187 675777244573440540 67846720 678393332845664412 [(4096, 64)] (by decide) (by decide) cert254.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert255 : Checked 67846720 262144 678393332845664412 [(4096, 64)] 68108864 681016292930414656 := ⟨by decide +kernel⟩
private theorem link255 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 67846720 68108864 678393332845664412 681016292930414656 :=
  @Gold17Glue.link_of_run 67846720 262144 187 678393332845664412 68108864 681016292930414656 [(4096, 64)] (by decide) (by decide) cert255.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert256 : Checked 68108864 262144 681016292930414656 [(4096, 64)] 68371008 683631154457606160 := ⟨by decide +kernel⟩
private theorem link256 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 68108864 68371008 681016292930414656 683631154457606160 :=
  @Gold17Glue.link_of_run 68108864 262144 187 681016292930414656 68371008 683631154457606160 [(4096, 64)] (by decide) (by decide) cert256.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert257 : Checked 68371008 262144 683631154457606160 [(4096, 64)] 68633152 686250902173374962 := ⟨by decide +kernel⟩
private theorem link257 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 68371008 68633152 683631154457606160 686250902173374962 :=
  @Gold17Glue.link_of_run 68371008 262144 187 683631154457606160 68633152 686250902173374962 [(4096, 64)] (by decide) (by decide) cert257.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert258 : Checked 68633152 262144 686250902173374962 [(4096, 64)] 68895296 688871746862923363 := ⟨by decide +kernel⟩
private theorem link258 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 68633152 68895296 686250902173374962 688871746862923363 :=
  @Gold17Glue.link_of_run 68633152 262144 187 686250902173374962 68895296 688871746862923363 [(4096, 64)] (by decide) (by decide) cert258.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert259 : Checked 68895296 262144 688871746862923363 [(4096, 64)] 69157440 691485202044434386 := ⟨by decide +kernel⟩
private theorem link259 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 68895296 69157440 688871746862923363 691485202044434386 :=
  @Gold17Glue.link_of_run 68895296 262144 187 688871746862923363 69157440 691485202044434386 [(4096, 64)] (by decide) (by decide) cert259.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert260 : Checked 69157440 262144 691485202044434386 [(4096, 64)] 69419584 694113109011563792 := ⟨by decide +kernel⟩
private theorem link260 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 69157440 69419584 691485202044434386 694113109011563792 :=
  @Gold17Glue.link_of_run 69157440 262144 187 691485202044434386 69419584 694113109011563792 [(4096, 64)] (by decide) (by decide) cert260.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert261 : Checked 69419584 262144 694113109011563792 [(4096, 64)] 69681728 696746259231481092 := ⟨by decide +kernel⟩
private theorem link261 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 69419584 69681728 694113109011563792 696746259231481092 :=
  @Gold17Glue.link_of_run 69419584 262144 187 694113109011563792 69681728 696746259231481092 [(4096, 64)] (by decide) (by decide) cert261.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert262 : Checked 69681728 262144 696746259231481092 [(4096, 64)] 69943872 699363882677633971 := ⟨by decide +kernel⟩
private theorem link262 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 69681728 69943872 696746259231481092 699363882677633971 :=
  @Gold17Glue.link_of_run 69681728 262144 187 696746259231481092 69943872 699363882677633971 [(4096, 64)] (by decide) (by decide) cert262.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert263 : Checked 69943872 262144 699363882677633971 [(4096, 64)] 70206016 701975366496781417 := ⟨by decide +kernel⟩
private theorem link263 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 69943872 70206016 699363882677633971 701975366496781417 :=
  @Gold17Glue.link_of_run 69943872 262144 187 699363882677633971 70206016 701975366496781417 [(4096, 64)] (by decide) (by decide) cert263.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert264 : Checked 70206016 262144 701975366496781417 [(4096, 64)] 70468160 704606722880091715 := ⟨by decide +kernel⟩
private theorem link264 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 70206016 70468160 701975366496781417 704606722880091715 :=
  @Gold17Glue.link_of_run 70206016 262144 187 701975366496781417 70468160 704606722880091715 [(4096, 64)] (by decide) (by decide) cert264.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert265 : Checked 70468160 262144 704606722880091715 [(4096, 64)] 70730304 707228499867041130 := ⟨by decide +kernel⟩
private theorem link265 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 70468160 70730304 704606722880091715 707228499867041130 :=
  @Gold17Glue.link_of_run 70468160 262144 187 704606722880091715 70730304 707228499867041130 [(4096, 64)] (by decide) (by decide) cert265.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert266 : Checked 70730304 262144 707228499867041130 [(4096, 64)] 70992448 709840874405124969 := ⟨by decide +kernel⟩
private theorem link266 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 70730304 70992448 707228499867041130 709840874405124969 :=
  @Gold17Glue.link_of_run 70730304 262144 187 707228499867041130 70992448 709840874405124969 [(4096, 64)] (by decide) (by decide) cert266.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert267 : Checked 70992448 262144 709840874405124969 [(4096, 64)] 71254592 712459205789053861 := ⟨by decide +kernel⟩
private theorem link267 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 70992448 71254592 709840874405124969 712459205789053861 :=
  @Gold17Glue.link_of_run 70992448 262144 187 709840874405124969 71254592 712459205789053861 [(4096, 64)] (by decide) (by decide) cert267.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert268 : Checked 71254592 262144 712459205789053861 [(4096, 64)] 71516736 715094345467679968 := ⟨by decide +kernel⟩
private theorem link268 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 71254592 71516736 712459205789053861 715094345467679968 :=
  @Gold17Glue.link_of_run 71254592 262144 187 712459205789053861 71516736 715094345467679968 [(4096, 64)] (by decide) (by decide) cert268.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert269 : Checked 71516736 262144 715094345467679968 [(4096, 64)] 71778880 717699087714064972 := ⟨by decide +kernel⟩
private theorem link269 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 71516736 71778880 715094345467679968 717699087714064972 :=
  @Gold17Glue.link_of_run 71516736 262144 187 715094345467679968 71778880 717699087714064972 [(4096, 64)] (by decide) (by decide) cert269.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert270 : Checked 71778880 262144 717699087714064972 [(4096, 64)] 72041024 720321724292527653 := ⟨by decide +kernel⟩
private theorem link270 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 71778880 72041024 717699087714064972 720321724292527653 :=
  @Gold17Glue.link_of_run 71778880 262144 187 717699087714064972 72041024 720321724292527653 [(4096, 64)] (by decide) (by decide) cert270.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert271 : Checked 72041024 262144 720321724292527653 [(4096, 64)] 72303168 722975830778787429 := ⟨by decide +kernel⟩
private theorem link271 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 72041024 72303168 720321724292527653 722975830778787429 :=
  @Gold17Glue.link_of_run 72041024 262144 187 720321724292527653 72303168 722975830778787429 [(4096, 64)] (by decide) (by decide) cert271.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert272 : Checked 72303168 262144 722975830778787429 [(4096, 64)] 72565312 725598617328199979 := ⟨by decide +kernel⟩
private theorem link272 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 72303168 72565312 722975830778787429 725598617328199979 :=
  @Gold17Glue.link_of_run 72303168 262144 187 722975830778787429 72565312 725598617328199979 [(4096, 64)] (by decide) (by decide) cert272.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert273 : Checked 72565312 262144 725598617328199979 [(4096, 64)] 72827456 728208532495576860 := ⟨by decide +kernel⟩
private theorem link273 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 72565312 72827456 725598617328199979 728208532495576860 :=
  @Gold17Glue.link_of_run 72565312 262144 187 725598617328199979 72827456 728208532495576860 [(4096, 64)] (by decide) (by decide) cert273.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert274 : Checked 72827456 262144 728208532495576860 [(4096, 64)] 73089600 730838518885015046 := ⟨by decide +kernel⟩
private theorem link274 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 72827456 73089600 728208532495576860 730838518885015046 :=
  @Gold17Glue.link_of_run 72827456 262144 187 728208532495576860 73089600 730838518885015046 [(4096, 64)] (by decide) (by decide) cert274.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert275 : Checked 73089600 262144 730838518885015046 [(4096, 64)] 73351744 733451642883422045 := ⟨by decide +kernel⟩
private theorem link275 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 73089600 73351744 730838518885015046 733451642883422045 :=
  @Gold17Glue.link_of_run 73089600 262144 187 730838518885015046 73351744 733451642883422045 [(4096, 64)] (by decide) (by decide) cert275.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert276 : Checked 73351744 262144 733451642883422045 [(4096, 64)] 73613888 736071259564097002 := ⟨by decide +kernel⟩
private theorem link276 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 73351744 73613888 733451642883422045 736071259564097002 :=
  @Gold17Glue.link_of_run 73351744 262144 187 733451642883422045 73613888 736071259564097002 [(4096, 64)] (by decide) (by decide) cert276.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert277 : Checked 73613888 262144 736071259564097002 [(4096, 64)] 73876032 738693020362409704 := ⟨by decide +kernel⟩
private theorem link277 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 73613888 73876032 736071259564097002 738693020362409704 :=
  @Gold17Glue.link_of_run 73613888 262144 187 736071259564097002 73876032 738693020362409704 [(4096, 64)] (by decide) (by decide) cert277.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert278 : Checked 73876032 262144 738693020362409704 [(4096, 64)] 74138176 741304603910061418 := ⟨by decide +kernel⟩
private theorem link278 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 73876032 74138176 738693020362409704 741304603910061418 :=
  @Gold17Glue.link_of_run 73876032 262144 187 738693020362409704 74138176 741304603910061418 [(4096, 64)] (by decide) (by decide) cert278.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert279 : Checked 74138176 262144 741304603910061418 [(4096, 64)] 74400320 743923041723663412 := ⟨by decide +kernel⟩
private theorem link279 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 74138176 74400320 741304603910061418 743923041723663412 :=
  @Gold17Glue.link_of_run 74138176 262144 187 741304603910061418 74400320 743923041723663412 [(4096, 64)] (by decide) (by decide) cert279.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert280 : Checked 74400320 262144 743923041723663412 [(4096, 64)] 74662464 746539088076113595 := ⟨by decide +kernel⟩
private theorem link280 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 74400320 74662464 743923041723663412 746539088076113595 :=
  @Gold17Glue.link_of_run 74400320 262144 187 743923041723663412 74662464 746539088076113595 [(4096, 64)] (by decide) (by decide) cert280.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert281 : Checked 74662464 262144 746539088076113595 [(4096, 64)] 74924608 749164525081070674 := ⟨by decide +kernel⟩
private theorem link281 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 74662464 74924608 746539088076113595 749164525081070674 :=
  @Gold17Glue.link_of_run 74662464 262144 187 746539088076113595 74924608 749164525081070674 [(4096, 64)] (by decide) (by decide) cert281.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert282 : Checked 74924608 262144 749164525081070674 [(4096, 64)] 75186752 751781220569569047 := ⟨by decide +kernel⟩
private theorem link282 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 74924608 75186752 749164525081070674 751781220569569047 :=
  @Gold17Glue.link_of_run 74924608 262144 187 749164525081070674 75186752 751781220569569047 [(4096, 64)] (by decide) (by decide) cert282.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert283 : Checked 75186752 262144 751781220569569047 [(4096, 64)] 75448896 754421815337024267 := ⟨by decide +kernel⟩
private theorem link283 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 75186752 75448896 751781220569569047 754421815337024267 :=
  @Gold17Glue.link_of_run 75186752 262144 187 751781220569569047 75448896 754421815337024267 [(4096, 64)] (by decide) (by decide) cert283.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert284 : Checked 75448896 262144 754421815337024267 [(4096, 64)] 75711040 757039333530801019 := ⟨by decide +kernel⟩
private theorem link284 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 75448896 75711040 754421815337024267 757039333530801019 :=
  @Gold17Glue.link_of_run 75448896 262144 187 754421815337024267 75711040 757039333530801019 [(4096, 64)] (by decide) (by decide) cert284.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert285 : Checked 75711040 262144 757039333530801019 [(4096, 64)] 75973184 759675677004204424 := ⟨by decide +kernel⟩
private theorem link285 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 75711040 75973184 757039333530801019 759675677004204424 :=
  @Gold17Glue.link_of_run 75711040 262144 187 757039333530801019 75973184 759675677004204424 [(4096, 64)] (by decide) (by decide) cert285.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert286 : Checked 75973184 262144 759675677004204424 [(4096, 64)] 76235328 762288202907535112 := ⟨by decide +kernel⟩
private theorem link286 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 75973184 76235328 759675677004204424 762288202907535112 :=
  @Gold17Glue.link_of_run 75973184 262144 187 759675677004204424 76235328 762288202907535112 [(4096, 64)] (by decide) (by decide) cert286.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert287 : Checked 76235328 262144 762288202907535112 [(4096, 64)] 76497472 764899772308511977 := ⟨by decide +kernel⟩
private theorem link287 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 76235328 76497472 762288202907535112 764899772308511977 :=
  @Gold17Glue.link_of_run 76235328 262144 187 762288202907535112 76497472 764899772308511977 [(4096, 64)] (by decide) (by decide) cert287.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert288 : Checked 76497472 262144 764899772308511977 [(4096, 64)] 76759616 767501849512704126 := ⟨by decide +kernel⟩
private theorem link288 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 76497472 76759616 764899772308511977 767501849512704126 :=
  @Gold17Glue.link_of_run 76497472 262144 187 764899772308511977 76759616 767501849512704126 [(4096, 64)] (by decide) (by decide) cert288.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert289 : Checked 76759616 262144 767501849512704126 [(4096, 64)] 77021760 770139825055285407 := ⟨by decide +kernel⟩
private theorem link289 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 76759616 77021760 767501849512704126 770139825055285407 :=
  @Gold17Glue.link_of_run 76759616 262144 187 767501849512704126 77021760 770139825055285407 [(4096, 64)] (by decide) (by decide) cert289.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert290 : Checked 77021760 262144 770139825055285407 [(4096, 64)] 77283904 772757954122535589 := ⟨by decide +kernel⟩
private theorem link290 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 77021760 77283904 770139825055285407 772757954122535589 :=
  @Gold17Glue.link_of_run 77021760 262144 187 770139825055285407 77283904 772757954122535589 [(4096, 64)] (by decide) (by decide) cert290.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert291 : Checked 77283904 262144 772757954122535589 [(4096, 64)] 77546048 775374937376420771 := ⟨by decide +kernel⟩
private theorem link291 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 77283904 77546048 772757954122535589 775374937376420771 :=
  @Gold17Glue.link_of_run 77283904 262144 187 772757954122535589 77546048 775374937376420771 [(4096, 64)] (by decide) (by decide) cert291.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert292 : Checked 77546048 262144 775374937376420771 [(4096, 64)] 77808192 777991136260889690 := ⟨by decide +kernel⟩
private theorem link292 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 77546048 77808192 775374937376420771 777991136260889690 :=
  @Gold17Glue.link_of_run 77546048 262144 187 775374937376420771 77808192 777991136260889690 [(4096, 64)] (by decide) (by decide) cert292.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert293 : Checked 77808192 262144 777991136260889690 [(4096, 64)] 78070336 780614724932165483 := ⟨by decide +kernel⟩
private theorem link293 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 77808192 78070336 777991136260889690 780614724932165483 :=
  @Gold17Glue.link_of_run 77808192 262144 187 777991136260889690 78070336 780614724932165483 [(4096, 64)] (by decide) (by decide) cert293.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert294 : Checked 78070336 262144 780614724932165483 [(4096, 64)] 78332480 783222439927630196 := ⟨by decide +kernel⟩
private theorem link294 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 78070336 78332480 780614724932165483 783222439927630196 :=
  @Gold17Glue.link_of_run 78070336 262144 187 780614724932165483 78332480 783222439927630196 [(4096, 64)] (by decide) (by decide) cert294.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert295 : Checked 78332480 262144 783222439927630196 [(4096, 64)] 78594624 785845906605551071 := ⟨by decide +kernel⟩
private theorem link295 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 78332480 78594624 783222439927630196 785845906605551071 :=
  @Gold17Glue.link_of_run 78332480 262144 187 783222439927630196 78594624 785845906605551071 [(4096, 64)] (by decide) (by decide) cert295.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert296 : Checked 78594624 262144 785845906605551071 [(4096, 64)] 78856768 788459308422969538 := ⟨by decide +kernel⟩
private theorem link296 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 78594624 78856768 785845906605551071 788459308422969538 :=
  @Gold17Glue.link_of_run 78594624 262144 187 785845906605551071 78856768 788459308422969538 [(4096, 64)] (by decide) (by decide) cert296.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert297 : Checked 78856768 262144 788459308422969538 [(4096, 64)] 79118912 791087554734058006 := ⟨by decide +kernel⟩
private theorem link297 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 78856768 79118912 788459308422969538 791087554734058006 :=
  @Gold17Glue.link_of_run 78856768 262144 187 788459308422969538 79118912 791087554734058006 [(4096, 64)] (by decide) (by decide) cert297.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert298 : Checked 79118912 262144 791087554734058006 [(4096, 64)] 79381056 793697364021663230 := ⟨by decide +kernel⟩
private theorem link298 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 79118912 79381056 791087554734058006 793697364021663230 :=
  @Gold17Glue.link_of_run 79118912 262144 187 791087554734058006 79381056 793697364021663230 [(4096, 64)] (by decide) (by decide) cert298.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert299 : Checked 79381056 262144 793697364021663230 [(4096, 64)] 79643200 796329840658982778 := ⟨by decide +kernel⟩
private theorem link299 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 79381056 79643200 793697364021663230 796329840658982778 :=
  @Gold17Glue.link_of_run 79381056 262144 187 793697364021663230 79643200 796329840658982778 [(4096, 64)] (by decide) (by decide) cert299.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert300 : Checked 79643200 262144 796329840658982778 [(4096, 64)] 79905344 798944963212228751 := ⟨by decide +kernel⟩
private theorem link300 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 79643200 79905344 796329840658982778 798944963212228751 :=
  @Gold17Glue.link_of_run 79643200 262144 187 796329840658982778 79905344 798944963212228751 [(4096, 64)] (by decide) (by decide) cert300.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert301 : Checked 79905344 262144 798944963212228751 [(4096, 32), (2048, 2), (4096, 5), (2048, 1), (4096, 1), (2048, 2), (4096, 23), (2048, 1)] 80167488 801553096176691387 := ⟨by decide +kernel⟩
private theorem link301 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 79905344 80167488 798944963212228751 801553096176691387 :=
  @Gold17Glue.link_of_run 79905344 262144 187 798944963212228751 80167488 801553096176691387 [(4096, 32), (2048, 2), (4096, 5), (2048, 1), (4096, 1), (2048, 2), (4096, 23), (2048, 1)] (by decide) (by decide) cert301.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert302 : Checked 80167488 262144 801553096176691387 [(4096, 7), (2048, 2), (4096, 4), (2048, 1), (4096, 1), (2048, 8), (4096, 46), (2048, 1)] 80429632 804185359329156767 := ⟨by decide +kernel⟩
private theorem link302 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 80167488 80429632 801553096176691387 804185359329156767 :=
  @Gold17Glue.link_of_run 80167488 262144 187 801553096176691387 80429632 804185359329156767 [(4096, 7), (2048, 2), (4096, 4), (2048, 1), (4096, 1), (2048, 8), (4096, 46), (2048, 1)] (by decide) (by decide) cert302.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert303 : Checked 80429632 262144 804185359329156767 [(4096, 64)] 80691776 806800252618457711 := ⟨by decide +kernel⟩
private theorem link303 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 80429632 80691776 804185359329156767 806800252618457711 :=
  @Gold17Glue.link_of_run 80429632 262144 187 804185359329156767 80691776 806800252618457711 [(4096, 64)] (by decide) (by decide) cert303.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert304 : Checked 80691776 262144 806800252618457711 [(4096, 64)] 80953920 809436369508355599 := ⟨by decide +kernel⟩
private theorem link304 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 80691776 80953920 806800252618457711 809436369508355599 :=
  @Gold17Glue.link_of_run 80691776 262144 187 806800252618457711 80953920 809436369508355599 [(4096, 64)] (by decide) (by decide) cert304.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert305 : Checked 80953920 262144 809436369508355599 [(4096, 64)] 81216064 812082788530628233 := ⟨by decide +kernel⟩
private theorem link305 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 80953920 81216064 809436369508355599 812082788530628233 :=
  @Gold17Glue.link_of_run 80953920 262144 187 809436369508355599 81216064 812082788530628233 [(4096, 64)] (by decide) (by decide) cert305.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert306 : Checked 81216064 262144 812082788530628233 [(4096, 64)] 81478208 814711099883997759 := ⟨by decide +kernel⟩
private theorem link306 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 81216064 81478208 812082788530628233 814711099883997759 :=
  @Gold17Glue.link_of_run 81216064 262144 187 812082788530628233 81478208 814711099883997759 [(4096, 64)] (by decide) (by decide) cert306.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert307 : Checked 81478208 262144 814711099883997759 [(4096, 64)] 81740352 817321293247102057 := ⟨by decide +kernel⟩
private theorem link307 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 81478208 81740352 814711099883997759 817321293247102057 :=
  @Gold17Glue.link_of_run 81478208 262144 187 814711099883997759 81740352 817321293247102057 [(4096, 64)] (by decide) (by decide) cert307.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert308 : Checked 81740352 262144 817321293247102057 [(4096, 64)] 82002496 819949620611442123 := ⟨by decide +kernel⟩
private theorem link308 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 81740352 82002496 817321293247102057 819949620611442123 :=
  @Gold17Glue.link_of_run 81740352 262144 187 817321293247102057 82002496 819949620611442123 [(4096, 64)] (by decide) (by decide) cert308.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert309 : Checked 82002496 262144 819949620611442123 [(4096, 64)] 82264640 822555809566175281 := ⟨by decide +kernel⟩
private theorem link309 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 82002496 82264640 819949620611442123 822555809566175281 :=
  @Gold17Glue.link_of_run 82002496 262144 187 819949620611442123 82264640 822555809566175281 [(4096, 64)] (by decide) (by decide) cert309.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert310 : Checked 82264640 262144 822555809566175281 [(4096, 64)] 82526784 825173755918132282 := ⟨by decide +kernel⟩
private theorem link310 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 82264640 82526784 822555809566175281 825173755918132282 :=
  @Gold17Glue.link_of_run 82264640 262144 187 822555809566175281 82526784 825173755918132282 [(4096, 64)] (by decide) (by decide) cert310.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert311 : Checked 82526784 262144 825173755918132282 [(4096, 64)] 82788928 827803461214881799 := ⟨by decide +kernel⟩
private theorem link311 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 82526784 82788928 825173755918132282 827803461214881799 :=
  @Gold17Glue.link_of_run 82526784 262144 187 825173755918132282 82788928 827803461214881799 [(4096, 64)] (by decide) (by decide) cert311.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert312 : Checked 82788928 262144 827803461214881799 [(4096, 64)] 83051072 830440551546777130 := ⟨by decide +kernel⟩
private theorem link312 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 82788928 83051072 827803461214881799 830440551546777130 :=
  @Gold17Glue.link_of_run 82788928 262144 187 827803461214881799 83051072 830440551546777130 [(4096, 64)] (by decide) (by decide) cert312.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert313 : Checked 83051072 262144 830440551546777130 [(4096, 64)] 83313216 833039438452768655 := ⟨by decide +kernel⟩
private theorem link313 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 83051072 83313216 830440551546777130 833039438452768655 :=
  @Gold17Glue.link_of_run 83051072 262144 187 830440551546777130 83313216 833039438452768655 [(4096, 64)] (by decide) (by decide) cert313.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert314 : Checked 83313216 262144 833039438452768655 [(4096, 64)] 83575360 835658654498127021 := ⟨by decide +kernel⟩
private theorem link314 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 83313216 83575360 833039438452768655 835658654498127021 :=
  @Gold17Glue.link_of_run 83313216 262144 187 833039438452768655 83575360 835658654498127021 [(4096, 64)] (by decide) (by decide) cert314.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert315 : Checked 83575360 262144 835658654498127021 [(4096, 64)] 83837504 838284159401841995 := ⟨by decide +kernel⟩
private theorem link315 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 83575360 83837504 835658654498127021 838284159401841995 :=
  @Gold17Glue.link_of_run 83575360 262144 187 835658654498127021 83837504 838284159401841995 [(4096, 64)] (by decide) (by decide) cert315.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert316 : Checked 83837504 262144 838284159401841995 [(4096, 64)] 84099648 840907010076712667 := ⟨by decide +kernel⟩
private theorem link316 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 83837504 84099648 838284159401841995 840907010076712667 :=
  @Gold17Glue.link_of_run 83837504 262144 187 838284159401841995 84099648 840907010076712667 [(4096, 64)] (by decide) (by decide) cert316.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert317 : Checked 84099648 262144 840907010076712667 [(4096, 64)] 84361792 843521551101683130 := ⟨by decide +kernel⟩
private theorem link317 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 84099648 84361792 840907010076712667 843521551101683130 :=
  @Gold17Glue.link_of_run 84099648 262144 187 840907010076712667 84361792 843521551101683130 [(4096, 64)] (by decide) (by decide) cert317.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert318 : Checked 84361792 262144 843521551101683130 [(4096, 64)] 84623936 846137083760018930 := ⟨by decide +kernel⟩
private theorem link318 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 84361792 84623936 843521551101683130 846137083760018930 :=
  @Gold17Glue.link_of_run 84361792 262144 187 843521551101683130 84623936 846137083760018930 [(4096, 64)] (by decide) (by decide) cert318.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert319 : Checked 84623936 262144 846137083760018930 [(4096, 64)] 84886080 848756346876817085 := ⟨by decide +kernel⟩
private theorem link319 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 84623936 84886080 846137083760018930 848756346876817085 :=
  @Gold17Glue.link_of_run 84623936 262144 187 846137083760018930 84886080 848756346876817085 [(4096, 64)] (by decide) (by decide) cert319.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert320 : Checked 84886080 262144 848756346876817085 [(4096, 64)] 85148224 851367655154875277 := ⟨by decide +kernel⟩
private theorem link320 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 84886080 85148224 848756346876817085 851367655154875277 :=
  @Gold17Glue.link_of_run 84886080 262144 187 848756346876817085 85148224 851367655154875277 [(4096, 64)] (by decide) (by decide) cert320.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert321 : Checked 85148224 262144 851367655154875277 [(4096, 64)] 85410368 853992187003020462 := ⟨by decide +kernel⟩
private theorem link321 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 85148224 85410368 851367655154875277 853992187003020462 :=
  @Gold17Glue.link_of_run 85148224 262144 187 851367655154875277 85410368 853992187003020462 [(4096, 64)] (by decide) (by decide) cert321.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert322 : Checked 85410368 262144 853992187003020462 [(4096, 64)] 85672512 856618254594762962 := ⟨by decide +kernel⟩
private theorem link322 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 85410368 85672512 853992187003020462 856618254594762962 :=
  @Gold17Glue.link_of_run 85410368 262144 187 853992187003020462 85672512 856618254594762962 [(4096, 64)] (by decide) (by decide) cert322.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert323 : Checked 85672512 262144 856618254594762962 [(4096, 64)] 85934656 859240378841384331 := ⟨by decide +kernel⟩
private theorem link323 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 85672512 85934656 856618254594762962 859240378841384331 :=
  @Gold17Glue.link_of_run 85672512 262144 187 856618254594762962 85934656 859240378841384331 [(4096, 64)] (by decide) (by decide) cert323.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert324 : Checked 85934656 262144 859240378841384331 [(4096, 64)] 86196800 861855083817276732 := ⟨by decide +kernel⟩
private theorem link324 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 85934656 86196800 859240378841384331 861855083817276732 :=
  @Gold17Glue.link_of_run 85934656 262144 187 859240378841384331 86196800 861855083817276732 [(4096, 64)] (by decide) (by decide) cert324.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert325 : Checked 86196800 262144 861855083817276732 [(4096, 64)] 86458944 864479544304680767 := ⟨by decide +kernel⟩
private theorem link325 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 86196800 86458944 861855083817276732 864479544304680767 :=
  @Gold17Glue.link_of_run 86196800 262144 187 861855083817276732 86458944 864479544304680767 [(4096, 64)] (by decide) (by decide) cert325.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert326 : Checked 86458944 262144 864479544304680767 [(4096, 64)] 86721088 867102246150495428 := ⟨by decide +kernel⟩
private theorem link326 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 86458944 86721088 864479544304680767 867102246150495428 :=
  @Gold17Glue.link_of_run 86458944 262144 187 864479544304680767 86721088 867102246150495428 [(4096, 64)] (by decide) (by decide) cert326.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert327 : Checked 86721088 262144 867102246150495428 [(4096, 64)] 86983232 869721726025301024 := ⟨by decide +kernel⟩
private theorem link327 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 86721088 86983232 867102246150495428 869721726025301024 :=
  @Gold17Glue.link_of_run 86721088 262144 187 867102246150495428 86983232 869721726025301024 [(4096, 64)] (by decide) (by decide) cert327.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert328 : Checked 86983232 262144 869721726025301024 [(4096, 64)] 87245376 872350048352459742 := ⟨by decide +kernel⟩
private theorem link328 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 86983232 87245376 869721726025301024 872350048352459742 :=
  @Gold17Glue.link_of_run 86983232 262144 187 869721726025301024 87245376 872350048352459742 [(4096, 64)] (by decide) (by decide) cert328.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert329 : Checked 87245376 262144 872350048352459742 [(4096, 64)] 87507520 874952288220235264 := ⟨by decide +kernel⟩
private theorem link329 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 87245376 87507520 872350048352459742 874952288220235264 :=
  @Gold17Glue.link_of_run 87245376 262144 187 872350048352459742 87507520 874952288220235264 [(4096, 64)] (by decide) (by decide) cert329.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert330 : Checked 87507520 262144 874952288220235264 [(4096, 64)] 87769664 877569584404797230 := ⟨by decide +kernel⟩
private theorem link330 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 87507520 87769664 874952288220235264 877569584404797230 :=
  @Gold17Glue.link_of_run 87507520 262144 187 874952288220235264 87769664 877569584404797230 [(4096, 64)] (by decide) (by decide) cert330.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert331 : Checked 87769664 262144 877569584404797230 [(4096, 64)] 88031808 880202491158351568 := ⟨by decide +kernel⟩
private theorem link331 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 87769664 88031808 877569584404797230 880202491158351568 :=
  @Gold17Glue.link_of_run 87769664 262144 187 877569584404797230 88031808 880202491158351568 [(4096, 64)] (by decide) (by decide) cert331.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert332 : Checked 88031808 262144 880202491158351568 [(4096, 64)] 88293952 882845705916912783 := ⟨by decide +kernel⟩
private theorem link332 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 88031808 88293952 880202491158351568 882845705916912783 :=
  @Gold17Glue.link_of_run 88031808 262144 187 880202491158351568 88293952 882845705916912783 [(4096, 64)] (by decide) (by decide) cert332.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert333 : Checked 88293952 262144 882845705916912783 [(4096, 64)] 88556096 885438114683455086 := ⟨by decide +kernel⟩
private theorem link333 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 88293952 88556096 882845705916912783 885438114683455086 :=
  @Gold17Glue.link_of_run 88293952 262144 187 882845705916912783 88556096 885438114683455086 [(4096, 64)] (by decide) (by decide) cert333.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert334 : Checked 88556096 262144 885438114683455086 [(4096, 64)] 88818240 888067911193002213 := ⟨by decide +kernel⟩
private theorem link334 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 88556096 88818240 885438114683455086 888067911193002213 :=
  @Gold17Glue.link_of_run 88556096 262144 187 885438114683455086 88818240 888067911193002213 [(4096, 64)] (by decide) (by decide) cert334.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert335 : Checked 88818240 262144 888067911193002213 [(4096, 64)] 89080384 890695019565346228 := ⟨by decide +kernel⟩
private theorem link335 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 88818240 89080384 888067911193002213 890695019565346228 :=
  @Gold17Glue.link_of_run 88818240 262144 187 888067911193002213 89080384 890695019565346228 [(4096, 64)] (by decide) (by decide) cert335.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert336 : Checked 89080384 262144 890695019565346228 [(4096, 64)] 89342528 893327676605370654 := ⟨by decide +kernel⟩
private theorem link336 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 89080384 89342528 890695019565346228 893327676605370654 :=
  @Gold17Glue.link_of_run 89080384 262144 187 890695019565346228 89342528 893327676605370654 [(4096, 64)] (by decide) (by decide) cert336.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert337 : Checked 89342528 262144 893327676605370654 [(4096, 64)] 89604672 895928348402247066 := ⟨by decide +kernel⟩
private theorem link337 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 89342528 89604672 893327676605370654 895928348402247066 :=
  @Gold17Glue.link_of_run 89342528 262144 187 893327676605370654 89604672 895928348402247066 [(4096, 64)] (by decide) (by decide) cert337.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert338 : Checked 89604672 262144 895928348402247066 [(4096, 38), (2048, 2), (4096, 1), (2048, 48)] 89866816 898529070456519231 := ⟨by decide +kernel⟩
private theorem link338 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 89604672 89866816 895928348402247066 898529070456519231 :=
  @Gold17Glue.link_of_run 89604672 262144 187 895928348402247066 89866816 898529070456519231 [(4096, 38), (2048, 2), (4096, 1), (2048, 48)] (by decide) (by decide) cert338.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert339 : Checked 89866816 262144 898529070456519231 [(2048, 26), (4096, 1), (2048, 72), (4096, 3), (2048, 1), (4096, 6), (2048, 2), (4096, 3), (2048, 1)] 90128960 901157497366455368 := ⟨by decide +kernel⟩
private theorem link339 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 89866816 90128960 898529070456519231 901157497366455368 :=
  @Gold17Glue.link_of_run 89866816 262144 187 898529070456519231 90128960 901157497366455368 [(2048, 26), (4096, 1), (2048, 72), (4096, 3), (2048, 1), (4096, 6), (2048, 2), (4096, 3), (2048, 1)] (by decide) (by decide) cert339.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert340 : Checked 90128960 262144 901157497366455368 [(4096, 64)] 90391104 903789819938854167 := ⟨by decide +kernel⟩
private theorem link340 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 90128960 90391104 901157497366455368 903789819938854167 :=
  @Gold17Glue.link_of_run 90128960 262144 187 901157497366455368 90391104 903789819938854167 [(4096, 64)] (by decide) (by decide) cert340.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert341 : Checked 90391104 262144 903789819938854167 [(4096, 64)] 90653248 906407169012861600 := ⟨by decide +kernel⟩
private theorem link341 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 90391104 90653248 903789819938854167 906407169012861600 :=
  @Gold17Glue.link_of_run 90391104 262144 187 903789819938854167 90653248 906407169012861600 [(4096, 64)] (by decide) (by decide) cert341.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert342 : Checked 90653248 262144 906407169012861600 [(4096, 64)] 90915392 909029329522378505 := ⟨by decide +kernel⟩
private theorem link342 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 90653248 90915392 906407169012861600 909029329522378505 :=
  @Gold17Glue.link_of_run 90653248 262144 187 906407169012861600 90915392 909029329522378505 [(4096, 64)] (by decide) (by decide) cert342.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert343 : Checked 90915392 262144 909029329522378505 [(4096, 64)] 91177536 911652818622780262 := ⟨by decide +kernel⟩
private theorem link343 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 90915392 91177536 909029329522378505 911652818622780262 :=
  @Gold17Glue.link_of_run 90915392 262144 187 909029329522378505 91177536 911652818622780262 [(4096, 64)] (by decide) (by decide) cert343.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert344 : Checked 91177536 262144 911652818622780262 [(4096, 64)] 91439680 914278918035444179 := ⟨by decide +kernel⟩
private theorem link344 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 91177536 91439680 911652818622780262 914278918035444179 :=
  @Gold17Glue.link_of_run 91177536 262144 187 911652818622780262 91439680 914278918035444179 [(4096, 64)] (by decide) (by decide) cert344.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert345 : Checked 91439680 262144 914278918035444179 [(4096, 64)] 91701824 916910013056543800 := ⟨by decide +kernel⟩
private theorem link345 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 91439680 91701824 914278918035444179 916910013056543800 :=
  @Gold17Glue.link_of_run 91439680 262144 187 914278918035444179 91701824 916910013056543800 [(4096, 64)] (by decide) (by decide) cert345.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert346 : Checked 91701824 262144 916910013056543800 [(4096, 64)] 91963968 919522999634562646 := ⟨by decide +kernel⟩
private theorem link346 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 91701824 91963968 916910013056543800 919522999634562646 :=
  @Gold17Glue.link_of_run 91701824 262144 187 916910013056543800 91963968 919522999634562646 [(4096, 64)] (by decide) (by decide) cert346.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert347 : Checked 91963968 262144 919522999634562646 [(4096, 64)] 92226112 922145744775057133 := ⟨by decide +kernel⟩
private theorem link347 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 91963968 92226112 919522999634562646 922145744775057133 :=
  @Gold17Glue.link_of_run 91963968 262144 187 919522999634562646 92226112 922145744775057133 [(4096, 64)] (by decide) (by decide) cert347.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert348 : Checked 92226112 262144 922145744775057133 [(4096, 64)] 92488256 924757341902084375 := ⟨by decide +kernel⟩
private theorem link348 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 92226112 92488256 922145744775057133 924757341902084375 :=
  @Gold17Glue.link_of_run 92226112 262144 187 922145744775057133 92488256 924757341902084375 [(4096, 64)] (by decide) (by decide) cert348.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert349 : Checked 92488256 262144 924757341902084375 [(4096, 64)] 92750400 927388603856548232 := ⟨by decide +kernel⟩
private theorem link349 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 92488256 92750400 924757341902084375 927388603856548232 :=
  @Gold17Glue.link_of_run 92488256 262144 187 924757341902084375 92750400 927388603856548232 [(4096, 64)] (by decide) (by decide) cert349.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert350 : Checked 92750400 262144 927388603856548232 [(4096, 64)] 93012544 929994400745797299 := ⟨by decide +kernel⟩
private theorem link350 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 92750400 93012544 927388603856548232 929994400745797299 :=
  @Gold17Glue.link_of_run 92750400 262144 187 927388603856548232 93012544 929994400745797299 [(4096, 64)] (by decide) (by decide) cert350.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert351 : Checked 93012544 262144 929994400745797299 [(4096, 8), (2048, 1), (4096, 6), (2048, 1), (4096, 3), (2048, 1), (4096, 12), (2048, 3), (4096, 32)] 93274688 932611976032746257 := ⟨by decide +kernel⟩
private theorem link351 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 93012544 93274688 929994400745797299 932611976032746257 :=
  @Gold17Glue.link_of_run 93012544 262144 187 929994400745797299 93274688 932611976032746257 [(4096, 8), (2048, 1), (4096, 6), (2048, 1), (4096, 3), (2048, 1), (4096, 12), (2048, 3), (4096, 32)] (by decide) (by decide) cert351.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert352 : Checked 93274688 262144 932611976032746257 [(4096, 3), (2048, 3), (4096, 1), (2048, 1), (4096, 3), (2048, 1), (4096, 54), (2048, 1)] 93536832 935239128089869104 := ⟨by decide +kernel⟩
private theorem link352 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 93274688 93536832 932611976032746257 935239128089869104 :=
  @Gold17Glue.link_of_run 93274688 262144 187 932611976032746257 93536832 935239128089869104 [(4096, 3), (2048, 3), (4096, 1), (2048, 1), (4096, 3), (2048, 1), (4096, 54), (2048, 1)] (by decide) (by decide) cert352.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert353 : Checked 93536832 262144 935239128089869104 [(4096, 40), (2048, 29), (4096, 1), (2048, 1), (4096, 2), (2048, 12)] 93798976 937839699345523255 := ⟨by decide +kernel⟩
private theorem link353 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 93536832 93798976 935239128089869104 937839699345523255 :=
  @Gold17Glue.link_of_run 93536832 262144 187 935239128089869104 93798976 937839699345523255 [(4096, 40), (2048, 29), (4096, 1), (2048, 1), (4096, 2), (2048, 12)] (by decide) (by decide) cert353.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert354 : Checked 93798976 262144 937839699345523255 [(2048, 45), (4096, 1), (2048, 1), (4096, 14), (2048, 1), (4096, 5), (2048, 1), (4096, 4), (2048, 2), (4096, 15)] 94061120 940484542673228394 := ⟨by decide +kernel⟩
private theorem link354 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 93798976 94061120 937839699345523255 940484542673228394 :=
  @Gold17Glue.link_of_run 93798976 262144 187 937839699345523255 94061120 940484542673228394 [(2048, 45), (4096, 1), (2048, 1), (4096, 14), (2048, 1), (4096, 5), (2048, 1), (4096, 4), (2048, 2), (4096, 15)] (by decide) (by decide) cert354.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert355 : Checked 94061120 262144 940484542673228394 [(4096, 64)] 94323264 943100776659889740 := ⟨by decide +kernel⟩
private theorem link355 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 94061120 94323264 940484542673228394 943100776659889740 :=
  @Gold17Glue.link_of_run 94061120 262144 187 940484542673228394 94323264 943100776659889740 [(4096, 64)] (by decide) (by decide) cert355.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert356 : Checked 94323264 262144 943100776659889740 [(4096, 64)] 94585408 945713917427472601 := ⟨by decide +kernel⟩
private theorem link356 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 94323264 94585408 943100776659889740 945713917427472601 :=
  @Gold17Glue.link_of_run 94323264 262144 187 943100776659889740 94585408 945713917427472601 [(4096, 64)] (by decide) (by decide) cert356.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert357 : Checked 94585408 262144 945713917427472601 [(4096, 64)] 94847552 948353533378538154 := ⟨by decide +kernel⟩
private theorem link357 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 94585408 94847552 945713917427472601 948353533378538154 :=
  @Gold17Glue.link_of_run 94585408 262144 187 945713917427472601 94847552 948353533378538154 [(4096, 64)] (by decide) (by decide) cert357.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert358 : Checked 94847552 262144 948353533378538154 [(4096, 64)] 95109696 950984544467185901 := ⟨by decide +kernel⟩
private theorem link358 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 94847552 95109696 948353533378538154 950984544467185901 :=
  @Gold17Glue.link_of_run 94847552 262144 187 948353533378538154 95109696 950984544467185901 [(4096, 64)] (by decide) (by decide) cert358.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert359 : Checked 95109696 262144 950984544467185901 [(4096, 64)] 95371840 953597395250032938 := ⟨by decide +kernel⟩
private theorem link359 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 95109696 95371840 950984544467185901 953597395250032938 :=
  @Gold17Glue.link_of_run 95109696 262144 187 950984544467185901 95371840 953597395250032938 [(4096, 64)] (by decide) (by decide) cert359.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert360 : Checked 95371840 262144 953597395250032938 [(4096, 64)] 95633984 956231031817158298 := ⟨by decide +kernel⟩
private theorem link360 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 95371840 95633984 953597395250032938 956231031817158298 :=
  @Gold17Glue.link_of_run 95371840 262144 187 953597395250032938 95633984 956231031817158298 [(4096, 64)] (by decide) (by decide) cert360.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert361 : Checked 95633984 262144 956231031817158298 [(4096, 64)] 95896128 958852750527254464 := ⟨by decide +kernel⟩
private theorem link361 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 95633984 95896128 956231031817158298 958852750527254464 :=
  @Gold17Glue.link_of_run 95633984 262144 187 956231031817158298 95896128 958852750527254464 [(4096, 64)] (by decide) (by decide) cert361.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert362 : Checked 95896128 262144 958852750527254464 [(4096, 64)] 96158272 961472468780840930 := ⟨by decide +kernel⟩
private theorem link362 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 95896128 96158272 958852750527254464 961472468780840930 :=
  @Gold17Glue.link_of_run 95896128 262144 187 958852750527254464 96158272 961472468780840930 [(4096, 64)] (by decide) (by decide) cert362.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert363 : Checked 96158272 262144 961472468780840930 [(4096, 64)] 96420416 964092760655706169 := ⟨by decide +kernel⟩
private theorem link363 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 96158272 96420416 961472468780840930 964092760655706169 :=
  @Gold17Glue.link_of_run 96158272 262144 187 961472468780840930 96420416 964092760655706169 [(4096, 64)] (by decide) (by decide) cert363.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert364 : Checked 96420416 262144 964092760655706169 [(4096, 64)] 96682560 966715830374097486 := ⟨by decide +kernel⟩
private theorem link364 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 96420416 96682560 964092760655706169 966715830374097486 :=
  @Gold17Glue.link_of_run 96420416 262144 187 964092760655706169 96682560 966715830374097486 [(4096, 64)] (by decide) (by decide) cert364.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert365 : Checked 96682560 262144 966715830374097486 [(4096, 64)] 96944704 969330458993542484 := ⟨by decide +kernel⟩
private theorem link365 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 96682560 96944704 966715830374097486 969330458993542484 :=
  @Gold17Glue.link_of_run 96682560 262144 187 966715830374097486 96944704 969330458993542484 [(4096, 64)] (by decide) (by decide) cert365.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert366 : Checked 96944704 262144 969330458993542484 [(4096, 64)] 97206848 971946574515390485 := ⟨by decide +kernel⟩
private theorem link366 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 96944704 97206848 969330458993542484 971946574515390485 :=
  @Gold17Glue.link_of_run 96944704 262144 187 969330458993542484 97206848 971946574515390485 [(4096, 64)] (by decide) (by decide) cert366.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert367 : Checked 97206848 262144 971946574515390485 [(4096, 64)] 97468992 974574847720411662 := ⟨by decide +kernel⟩
private theorem link367 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 97206848 97468992 971946574515390485 974574847720411662 :=
  @Gold17Glue.link_of_run 97206848 262144 187 971946574515390485 97468992 974574847720411662 [(4096, 64)] (by decide) (by decide) cert367.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert368 : Checked 97468992 262144 974574847720411662 [(4096, 64)] 97731136 977212885939800987 := ⟨by decide +kernel⟩
private theorem link368 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 97468992 97731136 974574847720411662 977212885939800987 :=
  @Gold17Glue.link_of_run 97468992 262144 187 974574847720411662 97731136 977212885939800987 [(4096, 64)] (by decide) (by decide) cert368.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert369 : Checked 97731136 262144 977212885939800987 [(4096, 64)] 97993280 979843582102766197 := ⟨by decide +kernel⟩
private theorem link369 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 97731136 97993280 977212885939800987 979843582102766197 :=
  @Gold17Glue.link_of_run 97731136 262144 187 977212885939800987 97993280 979843582102766197 [(4096, 64)] (by decide) (by decide) cert369.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert370 : Checked 97993280 262144 979843582102766197 [(4096, 64)] 98255424 982445771057377765 := ⟨by decide +kernel⟩
private theorem link370 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 97993280 98255424 979843582102766197 982445771057377765 :=
  @Gold17Glue.link_of_run 97993280 262144 187 979843582102766197 98255424 982445771057377765 [(4096, 64)] (by decide) (by decide) cert370.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert371 : Checked 98255424 262144 982445771057377765 [(4096, 64)] 98517568 985073550336196209 := ⟨by decide +kernel⟩
private theorem link371 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 98255424 98517568 982445771057377765 985073550336196209 :=
  @Gold17Glue.link_of_run 98255424 262144 187 982445771057377765 98517568 985073550336196209 [(4096, 64)] (by decide) (by decide) cert371.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert372 : Checked 98517568 262144 985073550336196209 [(4096, 64)] 98779712 987680723888770868 := ⟨by decide +kernel⟩
private theorem link372 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 98517568 98779712 985073550336196209 987680723888770868 :=
  @Gold17Glue.link_of_run 98517568 262144 187 985073550336196209 98779712 987680723888770868 [(4096, 64)] (by decide) (by decide) cert372.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert373 : Checked 98779712 262144 987680723888770868 [(4096, 64)] 99041856 990302082797196646 := ⟨by decide +kernel⟩
private theorem link373 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 98779712 99041856 987680723888770868 990302082797196646 :=
  @Gold17Glue.link_of_run 98779712 262144 187 987680723888770868 99041856 990302082797196646 [(4096, 64)] (by decide) (by decide) cert373.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert374 : Checked 99041856 262144 990302082797196646 [(4096, 64)] 99304000 992901354458104424 := ⟨by decide +kernel⟩
private theorem link374 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 99041856 99304000 990302082797196646 992901354458104424 :=
  @Gold17Glue.link_of_run 99041856 262144 187 990302082797196646 99304000 992901354458104424 [(4096, 64)] (by decide) (by decide) cert374.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert375 : Checked 99304000 262144 992901354458104424 [(4096, 35), (2048, 1), (4096, 28), (2048, 1)] 99566144 995524017928973344 := ⟨by decide +kernel⟩
private theorem link375 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 99304000 99566144 992901354458104424 995524017928973344 :=
  @Gold17Glue.link_of_run 99304000 262144 187 992901354458104424 99566144 995524017928973344 [(4096, 35), (2048, 1), (4096, 28), (2048, 1)] (by decide) (by decide) cert375.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert376 : Checked 99566144 262144 995524017928973344 [(4096, 64)] 99828288 998147975977271225 := ⟨by decide +kernel⟩
private theorem link376 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 99566144 99828288 995524017928973344 998147975977271225 :=
  @Gold17Glue.link_of_run 99566144 262144 187 995524017928973344 99828288 998147975977271225 [(4096, 64)] (by decide) (by decide) cert376.verified


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def cert377 : Checked 99828288 262144 998147975977271225 [(4096, 64)] 100090432 1000775993033760437 := ⟨by decide +kernel⟩
private theorem link377 : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 99828288 100090432 998147975977271225 1000775993033760437 :=
  @Gold17Glue.link_of_run 99828288 262144 187 998147975977271225 100090432 1000775993033760437 [(4096, 64)] (by decide) (by decide) cert377.verified


private theorem interval : Gold17Grid.Link Gold17Cell.T Gold17Log.scale 187 1000000 100090432 9984800000000000 1000775993033760437 :=
  (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1000000 50545216 100090432 9984800000000000 505382496844359826 1000775993033760437 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1000000 25641536 50545216 9984800000000000 256347947582365507 505382496844359826 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1000000 13320768 25641536 9984800000000000 133168717663363426 256347947582365507 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1000000 7029312 13320768 9984800000000000 70272275638779102 133168717663363426 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1000000 3883584 7029312 9984800000000000 38813855849863641 70272275638779102 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1000000 2310720 3883584 9984800000000000 23094122781658431 38813855849863641 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1000000 1524288 2310720 9984800000000000 15233751152638375 23094122781658431 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1000000 1262144 1524288 9984800000000000 12609481996616613 15233751152638375 link0 link1) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1524288 1786432 2310720 15233751152638375 17844701145879720 23094122781658431 link2 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 1786432 2048576 2310720 17844701145879720 20473222229266799 23094122781658431 link3 link4))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 2310720 3097152 3883584 23094122781658431 30951902628582801 38813855849863641 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 2310720 2572864 3097152 23094122781658431 25707387431651589 30951902628582801 link5 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 2572864 2835008 3097152 25707387431651589 28337140076521222 30951902628582801 link6 link7)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 3097152 3359296 3883584 30951902628582801 33572805591164660 38813855849863641 link8 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 3359296 3621440 3883584 33572805591164660 36190517410793642 38813855849863641 link9 link10)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 3883584 5456448 7029312 38813855849863641 54545789315884576 70272275638779102 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 3883584 4670016 5456448 38813855849863641 46672386916517349 54545789315884576 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 3883584 4145728 4670016 38813855849863641 41430953531032859 46672386916517349 link11 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 4145728 4407872 4670016 41430953531032859 44044280952468252 46672386916517349 link12 link13)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 4670016 4932160 5456448 46672386916517349 49300609794141622 54545789315884576 link14 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 4932160 5194304 5456448 49300609794141622 51918605584725243 54545789315884576 link15 link16))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 5456448 6242880 7029312 54545789315884576 62394410025058476 70272275638779102 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 5456448 5718592 6242880 54545789315884576 57159083540711781 62394410025058476 link17 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 5718592 5980736 6242880 57159083540711781 59778380802429103 62394410025058476 link18 link19)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 6242880 6505024 7029312 62394410025058476 65015430913261932 70272275638779102 link20 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 6505024 6767168 7029312 65015430913261932 67640221691778848 70272275638779102 link21 link22))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 7029312 10175040 13320768 70272275638779102 101706848620009260 133168717663363426 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 7029312 8602176 10175040 70272275638779102 85992185789628277 101706848620009260 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 7029312 7815744 8602176 70272275638779102 78125830159378467 85992185789628277 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 7029312 7291456 7815744 70272275638779102 72893357300915312 78125830159378467 link23 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 7291456 7553600 7815744 72893357300915312 75507282460716296 78125830159378467 link24 link25)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 7815744 8077888 8602176 78125830159378467 80746576207116033 85992185789628277 link26 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 8077888 8340032 8602176 80746576207116033 83365199352008125 85992185789628277 link27 link28))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 8602176 9388608 10175040 85992185789628277 93857480276296307 101706848620009260 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 8602176 8864320 9388608 85992185789628277 88615065711450032 93857480276296307 link29 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 8864320 9126464 9388608 88615065711450032 91226791011471701 93857480276296307 link30 link31)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 9388608 9650752 10175040 93857480276296307 96477816491048829 101706848620009260 link32 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 9650752 9912896 10175040 96477816491048829 99088728959061501 101706848620009260 link33 link34)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 10175040 11747904 13320768 101706848620009260 117445971787374276 133168717663363426 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 10175040 10961472 11747904 101706848620009260 109580218071323297 117445971787374276 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 10175040 10437184 10961472 101706848620009260 104328512339488288 109580218071323297 link35 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 10437184 10699328 10961472 104328512339488288 106958934366345787 109580218071323297 link36 link37)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 10961472 11223616 11747904 109580218071323297 112202450874031527 117445971787374276 link38 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 11223616 11485760 11747904 112202450874031527 114817577585833507 117445971787374276 link39 link40))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 11747904 12534336 13320768 117445971787374276 125315127417341830 133168717663363426 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 11747904 12010048 12534336 117445971787374276 120067385386506672 125315127417341830 link41 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 12010048 12272192 12534336 120067385386506672 122686929790212378 125315127417341830 link42 link43)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 12534336 12796480 13320768 125315127417341830 127942283908467159 133168717663363426 link44 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 12796480 13058624 13320768 127942283908467159 130550618533082716 133168717663363426 link45 link46)))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 13320768 19350080 25641536 133168717663363426 193450385317151096 256347947582365507 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 13320768 16204352 19350080 133168717663363426 161988906883673592 193450385317151096 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 13320768 14631488 16204352 133168717663363426 146271076389298596 161988906883673592 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 13320768 13845056 14631488 133168717663363426 138409030968023477 146271076389298596 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 13320768 13582912 13845056 133168717663363426 135776496465073399 138409030968023477 link47 link48) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 13845056 14107200 14631488 138409030968023477 141026170962365404 146271076389298596 link49 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 14107200 14369344 14631488 141026170962365404 143654674443688281 146271076389298596 link50 link51))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 14631488 15417920 16204352 146271076389298596 154122095681266295 161988906883673592 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 14631488 14893632 15417920 146271076389298596 148895274987989633 154122095681266295 link52 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 14893632 15155776 15417920 148895274987989633 151506410458525738 154122095681266295 link53 link54)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 15417920 15680064 16204352 154122095681266295 156754386339219030 161988906883673592 link55 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 15680064 15942208 16204352 156754386339219030 159378559634483148 161988906883673592 link56 link57)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 16204352 17777216 19350080 161988906883673592 177732820461910065 193450385317151096 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 16204352 16990784 17777216 161988906883673592 169864992982105956 177732820461910065 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 16204352 16466496 16990784 161988906883673592 164608109720760633 169864992982105956 link58 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 16466496 16728640 16990784 164608109720760633 167230989313534099 169864992982105956 link59 link60)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 16990784 17252928 17777216 169864992982105956 172476450609478401 177732820461910065 link61 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 17252928 17515072 17777216 172476450609478401 175121470171109102 177732820461910065 link62 link63))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 17777216 18563648 19350080 177732820461910065 185586590416079902 193450385317151096 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 17777216 18039360 18563648 177732820461910065 180361845450874954 185586590416079902 link64 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 18039360 18301504 18563648 180361845450874954 182978454273429237 185586590416079902 link65 link66)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 18563648 18825792 19350080 185586590416079902 188215177353503917 193450385317151096 link67 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 18825792 19087936 19350080 188215177353503917 190837575982343611 193450385317151096 link68 link69))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 19350080 22495808 25641536 193450385317151096 224890400686965710 256347947582365507 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 19350080 20922944 22495808 193450385317151096 209179977494610075 224890400686965710 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 19350080 20136512 20922944 193450385317151096 201324205856052089 209179977494610075 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 19350080 19612224 20136512 193450385317151096 196067648318017853 201324205856052089 link70 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 19612224 19874368 20136512 196067648318017853 198696744819963614 201324205856052089 link71 link72)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 20136512 20398656 20922944 201324205856052089 203939571436048493 209179977494610075 link73 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 20398656 20660800 20922944 203939571436048493 206554074244536355 209179977494610075 link74 link75))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 20922944 21709376 22495808 209179977494610075 217044683186009377 224890400686965710 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 20922944 21185088 21709376 209179977494610075 211795019287852130 217044683186009377 link76 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 21185088 21447232 21709376 211795019287852130 214418900941636400 217044683186009377 link77 link78)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 21709376 21971520 22495808 217044683186009377 219678597242923361 224890400686965710 link79 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 21971520 22233664 22495808 219678597242923361 222278683279048900 224890400686965710 link80 link81)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 22495808 24068672 25641536 224890400686965710 240629784353130649 256347947582365507 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 22495808 23282240 24068672 224890400686965710 232770824602113903 240629784353130649 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 22495808 22757952 23282240 224890400686965710 227525762161897743 232770824602113903 link82 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 22757952 23020096 23282240 227525762161897743 230151057776442971 232770824602113903 link83 link84)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 23282240 23544384 24068672 232770824602113903 235391311198370888 240629784353130649 link85 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 23544384 23806528 24068672 235391311198370888 238005875998109814 240629784353130649 link86 link87))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 24068672 24855104 25641536 240629784353130649 248499267455981977 256347947582365507 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 24068672 24330816 24855104 240629784353130649 243259966062479172 248499267455981977 link88 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 24330816 24592960 24855104 243259966062479172 245879563124233040 248499267455981977 link89 link90)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 24855104 25117248 25641536 248499267455981977 251127753199130504 256347947582365507 link91 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 25117248 25379392 25641536 251127753199130504 253722057298308482 256347947582365507 link92 link93))))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 25641536 37962304 50545216 256347947582365507 379525614450088634 505382496844359826 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 25641536 31670848 37962304 256347947582365507 316650960777627866 379525614450088634 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 25641536 28525120 31670848 256347947582365507 285202785014205976 316650960777627866 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 25641536 26952256 28525120 256347947582365507 269463954053212717 285202785014205976 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 25641536 26165824 26952256 256347947582365507 261597776931052706 269463954053212717 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 25641536 25903680 26165824 256347947582365507 258972852750342634 261597776931052706 link94 link95) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 26165824 26427968 26952256 261597776931052706 264224246639315786 269463954053212717 link96 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 26427968 26690112 26952256 264224246639315786 266845741462442794 269463954053212717 link97 link98))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 26952256 27738688 28525120 269463954053212717 277337910876608417 285202785014205976 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 26952256 27214400 27738688 269463954053212717 272089299281141168 277337910876608417 link99 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 27214400 27476544 27738688 272089299281141168 274706364999812338 277337910876608417 link100 link101)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 27738688 28000832 28525120 277337910876608417 279949821926626475 285202785014205976 link102 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 28000832 28262976 28525120 279949821926626475 282573276825461982 285202785014205976 link103 link104)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 28525120 30097984 31670848 285202785014205976 300936615685584694 316650960777627866 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 28525120 29311552 30097984 285202785014205976 293051091145544543 300936615685584694 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 28525120 28787264 29311552 285202785014205976 287814640661672245 293051091145544543 link105 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 28787264 29049408 29311552 287814640661672245 290435957697211408 293051091145544543 link106 link107)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 29311552 29573696 30097984 293051091145544543 295663452933351152 300936615685584694 link108 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 29573696 29835840 30097984 295663452933351152 298284042584301664 300936615685584694 link109 link110))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 30097984 30884416 31670848 300936615685584694 308818768626613220 316650960777627866 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 30097984 30360128 30884416 300936615685584694 303568658752301648 308818768626613220 link111 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 30360128 30622272 30884416 303568658752301648 306186513304489155 308818768626613220 link112 link113)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 30884416 31146560 31670848 308818768626613220 311424031253710253 316650960777627866 link114 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 31146560 31408704 31670848 311424031253710253 314040230341586712 316650960777627866 link115 link116))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 31670848 34816576 37962304 316650960777627866 348078482022464099 379525614450088634 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 31670848 33243712 34816576 316650960777627866 332387077031901024 348078482022464099 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 31670848 32457280 33243712 316650960777627866 324521377805426678 332387077031901024 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 31670848 31932992 32457280 316650960777627866 319274687345958223 324521377805426678 link117 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 31932992 32195136 32457280 319274687345958223 321895685356553922 324521377805426678 link118 link119)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 32457280 32719424 33243712 324521377805426678 327149160558255034 332387077031901024 link120 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 32719424 32981568 33243712 327149160558255034 329771932400702973 332387077031901024 link121 link122))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 33243712 34030144 34816576 332387077031901024 340252428496452311 348078482022464099 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 33243712 33505856 34030144 332387077031901024 335021772661948101 340252428496452311 link123 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 33505856 33768000 34030144 335021772661948101 337639290712467044 340252428496452311 link124 link125)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 34030144 34292288 34816576 340252428496452311 342855107949726013 348078482022464099 link126 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 34292288 34554432 34816576 342855107949726013 345469696494933941 348078482022464099 link127 link128)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 34816576 36389440 37962304 348078482022464099 363814992434721551 379525614450088634 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 34816576 35603008 36389440 348078482022464099 355942171280587563 363814992434721551 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 34816576 35078720 35603008 348078482022464099 350697255041104771 355942171280587563 link129 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 35078720 35340864 35603008 350697255041104771 353323586501718171 355942171280587563 link130 link131)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 35603008 35865152 36389440 355942171280587563 358566734701410523 363814992434721551 link132 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 35865152 36127296 36389440 358566734701410523 361188054265760659 363814992434721551 link133 link134))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 36389440 37175872 37962304 363814992434721551 371674082588188107 379525614450088634 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 36389440 36651584 37175872 363814992434721551 366431697399998533 371674082588188107 link135 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 36651584 36913728 37175872 366431697399998533 369027524962094905 371674082588188107 link136 link137)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 37175872 37438016 37962304 371674082588188107 374285969956054321 379525614450088634 link138 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 37438016 37700160 37962304 374285969956054321 376913207279674284 379525614450088634 link139 link140)))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 37962304 44253760 50545216 379525614450088634 442445617055978970 505382496844359826 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 37962304 41108032 44253760 379525614450088634 411030719242605676 442445617055978970 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 37962304 39535168 41108032 379525614450088634 395305387762309837 411030719242605676 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 37962304 38748736 39535168 379525614450088634 387412139248481335 395305387762309837 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 37962304 38224448 38748736 379525614450088634 382157908309161200 387412139248481335 link141 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 38224448 38486592 38748736 382157908309161200 384787217002022788 387412139248481335 link142 link143)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 38748736 39010880 39535168 387412139248481335 390039298173971477 395305387762309837 link144 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 39010880 39273024 39535168 390039298173971477 392662748547694130 395305387762309837 link145 link146))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 39535168 40321600 41108032 395305387762309837 403171383995226068 411030719242605676 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 39535168 39797312 40321600 395305387762309837 397933108754584055 403171383995226068 link147 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 39797312 40059456 40321600 397933108754584055 400536089982321948 403171383995226068 link148 link149)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 40321600 40583744 41108032 403171383995226068 405781380403120431 411030719242605676 link150 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 40583744 40845888 41108032 405781380403120431 408421955109000430 411030719242605676 link151 link152)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 41108032 42680896 44253760 411030719242605676 426745671809679057 442445617055978970 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 41108032 41894464 42680896 411030719242605676 418884605472647459 426745671809679057 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 41108032 41370176 41894464 411030719242605676 413648320459483729 418884605472647459 link153 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 41370176 41632320 41894464 413648320459483729 416250202382995386 418884605472647459 link154 link155)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 41894464 42156608 42680896 418884605472647459 421491865183632700 426745671809679057 link156 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 42156608 42418752 42680896 421491865183632700 424123750330497732 426745671809679057 link157 link158))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 42680896 43467328 44253760 426745671809679057 434595125734667578 442445617055978970 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 42680896 42943040 43467328 426745671809679057 429355857687678262 434595125734667578 link159 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 42943040 43205184 43467328 429355857687678262 431972930230477033 434595125734667578 link160 link161)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 43467328 43729472 44253760 434595125734667578 437208190784730671 442445617055978970 link162 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 43729472 43991616 44253760 437208190784730671 439837109443277110 442445617055978970 link163 link164))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 44253760 47399488 50545216 442445617055978970 473937941513149737 505382496844359826 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 44253760 45826624 47399488 442445617055978970 458211650049571706 473937941513149737 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 44253760 45040192 45826624 442445617055978970 450318475552471102 458211650049571706 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 44253760 44515904 45040192 442445617055978970 445067151224239016 450318475552471102 link165 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 44515904 44778048 45040192 445067151224239016 447708761465777812 450318475552471102 link166 link167)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 45040192 45302336 45826624 450318475552471102 452953903359686583 458211650049571706 link168 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 45302336 45564480 45826624 452953903359686583 455591429739007144 458211650049571706 link169 link170))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 45826624 46613056 47399488 458211650049571706 466072628468338896 473937941513149737 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 45826624 46088768 46613056 458211650049571706 460840484155680473 466072628468338896 link171 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 46088768 46350912 46613056 460840484155680473 463448988472637604 466072628468338896 link172 link173)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 46613056 46875200 47399488 466072628468338896 468697633124866463 473937941513149737 link174 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 46875200 47137344 47399488 468697633124866463 471315166420641782 473937941513149737 link175 link176)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 47399488 48972352 50545216 473937941513149737 489632594163022729 505382496844359826 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 47399488 48185920 48972352 473937941513149737 481778991505590602 489632594163022729 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 47399488 47661632 48185920 473937941513149737 476548986343907437 481778991505590602 link177 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 47661632 47923776 48185920 476548986343907437 479174814398561187 481778991505590602 link178 link179)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 48185920 48448064 48972352 481778991505590602 484392461180357131 489632594163022729 link180 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 48448064 48710208 48972352 484392461180357131 487013809160995266 489632594163022729 link181 link182))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 48972352 49758784 50545216 489632594163022729 497521316077931207 505382496844359826 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 48972352 49234496 49758784 489632594163022729 492258016045767902 497521316077931207 link183 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 49234496 49496640 49758784 492258016045767902 494891134055027612 497521316077931207 link184 link185)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 49758784 50020928 50545216 497521316077931207 500140226893067607 505382496844359826 link186 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 50020928 50283072 50545216 500140226893067607 502757429932222926 505382496844359826 link187 link188)))))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 50545216 75186752 100090432 505382496844359826 751781220569569047 1000775993033760437 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 50545216 62865984 75186752 505382496844359826 628556859882315970 751781220569569047 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 50545216 56574528 62865984 505382496844359826 565647927907556901 628556859882315970 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 50545216 53428800 56574528 505382496844359826 534223104912286347 565647927907556901 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 50545216 51855936 53428800 505382496844359826 518500635071282668 534223104912286347 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 50545216 51069504 51855936 505382496844359826 510617359204245896 518500635071282668 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 50545216 50807360 51069504 505382496844359826 508006556679003717 510617359204245896 link189 link190) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 51069504 51331648 51855936 510617359204245896 513238326434445430 518500635071282668 link191 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 51331648 51593792 51855936 513238326434445430 515871056821498956 518500635071282668 link192 link193))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 51855936 52642368 53428800 518500635071282668 526359545590937463 534223104912286347 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 51855936 52118080 52642368 518500635071282668 521119412158808842 526359545590937463 link194 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 52118080 52380224 52642368 521119412158808842 523731822290432466 526359545590937463 link195 link196)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 52642368 52904512 53428800 526359545590937463 528976268992461772 534223104912286347 link197 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 52904512 53166656 53428800 528976268992461772 531602792579516464 534223104912286347 link198 link199)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 53428800 55001664 56574528 534223104912286347 549911778172988118 565647927907556901 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 53428800 54215232 55001664 534223104912286347 542064156655919496 549911778172988118 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 53428800 53690944 54215232 534223104912286347 536828124507580068 542064156655919496 link200 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 53690944 53953088 54215232 536828124507580068 539449166828591890 542064156655919496 link201 link202)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 54215232 54477376 55001664 542064156655919496 544672912213227867 549911778172988118 link203 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 54477376 54739520 55001664 544672912213227867 547301435369593735 549911778172988118 link204 link205))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 55001664 55788096 56574528 549911778172988118 557790838783034175 565647927907556901 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 55001664 55263808 55788096 549911778172988118 552539035908492628 557790838783034175 link206 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 55263808 55525952 55788096 552539035908492628 555155048513968681 557790838783034175 link207 link208)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 55788096 56050240 56574528 557790838783034175 560404665243661586 565647927907556901 link209 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 56050240 56312384 56574528 560404665243661586 563043085919288987 565647927907556901 link210 link211))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 56574528 59720256 62865984 565647927907556901 597109797653722889 628556859882315970 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 56574528 58147392 59720256 565647927907556901 581387513291755493 597109797653722889 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 56574528 57360960 58147392 565647927907556901 573547391217408975 581387513291755493 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 56574528 56836672 57360960 565647927907556901 568296292989816936 573547391217408975 link212 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 56836672 57098816 57360960 568296292989816936 570910341909229758 573547391217408975 link213 link214)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 57360960 57623104 58147392 573547391217408975 576157241530154570 581387513291755493 link215 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 57623104 57885248 58147392 576157241530154570 578770079878165861 581387513291755493 link216 link217))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 58147392 58933824 59720256 581387513291755493 589271845145504275 597109797653722889 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 58147392 58409536 58933824 581387513291755493 584008646212774798 589271845145504275 link218 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 58409536 58671680 58933824 584008646212774798 586632761998462460 589271845145504275 link219 link220)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 58933824 59195968 59720256 589271845145504275 591877228817741162 597109797653722889 link221 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 59195968 59458112 59720256 591877228817741162 594486836744901790 597109797653722889 link222 link223)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 59720256 61293120 62865984 597109797653722889 612844301153452350 628556859882315970 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 59720256 60506688 61293120 597109797653722889 604979842849687170 612844301153452350 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 59720256 59982400 60506688 597109797653722889 599726416856607142 604979842849687170 link224 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 59982400 60244544 60506688 599726416856607142 602356751892296200 604979842849687170 link225 link226)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 60506688 60768832 61293120 604979842849687170 607610378813598180 612844301153452350 link227 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 60768832 61030976 61293120 607610378813598180 610243877481492817 612844301153452350 link228 link229))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 61293120 62079552 62865984 612844301153452350 620692337192303951 628556859882315970 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 61293120 61555264 62079552 612844301153452350 615453415037741383 620692337192303951 link230 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 61555264 61817408 62079552 615453415037741383 618065121849611933 620692337192303951 link231 link232)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 62079552 62341696 62865984 620692337192303951 623322144501843849 628556859882315970 link233 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 62341696 62603840 62865984 623322144501843849 625930309506621716 628556859882315970 link234 link235)))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 62865984 68895296 75186752 628556859882315970 688871746862923363 751781220569569047 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 62865984 65749568 68895296 628556859882315970 657379807244969240 688871746862923363 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 62865984 64176704 65749568 628556859882315970 641676605708034870 657379807244969240 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 62865984 63390272 64176704 628556859882315970 633795980943651951 641676605708034870 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 62865984 63128128 63390272 628556859882315970 631172345401536787 633795980943651951 link236 link237) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 63390272 63652416 64176704 633795980943651951 636423093573232299 641676605708034870 link238 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 63652416 63914560 64176704 636423093573232299 639060154587325269 641676605708034870 link239 link240))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 64176704 64963136 65749568 641676605708034870 649518365409103923 657379807244969240 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 64176704 64438848 64963136 641676605708034870 644307855287719960 649518365409103923 link241 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 64438848 64700992 64963136 644307855287719960 646911107541445548 649518365409103923 link242 link243)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 64963136 65225280 65749568 649518365409103923 652133942565196842 657379807244969240 link244 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 65225280 65487424 65749568 652133942565196842 654773861349905219 657379807244969240 link245 link246)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 65749568 67322432 68895296 657379807244969240 673145674706751053 688871746862923363 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 65749568 66536000 67322432 657379807244969240 665277987731208238 673145674706751053 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 65749568 66011712 66536000 657379807244969240 660013696905706158 665277987731208238 link247 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 66011712 66273856 66536000 660013696905706158 662640421049181957 665277987731208238 link248 link249)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 66536000 66798144 67322432 665277987731208238 667899017627050867 673145674706751053 link250 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 66798144 67060288 67322432 667899017627050867 670513591214238746 673145674706751053 link251 link252))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 67322432 68108864 68895296 673145674706751053 681016292930414656 688871746862923363 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 67322432 67584576 68108864 673145674706751053 675777244573440540 681016292930414656 link253 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 67584576 67846720 68108864 675777244573440540 678393332845664412 681016292930414656 link254 link255)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 68108864 68371008 68895296 681016292930414656 683631154457606160 688871746862923363 link256 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 68371008 68633152 68895296 683631154457606160 686250902173374962 688871746862923363 link257 link258))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 68895296 72041024 75186752 688871746862923363 720321724292527653 751781220569569047 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 68895296 70468160 72041024 688871746862923363 704606722880091715 720321724292527653 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 68895296 69681728 70468160 688871746862923363 696746259231481092 704606722880091715 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 68895296 69157440 69681728 688871746862923363 691485202044434386 696746259231481092 link259 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 69157440 69419584 69681728 691485202044434386 694113109011563792 696746259231481092 link260 link261)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 69681728 69943872 70468160 696746259231481092 699363882677633971 704606722880091715 link262 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 69943872 70206016 70468160 699363882677633971 701975366496781417 704606722880091715 link263 link264))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 70468160 71254592 72041024 704606722880091715 712459205789053861 720321724292527653 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 70468160 70730304 71254592 704606722880091715 707228499867041130 712459205789053861 link265 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 70730304 70992448 71254592 707228499867041130 709840874405124969 712459205789053861 link266 link267)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 71254592 71516736 72041024 712459205789053861 715094345467679968 720321724292527653 link268 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 71516736 71778880 72041024 715094345467679968 717699087714064972 720321724292527653 link269 link270)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 72041024 73613888 75186752 720321724292527653 736071259564097002 751781220569569047 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 72041024 72827456 73613888 720321724292527653 728208532495576860 736071259564097002 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 72041024 72303168 72827456 720321724292527653 722975830778787429 728208532495576860 link271 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 72303168 72565312 72827456 722975830778787429 725598617328199979 728208532495576860 link272 link273)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 72827456 73089600 73613888 728208532495576860 730838518885015046 736071259564097002 link274 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 73089600 73351744 73613888 730838518885015046 733451642883422045 736071259564097002 link275 link276))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 73613888 74400320 75186752 736071259564097002 743923041723663412 751781220569569047 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 73613888 73876032 74400320 736071259564097002 738693020362409704 743923041723663412 link277 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 73876032 74138176 74400320 738693020362409704 741304603910061418 743923041723663412 link278 link279)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 74400320 74662464 75186752 743923041723663412 746539088076113595 751781220569569047 link280 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 74662464 74924608 75186752 746539088076113595 749164525081070674 751781220569569047 link281 link282))))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 75186752 87507520 100090432 751781220569569047 874952288220235264 1000775993033760437 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 75186752 81216064 87507520 751781220569569047 812082788530628233 874952288220235264 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 75186752 78070336 81216064 751781220569569047 780614724932165483 812082788530628233 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 75186752 76497472 78070336 751781220569569047 764899772308511977 780614724932165483 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 75186752 75711040 76497472 751781220569569047 757039333530801019 764899772308511977 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 75186752 75448896 75711040 751781220569569047 754421815337024267 757039333530801019 link283 link284) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 75711040 75973184 76497472 757039333530801019 759675677004204424 764899772308511977 link285 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 75973184 76235328 76497472 759675677004204424 762288202907535112 764899772308511977 link286 link287))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 76497472 77283904 78070336 764899772308511977 772757954122535589 780614724932165483 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 76497472 76759616 77283904 764899772308511977 767501849512704126 772757954122535589 link288 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 76759616 77021760 77283904 767501849512704126 770139825055285407 772757954122535589 link289 link290)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 77283904 77546048 78070336 772757954122535589 775374937376420771 780614724932165483 link291 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 77546048 77808192 78070336 775374937376420771 777991136260889690 780614724932165483 link292 link293)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 78070336 79643200 81216064 780614724932165483 796329840658982778 812082788530628233 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 78070336 78856768 79643200 780614724932165483 788459308422969538 796329840658982778 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 78070336 78332480 78856768 780614724932165483 783222439927630196 788459308422969538 link294 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 78332480 78594624 78856768 783222439927630196 785845906605551071 788459308422969538 link295 link296)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 78856768 79118912 79643200 788459308422969538 791087554734058006 796329840658982778 link297 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 79118912 79381056 79643200 791087554734058006 793697364021663230 796329840658982778 link298 link299))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 79643200 80429632 81216064 796329840658982778 804185359329156767 812082788530628233 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 79643200 79905344 80429632 796329840658982778 798944963212228751 804185359329156767 link300 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 79905344 80167488 80429632 798944963212228751 801553096176691387 804185359329156767 link301 link302)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 80429632 80691776 81216064 804185359329156767 806800252618457711 812082788530628233 link303 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 80691776 80953920 81216064 806800252618457711 809436369508355599 812082788530628233 link304 link305))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 81216064 84361792 87507520 812082788530628233 843521551101683130 874952288220235264 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 81216064 82788928 84361792 812082788530628233 827803461214881799 843521551101683130 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 81216064 82002496 82788928 812082788530628233 819949620611442123 827803461214881799 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 81216064 81478208 82002496 812082788530628233 814711099883997759 819949620611442123 link306 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 81478208 81740352 82002496 814711099883997759 817321293247102057 819949620611442123 link307 link308)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 82002496 82264640 82788928 819949620611442123 822555809566175281 827803461214881799 link309 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 82264640 82526784 82788928 822555809566175281 825173755918132282 827803461214881799 link310 link311))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 82788928 83575360 84361792 827803461214881799 835658654498127021 843521551101683130 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 82788928 83051072 83575360 827803461214881799 830440551546777130 835658654498127021 link312 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 83051072 83313216 83575360 830440551546777130 833039438452768655 835658654498127021 link313 link314)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 83575360 83837504 84361792 835658654498127021 838284159401841995 843521551101683130 link315 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 83837504 84099648 84361792 838284159401841995 840907010076712667 843521551101683130 link316 link317)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 84361792 85934656 87507520 843521551101683130 859240378841384331 874952288220235264 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 84361792 85148224 85934656 843521551101683130 851367655154875277 859240378841384331 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 84361792 84623936 85148224 843521551101683130 846137083760018930 851367655154875277 link318 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 84623936 84886080 85148224 846137083760018930 848756346876817085 851367655154875277 link319 link320)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 85148224 85410368 85934656 851367655154875277 853992187003020462 859240378841384331 link321 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 85410368 85672512 85934656 853992187003020462 856618254594762962 859240378841384331 link322 link323))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 85934656 86721088 87507520 859240378841384331 867102246150495428 874952288220235264 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 85934656 86196800 86721088 859240378841384331 861855083817276732 867102246150495428 link324 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 86196800 86458944 86721088 861855083817276732 864479544304680767 867102246150495428 link325 link326)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 86721088 86983232 87507520 867102246150495428 869721726025301024 874952288220235264 link327 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 86983232 87245376 87507520 869721726025301024 872350048352459742 874952288220235264 link328 link329)))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 87507520 93798976 100090432 874952288220235264 937839699345523255 1000775993033760437 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 87507520 90653248 93798976 874952288220235264 906407169012861600 937839699345523255 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 87507520 89080384 90653248 874952288220235264 890695019565346228 906407169012861600 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 87507520 88293952 89080384 874952288220235264 882845705916912783 890695019565346228 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 87507520 87769664 88293952 874952288220235264 877569584404797230 882845705916912783 link330 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 87769664 88031808 88293952 877569584404797230 880202491158351568 882845705916912783 link331 link332)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 88293952 88556096 89080384 882845705916912783 885438114683455086 890695019565346228 link333 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 88556096 88818240 89080384 885438114683455086 888067911193002213 890695019565346228 link334 link335))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 89080384 89866816 90653248 890695019565346228 898529070456519231 906407169012861600 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 89080384 89342528 89866816 890695019565346228 893327676605370654 898529070456519231 link336 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 89342528 89604672 89866816 893327676605370654 895928348402247066 898529070456519231 link337 link338)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 89866816 90128960 90653248 898529070456519231 901157497366455368 906407169012861600 link339 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 90128960 90391104 90653248 901157497366455368 903789819938854167 906407169012861600 link340 link341)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 90653248 92226112 93798976 906407169012861600 922145744775057133 937839699345523255 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 90653248 91439680 92226112 906407169012861600 914278918035444179 922145744775057133 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 90653248 90915392 91439680 906407169012861600 909029329522378505 914278918035444179 link342 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 90915392 91177536 91439680 909029329522378505 911652818622780262 914278918035444179 link343 link344)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 91439680 91701824 92226112 914278918035444179 916910013056543800 922145744775057133 link345 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 91701824 91963968 92226112 916910013056543800 919522999634562646 922145744775057133 link346 link347))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 92226112 93012544 93798976 922145744775057133 929994400745797299 937839699345523255 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 92226112 92488256 93012544 922145744775057133 924757341902084375 929994400745797299 link348 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 92488256 92750400 93012544 924757341902084375 927388603856548232 929994400745797299 link349 link350)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 93012544 93274688 93798976 929994400745797299 932611976032746257 937839699345523255 link351 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 93274688 93536832 93798976 932611976032746257 935239128089869104 937839699345523255 link352 link353))))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 93798976 96944704 100090432 937839699345523255 969330458993542484 1000775993033760437 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 93798976 95371840 96944704 937839699345523255 953597395250032938 969330458993542484 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 93798976 94585408 95371840 937839699345523255 945713917427472601 953597395250032938 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 93798976 94061120 94585408 937839699345523255 940484542673228394 945713917427472601 link354 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 94061120 94323264 94585408 940484542673228394 943100776659889740 945713917427472601 link355 link356)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 94585408 94847552 95371840 945713917427472601 948353533378538154 953597395250032938 link357 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 94847552 95109696 95371840 948353533378538154 950984544467185901 953597395250032938 link358 link359))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 95371840 96158272 96944704 953597395250032938 961472468780840930 969330458993542484 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 95371840 95633984 96158272 953597395250032938 956231031817158298 961472468780840930 link360 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 95633984 95896128 96158272 956231031817158298 958852750527254464 961472468780840930 link361 link362)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 96158272 96420416 96944704 961472468780840930 964092760655706169 969330458993542484 link363 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 96420416 96682560 96944704 964092760655706169 966715830374097486 969330458993542484 link364 link365)))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 96944704 98517568 100090432 969330458993542484 985073550336196209 1000775993033760437 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 96944704 97731136 98517568 969330458993542484 977212885939800987 985073550336196209 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 96944704 97206848 97731136 969330458993542484 971946574515390485 977212885939800987 link366 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 97206848 97468992 97731136 971946574515390485 974574847720411662 977212885939800987 link367 link368)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 97731136 97993280 98517568 977212885939800987 979843582102766197 985073550336196209 link369 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 97993280 98255424 98517568 979843582102766197 982445771057377765 985073550336196209 link370 link371))) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 98517568 99304000 100090432 985073550336196209 992901354458104424 1000775993033760437 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 98517568 98779712 99304000 985073550336196209 987680723888770868 992901354458104424 link372 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 98779712 99041856 99304000 987680723888770868 990302082797196646 992901354458104424 link373 link374)) (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 99304000 99566144 100090432 992901354458104424 995524017928973344 1000775993033760437 link375 (@Gold17Grid.Link.trans Gold17Cell.T Gold17Log.scale 187 99566144 99828288 100090432 995524017928973344 998147975977271225 1000775993033760437 link376 link377)))))))))

theorem theta_bound (x : ℝ) (hlo : 1000000 ≤ x) (hhi : x ≤ 100000000) :
    x ≤ Chebyshev.theta x + ((187 : ℝ) / 100) * Real.sqrt x := by
  have hseed := Gold17Seed.theta_seed_of_psi GBButheIntervalCert.certified_psi_million.1
  rw [Gold17Cell.theta_eq_T] at hseed
  norm_num only [Nat.floor_ofNat, Nat.reduceAdd] at hseed
  have hstart : (9984800000000000 : ℝ) ≤ Gold17Log.scale * Gold17Cell.T 1000000 := by
    unfold Gold17Log.scale
    push_cast
    linarith only [hseed]
  rw [Gold17Cell.theta_eq_T]
  exact (interval hstart).2 x hlo (lt_of_le_of_lt hhi (by norm_num))
end Gold17Interval

theorem Conjectures.Cuts.Task5aaad173885db78a4f9c8fa7 : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :=
  Gold17Final.assemble (k := 187) (c := 0.94) (by norm_num) Gold17Interval.theta_bound Gold17Powers.psi_ge
