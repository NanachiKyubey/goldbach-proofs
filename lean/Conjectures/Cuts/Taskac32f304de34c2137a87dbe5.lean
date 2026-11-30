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

-- The finite sieve and the initial interval follow the published proof of
-- Conjectures.Cuts.Task7297637066adea8289a754b2. The extended prime base and
-- the following interval certificates cover the range through 500 million.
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
namespace PsiFinite500M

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
  9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039,
  10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169,
  10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313,
  10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463,
  10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631,
  10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781,
  10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939,
  10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093,
  11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257,
  11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411,
  11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579,
  11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743,
  11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897,
  11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037,
  12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163,
  12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329,
  12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479,
  12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601,
  12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743,
  12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911,
  12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037,
  13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183,
  13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339,
  13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513,
  13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687,
  13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807,
  13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963,
  13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149,
  14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327,
  14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479,
  14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629,
  14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759,
  14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891,
  14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077,
  15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227,
  15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349,
  15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493,
  15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647,
  15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787,
  15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923,
  15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091,
  16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253,
  16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433,
  16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607,
  16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759,
  16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931,
  16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077,
  17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239,
  17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393,
  17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539,
  17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707,
  17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881,
  17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013,
  18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149,
  18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301,
  18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443,
  18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617,
  18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797,
  18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013,
  19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207,
  19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379,
  19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471,
  19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609,
  19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801,
  19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963,
  19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107,
  20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249,
  20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399,
  20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563,
  20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749,
  20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921,
  20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061,
  21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211,
  21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391,
  21397, 21401, 21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529,
  21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673,
  21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839,
  21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003,
  22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129,
  22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283,
  22291, 22303, 22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469,
  22481, 22483, 22501
]

end PsiFinite500M
end

-- Adapted from RSBounds.PsiFinite.Kernel
section
namespace PsiFinite500M

universe u



def brk {α : Sort u} (x : α) : α := x



def D : Nat := 1000000000000000000000000000000



def baseCover : Nat := 506295001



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

end PsiFinite500M
end

-- Adapted from RSBounds.PsiFinite.Bits
section
namespace PsiFinite500M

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

end PsiFinite500M
end

-- Adapted from RSBounds.PsiFinite.Swar
section
namespace PsiFinite500M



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

end PsiFinite500M
end

-- Adapted from RSBounds.PsiFinite.Pows
section
namespace PsiFinite500M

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

end PsiFinite500M
end

-- Adapted from RSBounds.PsiSieveEndpointReduction
section
namespace Psi500MSource.RSBounds.PsiSieveEndpointReduction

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

end Psi500MSource.RSBounds.PsiSieveEndpointReduction
end

-- Adapted from RSBounds.PsiSieveBlockReduction
section
namespace Psi500MSource.RSBounds.PsiSieveBlockReduction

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

end Psi500MSource.RSBounds.PsiSieveBlockReduction
end

-- Adapted from TernaryGoldbach.Prelim.RamareHarm
section
open Real Finset Filter Topology

namespace Psi500MSource.Prelim.RamPf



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



end Psi500MSource.Prelim.RamPf
end

-- Adapted from RSBounds.PsiFinite.LogBounds
section
namespace PsiFinite500M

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
  obtain ⟨hlo, hhi⟩ := Psi500MSource.Prelim.RamPf.log_one_add_inv_bounds ha0 3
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

end PsiFinite500M
end

-- Adapted from RSBounds.PsiFinite.Block
section
namespace PsiFinite500M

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
    Psi500MSource.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((up : ℤ) - (point : ℤ) * D) := by
  unfold guardUp at h
  unfold Psi500MSource.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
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
    Psi500MSource.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((point : ℤ) * D - low) := by
  unfold guardLow at h
  unfold Psi500MSource.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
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
    refine Psi500MSource.RSBounds.PsiSieveBlockReduction.psi_block_abs_le_of_guards (lowerAtA := s.plo) (upperAtB := phi')
      (by omega) hDn hnum hden hx1 hx2 ?_ ?_ (guardUp_safe hgu) (guardLow_safe hgl)
    · rw [div_le_iff₀ hD]; linarith
    · rw [le_div_iff₀ hD]; linarith

end PsiFinite500M
end

-- Adapted from RSBounds.PsiFinite.Segment
section
namespace PsiFinite500M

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

end PsiFinite500M
end

-- Adapted from RSBounds.PsiFinite.Chain
section
namespace PsiFinite500M



def Step (a : ℕ) (s : St) (b : ℕ) (t : St) : Prop := Encl a s → Encl b t ∧ BoundOn 47 50 a b

theorem Step.comp {a b c : ℕ} {s t u : St} (f : Step a s b t) (g : Step b t c u) : Step a s c u :=
  fun h => ⟨(g (f h).1).1, BoundOn.trans (f h).2 (g (f h).1).2⟩

theorem step_of_seg (hb : BaseFacts) {lo w B : ℕ} {s s' : St}
    (h : checkSegK 47 50 lo w B s = some s') {A A' : ℕ} (hA : lo - 1 = A)
    (hA' : A + 2 * 2 ^ w * B = A') (hB : 0 < B) : Step A s A' s' :=
  fun hs => seg_chain hb h hA hA' hB hs

end PsiFinite500M
end

-- Adapted from TernaryGoldbach.Prelim.LogWalk
section
open Finset Real

namespace Psi500MSource.Prelim.LogWalk

open Psi500MSource.Prelim.RamPf (log_one_add_inv_bounds)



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

end Psi500MSource.Prelim.LogWalk
end

-- Adapted from RSBounds.PsiFinite.BaseCert
section
namespace PsiFinite500M

open Psi500MSource.Prelim.LogWalk (isPr isPr_iff)



noncomputable def chainK (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun d _ ih prev => Bool.rec false (brk (ih d)) (Nat.blt prev d)) l



noncomputable def oddK (l : List ℕ) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun b => b)
    (fun d _ ih b => Bool.rec false
      (brk (ih true)) (Bool.and b (Bool.and (Nat.beq (Nat.mod d 2) 1)
        (Bool.and (Nat.ble 3 d) (Nat.ble d 22501))))) l



noncomputable def encK (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun d _ ih acc =>
      let a := Nat.lor acc (Nat.shiftLeft 1 (Nat.div (Nat.sub d 3) 2))
      Bool.rec (brk (ih a)) (brk (ih 0)) (Nat.beq a 0)) l



def smallK : Bool :=
  (List.range 151).all fun n => !(isPr n && n % 2 == 1) || basePrimes.contains n



noncomputable def baseBits : ℕ := primeBitsOf 3 11250 22501 22501 basePrimes []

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
    ∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d ∧ d ≤ 22501 := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons d ds ih =>
    intro b h
    change Bool.rec (motive := fun _ => Bool) false (brk (oddK ds true))
      (Bool.and b (Bool.and (Nat.beq (Nat.mod d 2) 1) (Bool.and (Nat.ble 3 d) (Nat.ble d 22501))))
      = true at h
    cases hb : Bool.and b (Bool.and (Nat.beq (Nat.mod d 2) 1) (Bool.and (Nat.ble 3 d)
        (Nat.ble d 22501)))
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

theorem smallK_spec (p : ℕ) (hp : p.Prime) (ho : p % 2 = 1) (hp101 : p < 151) : p ∈ basePrimes := by
  have h := List.all_eq_true.mp smallK_true p (List.mem_range.mpr hp101)
  have hi : isPr p = true := (isPr_iff (by omega)).mpr hp
  simp only [hi, ho, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_iff_mem] at h
  exact h



theorem baseFacts : BaseFacts := by
  obtain ⟨-, hsorted⟩ := chainK_spec basePrimes 0 chainK_true
  have hodd := oddK_spec basePrimes true oddK_true
  have hodd3 : ∀ d ∈ basePrimes, d % 2 = 1 ∧ 3 ≤ d := fun d hd => ⟨(hodd d hd).1, (hodd d hd).2.1⟩
  have hsmall : ∀ p, p.Prime → p % 2 = 1 → p * p ≤ 22501 → p ∈ basePrimes := by
    intro p hp ho hpp
    exact smallK_spec p hp ho (by nlinarith)
  have hX : ∀ i, baseBits.testBit i = true ↔ i < 11250 ∧ (3 + 2 * i).Prime := by
    intro i
    exact primeBitsOf_testBit (lo := 3) (L := 11250) (hi := 22501) (top := 22501) (E := [])
      hsorted hodd3 hsmall rfl le_rfl (by intro i hi; omega) i
  have heq : baseBits = encK basePrimes 0 := Nat.eq_of_beq_eq_true baseBits_eq
  have key : ∀ i, (i < 11250 ∧ (3 + 2 * i).Prime) ↔ ∃ d ∈ basePrimes, (d - 3) / 2 = i := by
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
    have hp5 : p ≤ 22501 := by
      by_contra h
      have : 22503 * 22503 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
      simp only [baseCover] at hpp
      exact absurd (le_trans this hpp) (by norm_num)
    obtain ⟨d, hd, hdi⟩ := (key ((p - 3) / 2)).mp ⟨by omega, by
      rw [show 3 + 2 * ((p - 3) / 2) = p by omega]; exact hp⟩
    obtain ⟨h1, h2, -⟩ := hodd d hd
    have : d = p := by omega
    exact this ▸ hd

end PsiFinite500M
end

namespace PsiFinite500M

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

end PsiFinite500M

namespace PsiFinite500M.GoldbachChebyshev

private theorem encl_two : Encl 2 ⟨693147180559900000000000000000, 693147180560000000000000000000, 693147180559900000000000000000, 693147180560000000000000000000⟩ := by
  have hpsi : Chebyshev.psi 2 = Real.log 2 := by
    have he : Finset.Ioc 0 2 = ({1, 2} : Finset ℕ) := by decide
    have h := psi_natCast 2
    rw [he] at h
    simpa [ArithmeticFunction.vonMangoldt_apply_one,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] using h
  have ⟨hlo, hhi⟩ := Psi500MSource.Prelim.RamPf.log_one_add_inv_bounds (a := 1) (by norm_num) 16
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

end PsiFinite500M.GoldbachChebyshev

namespace PsiFinite500M.GoldbachChebyshev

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


set_option maxHeartbeats 40000000 in
private theorem extension0 : Step 100005648 ⟨100003181077789994559604768423138405034, 100004451275860312302229440807516500539, 18420589947006287070224352188558, 18420741165972519140040808765417⟩ 120977168 ⟨120971752230242373107500039004551319056, 120973231926637709361398419313706730723, 18610965116190002704372808778313, 18611116335156234774189265382308⟩ := by
  have c0 : checkSegKShared 47 50 100005649 10 512 ⟨100003181077789994559604768423138405034, 100004451275860312302229440807516500539, 18420589947006287070224352188558, 18420741165972519140040808765417⟩ = some ⟨101050798809380595394524141587749344604, 101052078763435418438323905048606484546, 18431020526677689722746036758449, 18431171745643921792562493337356⟩ := by decide +kernel
  have h0 : Step 100005648 ⟨100003181077789994559604768423138405034, 100004451275860312302229440807516500539, 18420589947006287070224352188558, 18420741165972519140040808765417⟩ 101054224 ⟨101050798809380595394524141587749344604, 101052078763435418438323905048606484546, 18431020526677689722746036758449, 18431171745643921792562493337356⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 101054225 11 256 ⟨101050798809380595394524141587749344604, 101052078763435418438323905048606484546, 18431020526677689722746036758449, 18431171745643921792562493337356⟩ = some ⟨102100579033952591531747170475603658034, 102101869894707241271324312425244834963, 18441343431501742593080547796153, 18441494650467974662897004376084⟩ := by decide +kernel
  have h1 : Step 101054224 ⟨101050798809380595394524141587749344604, 101052078763435418438323905048606484546, 18431020526677689722746036758449, 18431171745643921792562493337356⟩ 102102800 ⟨102100579033952591531747170475603658034, 102101869894707241271324312425244834963, 18441343431501742593080547796153, 18441494650467974662897004376084⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 102102801 11 256 ⟨102100579033952591531747170475603658034, 102101869894707241271324312425244834963, 18441343431501742593080547796153, 18441494650467974662897004376084⟩ = some ⟨103150577620909056528089752580902349432, 103151879361135624344943749062946394803, 18451560861837830375363346020048, 18451712080804062445179802601003⟩ := by decide +kernel
  have h2 : Step 102102800 ⟨102100579033952591531747170475603658034, 102101869894707241271324312425244834963, 18441343431501742593080547796153, 18441494650467974662897004376084⟩ 103151376 ⟨103150577620909056528089752580902349432, 103151879361135624344943749062946394803, 18451560861837830375363346020048, 18451712080804062445179802601003⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 103151377 11 256 ⟨103150577620909056528089752580902349432, 103151879361135624344943749062946394803, 18451560861837830375363346020048, 18451712080804062445179802601003⟩ = some ⟨104200135948652169546600831680908498533, 104201448534802715650338569071506350170, 18461674951279700120071674009627, 18461826170245932189888130591606⟩ := by decide +kernel
  have h3 : Step 103151376 ⟨103150577620909056528089752580902349432, 103151879361135624344943749062946394803, 18451560861837830375363346020048, 18451712080804062445179802601003⟩ 104199952 ⟨104200135948652169546600831680908498533, 104201448534802715650338569071506350170, 18461674951279700120071674009627, 18461826170245932189888130591606⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 104199953 11 256 ⟨104200135948652169546600831680908498533, 104201448534802715650338569071506350170, 18461674951279700120071674009627, 18461826170245932189888130591606⟩ = some ⟨105249578110777943540577330026540541912, 105250901513288669589701108875614765328, 18471687769329601630782925677134, 18471838988295833700599382260137⟩ := by decide +kernel
  have h4 : Step 104199952 ⟨104200135948652169546600831680908498533, 104201448534802715650338569071506350170, 18461674951279700120071674009627, 18461826170245932189888130591606⟩ 105248528 ⟨105249578110777943540577330026540541912, 105250901513288669589701108875614765328, 18471687769329601630782925677134, 18471838988295833700599382260137⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 105248529 11 256 ⟨105249578110777943540577330026540541912, 105250901513288669589701108875614765328, 18471687769329601630782925677134, 18471838988295833700599382260137⟩ = some ⟨106296057679999816194638581136948241465, 106297391840546536648087866418096491082, 18481601323939871081261458044834, 18481752542906103151077914628861⟩ := by decide +kernel
  have h5 : Step 105248528 ⟨105249578110777943540577330026540541912, 105250901513288669589701108875614765328, 18471687769329601630782925677134, 18471838988295833700599382260137⟩ 106297104 ⟨106296057679999816194638581136948241465, 106297391840546536648087866418096491082, 18481601323939871081261458044834, 18481752542906103151077914628861⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 106297105 11 256 ⟨106296057679999816194638581136948241465, 106297391840546536648087866418096491082, 18481601323939871081261458044834, 18481752542906103151077914628861⟩ = some ⟨107346636417636312111751276252926108412, 107347981350979885288384021619285912198, 18491417563929765497482691167197, 18491568782895997567299147752248⟩ := by decide +kernel
  have h6 : Step 106297104 ⟨106296057679999816194638581136948241465, 106297391840546536648087866418096491082, 18481601323939871081261458044834, 18481752542906103151077914628861⟩ 107345680 ⟨107346636417636312111751276252926108412, 107347981350979885288384021619285912198, 18491417563929765497482691167197, 18491568782895997567299147752248⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 107345681 11 256 ⟨107346636417636312111751276252926108412, 107347981350979885288384021619285912198, 18491417563929765497482691167197, 18491568782895997567299147752248⟩ = some ⟨108396679172652773097240417895328005354, 108398034846442273532649448232795995845, 18501138381284824441911893988169, 18501289600251056511728350574244⟩ := by decide +kernel
  have h7 : Step 107345680 ⟨107346636417636312111751276252926108412, 107347981350979885288384021619285912198, 18491417563929765497482691167197, 18491568782895997567299147752248⟩ 108394256 ⟨108396679172652773097240417895328005354, 108398034846442273532649448232795995845, 18501138381284824441911893988169, 18501289600251056511728350574244⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 108394257 10 512 ⟨108396679172652773097240417895328005354, 108398034846442273532649448232795995845, 18501138381284824441911893988169, 18501289600251056511728350574244⟩ = some ⟨109446873319741440401447139059072940921, 109448238642118684725901805694644985613, 18510765613345544852856500915203, 18510916832311776922672957503326⟩ := by decide +kernel
  have h8 : Step 108394256 ⟨108396679172652773097240417895328005354, 108398034846442273532649448232795995845, 18501138381284824441911893988169, 18501289600251056511728350574244⟩ 109442832 ⟨109446873319741440401447139059072940921, 109448238642118684725901805694644985613, 18510765613345544852856500915203, 18510916832311776922672957503326⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 109442833 9 1024 ⟨109446873319741440401447139059072940921, 109448238642118684725901805694644985613, 18510765613345544852856500915203, 18510916832311776922672957503326⟩ = some ⟨110494978806839592983337144990032910312, 110496353216366973498560710545364367429, 18520301044891702017805102899085, 18520452263857934087621559491304⟩ := by decide +kernel
  have h9 : Step 109442832 ⟨109446873319741440401447139059072940921, 109448238642118684725901805694644985613, 18510765613345544852856500915203, 18510916832311776922672957503326⟩ 110491408 ⟨110494978806839592983337144990032910312, 110496353216366973498560710545364367429, 18520301044891702017805102899085, 18520452263857934087621559491304⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 110491409 11 256 ⟨110494978806839592983337144990032910312, 110496353216366973498560710545364367429, 18520301044891702017805102899085, 18520452263857934087621559491304⟩ = some ⟨111541586255673351686443222283407930734, 111542971293136758719852919414015530260, 18529746410128230915919520308628, 18529897629094462985735976901871⟩ := by decide +kernel
  have h10 : Step 110491408 ⟨110494978806839592983337144990032910312, 110496353216366973498560710545364367429, 18520301044891702017805102899085, 18520452263857934087621559491304⟩ 111539984 ⟨111541586255673351686443222283407930734, 111542971293136758719852919414015530260, 18529746410128230915919520308628, 18529897629094462985735976901871⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 111539985 11 256 ⟨111541586255673351686443222283407930734, 111542971293136758719852919414015530260, 18529746410128230915919520308628, 18529897629094462985735976901871⟩ = some ⟨112590703506703390427107729898789453095, 112592099172638141522987107759947616788, 18539103394578194768440316438797, 18539254613544426838256773033064⟩ := by decide +kernel
  have h11 : Step 111539984 ⟨111541586255673351686443222283407930734, 111542971293136758719852919414015530260, 18529746410128230915919520308628, 18529897629094462985735976901871⟩ 112588560 ⟨112590703506703390427107729898789453095, 112592099172638141522987107759947616788, 18539103394578194768440316438797, 18539254613544426838256773033064⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 112588561 10 512 ⟨112590703506703390427107729898789453095, 112592099172638141522987107759947616788, 18539103394578194768440316438797, 18539254613544426838256773033064⟩ = some ⟨113639221618919799698764382429223794826, 113640626858999850140613031742384669926, 18548373636888008971146893988227, 18548524855854241040963350584542⟩ := by decide +kernel
  have h12 : Step 112588560 ⟨112590703506703390427107729898789453095, 112592099172638141522987107759947616788, 18539103394578194768440316438797, 18539254613544426838256773033064⟩ 113637136 ⟨113639221618919799698764382429223794826, 113640626858999850140613031742384669926, 18548373636888008971146893988227, 18548524855854241040963350584542⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 113637137 11 256 ⟨113639221618919799698764382429223794826, 113640626858999850140613031742384669926, 18548373636888008971146893988227, 18548524855854241040963350584542⟩ = some ⟨114685265276969412492426351027405993479, 114686681065921239477945721571659762087, 18557558730549756274885948327694, 18557709949515988344702404925033⟩ := by decide +kernel
  have h13 : Step 113637136 ⟨113639221618919799698764382429223794826, 113640626858999850140613031742384669926, 18548373636888008971146893988227, 18548524855854241040963350584542⟩ 114685712 ⟨114685265276969412492426351027405993479, 114686681065921239477945721571659762087, 18557558730549756274885948327694, 18557709949515988344702404925033⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 114685713 11 256 ⟨114685265276969412492426351027405993479, 114686681065921239477945721571659762087, 18557558730549756274885948327694, 18557709949515988344702404925033⟩ = some ⟨115732637981121855875416396933333608466, 115734064308724377827356894867829236511, 18566660225545120969454621649887, 18566811444511353039271078248250⟩ := by decide +kernel
  have h14 : Step 114685712 ⟨114685265276969412492426351027405993479, 114686681065921239477945721571659762087, 18557558730549756274885948327694, 18557709949515988344702404925033⟩ 115734288 ⟨115732637981121855875416396933333608466, 115734064308724377827356894867829236511, 18566660225545120969454621649887, 18566811444511353039271078248250⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 115734289 11 256 ⟨115732637981121855875416396933333608466, 115734064308724377827356894867829236511, 18566660225545120969454621649887, 18566811444511353039271078248250⟩ = some ⟨116783248985810739937498959834434225517, 116784685861368667952481602331745532628, 18575679629915183948456431421270, 18575830848881416018272888020657⟩ := by decide +kernel
  have h15 : Step 115734288 ⟨115732637981121855875416396933333608466, 115734064308724377827356894867829236511, 18566660225545120969454621649887, 18566811444511353039271078248250⟩ 116782864 ⟨116783248985810739937498959834434225517, 116784685861368667952481602331745532628, 18575679629915183948456431421270, 18575830848881416018272888020657⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 116782865 11 256 ⟨116783248985810739937498959834434225517, 116784685861368667952481602331745532628, 18575679629915183948456431421270, 18575830848881416018272888020657⟩ = some ⟨117831652170060391693638365698719671382, 117833099548522176941281291298480879609, 18584618411260055099398586310781, 18584769630226287169215042911192⟩ := by decide +kernel
  have h16 : Step 116782864 ⟨116783248985810739937498959834434225517, 116784685861368667952481602331745532628, 18575679629915183948456431421270, 18575830848881416018272888020657⟩ 117831440 ⟨117831652170060391693638365698719671382, 117833099548522176941281291298480879609, 18584618411260055099398586310781, 18584769630226287169215042911192⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 117831441 12 128 ⟨117831652170060391693638365698719671382, 117833099548522176941281291298480879609, 18584618411260055099398586310781, 18584769630226287169215042911192⟩ = some ⟨118878935788423786970019918977548708028, 118880395585913646155920298367573253412, 18593477998172072844014213873435, 18593629217138304913830670474358⟩ := by decide +kernel
  have h17 : Step 117831440 ⟨117831652170060391693638365698719671382, 117833099548522176941281291298480879609, 18584618411260055099398586310781, 18584769630226287169215042911192⟩ 118880016 ⟨118878935788423786970019918977548708028, 118880395585913646155920298367573253412, 18593477998172072844014213873435, 18593629217138304913830670474358⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 118880017 11 256 ⟨118878935788423786970019918977548708028, 118880395585913646155920298367573253412, 18593477998172072844014213873435, 18593629217138304913830670474358⟩ = some ⟨119925289123662156601402888043048052941, 119926759359014294689452020281745991444, 18602259781606071361492955470454, 18602411000572303431309412072401⟩ := by decide +kernel
  have h18 : Step 118880016 ⟨118878935788423786970019918977548708028, 118880395585913646155920298367573253412, 18593477998172072844014213873435, 18593629217138304913830670474358⟩ 119928592 ⟨119925289123662156601402888043048052941, 119926759359014294689452020281745991444, 18602259781606071361492955470454, 18602411000572303431309412072401⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 119928593 10 512 ⟨119925289123662156601402888043048052941, 119926759359014294689452020281745991444, 18602259781606071361492955470454, 18602411000572303431309412072401⟩ = some ⟨120971752230242373107500039004551319056, 120973231926637709361398419313706730723, 18610965116190002704372808778313, 18611116335156234774189265382308⟩ := by decide +kernel
  have h19 : Step 119928592 ⟨119925289123662156601402888043048052941, 119926759359014294689452020281745991444, 18602259781606071361492955470454, 18602411000572303431309412072401⟩ 120977168 ⟨120971752230242373107500039004551319056, 120973231926637709361398419313706730723, 18610965116190002704372808778313, 18611116335156234774189265382308⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension1 : Step 120977168 ⟨120971752230242373107500039004551319056, 120973231926637709361398419313706730723, 18610965116190002704372808778313, 18611116335156234774189265382308⟩ 141948688 ⟨141943356740796707220770439660368855893, 141945044715150305458627343321086754326, 18770828922798308698035368045157, 18770980141764540767851824670144⟩ := by
  have c0 : checkSegKShared 47 50 120977169 11 256 ⟨120971752230242373107500039004551319056, 120973231926637709361398419313706730723, 18610965116190002704372808778313, 18611116335156234774189265382308⟩ = some ⟨122021988266191976033310626796313316830, 122023478396016070264601296515277648894, 18619595321479002422842136270415, 18619746540445234492658592875434⟩ := by decide +kernel
  have h0 : Step 120977168 ⟨120971752230242373107500039004551319056, 120973231926637709361398419313706730723, 18610965116190002704372808778313, 18611116335156234774189265382308⟩ 122025744 ⟨122021988266191976033310626796313316830, 122023478396016070264601296515277648894, 18619595321479002422842136270415, 18619746540445234492658592875434⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 122025745 10 512 ⟨122021988266191976033310626796313316830, 122023478396016070264601296515277648894, 18619595321479002422842136270415, 18619746540445234492658592875434⟩ = some ⟨123068109760095148606686473547001676738, 123069609322749171847136454368458799161, 18628151683155802313824107098590, 18628302902122034383640563705657⟩ := by decide +kernel
  have h1 : Step 122025744 ⟨122021988266191976033310626796313316830, 122023478396016070264601296515277648894, 18619595321479002422842136270415, 18619746540445234492658592875434⟩ 123074320 ⟨123068109760095148606686473547001676738, 123069609322749171847136454368458799161, 18628151683155802313824107098590, 18628302902122034383640563705657⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 123074321 11 256 ⟨123068109760095148606686473547001676738, 123069609322749171847136454368458799161, 18628151683155802313824107098590, 18628302902122034383640563705657⟩ = some ⟨124119087601170612994749036746006303770, 124120597562773023660881673793340121908, 18636635454180221468404611030198, 18636786673146453538221067638289⟩ := by decide +kernel
  have h2 : Step 123074320 ⟨123068109760095148606686473547001676738, 123069609322749171847136454368458799161, 18628151683155802313824107098590, 18628302902122034383640563705657⟩ 124122896 ⟨124119087601170612994749036746006303770, 124120597562773023660881673793340121908, 18636635454180221468404611030198, 18636786673146453538221067638289⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 124122897 11 256 ⟨124119087601170612994749036746006303770, 124120597562773023660881673793340121908, 18636635454180221468404611030198, 18636786673146453538221067638289⟩ = some ⟨125168385801834370463620178802601715683, 125169906125369345320068494633226105981, 18645047855890305954188326526225, 18645199074856538024004783135340⟩ := by decide +kernel
  have h3 : Step 124122896 ⟨124119087601170612994749036746006303770, 124120597562773023660881673793340121908, 18636635454180221468404611030198, 18636786673146453538221067638289⟩ 125171472 ⟨125168385801834370463620178802601715683, 125169906125369345320068494633226105981, 18645047855890305954188326526225, 18645199074856538024004783135340⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 125171473 11 256 ⟨125168385801834370463620178802601715683, 125169906125369345320068494633226105981, 18645047855890305954188326526225, 18645199074856538024004783135340⟩ = some ⟨126219362034905845329724879888193581505, 126220892716812388447884175780307310352, 18653390079057537366612478476084, 18653541298023769436428935086223⟩ := by decide +kernel
  have h4 : Step 125171472 ⟨125168385801834370463620178802601715683, 125169906125369345320068494633226105981, 18645047855890305954188326526225, 18645199074856538024004783135340⟩ 126220048 ⟨126219362034905845329724879888193581505, 126220892716812388447884175780307310352, 18653390079057537366612478476084, 18653541298023769436428935086223⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 126220049 12 128 ⟨126219362034905845329724879888193581505, 126220892716812388447884175780307310352, 18653390079057537366612478476084, 18653541298023769436428935086223⟩ = some ⟨127267817089756470779041800480690524191, 127269359901511456695107153730080900830, 18661663284898390315798378671067, 18661814503864622385614835281718⟩ := by decide +kernel
  have h5 : Step 126220048 ⟨126219362034905845329724879888193581505, 126220892716812388447884175780307310352, 18653390079057537366612478476084, 18653541298023769436428935086223⟩ 127268624 ⟨127267817089756470779041800480690524191, 127269359901511456695107153730080900830, 18661663284898390315798378671067, 18661814503864622385614835281718⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 127268625 12 128 ⟨127267817089756470779041800480690524191, 127269359901511456695107153730080900830, 18661663284898390315798378671067, 18661814503864622385614835281718⟩ = some ⟨128315814375541381647556393918150128059, 128317369276715411548546247130945968235, 18669868606044387949451858061381, 18670019825010620019268314672544⟩ := by decide +kernel
  have h6 : Step 127268624 ⟨127267817089756470779041800480690524191, 127269359901511456695107153730080900830, 18661663284898390315798378671067, 18661814503864622385614835281718⟩ 128317200 ⟨128315814375541381647556393918150128059, 128317369276715411548546247130945968235, 18669868606044387949451858061381, 18670019825010620019268314672544⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 128317201 11 256 ⟨128315814375541381647556393918150128059, 128317369276715411548546247130945968235, 18669868606044387949451858061381, 18670019825010620019268314672544⟩ = some ⟨129367437721385820707804914457909737853, 129369002928786211357422337294861457858, 18678007147472682173627913767262, 18678158366438914243444370379449⟩ := by decide +kernel
  have h7 : Step 128317200 ⟨128315814375541381647556393918150128059, 128317369276715411548546247130945968235, 18669868606044387949451858061381, 18670019825010620019268314672544⟩ 129365776 ⟨129367437721385820707804914457909737853, 129369002928786211357422337294861457858, 18678007147472682173627913767262, 18678158366438914243444370379449⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 129365777 11 256 ⟨129367437721385820707804914457909737853, 129369002928786211357422337294861457858, 18678007147472682173627913767262, 18678158366438914243444370379449⟩ = some ⟨130413500567021827188989703777463159544, 130415076007346401364336649041924680783, 18686079987399070702259666460865, 18686231206365302772076123074076⟩ := by decide +kernel
  have h8 : Step 129365776 ⟨129367437721385820707804914457909737853, 129369002928786211357422337294861457858, 18678007147472682173627913767262, 18678158366438914243444370379449⟩ 130414352 ⟨130413500567021827188989703777463159544, 130415076007346401364336649041924680783, 18686079987399070702259666460865, 18686231206365302772076123074076⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 130414353 11 256 ⟨130413500567021827188989703777463159544, 130415076007346401364336649041924680783, 18686079987399070702259666460865, 18686231206365302772076123074076⟩ = some ⟨131464055636398595846714049864834570232, 131465641334964086010199439719156242995, 18694088178135255873245351503847, 18694239397101487943061808118082⟩ := by decide +kernel
  have h9 : Step 130414352 ⟨130413500567021827188989703777463159544, 130415076007346401364336649041924680783, 18686079987399070702259666460865, 18686231206365302772076123074076⟩ 131462928 ⟨131464055636398595846714049864834570232, 131465641334964086010199439719156242995, 18694088178135255873245351503847, 18694239397101487943061808118082⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 131462929 11 256 ⟨131464055636398595846714049864834570232, 131465641334964086010199439719156242995, 18694088178135255873245351503847, 18694239397101487943061808118082⟩ = some ⟨132511910043699452151068295182284855385, 132513505955840594993780400693266442277, 18702032746912049788902132258317, 18702183965878281858718588873576⟩ := by decide +kernel
  have h10 : Step 131462928 ⟨131464055636398595846714049864834570232, 131465641334964086010199439719156242995, 18694088178135255873245351503847, 18694239397101487943061808118082⟩ 132511504 ⟨132511910043699452151068295182284855385, 132513505955840594993780400693266442277, 18702032746912049788902132258317, 18702183965878281858718588873576⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 132511505 12 128 ⟨132511910043699452151068295182284855385, 132513505955840594993780400693266442277, 18702032746912049788902132258317, 18702183965878281858718588873576⟩ = some ⟨133558769753505945472012398175322915164, 133560377574599686047306593141695940837, 18709914696670136288402446219853, 18710065915636368358218902835624⟩ := by decide +kernel
  have h11 : Step 132511504 ⟨132511910043699452151068295182284855385, 132513505955840594993780400693266442277, 18702032746912049788902132258317, 18702183965878281858718588873576⟩ 133560080 ⟨133558769753505945472012398175322915164, 133560377574599686047306593141695940837, 18709914696670136288402446219853, 18710065915636368358218902835624⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 133560081 11 256 ⟨133558769753505945472012398175322915164, 133560377574599686047306593141695940837, 18709914696670136288402446219853, 18710065915636368358218902835624⟩ = some ⟨134606070477459959655064672710392720287, 134607688470968508635316669050300256838, 18717735006819912093877680101664, 18717886225786144163694136718459⟩ := by decide +kernel
  have h12 : Step 133560080 ⟨133558769753505945472012398175322915164, 133560377574599686047306593141695940837, 18709914696670136288402446219853, 18710065915636368358218902835624⟩ 134608656 ⟨134606070477459959655064672710392720287, 134607688470968508635316669050300256838, 18717735006819912093877680101664, 18717886225786144163694136718459⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 134608657 11 256 ⟨134606070477459959655064672710392720287, 134607688470968508635316669050300256838, 18717735006819912093877680101664, 18717886225786144163694136718459⟩ = some ⟨135654751135978526813445851710807786983, 135656379297820017327047980894303527526, 18725494633971846779248780744586, 18725645852938078849065237362405⟩ := by decide +kernel
  have h13 : Step 134608656 ⟨134606070477459959655064672710392720287, 134607688470968508635316669050300256838, 18717735006819912093877680101664, 18717886225786144163694136718459⟩ 135657232 ⟨135654751135978526813445851710807786983, 135656379297820017327047980894303527526, 18725494633971846779248780744586, 18725645852938078849065237362405⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 135657233 11 256 ⟨135654751135978526813445851710807786983, 135656379297820017327047980894303527526, 18725494633971846779248780744586, 18725645852938078849065237362405⟩ = some ⟨136704830451993497901198735414077310502, 136706468778397619611692436967363575223, 18733194512638723612212287120642, 18733345731604955682028743739485⟩ := by decide +kernel
  have h14 : Step 135657232 ⟨135654751135978526813445851710807786983, 135656379297820017327047980894303527526, 18725494633971846779248780744586, 18725645852938078849065237362405⟩ 136705808 ⟨136704830451993497901198735414077310502, 136706468778397619611692436967363575223, 18733194512638723612212287120642, 18733345731604955682028743739485⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 136705809 11 256 ⟨136704830451993497901198735414077310502, 136706468778397619611692436967363575223, 18733194512638723612212287120642, 18733345731604955682028743739485⟩ = some ⟨137752875506788070286380145761875065370, 137754523961071144755223484074788480212, 18740835555911050464846397770735, 18740986774877282534662854390602⟩ := by decide +kernel
  have h15 : Step 136705808 ⟨136704830451993497901198735414077310502, 136706468778397619611692436967363575223, 18733194512638723612212287120642, 18733345731604955682028743739485⟩ 137754384 ⟨137752875506788070286380145761875065370, 137754523961071144755223484074788480212, 18740835555911050464846397770735, 18740986774877282534662854390602⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 137754385 11 256 ⟨137752875506788070286380145761875065370, 137754523961071144755223484074788480212, 18740835555911050464846397770735, 18740986774877282534662854390602⟩ = some ⟨138798441121977827767528290876226209700, 138800099663443563614413964096823802649, 18748418656106861553245213313890, 18748569875073093623061669934781⟩ := by decide +kernel
  have h16 : Step 137754384 ⟨137752875506788070286380145761875065370, 137754523961071144755223484074788480212, 18740835555911050464846397770735, 18740986774877282534662854390602⟩ 138802960 ⟨138798441121977827767528290876226209700, 138800099663443563614413964096823802649, 18748418656106861553245213313890, 18748569875073093623061669934781⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 138802961 11 256 ⟨138798441121977827767528290876226209700, 138800099663443563614413964096823802649, 18748418656106861553245213313890, 18748569875073093623061669934781⟩ = some ⟨139849200429207304141515429942674546968, 139850869091391571430275532301913276721, 18755944685397066452047822555621, 18756095904363298521864279177536⟩ := by decide +kernel
  have h17 : Step 138802960 ⟨138798441121977827767528290876226209700, 138800099663443563614413964096823802649, 18748418656106861553245213313890, 18748569875073093623061669934781⟩ 139851536 ⟨139849200429207304141515429942674546968, 139850869091391571430275532301913276721, 18755944685397066452047822555621, 18756095904363298521864279177536⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 139851537 11 256 ⟨139849200429207304141515429942674546968, 139850869091391571430275532301913276721, 18755944685397066452047822555621, 18756095904363298521864279177536⟩ = some ⟨140894019793126699211652443244192963665, 140895698502585619702751420856308884587, 18763414496407442358675171382407, 18763565715373674428491628005346⟩ := by decide +kernel
  have h18 : Step 139851536 ⟨139849200429207304141515429942674546968, 139850869091391571430275532301913276721, 18755944685397066452047822555621, 18756095904363298521864279177536⟩ 140900112 ⟨140894019793126699211652443244192963665, 140895698502585619702751420856308884587, 18763414496407442358675171382407, 18763565715373674428491628005346⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 140900113 10 512 ⟨140894019793126699211652443244192963665, 140895698502585619702751420856308884587, 18763414496407442358675171382407, 18763565715373674428491628005346⟩ = some ⟨141943356740796707220770439660368855893, 141945044715150305458627343321086754326, 18770828922798308698035368045157, 18770980141764540767851824670144⟩ := by decide +kernel
  have h19 : Step 140900112 ⟨140894019793126699211652443244192963665, 140895698502585619702751420856308884587, 18763414496407442358675171382407, 18763565715373674428491628005346⟩ 141948688 ⟨141943356740796707220770439660368855893, 141945044715150305458627343321086754326, 18770828922798308698035368045157, 18770980141764540767851824670144⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension2 : Step 141948688 ⟨141943356740796707220770439660368855893, 141945044715150305458627343321086754326, 18770828922798308698035368045157, 18770980141764540767851824670144⟩ 162920208 ⟨162915580378366131335995593883168419806, 162917472772260684117096039911163617780, 18908623842092748664712696228965, 18908775061058980734529152872384⟩ := by
  have c0 : checkSegKShared 47 50 141948689 11 256 ⟨141943356740796707220770439660368855893, 141945044715150305458627343321086754326, 18770828922798308698035368045157, 18770980141764540767851824670144⟩ = some ⟨142995085149844284935618506571892536276, 142996783205855305156612654680389022485, 18778188779822869623798851844754, 18778339998789101693615308470765⟩ := by decide +kernel
  have h0 : Step 141948688 ⟨141943356740796707220770439660368855893, 141945044715150305458627343321086754326, 18770828922798308698035368045157, 18770980141764540767851824670144⟩ 142997264 ⟨142995085149844284935618506571892536276, 142996783205855305156612654680389022485, 18778188779822869623798851844754, 18778339998789101693615308470765⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 142997265 12 128 ⟨142995085149844284935618506571892536276, 142996783205855305156612654680389022485, 18778188779822869623798851844754, 18778339998789101693615308470765⟩ = some ⟨144046281379752644906714778034870129590, 144047991093957243830428264607201795432, 18785494864865159566830975390265, 18785646083831391636647432016788⟩ := by decide +kernel
  have h1 : Step 142997264 ⟨142995085149844284935618506571892536276, 142996783205855305156612654680389022485, 18778188779822869623798851844754, 18778339998789101693615308470765⟩ 144045840 ⟨144046281379752644906714778034870129590, 144047991093957243830428264607201795432, 18785494864865159566830975390265, 18785646083831391636647432016788⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 144045841 11 256 ⟨144046281379752644906714778034870129590, 144047991093957243830428264607201795432, 18785494864865159566830975390265, 18785646083831391636647432016788⟩ = some ⟨145093933716994587041928660775772581962, 145095653442723489501571439797786692114, 18792747957958479500728815415009, 18792899176924711570545272042556⟩ := by decide +kernel
  have h2 : Step 144045840 ⟨144046281379752644906714778034870129590, 144047991093957243830428264607201795432, 18785494864865159566830975390265, 18785646083831391636647432016788⟩ 145094416 ⟨145093933716994587041928660775772581962, 145095653442723489501571439797786692114, 18792747957958479500728815415009, 18792899176924711570545272042556⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 145094417 12 128 ⟨145093933716994587041928660775772581962, 145095653442723489501571439797786692114, 18792747957958479500728815415009, 18792899176924711570545272042556⟩ = some ⟨146143285950353763211513549552965653226, 146145017258909575938680997401301196749, 18799948822285166849079252084256, 18800100041251398918895708712315⟩ := by decide +kernel
  have h3 : Step 145094416 ⟨145093933716994587041928660775772581962, 145095653442723489501571439797786692114, 18792747957958479500728815415009, 18792899176924711570545272042556⟩ 146142992 ⟨146143285950353763211513549552965653226, 146145017258909575938680997401301196749, 18799948822285166849079252084256, 18800100041251398918895708712315⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 146142993 11 256 ⟨146143285950353763211513549552965653226, 146145017258909575938680997401301196749, 18799948822285166849079252084256, 18800100041251398918895708712315⟩ = some ⟨147192958409741156044008256553003210908, 147194699718809300171420686442808617283, 18807098204658499773027486685674, 18807249423624731842843943314757⟩ := by decide +kernel
  have h4 : Step 146142992 ⟨146143285950353763211513549552965653226, 146145017258909575938680997401301196749, 18799948822285166849079252084256, 18800100041251398918895708712315⟩ 147191568 ⟨147192958409741156044008256553003210908, 147194699718809300171420686442808617283, 18807098204658499773027486685674, 18807249423624731842843943314757⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 147191569 11 256 ⟨147192958409741156044008256553003210908, 147194699718809300171420686442808617283, 18807098204658499773027486685674, 18807249423624731842843943314757⟩ = some ⟨148240761038762715332748457173970252004, 148242512315713062875752606961321021116, 18814196835987496787504927523396, 18814348054953728857321384153503⟩ := by decide +kernel
  have h5 : Step 147191568 ⟨147192958409741156044008256553003210908, 147194699718809300171420686442808617283, 18807098204658499773027486685674, 18807249423624731842843943314757⟩ 148240144 ⟨148240761038762715332748457173970252004, 148242512315713062875752606961321021116, 18814196835987496787504927523396, 18814348054953728857321384153503⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 148240145 11 256 ⟨148240761038762715332748457173970252004, 148242512315713062875752606961321021116, 18814196835987496787504927523396, 18814348054953728857321384153503⟩ = some ⟨149288879218713026296609990468328522675, 149290640451915335204789181449419994691, 18821245431725335108024445517681, 18821396650691567177840902148812⟩ := by decide +kernel
  have h6 : Step 148240144 ⟨148240761038762715332748457173970252004, 148242512315713062875752606961321021116, 18814196835987496787504927523396, 18814348054953728857321384153503⟩ 149288720 ⟨149288879218713026296609990468328522675, 149290640451915335204789181449419994691, 18821245431725335108024445517681, 18821396650691567177840902148812⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 149288721 12 128 ⟨149288879218713026296609990468328522675, 149290640451915335204789181449419994691, 18821245431725335108024445517681, 18821396650691567177840902148812⟩ = some ⟨150336653823155272642379393940035694417, 150338426516686934406492629227657871941, 18828244692302075685959576578661, 18828395911268307755776033210304⟩ := by decide +kernel
  have h7 : Step 149288720 ⟨149288879218713026296609990468328522675, 149290640451915335204789181449419994691, 18821245431725335108024445517681, 18821396650691567177840902148812⟩ 150337296 ⟨150336653823155272642379393940035694417, 150338426516686934406492629227657871941, 18828244692302075685959576578661, 18828395911268307755776033210304⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 150337297 11 256 ⟨150336653823155272642379393940035694417, 150338426516686934406492629227657871941, 18828244692302075685959576578661, 18828395911268307755776033210304⟩ = some ⟨151383019039234053975852156153477658562, 151384801643703265638589196493686261456, 18835195303542349417157606387148, 18835346522508581486974063019815⟩ := by decide +kernel
  have h8 : Step 150337296 ⟨150336653823155272642379393940035694417, 150338426516686934406492629227657871941, 18828244692302075685959576578661, 18828395911268307755776033210304⟩ 151385872 ⟨151383019039234053975852156153477658562, 151384801643703265638589196493686261456, 18835195303542349417157606387148, 18835346522508581486974063019815⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 151385873 11 256 ⟨151383019039234053975852156153477658562, 151384801643703265638589196493686261456, 18835195303542349417157606387148, 18835346522508581486974063019815⟩ = some ⟨152428120456635101427661616446795529905, 152429912946045345595970297054473250346, 18842097937068627384148938258721, 18842249156034859453965394892412⟩ := by decide +kernel
  have h9 : Step 151385872 ⟨151383019039234053975852156153477658562, 151384801643703265638589196493686261456, 18835195303542349417157606387148, 18835346522508581486974063019815⟩ 152434448 ⟨152428120456635101427661616446795529905, 152429912946045345595970297054473250346, 18842097937068627384148938258721, 18842249156034859453965394892412⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 152434449 11 256 ⟨152428120456635101427661616446795529905, 152429912946045345595970297054473250346, 18842097937068627384148938258721, 18842249156034859453965394892412⟩ = some ⟨153478248927133481373407985425847792230, 153480051335106376427215213690495034344, 18848953250690668102055416607453, 18849104469656900171871873242168⟩ := by decide +kernel
  have h10 : Step 152434448 ⟨152428120456635101427661616446795529905, 152429912946045345595970297054473250346, 18842097937068627384148938258721, 18842249156034859453965394892412⟩ 153483024 ⟨153478248927133481373407985425847792230, 153480051335106376427215213690495034344, 18848953250690668102055416607453, 18849104469656900171871873242168⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 153483025 11 256 ⟨153478248927133481373407985425847792230, 153480051335106376427215213690495034344, 18848953250690668102055416607453, 18849104469656900171871873242168⟩ = some ⟨154526806845061401185410935237447829333, 154528619143034194045554472661395318203, 18855761888781706476282709527641, 18855913107747938546099166163380⟩ := by decide +kernel
  have h11 : Step 153483024 ⟨153478248927133481373407985425847792230, 153480051335106376427215213690495034344, 18848953250690668102055416607453, 18849104469656900171871873242168⟩ 154531600 ⟨154526806845061401185410935237447829333, 154528619143034194045554472661395318203, 18855761888781706476282709527641, 18855913107747938546099166163380⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 154531601 11 256 ⟨154526806845061401185410935237447829333, 154528619143034194045554472661395318203, 18855761888781706476282709527641, 18855913107747938546099166163380⟩ = some ⟨155575798827527442026389431853637873936, 155577621006027347469086435676763583784, 18862524482641922447108747786150, 18862675701608154516925204422913⟩ := by decide +kernel
  have h12 : Step 154531600 ⟨154526806845061401185410935237447829333, 154528619143034194045554472661395318203, 18855761888781706476282709527641, 18855913107747938546099166163380⟩ 155580176 ⟨155575798827527442026389431853637873936, 155577621006027347469086435676763583784, 18862524482641922447108747786150, 18862675701608154516925204422913⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 155580177 11 256 ⟨155575798827527442026389431853637873936, 155577621006027347469086435676763583784, 18862524482641922447108747786150, 18862675701608154516925204422913⟩ = some ⟨156625854211226495622190965099267625597, 156627686266863281094213742682996528249, 18869241650849701999910696648037, 18869392869815934069727153285824⟩ := by decide +kernel
  have h13 : Step 155580176 ⟨155575798827527442026389431853637873936, 155577621006027347469086435676763583784, 18862524482641922447108747786150, 18862675701608154516925204422913⟩ 156628752 ⟨156625854211226495622190965099267625597, 156627686266863281094213742682996528249, 18869241650849701999910696648037, 18869392869815934069727153285824⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 156628753 12 128 ⟨156625854211226495622190965099267625597, 156627686266863281094213742682996528249, 18869241650849701999910696648037, 18869392869815934069727153285824⟩ = some ⟨157673884703900397591441244704614068226, 157675728051799050962864424975192153791, 18875913999601179273734339373666, 18876065218567411343550796011965⟩ := by decide +kernel
  have h14 : Step 156628752 ⟨156625854211226495622190965099267625597, 156627686266863281094213742682996528249, 18869241650849701999910696648037, 18869392869815934069727153285824⟩ 157677328 ⟨157673884703900397591441244704614068226, 157675728051799050962864424975192153791, 18875913999601179273734339373666, 18876065218567411343550796011965⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 157677329 11 256 ⟨157673884703900397591441244704614068226, 157675728051799050962864424975192153791, 18875913999601179273734339373666, 18876065218567411343550796011965⟩ = some ⟨158720195720472047283622393969175231189, 158722048884059033776003602243273619558, 18882542123038525824647890732019, 18882693342004757894464347371342⟩ := by decide +kernel
  have h15 : Step 157677328 ⟨157673884703900397591441244704614068226, 157675728051799050962864424975192153791, 18875913999601179273734339373666, 18876065218567411343550796011965⟩ 158725904 ⟨158720195720472047283622393969175231189, 158722048884059033776003602243273619558, 18882542123038525824647890732019, 18882693342004757894464347371342⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 158725905 11 256 ⟨158720195720472047283622393969175231189, 158722048884059033776003602243273619558, 18882542123038525824647890732019, 18882693342004757894464347371342⟩ = some ⟨159768859346922425096400352875195379105, 159770722335349384921265318912092163402, 18889126603567431618587222896517, 18889277822533663688403679536864⟩ := by decide +kernel
  have h16 : Step 158725904 ⟨158720195720472047283622393969175231189, 158722048884059033776003602243273619558, 18882542123038525824647890732019, 18882693342004757894464347371342⟩ 159774480 ⟨159768859346922425096400352875195379105, 159770722335349384921265318912092163402, 18889126603567431618587222896517, 18889277822533663688403679536864⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 159774481 11 256 ⟨159768859346922425096400352875195379105, 159770722335349384921265318912092163402, 18889126603567431618587222896517, 18889277822533663688403679536864⟩ = some ⟨160820588986799022120369201659393326048, 160822461816002371102554220385950285742, 18895668012164201970863948410428, 18895819231130434040680405051799⟩ := by decide +kernel
  have h17 : Step 159774480 ⟨159768859346922425096400352875195379105, 159770722335349384921265318912092163402, 18889126603567431618587222896517, 18889277822533663688403679536864⟩ 160823056 ⟨160820588986799022120369201659393326048, 160822461816002371102554220385950285742, 18895668012164201970863948410428, 18895819231130434040680405051799⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 160823057 11 256 ⟨160820588986799022120369201659393326048, 160822461816002371102554220385950285742, 18895668012164201970863948410428, 18895819231130434040680405051799⟩ = some ⟨161867106359219337194291588969377398775, 161868988967857511697912511571558301172, 18902166908672875350415106384734, 18902318127639107420231563027129⟩ := by decide +kernel
  have h18 : Step 160823056 ⟨160820588986799022120369201659393326048, 160822461816002371102554220385950285742, 18895668012164201970863948410428, 18895819231130434040680405051799⟩ 161871632 ⟨161867106359219337194291588969377398775, 161868988967857511697912511571558301172, 18902166908672875350415106384734, 18902318127639107420231563027129⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 161871633 11 256 ⟨161867106359219337194291588969377398775, 161868988967857511697912511571558301172, 18902166908672875350415106384734, 18902318127639107420231563027129⟩ = some ⟨162915580378366131335995593883168419806, 162917472772260684117096039911163617780, 18908623842092748664712696228965, 18908775061058980734529152872384⟩ := by decide +kernel
  have h19 : Step 161871632 ⟨161867106359219337194291588969377398775, 161868988967857511697912511571558301172, 18902166908672875350415106384734, 18902318127639107420231563027129⟩ 162920208 ⟨162915580378366131335995593883168419806, 162917472772260684117096039911163617780, 18908623842092748664712696228965, 18908775061058980734529152872384⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension3 : Step 162920208 ⟨162915580378366131335995593883168419806, 162917472772260684117096039911163617780, 18908623842092748664712696228965, 18908775061058980734529152872384⟩ 183891728 ⟨183889964838692484560045605800428401570, 183892057222231898483761782843161729964, 19029710432243814833388952945878, 19029861651210046903205409608753⟩ := by
  have c0 : checkSegKShared 47 50 162920209 11 256 ⟨162915580378366131335995593883168419806, 162917472772260684117096039911163617780, 18908623842092748664712696228965, 18908775061058980734529152872384⟩ = some ⟨163968233222496490704419269357291357937, 163970135428293693305828815699412556738, 18915039350856679278458716564714, 18915190569822911348275173209157⟩ := by decide +kernel
  have h0 : Step 162920208 ⟨162915580378366131335995593883168419806, 162917472772260684117096039911163617780, 18908623842092748664712696228965, 18908775061058980734529152872384⟩ 163968784 ⟨163968233222496490704419269357291357937, 163970135428293693305828815699412556738, 18915039350856679278458716564714, 18915190569822911348275173209157⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 163968785 12 128 ⟨163968233222496490704419269357291357937, 163970135428293693305828815699412556738, 18915039350856679278458716564714, 18915190569822911348275173209157⟩ = some ⟨165014457555532336462262330932305568915, 165016370878258009724538666643117178140, 18921413963100516541872042611994, 18921565182066748611688499256949⟩ := by decide +kernel
  have h1 : Step 163968784 ⟨163968233222496490704419269357291357937, 163970135428293693305828815699412556738, 18915039350856679278458716564714, 18915190569822911348275173209157⟩ 165017360 ⟨165014457555532336462262330932305568915, 165016370878258009724538666643117178140, 18921413963100516541872042611994, 18921565182066748611688499256949⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 165017361 11 256 ⟨165014457555532336462262330932305568915, 165016370878258009724538666643117178140, 18921413963100516541872042611994, 18921565182066748611688499256949⟩ = some ⟨166059406312582744155982585468447576740, 166061329351314817217528719834712164432, 18927748196923999962046691988489, 18927899415890232031863148634468⟩ := by decide +kernel
  have h2 : Step 165017360 ⟨165014457555532336462262330932305568915, 165016370878258009724538666643117178140, 18921413963100516541872042611994, 18921565182066748611688499256949⟩ 166065936 ⟨166059406312582744155982585468447576740, 166061329351314817217528719834712164432, 18927748196923999962046691988489, 18927899415890232031863148634468⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 166065937 11 256 ⟨166059406312582744155982585468447576740, 166061329351314817217528719834712164432, 18927748196923999962046691988489, 18927899415890232031863148634468⟩ = some ⟨167110108195696661914223811594738292734, 167112040992035614326344200978943520649, 18934042560643446296223614153139, 18934193779609678366040070800142⟩ := by decide +kernel
  have h3 : Step 166065936 ⟨166059406312582744155982585468447576740, 166061329351314817217528719834712164432, 18927748196923999962046691988489, 18927899415890232031863148634468⟩ 167114512 ⟨167110108195696661914223811594738292734, 167112040992035614326344200978943520649, 18934042560643446296223614153139, 18934193779609678366040070800142⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 167114513 11 256 ⟨167110108195696661914223811594738292734, 167112040992035614326344200978943520649, 18934042560643446296223614153139, 18934193779609678366040070800142⟩ = some ⟨168159454036156737228982975569191974926, 168161396565756884319911022991829877652, 18940297553036533734525830038692, 18940448772002765804342286686719⟩ := by decide +kernel
  have h4 : Step 167114512 ⟨167110108195696661914223811594738292734, 167112040992035614326344200978943520649, 18934042560643446296223614153139, 18934193779609678366040070800142⟩ 168163088 ⟨168159454036156737228982975569191974926, 168161396565756884319911022991829877652, 18940297553036533734525830038692, 18940448772002765804342286686719⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 168163089 11 256 ⟨168159454036156737228982975569191974926, 168161396565756884319911022991829877652, 18940297553036533734525830038692, 18940448772002765804342286686719⟩ = some ⟨169208330874815078165005484020170989611, 169210283121712850677143273386362500204, 18946513663579477930171863483506, 18946664882545709999988320132557⟩ := by decide +kernel
  have h5 : Step 168163088 ⟨168159454036156737228982975569191974926, 168161396565756884319911022991829877652, 18940297553036533734525830038692, 18940448772002765804342286686719⟩ 169211664 ⟨169208330874815078165005484020170989611, 169210283121712850677143273386362500204, 18946513663579477930171863483506, 18946664882545709999988320132557⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 169211665 12 128 ⟨169208330874815078165005484020170989611, 169210283121712850677143273386362500204, 18946513663579477930171863483506, 18946664882545709999988320132557⟩ = some ⟨170260297766555055789750430221631825636, 170262261087522930177304042283798733991, 18952691372676881888386513214767, 18952842591643113958202969864330⟩ := by decide +kernel
  have h6 : Step 169211664 ⟨169208330874815078165005484020170989611, 169210283121712850677143273386362500204, 18946513663579477930171863483506, 18946664882545709999988320132557⟩ 170260240 ⟨170260297766555055789750430221631825636, 170262261087522930177304042283798733991, 18952691372676881888386513214767, 18952842591643113958202969864330⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 170260241 12 128 ⟨170260297766555055789750430221631825636, 170262261087522930177304042283798733991, 18952691372676881888386513214767, 18952842591643113958202969864330⟩ = some ⟨171309991241393232565523474990719250216, 171311965592465701691057878771156171477, 18958831151884529604548405177126, 18958982370850761674364861827201⟩ := by decide +kernel
  have h7 : Step 170260240 ⟨170260297766555055789750430221631825636, 170262261087522930177304042283798733991, 18952691372676881888386513214767, 18952842591643113958202969864330⟩ 171308816 ⟨171309991241393232565523474990719250216, 171311965592465701691057878771156171477, 18958831151884529604548405177126, 18958982370850761674364861827201⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 171308817 12 128 ⟨171309991241393232565523474990719250216, 171311965592465701691057878771156171477, 18958831151884529604548405177126, 18958982370850761674364861827201⟩ = some ⟨172358278828207260351954711160006964266, 172360264174894347588502030957092990078, 18964933464125381813162635538411, 18965084683091613882979092188998⟩ := by decide +kernel
  have h8 : Step 171308816 ⟨171309991241393232565523474990719250216, 171311965592465701691057878771156171477, 18958831151884529604548405177126, 18958982370850761674364861827201⟩ 172357392 ⟨172358278828207260351954711160006964266, 172360264174894347588502030957092990078, 18964933464125381813162635538411, 18965084683091613882979092188998⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 172357393 12 128 ⟨172358278828207260351954711160006964266, 172360264174894347588502030957092990078, 18964933464125381813162635538411, 18965084683091613882979092188998⟩ = some ⟨173407440267848684060494665094440093640, 173409436599787600696590344548865619720, 18970998763899021239722149910459, 18971149982865253309538606561558⟩ := by decide +kernel
  have h9 : Step 172357392 ⟨172358278828207260351954711160006964266, 172360264174894347588502030957092990078, 18964933464125381813162635538411, 18965084683091613882979092188998⟩ 173405968 ⟨173407440267848684060494665094440093640, 173409436599787600696590344548865619720, 18970998763899021239722149910459, 18971149982865253309538606561558⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 173405969 11 256 ⟨173407440267848684060494665094440093640, 173409436599787600696590344548865619720, 18970998763899021239722149910459, 18971149982865253309538606561558⟩ = some ⟨174455412229855085697219238263112055911, 174457418214625059213986970628226285180, 18977027497484784307068752837432, 18977178716451016376885209489555⟩ := by decide +kernel
  have h10 : Step 173405968 ⟨173407440267848684060494665094440093640, 173409436599787600696590344548865619720, 18970998763899021239722149910459, 18971149982865253309538606561558⟩ 174454544 ⟨174455412229855085697219238263112055911, 174457418214625059213986970628226285180, 18977027497484784307068752837432, 18977178716451016376885209489555⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 174454545 11 256 ⟨174455412229855085697219238263112055911, 174457418214625059213986970628226285180, 18977027497484784307068752837432, 18977178716451016376885209489555⟩ = some ⟨175505557886758775295160059921105563119, 175507573533488826998267472043482237295, 18983020103138806307948336908086, 18983171322105038377764793561233⟩ := by decide +kernel
  have h11 : Step 174454544 ⟨174455412229855085697219238263112055911, 174457418214625059213986970628226285180, 18977027497484784307068752837432, 18977178716451016376885209489555⟩ 175503120 ⟨175505557886758775295160059921105563119, 175507573533488826998267472043482237295, 18983020103138806307948336908086, 18983171322105038377764793561233⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 175503121 11 256 ⟨175505557886758775295160059921105563119, 175507573533488826998267472043482237295, 18983020103138806307948336908086, 18983171322105038377764793561233⟩ = some ⟨176553784002888669156262833861408864503, 176555809283193266173930198369187524838, 18988977011285197589239479947955, 18989128230251429659055936602126⟩ := by decide +kernel
  have h12 : Step 175503120 ⟨175505557886758775295160059921105563119, 175507573533488826998267472043482237295, 18983020103138806307948336908086, 18983171322105038377764793561233⟩ 176551696 ⟨176553784002888669156262833861408864503, 176555809283193266173930198369187524838, 18988977011285197589239479947955, 18989128230251429659055936602126⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 176551697 11 256 ⟨176553784002888669156262833861408864503, 176555809283193266173930198369187524838, 18988977011285197589239479947955, 18989128230251429659055936602126⟩ = some ⟨177603828806338676645461205854531157897, 177605863726298881766133682377330943564, 18994898644701559275573551516067, 18995049863667791345390008171262⟩ := by decide +kernel
  have h13 : Step 176551696 ⟨176553784002888669156262833861408864503, 176555809283193266173930198369187524838, 18988977011285197589239479947955, 18989128230251429659055936602126⟩ 177600272 ⟨177603828806338676645461205854531157897, 177605863726298881766133682377330943564, 18994898644701559275573551516067, 18995049863667791345390008171262⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 177600273 10 512 ⟨177603828806338676645461205854531157897, 177605863726298881766133682377330943564, 18994898644701559275573551516067, 18995049863667791345390008171262⟩ = some ⟨178652192678180956018912157021154129702, 178654236577386500216841526632107773908, 19000785418699038466997710874828, 19000936637665270536814167532071⟩ := by decide +kernel
  have h14 : Step 177600272 ⟨177603828806338676645461205854531157897, 177605863726298881766133682377330943564, 18994898644701559275573551516067, 18995049863667791345390008171262⟩ 178648848 ⟨178652192678180956018912157021154129702, 178654236577386500216841526632107773908, 19000785418699038466997710874828, 19000936637665270536814167532071⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 178648849 11 256 ⟨178652192678180956018912157021154129702, 178654236577386500216841526632107773908, 19000785418699038466997710874828, 19000936637665270536814167532071⟩ = some ⟨179703021489216817739901848329702224813, 179705075014326865326013167718232516997, 19006637741297114654590045973990, 19006788960263346724406502632257⟩ := by decide +kernel
  have h15 : Step 178648848 ⟨178652192678180956018912157021154129702, 178654236577386500216841526632107773908, 19000785418699038466997710874828, 19000936637665270536814167532071⟩ 179697424 ⟨179703021489216817739901848329702224813, 179705075014326865326013167718232516997, 19006637741297114654590045973990, 19006788960263346724406502632257⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 179697425 10 512 ⟨179703021489216817739901848329702224813, 179705075014326865326013167718232516997, 19006637741297114654590045973990, 19006788960263346724406502632257⟩ = some ⟨180749629463258899454828948861923522352, 180751691939694585517272709854070184159, 19012456013393301288450538412666, 19012607232359533358266995072981⟩ := by decide +kernel
  have h16 : Step 179697424 ⟨179703021489216817739901848329702224813, 179705075014326865326013167718232516997, 19006637741297114654590045973990, 19006788960263346724406502632257⟩ 180746000 ⟨180749629463258899454828948861923522352, 180751691939694585517272709854070184159, 19012456013393301288450538412666, 19012607232359533358266995072981⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 180746001 11 256 ⟨180749629463258899454828948861923522352, 180751691939694585517272709854070184159, 19012456013393301288450538412666, 19012607232359533358266995072981⟩ = some ⟨181796528475834435170699681009882478402, 181798600521749144126183217888420059864, 19018240628927938984413225782072, 19018391847894171054229682443411⟩ := by decide +kernel
  have h17 : Step 180746000 ⟨180749629463258899454828948861923522352, 180751691939694585517272709854070184159, 19012456013393301288450538412666, 19012607232359533358266995072981⟩ 181794576 ⟨181796528475834435170699681009882478402, 181798600521749144126183217888420059864, 19018240628927938984413225782072, 19018391847894171054229682443411⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 181794577 11 256 ⟨181796528475834435170699681009882478402, 181798600521749144126183217888420059864, 19018240628927938984413225782072, 19018391847894171054229682443411⟩ = some ⟨182840530335941294714072203349022710888, 182842611914830568156671860610138240938, 19023991975044249750446188540535, 19024143194010481820262645202898⟩ := by decide +kernel
  have h18 : Step 181794576 ⟨181796528475834435170699681009882478402, 181798600521749144126183217888420059864, 19018240628927938984413225782072, 19018391847894171054229682443411⟩ 182843152 ⟨182840530335941294714072203349022710888, 182842611914830568156671860610138240938, 19023991975044249750446188540535, 19024143194010481820262645202898⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 182843153 12 128 ⟨182840530335941294714072203349022710888, 182842611914830568156671860610138240938, 19023991975044249750446188540535, 19024143194010481820262645202898⟩ = some ⟨183889964838692484560045605800428401570, 183892057222231898483761782843161729964, 19029710432243814833388952945878, 19029861651210046903205409608753⟩ := by decide +kernel
  have h19 : Step 182843152 ⟨182840530335941294714072203349022710888, 182842611914830568156671860610138240938, 19023991975044249750446188540535, 19024143194010481820262645202898⟩ 183891728 ⟨183889964838692484560045605800428401570, 183892057222231898483761782843161729964, 19029710432243814833388952945878, 19029861651210046903205409608753⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension4 : Step 183891728 ⟨183889964838692484560045605800428401570, 183892057222231898483761782843161729964, 19029710432243814833388952945878, 19029861651210046903205409608753⟩ 204863248 ⟨204860082006835247151321062827586441061, 204862368346404869734751853634156919256, 19137705956225894039712753185560, 19137857175192126109529209866867⟩ := by
  have c0 : checkSegKShared 47 50 183891729 11 256 ⟨183889964838692484560045605800428401570, 183892057222231898483761782843161729964, 19029710432243814833388952945878, 19029861651210046903205409608753⟩ = some ⟨184943422728451101624527153109712285721, 184945524711377015769248584393583354255, 19035396374537632314786620202100, 19035547593503864384603076865999⟩ := by decide +kernel
  have h0 : Step 183891728 ⟨183889964838692484560045605800428401570, 183892057222231898483761782843161729964, 19029710432243814833388952945878, 19029861651210046903205409608753⟩ 184940304 ⟨184943422728451101624527153109712285721, 184945524711377015769248584393583354255, 19035396374537632314786620202100, 19035547593503864384603076865999⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 184940305 11 256 ⟨184943422728451101624527153109712285721, 184945524711377015769248584393583354255, 19035396374537632314786620202100, 19035547593503864384603076865999⟩ = some ⟨185992447566345516065838859090520207072, 185994559098497307553742675527053260140, 19041050169592904405422082738500, 19041201388559136475238539403423⟩ := by decide +kernel
  have h1 : Step 184940304 ⟨184943422728451101624527153109712285721, 184945524711377015769248584393583354255, 19035396374537632314786620202100, 19035547593503864384603076865999⟩ 185988880 ⟨185992447566345516065838859090520207072, 185994559098497307553742675527053260140, 19041050169592904405422082738500, 19041201388559136475238539403423⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 185988881 11 256 ⟨185992447566345516065838859090520207072, 185994559098497307553742675527053260140, 19041050169592904405422082738500, 19041201388559136475238539403423⟩ = some ⟨187039465984277278126593543007698436581, 187041587037744836686035333637110826860, 19046672178875698486910015040667, 19046823397841930556726471706614⟩ := by decide +kernel
  have h2 : Step 185988880 ⟨185992447566345516065838859090520207072, 185994559098497307553742675527053260140, 19041050169592904405422082738500, 19041201388559136475238539403423⟩ 187037456 ⟨187039465984277278126593543007698436581, 187041587037744836686035333637110826860, 19046672178875698486910015040667, 19046823397841930556726471706614⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 187037457 11 256 ⟨187039465984277278126593543007698436581, 187041587037744836686035333637110826860, 19046672178875698486910015040667, 19046823397841930556726471706614⟩ = some ⟨188089662555621289885736342198448724914, 188091793149732805590513577898403376276, 19052262757789620311414974351870, 19052413976755852381231431018841⟩ := by decide +kernel
  have h3 : Step 187037456 ⟨187039465984277278126593543007698436581, 187041587037744836686035333637110826860, 19046672178875698486910015040667, 19046823397841930556726471706614⟩ 188086032 ⟨188089662555621289885736342198448724914, 188091793149732805590513577898403376276, 19052262757789620311414974351870, 19052413976755852381231431018841⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 188086033 11 256 ⟨188089662555621289885736342198448724914, 188091793149732805590513577898403376276, 19052262757789620311414974351870, 19052413976755852381231431018841⟩ = some ⟨189137499185064067033343704621055134183, 189139639288906315620481478875717148822, 19057822255810632383984419776812, 19057973474776864453800876444807⟩ := by decide +kernel
  have h4 : Step 188086032 ⟨188089662555621289885736342198448724914, 188091793149732805590513577898403376276, 19052262757789620311414974351870, 19052413976755852381231431018841⟩ 189134608 ⟨189137499185064067033343704621055134183, 189139639288906315620481478875717148822, 19057822255810632383984419776812, 19057973474776864453800876444807⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 189134609 11 256 ⟨189137499185064067033343704621055134183, 189139639288906315620481478875717148822, 19057822255810632383984419776812, 19057973474776864453800876444807⟩ = some ⟨190185649933131086914889870308905536890, 190187799540194167919237053683187786294, 19063351016618145403669435577228, 19063502235584377473485892246247⟩ := by decide +kernel
  have h5 : Step 189134608 ⟨189137499185064067033343704621055134183, 189139639288906315620481478875717148822, 19057822255810632383984419776812, 19057973474776864453800876444807⟩ 190183184 ⟨190185649933131086914889870308905536890, 190187799540194167919237053683187786294, 19063351016618145403669435577228, 19063502235584377473485892246247⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 190183185 11 256 ⟨190185649933131086914889870308905536890, 190187799540194167919237053683187786294, 19063351016618145403669435577228, 19063502235584377473485892246247⟩ = some ⟨191232054159625703006149051941606922854, 191234213244817151711295914113753281884, 19068849378222505717751115536408, 19069000597188737787567572206451⟩ := by decide +kernel
  have h6 : Step 190183184 ⟨190185649933131086914889870308905536890, 190187799540194167919237053683187786294, 19063351016618145403669435577228, 19063502235584377473485892246247⟩ 191231760 ⟨191232054159625703006149051941606922854, 191234213244817151711295914113753281884, 19068849378222505717751115536408, 19069000597188737787567572206451⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 191231761 11 256 ⟨191232054159625703006149051941606922854, 191234213244817151711295914113753281884, 19068849378222505717751115536408, 19069000597188737787567572206451⟩ = some ⟨192276610909900866786566682827893504867, 192278779447324152871266960001993178236, 19074317673088997036853365483396, 19074468892055229106669822154463⟩ := by decide +kernel
  have h7 : Step 191231760 ⟨191232054159625703006149051941606922854, 191234213244817151711295914113753281884, 19068849378222505717751115536408, 19069000597188737787567572206451⟩ 192280336 ⟨192276610909900866786566682827893504867, 192278779447324152871266960001993178236, 19074317673088997036853365483396, 19074468892055229106669822154463⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 192280337 12 128 ⟨192276610909900866786566682827893504867, 192278779447324152871266960001993178236, 19074317673088997036853365483396, 19074468892055229106669822154463⟩ = some ⟨193326323582150720068980955997409719477, 193328502778349743904546372005414949349, 19079756228258470156963918785404, 19079907447224702226780375456983⟩ := by decide +kernel
  have h8 : Step 192280336 ⟨192276610909900866786566682827893504867, 192278779447324152871266960001993178236, 19074317673088997036853365483396, 19074468892055229106669822154463⟩ 193328912 ⟨193326323582150720068980955997409719477, 193328502778349743904546372005414949349, 19079756228258470156963918785404, 19079907447224702226780375456983⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 193328913 12 128 ⟨193326323582150720068980955997409719477, 193328502778349743904546372005414949349, 19079756228258470156963918785404, 19079907447224702226780375456983⟩ = some ⟨194377794633122411566071286513660167748, 194379984490246826602377264738377035585, 19085165365464710127435347704953, 19085316584430942197251804377044⟩ := by decide +kernel
  have h9 : Step 193328912 ⟨193326323582150720068980955997409719477, 193328502778349743904546372005414949349, 19079756228258470156963918785404, 19079907447224702226780375456983⟩ 194377488 ⟨194377794633122411566071286513660167748, 194379984490246826602377264738377035585, 19085165365464710127435347704953, 19085316584430942197251804377044⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 194377489 11 256 ⟨194377794633122411566071286513660167748, 194379984490246826602377264738377035585, 19085165365464710127435347704953, 19085316584430942197251804377044⟩ = some ⟨195426977036152121000956173130249563919, 195429176360335192144819055023932475221, 19090545401248646182463869394121, 19090696620214878252280326067236⟩ := by decide +kernel
  have h10 : Step 194377488 ⟨194377794633122411566071286513660167748, 194379984490246826602377264738377035585, 19085165365464710127435347704953, 19085316584430942197251804377044⟩ 195426064 ⟨195426977036152121000956173130249563919, 195429176360335192144819055023932475221, 19090545401248646182463869394121, 19090696620214878252280326067236⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 195426065 12 128 ⟨195426977036152121000956173130249563919, 195429176360335192144819055023932475221, 19090545401248646182463869394121, 19090696620214878252280326067236⟩ = some ⟨196473360747897580202936978839530526971, 196475570650660844296578782454718494010, 19095896647069505808417657657031, 19096047866035737878234114330658⟩ := by decide +kernel
  have h11 : Step 195426064 ⟨195426977036152121000956173130249563919, 195429176360335192144819055023932475221, 19090545401248646182463869394121, 19090696620214878252280326067236⟩ 196474640 ⟨196473360747897580202936978839530526971, 196475570650660844296578782454718494010, 19095896647069505808417657657031, 19096047866035737878234114330658⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 196474641 12 128 ⟨196473360747897580202936978839530526971, 196475570650660844296578782454718494010, 19095896647069505808417657657031, 19096047866035737878234114330658⟩ = some ⟨197520543053323067905450407731333312298, 197522763527580867361477308370639617947, 19101219409413010542255283935412, 19101370628379242612071740609551⟩ := by decide +kernel
  have h12 : Step 196474640 ⟨196473360747897580202936978839530526971, 196475570650660844296578782454718494010, 19095896647069505808417657657031, 19096047866035737878234114330658⟩ 197523216 ⟨197520543053323067905450407731333312298, 197522763527580867361477308370639617947, 19101219409413010542255283935412, 19101370628379242612071740609551⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 197523217 11 256 ⟨197520543053323067905450407731333312298, 197522763527580867361477308370639617947, 19101219409413010542255283935412, 19101370628379242612071740609551⟩ = some ⟨198567291626389634521335129994463866449, 198569521519520481668271458700943138605, 19106513989896707479133482920913, 19106665208862939548949939596076⟩ := by decide +kernel
  have h13 : Step 197523216 ⟨197520543053323067905450407731333312298, 197522763527580867361477308370639617947, 19101219409413010542255283935412, 19101370628379242612071740609551⟩ 198571792 ⟨198567291626389634521335129994463866449, 198569521519520481668271458700943138605, 19106513989896707479133482920913, 19106665208862939548949939596076⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 198571793 11 256 ⟨198567291626389634521335129994463866449, 198569521519520481668271458700943138605, 19106513989896707479133482920913, 19106665208862939548949939596076⟩ = some ⟨199616278399594747564829248687739210937, 199618517723158771001727560444882215730, 19111780685372527002567956346910, 19111931904338759072384413023097⟩ := by decide +kernel
  have h14 : Step 198571792 ⟨198567291626389634521335129994463866449, 198569521519520481668271458700943138605, 19106513989896707479133482920913, 19106665208862939548949939596076⟩ 199620368 ⟨199616278399594747564829248687739210937, 199618517723158771001727560444882215730, 19111780685372527002567956346910, 19111931904338759072384413023097⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 199620369 11 256 ⟨199616278399594747564829248687739210937, 199618517723158771001727560444882215730, 19111780685372527002567956346910, 19111931904338759072384413023097⟩ = some ⟨200664989562508558017553911686061971659, 200667238305526199949770732240590002968, 19117019788026653930995007360478, 19117171006992886000811464037689⟩ := by decide +kernel
  have h15 : Step 199620368 ⟨199616278399594747564829248687739210937, 199618517723158771001727560444882215730, 19111780685372527002567956346910, 19111931904338759072384413023097⟩ 200668944 ⟨200664989562508558017553911686061971659, 200667238305526199949770732240590002968, 19117019788026653930995007360478, 19117171006992886000811464037689⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 200668945 11 256 ⟨200664989562508558017553911686061971659, 200667238305526199949770732240590002968, 19117019788026653930995007360478, 19117171006992886000811464037689⟩ = some ⟨201712830543327596402280681852325737413, 201715088689569344717880424350588646861, 19122231585476796093473600487103, 19122382804443028163290057165338⟩ := by decide +kernel
  have h16 : Step 200668944 ⟨200664989562508558017553911686061971659, 200667238305526199949770732240590002968, 19117019788026653930995007360478, 19117171006992886000811464037689⟩ 201717520 ⟨201712830543327596402280681852325737413, 201715088689569344717880424350588646861, 19122231585476796093473600487103, 19122382804443028163290057165338⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 201717521 11 256 ⟨201712830543327596402280681852325737413, 201715088689569344717880424350588646861, 19122231585476796093473600487103, 19122382804443028163290057165338⟩ = some ⟨202760111461732336531603967804500337625, 202762378997845499542178181408275748393, 19127416360866931298108318228296, 19127567579833163367924774907555⟩ := by decide +kernel
  have h17 : Step 201717520 ⟨201712830543327596402280681852325737413, 201715088689569344717880424350588646861, 19122231585476796093473600487103, 19122382804443028163290057165338⟩ 202766096 ⟨202760111461732336531603967804500337625, 202762378997845499542178181408275748393, 19127416360866931298108318228296, 19127567579833163367924774907555⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 202766097 11 256 ⟨202760111461732336531603967804500337625, 202762378997845499542178181408275748393, 19127416360866931298108318228296, 19127567579833163367924774907555⟩ = some ⟨203809898066529009436289356047114322490, 203812175006695514760814314475330570406, 19132574392959610733438131305684, 19132725611925842803254587985967⟩ := by decide +kernel
  have h18 : Step 202766096 ⟨202760111461732336531603967804500337625, 202762378997845499542178181408275748393, 19127416360866931298108318228296, 19127567579833163367924774907555⟩ 203814672 ⟨203809898066529009436289356047114322490, 203812175006695514760814314475330570406, 19132574392959610733438131305684, 19132725611925842803254587985967⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 203814673 11 256 ⟨203809898066529009436289356047114322490, 203812175006695514760814314475330570406, 19132574392959610733438131305684, 19132725611925842803254587985967⟩ = some ⟨204860082006835247151321062827586441061, 204862368346404869734751853634156919256, 19137705956225894039712753185560, 19137857175192126109529209866867⟩ := by decide +kernel
  have h19 : Step 203814672 ⟨203809898066529009436289356047114322490, 203812175006695514760814314475330570406, 19132574392959610733438131305684, 19132725611925842803254587985967⟩ 204863248 ⟨204860082006835247151321062827586441061, 204862368346404869734751853634156919256, 19137705956225894039712753185560, 19137857175192126109529209866867⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension5 : Step 204863248 ⟨204860082006835247151321062827586441061, 204862368346404869734751853634156919256, 19137705956225894039712753185560, 19137857175192126109529209866867⟩ 225834768 ⟨225829541509046660013833755991296019048, 225832023432098482043435426071098615074, 19235166899446226054838422165060, 19235318118412458124654878862239⟩ := by
  have c0 : checkSegKShared 47 50 204863249 12 128 ⟨204860082006835247151321062827586441061, 204862368346404869734751853634156919256, 19137705956225894039712753185560, 19137857175192126109529209866867⟩ = some ⟨205907732629520003149593544022973215473, 205910029429298240180583810466769048710, 19142811320932988598153136152550, 19142962539899220667969592834369⟩ := by decide +kernel
  have h0 : Step 204863248 ⟨204860082006835247151321062827586441061, 204862368346404869734751853634156919256, 19137705956225894039712753185560, 19137857175192126109529209866867⟩ 205911824 ⟨205907732629520003149593544022973215473, 205910029429298240180583810466769048710, 19142811320932988598153136152550, 19142962539899220667969592834369⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 205911825 12 128 ⟨205907732629520003149593544022973215473, 205910029429298240180583810466769048710, 19142811320932988598153136152550, 19142962539899220667969592834369⟩ = some ⟨206957768179746559762328634904753255483, 206960075449635388314167614953119621289, 19147890753229663006731021418567, 19148041972195895076547478100898⟩ := by decide +kernel
  have h1 : Step 205911824 ⟨205907732629520003149593544022973215473, 205910029429298240180583810466769048710, 19142811320932988598153136152550, 19142962539899220667969592834369⟩ 206960400 ⟨206957768179746559762328634904753255483, 206960075449635388314167614953119621289, 19147890753229663006731021418567, 19148041972195895076547478100898⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 206960401 12 128 ⟨206957768179746559762328634904753255483, 206960075449635388314167614953119621289, 19147890753229663006731021418567, 19148041972195895076547478100898⟩ = some ⟨208006788838210561402098517649306993828, 208009106554343334096957464941547444807, 19152944515229502235734553239317, 19153095734195734305551009922160⟩ := by decide +kernel
  have h2 : Step 206960400 ⟨206957768179746559762328634904753255483, 206960075449635388314167614953119621289, 19147890753229663006731021418567, 19148041972195895076547478100898⟩ 208008976 ⟨208006788838210561402098517649306993828, 208009106554343334096957464941547444807, 19152944515229502235734553239317, 19153095734195734305551009922160⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 208008977 12 128 ⟨208006788838210561402098517649306993828, 208009106554343334096957464941547444807, 19152944515229502235734553239317, 19153095734195734305551009922160⟩ = some ⟨209052902679718593792478075195518495529, 209055230799563483109442523411602775532, 19157972865092069580692886108190, 19158124084058301650509342791545⟩ := by decide +kernel
  have h3 : Step 208008976 ⟨208006788838210561402098517649306993828, 208009106554343334096957464941547444807, 19152944515229502235734553239317, 19153095734195734305551009922160⟩ 209057552 ⟨209052902679718593792478075195518495529, 209055230799563483109442523411602775532, 19157972865092069580692886108190, 19158124084058301650509342791545⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 209057553 11 256 ⟨209052902679718593792478075195518495529, 209055230799563483109442523411602775532, 19157972865092069580692886108190, 19158124084058301650509342791545⟩ = some ⟨210104630267753286521633752953395784770, 210106967760847597587912162606303473845, 19162976057102038249628685931577, 19163127276068270319445142615956⟩ := by decide +kernel
  have h4 : Step 209057552 ⟨209052902679718593792478075195518495529, 209055230799563483109442523411602775532, 19157972865092069580692886108190, 19158124084058301650509342791545⟩ 210106128 ⟨210104630267753286521633752953395784770, 210106967760847597587912162606303473845, 19162976057102038249628685931577, 19163127276068270319445142615956⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 210106129 12 128 ⟨210104630267753286521633752953395784770, 210106967760847597587912162606303473845, 19162976057102038249628685931577, 19163127276068270319445142615956⟩ = some ⟨211150392999890149337298306912461637931, 211152740866432850142100948423764421483, 19167954341746353231832901281501, 19168105560712585301649357966392⟩ := by decide +kernel
  have h5 : Step 210106128 ⟨210104630267753286521633752953395784770, 210106967760847597587912162606303473845, 19162976057102038249628685931577, 19163127276068270319445142615956⟩ 211154704 ⟨211150392999890149337298306912461637931, 211152740866432850142100948423764421483, 19167954341746353231832901281501, 19168105560712585301649357966392⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 211154705 12 128 ⟨211150392999890149337298306912461637931, 211152740866432850142100948423764421483, 19167954341746353231832901281501, 19168105560712585301649357966392⟩ = some ⟨212198343261685602450964905943640377024, 212200701510174772199117605282238549833, 19172907965789481992361666035673, 19173059184755714062178122721076⟩ := by decide +kernel
  have h6 : Step 211154704 ⟨211150392999890149337298306912461637931, 211152740866432850142100948423764421483, 19167954341746353231832901281501, 19168105560712585301649357966392⟩ 212203280 ⟨212198343261685602450964905943640377024, 212200701510174772199117605282238549833, 19172907965789481992361666035673, 19173059184755714062178122721076⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 212203281 11 256 ⟨212198343261685602450964905943640377024, 212200701510174772199117605282238549833, 19172907965789481992361666035673, 19173059184755714062178122721076⟩ = some ⟨213248155995542378720236619440683034624, 213250523577127382897221831107335183564, 19177837172346810516390808679028, 19177988391313042586207265365455⟩ := by decide +kernel
  have h7 : Step 212203280 ⟨212198343261685602450964905943640377024, 212200701510174772199117605282238549833, 19172907965789481992361666035673, 19173059184755714062178122721076⟩ 213251856 ⟨213248155995542378720236619440683034624, 213250523577127382897221831107335183564, 19177837172346810516390808679028, 19177988391313042586207265365455⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 213251857 11 256 ⟨213248155995542378720236619440683034624, 213250523577127382897221831107335183564, 19177837172346810516390808679028, 19177988391313042586207265365455⟩ = some ⟨214294776127378320228595226611991879385, 214297153006130510885919956238640527437, 19182742200956239286768146611611, 19182893419922471356584603299062⟩ := by decide +kernel
  have h8 : Step 213251856 ⟨213248155995542378720236619440683034624, 213250523577127382897221831107335183564, 19177837172346810516390808679028, 19177988391313042586207265365455⟩ 214300432 ⟨214294776127378320228595226611991879385, 214297153006130510885919956238640527437, 19182742200956239286768146611611, 19182893419922471356584603299062⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 214300433 11 256 ⟨214294776127378320228595226611991879385, 214297153006130510885919956238640527437, 19182742200956239286768146611611, 19182893419922471356584603299062⟩ = some ⟨215347657982680053813001481545037630068, 215350044206700398008599345616532301135, 19187623287648031913095198554050, 19187774506614263982911655242525⟩ := by decide +kernel
  have h9 : Step 214300432 ⟨214294776127378320228595226611991879385, 214297153006130510885919956238640527437, 19182742200956239286768146611611, 19182893419922471356584603299062⟩ 215349008 ⟨215347657982680053813001481545037630068, 215350044206700398008599345616532301135, 19187623287648031913095198554050, 19187774506614263982911655242525⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 215349009 12 128 ⟨215347657982680053813001481545037630068, 215350044206700398008599345616532301135, 19187623287648031913095198554050, 19187774506614263982911655242525⟩ = some ⟨216394685642188600290272318362959233562, 216397082187355873565655820037112713576, 19192480665012967338134970790627, 19192631883979199407951427479614⟩ := by decide +kernel
  have h10 : Step 215349008 ⟨215347657982680053813001481545037630068, 215350044206700398008599345616532301135, 19187623287648031913095198554050, 19187774506614263982911655242525⟩ 216397584 ⟨216394685642188600290272318362959233562, 216397082187355873565655820037112713576, 19192480665012967338134970790627, 19192631883979199407951427479614⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 216397585 12 128 ⟨216394685642188600290272318362959233562, 216397082187355873565655820037112713576, 19192480665012967338134970790627, 19192631883979199407951427479614⟩ = some ⟨217443366220171440011180641015014203330, 217445773090143079318094667034867490214, 19197314562268844824128038873754, 19197465781235076893944495563253⟩ := by decide +kernel
  have h11 : Step 216397584 ⟨216394685642188600290272318362959233562, 216397082187355873565655820037112713576, 19192480665012967338134970790627, 19192631883979199407951427479614⟩ 217446160 ⟨217443366220171440011180641015014203330, 217445773090143079318094667034867490214, 19197314562268844824128038873754, 19197465781235076893944495563253⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 217446161 11 256 ⟨217443366220171440011180641015014203330, 217445773090143079318094667034867490214, 19197314562268844824128038873754, 19197465781235076893944495563253⟩ = some ⟨218489059508548968219772726896384881880, 218491475637971846030222939928729773936, 19202125205325389264703914651661, 19202276424291621334520371342184⟩ := by decide +kernel
  have h12 : Step 217446160 ⟨217443366220171440011180641015014203330, 217445773090143079318094667034867490214, 19197314562268844824128038873754, 19197465781235076893944495563253⟩ 218494736 ⟨218489059508548968219772726896384881880, 218491475637971846030222939928729773936, 19202125205325389264703914651661, 19202276424291621334520371342184⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 218494737 11 256 ⟨218489059508548968219772726896384881880, 218491475637971846030222939928729773936, 19202125205325389264703914651661, 19202276424291621334520371342184⟩ = some ⟨219537712221224015950913049053335681898, 219540137629075597891034352768663377439, 19206912816847602774641013526860, 19207064035813834844457470218407⟩ := by decide +kernel
  have h13 : Step 218494736 ⟨218489059508548968219772726896384881880, 218491475637971846030222939928729773936, 19202125205325389264703914651661, 19202276424291621334520371342184⟩ 219543312 ⟨219537712221224015950913049053335681898, 219540137629075597891034352768663377439, 19206912816847602774641013526860, 19207064035813834844457470218407⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 219543313 11 256 ⟨219537712221224015950913049053335681898, 219540137629075597891034352768663377439, 19206912816847602774641013526860, 19207064035813834844457470218407⟩ = some ⟨220583725217896767607911967396233087449, 220586159873665177131262672001194941276, 19211677616317606977034936908743, 19211828835283839046851393601314⟩ := by decide +kernel
  have h14 : Step 219543312 ⟨219537712221224015950913049053335681898, 219540137629075597891034352768663377439, 19206912816847602774641013526860, 19207064035813834844457470218407⟩ 220591888 ⟨220583725217896767607911967396233087449, 220586159873665177131262672001194941276, 19211677616317606977034936908743, 19211828835283839046851393601314⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 220591889 11 256 ⟨220583725217896767607911967396233087449, 220586159873665177131262672001194941276, 19211677616317606977034936908743, 19211828835283839046851393601314⟩ = some ⟨221632735011184660485497205110142928184, 221635178934252935045415124315218382569, 19216419820095018932888838778539, 19216571039061251002705295472134⟩ := by decide +kernel
  have h15 : Step 220591888 ⟨220583725217896767607911967396233087449, 220586159873665177131262672001194941276, 19211677616317606977034936908743, 19211828835283839046851393601314⟩ 221640464 ⟨221632735011184660485497205110142928184, 221635178934252935045415124315218382569, 19216419820095018932888838778539, 19216571039061251002705295472134⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 221640465 11 256 ⟨221632735011184660485497205110142928184, 221635178934252935045415124315218382569, 19216419820095018932888838778539, 19216571039061251002705295472134⟩ = some ⟨222684001980674393901078445035382910936, 222686455183910976628685954334036124816, 19221139641475902239271291999973, 19221290860442134309087748694592⟩ := by decide +kernel
  have h16 : Step 221640464 ⟨221632735011184660485497205110142928184, 221635178934252935045415124315218382569, 19216419820095018932888838778539, 19216571039061251002705295472134⟩ 222689040 ⟨222684001980674393901078445035382910936, 222686455183910976628685954334036124816, 19221139641475902239271291999973, 19221290860442134309087748694592⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 222689041 11 256 ⟨222684001980674393901078445035382910936, 222686455183910976628685954334036124816, 19221139641475902239271291999973, 19221290860442134309087748694592⟩ = some ⟨223736244288544607521772151914097716930, 223738706773540833142656780539408113826, 19225837290750333456642285358554, 19225988509716565526458742054197⟩ := by decide +kernel
  have h17 : Step 222689040 ⟨222684001980674393901078445035382910936, 222686455183910976628685954334036124816, 19221139641475902239271291999973, 19221290860442134309087748694592⟩ 223737616 ⟨223736244288544607521772151914097716930, 223738706773540833142656780539408113826, 19225837290750333456642285358554, 19225988509716565526458742054197⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 223737617 12 128 ⟨223736244288544607521772151914097716930, 223738706773540833142656780539408113826, 19225837290750333456642285358554, 19225988509716565526458742054197⟩ = some ⟨224782602254649919009005141987961751092, 224785074956502305003591449520696658176, 19230512975258622711482810962132, 19230664194224854781299267658287⟩ := by decide +kernel
  have h18 : Step 223737616 ⟨223736244288544607521772151914097716930, 223738706773540833142656780539408113826, 19225837290750333456642285358554, 19225988509716565526458742054197⟩ 224786192 ⟨224782602254649919009005141987961751092, 224785074956502305003591449520696658176, 19230512975258622711482810962132, 19230664194224854781299267658287⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 224786193 11 256 ⟨224782602254649919009005141987961751092, 224785074956502305003591449520696658176, 19230512975258622711482810962132, 19230664194224854781299267658287⟩ = some ⟨225829541509046660013833755991296019048, 225832023432098482043435426071098615074, 19235166899446226054838422165060, 19235318118412458124654878862239⟩ := by decide +kernel
  have h19 : Step 224786192 ⟨224782602254649919009005141987961751092, 224785074956502305003591449520696658176, 19230512975258622711482810962132, 19230664194224854781299267658287⟩ 225834768 ⟨225829541509046660013833755991296019048, 225832023432098482043435426071098615074, 19235166899446226054838422165060, 19235318118412458124654878862239⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension6 : Step 225834768 ⟨225829541509046660013833755991296019048, 225832023432098482043435426071098615074, 19235166899446226054838422165060, 19235318118412458124654878862239⟩ 246806288 ⟨246805388247704734102140359263679021793, 246808063343713594579539453929492104728, 19323967052439736981927552126720, 19324118271405969051744008839771⟩ := by
  have c0 : checkSegKShared 47 50 225834769 12 128 ⟨225829541509046660013833755991296019048, 225832023432098482043435426071098615074, 19235166899446226054838422165060, 19235318118412458124654878862239⟩ = some ⟨226879801443500243675853761352834230520, 226882293598068294512710484582078729087, 19239799264917385938761745448840, 19239950483883618008578202146531⟩ := by decide +kernel
  have h0 : Step 225834768 ⟨225829541509046660013833755991296019048, 225832023432098482043435426071098615074, 19235166899446226054838422165060, 19235318118412458124654878862239⟩ 226883344 ⟨226879801443500243675853761352834230520, 226882293598068294512710484582078729087, 19239799264917385938761745448840, 19239950483883618008578202146531⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 226883345 11 256 ⟨226879801443500243675853761352834230520, 226882293598068294512710484582078729087, 19239799264917385938761745448840, 19239950483883618008578202146531⟩ = some ⟨227924666365465399941156710252159478166, 227927167709433951061347144527914334419, 19244410270487534998966891628448, 19244561489453767068783348327163⟩ := by decide +kernel
  have h1 : Step 226883344 ⟨226879801443500243675853761352834230520, 226882293598068294512710484582078729087, 19239799264917385938761745448840, 19239950483883618008578202146531⟩ 227931920 ⟨227924666365465399941156710252159478166, 227927167709433951061347144527914334419, 19244410270487534998966891628448, 19244561489453767068783348327163⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 227931921 11 256 ⟨227924666365465399941156710252159478166, 227927167709433951061347144527914334419, 19244410270487534998966891628448, 19244561489453767068783348327163⟩ = some ⟨228975285924474296034512170005407487850, 228977796501725654939627828846135444609, 19249000112234497201433043132441, 19249151331200729271249499832180⟩ := by decide +kernel
  have h2 : Step 227931920 ⟨227924666365465399941156710252159478166, 227927167709433951061347144527914334419, 19244410270487534998966891628448, 19244561489453767068783348327163⟩ 228980496 ⟨228975285924474296034512170005407487850, 228977796501725654939627828846135444609, 19249000112234497201433043132441, 19249151331200729271249499832180⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 228980497 11 256 ⟨228975285924474296034512170005407487850, 228977796501725654939627828846135444609, 19249000112234497201433043132441, 19249151331200729271249499832180⟩ = some ⟨230024561713839206373421470785451598625, 230027081505898506317394173027656447464, 19253568983548519321443050595588, 19253720202514751391259507296351⟩ := by decide +kernel
  have h3 : Step 228980496 ⟨228975285924474296034512170005407487850, 228977796501725654939627828846135444609, 19249000112234497201433043132441, 19249151331200729271249499832180⟩ 230029072 ⟨230024561713839206373421470785451598625, 230027081505898506317394173027656447464, 19253568983548519321443050595588, 19253720202514751391259507296351⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 230029073 11 256 ⟨230024561713839206373421470785451598625, 230027081505898506317394173027656447464, 19253568983548519321443050595588, 19253720202514751391259507296351⟩ = some ⟨231073472133099996098176200234743973630, 231076001130161833031918401470813846615, 19258117075181164673924109527642, 19258268294147396743740566229429⟩ := by decide +kernel
  have h4 : Step 230029072 ⟨230024561713839206373421470785451598625, 230027081505898506317394173027656447464, 19253568983548519321443050595588, 19253720202514751391259507296351⟩ 231077648 ⟨231073472133099996098176200234743973630, 231076001130161833031918401470813846615, 19258117075181164673924109527642, 19258268294147396743740566229429⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 231077649 12 128 ⟨231073472133099996098176200234743973630, 231076001130161833031918401470813846615, 19258117075181164673924109527642, 19258268294147396743740566229429⟩ = some ⟨232122901849650791908231453929472630922, 232125441013357383039998181881038169070, 19262644575293100002356548232333, 19262795794259332072173004934632⟩ := by decide +kernel
  have h5 : Step 231077648 ⟨231073472133099996098176200234743973630, 231076001130161833031918401470813846615, 19258117075181164673924109527642, 19258268294147396743740566229429⟩ 232126224 ⟨232122901849650791908231453929472630922, 232125441013357383039998181881038169070, 19262644575293100002356548232333, 19262795794259332072173004934632⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 232126225 12 128 ⟨232122901849650791908231453929472630922, 232125441013357383039998181881038169070, 19262644575293100002356548232333, 19262795794259332072173004934632⟩ = some ⟨233169659225370444240337283598433192050, 233172208518785811133596378911631352614, 19267151669500805458391272298500, 19267302888467037528207729001311⟩ := by decide +kernel
  have h6 : Step 232126224 ⟨232122901849650791908231453929472630922, 232125441013357383039998181881038169070, 19262644575293100002356548232333, 19262795794259332072173004934632⟩ 233174800 ⟨233169659225370444240337283598433192050, 233172208518785811133596378911631352614, 19267151669500805458391272298500, 19267302888467037528207729001311⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 233174801 11 256 ⟨233169659225370444240337283598433192050, 233172208518785811133596378911631352614, 19267151669500805458391272298500, 19267302888467037528207729001311⟩ = some ⟨234214879208912065417891649088670192112, 234217437655518335372564892305504931012, 19271638540922236664193506035165, 19271789759888468734009962739000⟩ := by decide +kernel
  have h7 : Step 233174800 ⟨233169659225370444240337283598433192050, 233172208518785811133596378911631352614, 19267151669500805458391272298500, 19267302888467037528207729001311⟩ 234223376 ⟨234214879208912065417891649088670192112, 234217437655518335372564892305504931012, 19271638540922236664193506035165, 19271789759888468734009962739000⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 234223377 10 512 ⟨234214879208912065417891649088670192112, 234217437655518335372564892305504931012, 19271638540922236664193506035165, 19271789759888468734009962739000⟩ = some ⟨235265398434833144546526031444855568622, 235267965599117476359777344247288927214, 19276105370221466943002970642623, 19276256589187699012819427348506⟩ := by decide +kernel
  have h8 : Step 234223376 ⟨234214879208912065417891649088670192112, 234217437655518335372564892305504931012, 19271638540922236664193506035165, 19271789759888468734009962739000⟩ 235271952 ⟨235265398434833144546526031444855568622, 235267965599117476359777344247288927214, 19276105370221466943002970642623, 19276256589187699012819427348506⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 235271953 11 256 ⟨235265398434833144546526031444855568622, 235267965599117476359777344247288927214, 19276105370221466943002970642623, 19276256589187699012819427348506⟩ = some ⟨236315363341610107270789978349724282449, 236317939687891357588333885858900214668, 19280552335652336929123943897386, 19280703554618568998940400604293⟩ := by decide +kernel
  have h9 : Step 235271952 ⟨235265398434833144546526031444855568622, 235267965599117476359777344247288927214, 19276105370221466943002970642623, 19276256589187699012819427348506⟩ 236320528 ⟨236315363341610107270789978349724282449, 236317939687891357588333885858900214668, 19280552335652336929123943897386, 19280703554618568998940400604293⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 236320529 11 256 ⟨236315363341610107270789978349724282449, 236317939687891357588333885858900214668, 19280552335652336929123943897386, 19280703554618568998940400604293⟩ = some ⟨237365441500717256166881025180652277051, 237368027023680973424391413170925865567, 19284979613101137925247687968153, 19285130832067369995064144676084⟩ := by decide +kernel
  have h10 : Step 236320528 ⟨236315363341610107270789978349724282449, 236317939687891357588333885858900214668, 19280552335652336929123943897386, 19280703554618568998940400604293⟩ 237369104 ⟨237365441500717256166881025180652277051, 237368027023680973424391413170925865567, 19284979613101137925247687968153, 19285130832067369995064144676084⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 237369105 12 128 ⟨237365441500717256166881025180652277051, 237368027023680973424391413170925865567, 19284979613101137925247687968153, 19285130832067369995064144676084⟩ = some ⟨238418125541551186550230472236265172575, 238420721197448866385104041598916307499, 19289387376128354561436085720954, 19289538595094586631252542429397⟩ := by decide +kernel
  have h11 : Step 237369104 ⟨237365441500717256166881025180652277051, 237368027023680973424391413170925865567, 19284979613101137925247687968153, 19285130832067369995064144676084⟩ 238417680 ⟨238418125541551186550230472236265172575, 238420721197448866385104041598916307499, 19289387376128354561436085720954, 19289538595094586631252542429397⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 238417681 12 128 ⟨238418125541551186550230472236265172575, 238420721197448866385104041598916307499, 19289387376128354561436085720954, 19289538595094586631252542429397⟩ = some ⟨239464316760532517516476742824094632614, 239466922476379405967443162596298492780, 19293775796009491525084475832264, 19293927014975723594900932541219⟩ := by decide +kernel
  have h12 : Step 238417680 ⟨238418125541551186550230472236265172575, 238420721197448866385104041598916307499, 19289387376128354561436085720954, 19289538595094586631252542429397⟩ 239466256 ⟨239464316760532517516476742824094632614, 239466922476379405967443162596298492780, 19293775796009491525084475832264, 19293927014975723594900932541219⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 239466257 12 128 ⟨239464316760532517516476742824094632614, 239466922476379405967443162596298492780, 19293775796009491525084475832264, 19293927014975723594900932541219⟩ = some ⟨240517508950741254384361455361964348944, 240520124783370895606346774952534670508, 19298145041775008373610425924458, 19298296260741240443426882633925⟩ := by decide +kernel
  have h13 : Step 239466256 ⟨239464316760532517516476742824094632614, 239466922476379405967443162596298492780, 19293775796009491525084475832264, 19293927014975723594900932541219⟩ 240514832 ⟨240517508950741254384361455361964348944, 240520124783370895606346774952534670508, 19298145041775008373610425924458, 19298296260741240443426882633925⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 240514833 11 256 ⟨240517508950741254384361455361964348944, 240520124783370895606346774952534670508, 19298145041775008373610425924458, 19298296260741240443426882633925⟩ = some ⟨241565487048534696080536647251669901587, 241568112014827582752967292204556257075, 19302495280249385710409195949229, 19302646499215617780225652659720⟩ := by decide +kernel
  have h14 : Step 240514832 ⟨240517508950741254384361455361964348944, 240520124783370895606346774952534670508, 19298145041775008373610425924458, 19298296260741240443426882633925⟩ 241563408 ⟨241565487048534696080536647251669901587, 241568112014827582752967292204556257075, 19302495280249385710409195949229, 19302646499215617780225652659720⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 241563409 12 128 ⟨241565487048534696080536647251669901587, 241568112014827582752967292204556257075, 19302495280249385710409195949229, 19302646499215617780225652659720⟩ = some ⟨242609665639113046218575886176033169598, 242612300615101729370265904201927589323, 19306826676089345298748120857269, 19306977895055577368564577568272⟩ := by decide +kernel
  have h15 : Step 241563408 ⟨241565487048534696080536647251669901587, 241568112014827582752967292204556257075, 19302495280249385710409195949229, 19302646499215617780225652659720⟩ 242611984 ⟨242609665639113046218575886176033169598, 242612300615101729370265904201927589323, 19306826676089345298748120857269, 19306977895055577368564577568272⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 242611985 12 128 ⟨242609665639113046218575886176033169598, 242612300615101729370265904201927589323, 19306826676089345298748120857269, 19306977895055577368564577568272⟩ = some ⟨243657814427345920054959599752799001702, 243660459440912721754572188254404295528, 19311139391821246006757608654768, 19311290610787478076574065366283⟩ := by decide +kernel
  have h16 : Step 242611984 ⟨242609665639113046218575886176033169598, 242612300615101729370265904201927589323, 19306826676089345298748120857269, 19306977895055577368564577568272⟩ 243660560 ⟨243657814427345920054959599752799001702, 243660459440912721754572188254404295528, 19311139391821246006757608654768, 19311290610787478076574065366283⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 243660561 12 128 ⟨243657814427345920054959599752799001702, 243660459440912721754572188254404295528, 19311139391821246006757608654768, 19311290610787478076574065366283⟩ = some ⟨244707203032069808869444034928079307410, 244709858084973739263645091342801204658, 19315433587877676818574666696278, 19315584806843908888391123408305⟩ := by decide +kernel
  have h17 : Step 243660560 ⟨243657814427345920054959599752799001702, 243660459440912721754572188254404295528, 19311139391821246006757608654768, 19311290610787478076574065366283⟩ 244709136 ⟨244707203032069808869444034928079307410, 244709858084973739263645091342801204658, 19315433587877676818574666696278, 19315584806843908888391123408305⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 244709137 12 128 ⟨244707203032069808869444034928079307410, 244709858084973739263645091342801204658, 19315433587877676818574666696278, 19315584806843908888391123408305⟩ = some ⟨245758029468891182058453289821964356893, 245760694564886223570372435785517496863, 19319709422633267511104841408575, 19319860641599499580921298121114⟩ := by decide +kernel
  have h18 : Step 244709136 ⟨244707203032069808869444034928079307410, 244709858084973739263645091342801204658, 19315433587877676818574666696278, 19315584806843908888391123408305⟩ 245757712 ⟨245758029468891182058453289821964356893, 245760694564886223570372435785517496863, 19319709422633267511104841408575, 19319860641599499580921298121114⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 245757713 12 128 ⟨245758029468891182058453289821964356893, 245760694564886223570372435785517496863, 19319709422633267511104841408575, 19319860641599499580921298121114⟩ = some ⟨246805388247704734102140359263679021793, 246808063343713594579539453929492104728, 19323967052439736981927552126720, 19324118271405969051744008839771⟩ := by decide +kernel
  have h19 : Step 245757712 ⟨245758029468891182058453289821964356893, 245760694564886223570372435785517496863, 19319709422633267511104841408575, 19319860641599499580921298121114⟩ 246806288 ⟨246805388247704734102140359263679021793, 246808063343713594579539453929492104728, 19323967052439736981927552126720, 19324118271405969051744008839771⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension7 : Step 246806288 ⟨246805388247704734102140359263679021793, 246808063343713594579539453929492104728, 19323967052439736981927552126720, 19324118271405969051744008839771⟩ 267777808 ⟨267776165984611424478877486744086435047, 267779036819831737025909837177237358997, 19405520844624676314923466164625, 19405672063590908384739922889452⟩ := by
  have c0 : checkSegKShared 47 50 246806289 12 128 ⟨246805388247704734102140359263679021793, 246808063343713594579539453929492104728, 19323967052439736981927552126720, 19324118271405969051744008839771⟩ = some ⟨247852793661196753309284846636438881260, 247855478747826399317114135083288833153, 19328206631660198620751958403841, 19328357850626430690568415117404⟩ := by decide +kernel
  have h0 : Step 246806288 ⟨246805388247704734102140359263679021793, 246808063343713594579539453929492104728, 19323967052439736981927552126720, 19324118271405969051744008839771⟩ 247854864 ⟨247852793661196753309284846636438881260, 247855478747826399317114135083288833153, 19328206631660198620751958403841, 19328357850626430690568415117404⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 247854865 12 128 ⟨247852793661196753309284846636438881260, 247855478747826399317114135083288833153, 19328206631660198620751958403841, 19328357850626430690568415117404⟩ = some ⟨248902448264451390940160061118840438432, 248905143353376333129929404520072073107, 19332428312702741543744536252715, 19332579531668973613560992966790⟩ := by decide +kernel
  have h1 : Step 247854864 ⟨247852793661196753309284846636438881260, 247855478747826399317114135083288833153, 19328206631660198620751958403841, 19328357850626430690568415117404⟩ 248903440 ⟨248902448264451390940160061118840438432, 248905143353376333129929404520072073107, 19332428312702741543744536252715, 19332579531668973613560992966790⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 248903441 12 128 ⟨248902448264451390940160061118840438432, 248905143353376333129929404520072073107, 19332428312702741543744536252715, 19332579531668973613560992966790⟩ = some ⟨249952225327300674047296454292378685428, 249954930409978308578058815769114445076, 19336632246053305956237527926392, 19336783465019538026053984640979⟩ := by decide +kernel
  have h2 : Step 248903440 ⟨248902448264451390940160061118840438432, 248905143353376333129929404520072073107, 19332428312702741543744536252715, 19332579531668973613560992966790⟩ 249952016 ⟨249952225327300674047296454292378685428, 249954930409978308578058815769114445076, 19336632246053305956237527926392, 19336783465019538026053984640979⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 249952017 12 128 ⟨249952225327300674047296454292378685428, 249954930409978308578058815769114445076, 19336632246053305956237527926392, 19336783465019538026053984640979⟩ = some ⟨251001215116801303275811155625823158832, 251003930176102828703587577343629751202, 19340818580307870374063177409615, 19340969799274102443879634124714⟩ := by decide +kernel
  have h3 : Step 249952016 ⟨249952225327300674047296454292378685428, 249954930409978308578058815769114445076, 19336632246053305956237527926392, 19336783465019538026053984640979⟩ 251000592 ⟨251001215116801303275811155625823158832, 251003930176102828703587577343629751202, 19340818580307870374063177409615, 19340969799274102443879634124714⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 251000593 12 128 ⟨251001215116801303275811155625823158832, 251003930176102828703587577343629751202, 19340818580307870374063177409615, 19340969799274102443879634124714⟩ = some ⟨252049054760036443994208481983433637230, 252051779775492499971531960953877924567, 19344987462203967916346249777603, 19345138681170199986162706493214⟩ := by decide +kernel
  have h4 : Step 251000592 ⟨251001215116801303275811155625823158832, 251003930176102828703587577343629751202, 19340818580307870374063177409615, 19340969799274102443879634124714⟩ 252049168 ⟨252049054760036443994208481983433637230, 252051779775492499971531960953877924567, 19344987462203967916346249777603, 19345138681170199986162706493214⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 252049169 12 128 ⟨252049054760036443994208481983433637230, 252051779775492499971531960953877924567, 19344987462203967916346249777603, 19345138681170199986162706493214⟩ = some ⟨253096155592437347527376126748698966076, 253098890547572780678072099569622815507, 19349139036651548382359729052580, 19349290255617780452176185768703⟩ := by decide +kernel
  have h5 : Step 252049168 ⟨252049054760036443994208481983433637230, 252051779775492499971531960953877924567, 19344987462203967916346249777603, 19345138681170199986162706493214⟩ 253097744 ⟨253096155592437347527376126748698966076, 253098890547572780678072099569622815507, 19349139036651548382359729052580, 19349290255617780452176185768703⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 253097745 12 128 ⟨253096155592437347527376126748698966076, 253098890547572780678072099569622815507, 19349139036651548382359729052580, 19349290255617780452176185768703⟩ = some ⟨254145048040334424495530137027631600666, 254147792942758668592264188630996071809, 19353273446763202341366346291633, 19353424665729434411182803008268⟩ := by decide +kernel
  have h6 : Step 253097744 ⟨253096155592437347527376126748698966076, 253098890547572780678072099569622815507, 19349139036651548382359729052580, 19349290255617780452176185768703⟩ 254146320 ⟨254145048040334424495530137027631600666, 254147792942758668592264188630996071809, 19353273446763202341366346291633, 19353424665729434411182803008268⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 254146321 12 128 ⟨254145048040334424495530137027631600666, 254147792942758668592264188630996071809, 19353273446763202341366346291633, 19353424665729434411182803008268⟩ = some ⟨255195277051909052304151807353238535424, 255198031904958406174568816978968186892, 19357390833883762996618586518015, 19357542052849995066435043235162⟩ := by decide +kernel
  have h7 : Step 254146320 ⟨254145048040334424495530137027631600666, 254147792942758668592264188630996071809, 19353273446763202341366346291633, 19353424665729434411182803008268⟩ 255194896 ⟨255195277051909052304151807353238535424, 255198031904958406174568816978968186892, 19357390833883762996618586518015, 19357542052849995066435043235162⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 255194897 12 128 ⟨255195277051909052304151807353238535424, 255198031904958406174568816978968186892, 19357390833883762996618586518015, 19357542052849995066435043235162⟩ = some ⟨256245748522841986367509108586029510282, 256248513319538040652943265920701886181, 19361491337619301132284080313922, 19361642556585533202100537031581⟩ := by decide +kernel
  have h8 : Step 255194896 ⟨255195277051909052304151807353238535424, 255198031904958406174568816978968186892, 19357390833883762996618586518015, 19357542052849995066435043235162⟩ 256243472 ⟨256245748522841986367509108586029510282, 256248513319538040652943265920701886181, 19361491337619301132284080313922, 19361642556585533202100537031581⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 256243473 12 128 ⟨256245748522841986367509108586029510282, 256248513319538040652943265920701886181, 19361491337619301132284080313922, 19361642556585533202100537031581⟩ = some ⟨257292918402692045915160627515198429790, 257295693102591008181969480893981722687, 19365575095865528014437835976926, 19365726314831760084254292695097⟩ := by decide +kernel
  have h9 : Step 256243472 ⟨256245748522841986367509108586029510282, 256248513319538040652943265920701886181, 19361491337619301132284080313922, 19361642556585533202100537031581⟩ 257292048 ⟨257292918402692045915160627515198429790, 257295693102591008181969480893981722687, 19365575095865528014437835976926, 19365726314831760084254292695097⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 257292049 12 128 ⟨257292918402692045915160627515198429790, 257295693102591008181969480893981722687, 19365575095865528014437835976926, 19365726314831760084254292695097⟩ = some ⟨258341160458013460187516609642715026872, 258343945062162464581282501164519534565, 19369642244835620693876581375962, 19369793463801852763693038094645⟩ := by decide +kernel
  have h10 : Step 257292048 ⟨257292918402692045915160627515198429790, 257295693102591008181969480893981722687, 19365575095865528014437835976926, 19365726314831760084254292695097⟩ 258340624 ⟨258341160458013460187516609642715026872, 258343945062162464581282501164519534565, 19369642244835620693876581375962, 19369793463801852763693038094645⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 258340625 12 128 ⟨258341160458013460187516609642715026872, 258343945062162464581282501164519534565, 19369642244835620693876581375962, 19369793463801852763693038094645⟩ = some ⟨259390087109338808823811812743542651866, 259392881615160742327946108035968565102, 19373692919087483748844446956023, 19373844138053715818660903675218⟩ := by decide +kernel
  have h11 : Step 258340624 ⟨258341160458013460187516609642715026872, 258343945062162464581282501164519534565, 19369642244835620693876581375962, 19369793463801852763693038094645⟩ 259389200 ⟨259390087109338808823811812743542651866, 259392881615160742327946108035968565102, 19373692919087483748844446956023, 19373844138053715818660903675218⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 259389201 12 128 ⟨259390087109338808823811812743542651866, 259392881615160742327946108035968565102, 19373692919087483748844446956023, 19373844138053715818660903675218⟩ = some ⟨260435933819343397319638971789759997524, 260438738188818129441408952929455952523, 19377727251550461109315161740987, 19377878470516693179131618460694⟩ := by decide +kernel
  have h12 : Step 259389200 ⟨259390087109338808823811812743542651866, 259392881615160742327946108035968565102, 19373692919087483748844446956023, 19373844138053715818660903675218⟩ 260437776 ⟨260435933819343397319638971789759997524, 260438738188818129441408952929455952523, 19377727251550461109315161740987, 19377878470516693179131618460694⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 260437777 12 128 ⟨260435933819343397319638971789759997524, 260438738188818129441408952929455952523, 19377727251550461109315161740987, 19377878470516693179131618460694⟩ = some ⟨261488252766356950736514333641662500247, 261491067051582849256454775367416744350, 19381745373551511220775699072740, 19381896592517743290592155792959⟩ := by decide +kernel
  have h13 : Step 260437776 ⟨260435933819343397319638971789759997524, 260438738188818129441408952929455952523, 19377727251550461109315161740987, 19377878470516693179131618460694⟩ 261486352 ⟨261488252766356950736514333641662500247, 261491067051582849256454775367416744350, 19381745373551511220775699072740, 19381896592517743290592155792959⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 261486353 11 256 ⟨261488252766356950736514333641662500247, 261491067051582849256454775367416744350, 19381745373551511220775699072740, 19381896592517743290592155792959⟩ = some ⟨262538929144456326745822141015214743601, 262541752473722593408111294971863315784, 19385747414840858434040880768804, 19385898633807090503857337490047⟩ := by decide +kernel
  have h14 : Step 261486352 ⟨261488252766356950736514333641662500247, 261491067051582849256454775367416744350, 19381745373551511220775699072740, 19381896592517743290592155792959⟩ 262534928 ⟨262538929144456326745822141015214743601, 262541752473722593408111294971863315784, 19385747414840858434040880768804, 19385898633807090503857337490047⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 262534929 11 256 ⟨262538929144456326745822141015214743601, 262541752473722593408111294971863315784, 19385747414840858434040880768804, 19385898633807090503857337490047⟩ = some ⟨263584903604981505651124484590278974623, 263587735932607576574441715485745047676, 19389733503617133148057107038849, 19389884722583365217873563761116⟩ := by decide +kernel
  have h15 : Step 262534928 ⟨262538929144456326745822141015214743601, 262541752473722593408111294971863315784, 19385747414840858434040880768804, 19385898633807090503857337490047⟩ 263583504 ⟨263584903604981505651124484590278974623, 263587735932607576574441715485745047676, 19389733503617133148057107038849, 19389884722583365217873563761116⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 263583505 12 128 ⟨263584903604981505651124484590278974623, 263587735932607576574441715485745047676, 19389733503617133148057107038849, 19389884722583365217873563761116⟩ = some ⟨264630630419996022747961915336560954239, 264633472575004517148264190922863548274, 19393703766552012884502902515264, 19393854985518244954319359238043⟩ := by decide +kernel
  have h16 : Step 263583504 ⟨263584903604981505651124484590278974623, 263587735932607576574441715485745047676, 19389733503617133148057107038849, 19389884722583365217873563761116⟩ 264632080 ⟨264630630419996022747961915336560954239, 264633472575004517148264190922863548274, 19393703766552012884502902515264, 19393854985518244954319359238043⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 264632081 12 128 ⟨264630630419996022747961915336560954239, 264633472575004517148264190922863548274, 19393703766552012884502902515264, 19393854985518244954319359238043⟩ = some ⟨265684154748622617422546174033912783049, 265687006795601511659189868369707198090, 19397658328814376135857870598529, 19397809547780608205674327321820⟩ := by decide +kernel
  have h17 : Step 264632080 ⟨264630630419996022747961915336560954239, 264633472575004517148264190922863548274, 19393703766552012884502902515264, 19393854985518244954319359238043⟩ 265680656 ⟨265684154748622617422546174033912783049, 265687006795601511659189868369707198090, 19397658328814376135857870598529, 19397809547780608205674327321820⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 265680657 11 256 ⟨265684154748622617422546174033912783049, 265687006795601511659189868369707198090, 19397658328814376135857870598529, 19397809547780608205674327321820⟩ = some ⟨266729238046665801346371753982731226446, 266732099068914668084271980019960849264, 19401597314093980502099455063246, 19401748533060212571915911787561⟩ := by decide +kernel
  have h18 : Step 265680656 ⟨265684154748622617422546174033912783049, 265687006795601511659189868369707198090, 19397658328814376135857870598529, 19397809547780608205674327321820⟩ 266729232 ⟨266729238046665801346371753982731226446, 266732099068914668084271980019960849264, 19401597314093980502099455063246, 19401748533060212571915911787561⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 266729233 12 128 ⟨266729238046665801346371753982731226446, 266732099068914668084271980019960849264, 19401597314093980502099455063246, 19401748533060212571915911787561⟩ = some ⟨267776165984611424478877486744086435047, 267779036819831737025909837177237358997, 19405520844624676314923466164625, 19405672063590908384739922889452⟩ := by decide +kernel
  have h19 : Step 266729232 ⟨266729238046665801346371753982731226446, 266732099068914668084271980019960849264, 19401597314093980502099455063246, 19401748533060212571915911787561⟩ 267777808 ⟨267776165984611424478877486744086435047, 267779036819831737025909837177237358997, 19405520844624676314923466164625, 19405672063590908384739922889452⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension8 : Step 267777808 ⟨267776165984611424478877486744086435047, 267779036819831737025909837177237358997, 19405520844624676314923466164625, 19405672063590908384739922889452⟩ 288749328 ⟨288745226117689906657461052705322008452, 288748290988223101033451762448306785135, 19480922217173698768072679266706, 19481073436139930837889136002285⟩ := by
  have c0 : checkSegKShared 47 50 267777809 12 128 ⟨267776165984611424478877486744086435047, 267779036819831737025909837177237358997, 19405520844624676314923466164625, 19405672063590908384739922889452⟩ = some ⟨268825392126908049489225794712023238324, 268828272788183247226757734385039290115, 19409429041207166642009146892304, 19409580260173398711825603617643⟩ := by decide +kernel
  have h0 : Step 267777808 ⟨267776165984611424478877486744086435047, 267779036819831737025909837177237358997, 19405520844624676314923466164625, 19405672063590908384739922889452⟩ 268826384 ⟨268825392126908049489225794712023238324, 268828272788183247226757734385039290115, 19409429041207166642009146892304, 19409580260173398711825603617643⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 268826385 12 128 ⟨268825392126908049489225794712023238324, 268828272788183247226757734385039290115, 19409429041207166642009146892304, 19409580260173398711825603617643⟩ = some ⟨269872382307302414682152583544041343789, 269875272765323774394174221049597085998, 19413322023231324267016176161096, 19413473242197556336832632886947⟩ := by decide +kernel
  have h1 : Step 268826384 ⟨268825392126908049489225794712023238324, 268828272788183247226757734385039290115, 19409429041207166642009146892304, 19409580260173398711825603617643⟩ 269874960 ⟨269872382307302414682152583544041343789, 269875272765323774394174221049597085998, 19413322023231324267016176161096, 19413473242197556336832632886947⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 269874961 12 128 ⟨269872382307302414682152583544041343789, 269875272765323774394174221049597085998, 19413322023231324267016176161096, 19413473242197556336832632886947⟩ = some ⟨270921181022350606384272757018293045083, 270924081285688005395486952106559839451, 19417199908698075953376407592308, 19417351127664308023192864318671⟩ := by decide +kernel
  have h2 : Step 269874960 ⟨269872382307302414682152583544041343789, 269875272765323774394174221049597085998, 19413322023231324267016176161096, 19413473242197556336832632886947⟩ 270923536 ⟨270921181022350606384272757018293045083, 270924081285688005395486952106559839451, 19417199908698075953376407592308, 19417351127664308023192864318671⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 270923537 11 256 ⟨270921181022350606384272757018293045083, 270924081285688005395486952106559839451, 19417199908698075953376407592308, 19417351127664308023192864318671⟩ = some ⟨271966697284275463101520945152564484595, 271969606501571971811655058574948611286, 19421062814240864021207167643249, 19421214033207096091023624370636⟩ := by decide +kernel
  have h3 : Step 270923536 ⟨270921181022350606384272757018293045083, 270924081285688005395486952106559839451, 19417199908698075953376407592308, 19417351127664308023192864318671⟩ 271972112 ⟨271966697284275463101520945152564484595, 271969606501571971811655058574948611286, 19421062814240864021207167643249, 19421214033207096091023624370636⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 271972113 12 128 ⟨271966697284275463101520945152564484595, 271969606501571971811655058574948611286, 19421062814240864021207167643249, 19421214033207096091023624370636⟩ = some ⟨273015304728110581668223309356800900519, 273018223732448876552369955626146361160, 19424910855146694996517747613192, 19425062074112927066334204341091⟩ := by decide +kernel
  have h4 : Step 271972112 ⟨271966697284275463101520945152564484595, 271969606501571971811655058574948611286, 19421062814240864021207167643249, 19421214033207096091023624370636⟩ 273020688 ⟨273015304728110581668223309356800900519, 273018223732448876552369955626146361160, 19424910855146694996517747613192, 19425062074112927066334204341091⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 273020689 12 128 ⟨273015304728110581668223309356800900519, 273018223732448876552369955626146361160, 19424910855146694996517747613192, 19425062074112927066334204341091⟩ = some ⟨274066246978621498206384498782453816350, 274069175783611226637009770339398813040, 19428744145376784830010283388661, 19428895364343016899826740117072⟩ := by decide +kernel
  have h5 : Step 273020688 ⟨273015304728110581668223309356800900519, 273018223732448876552369955626146361160, 19424910855146694996517747613192, 19425062074112927066334204341091⟩ 274069264 ⟨274066246978621498206384498782453816350, 274069175783611226637009770339398813040, 19428744145376784830010283388661, 19428895364343016899826740117072⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 274069265 12 128 ⟨274066246978621498206384498782453816350, 274069175783611226637009770339398813040, 19428744145376784830010283388661, 19428895364343016899826740117072⟩ = some ⟨275115297388261196443377409153595763631, 275118235968171420320263234384635945551, 19432562797586809928905792367689, 19432714016553041998722249096612⟩ := by decide +kernel
  have h6 : Step 274069264 ⟨274066246978621498206384498782453816350, 274069175783611226637009770339398813040, 19428744145376784830010283388661, 19428895364343016899826740117072⟩ 275117840 ⟨275115297388261196443377409153595763631, 275118235968171420320263234384635945551, 19432562797586809928905792367689, 19432714016553041998722249096612⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 275117841 12 128 ⟨275115297388261196443377409153595763631, 275118235968171420320263234384635945551, 19432562797586809928905792367689, 19432714016553041998722249096612⟩ = some ⟨276164407731763984256915508504857669962, 276167356079112945608817350582140255388, 19436366923146772999081828170884, 19436518142113005068898284900319⟩ := by decide +kernel
  have h7 : Step 275117840 ⟨275115297388261196443377409153595763631, 275118235968171420320263234384635945551, 19432562797586809928905792367689, 19432714016553041998722249096612⟩ 276166416 ⟨276164407731763984256915508504857669962, 276167356079112945608817350582140255388, 19436366923146772999081828170884, 19436518142113005068898284900319⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 276166417 12 128 ⟨276164407731763984256915508504857669962, 276167356079112945608817350582140255388, 19436366923146772999081828170884, 19436518142113005068898284900319⟩ = some ⟨277213412184559175065257592499156894512, 277216370290369134634541096612802742842, 19440156632160492456126500068808, 19440307851126724525942956798755⟩ := by decide +kernel
  have h8 : Step 276166416 ⟨276164407731763984256915508504857669962, 276167356079112945608817350582140255388, 19436366923146772999081828170884, 19436518142113005068898284900319⟩ 277214992 ⟨277213412184559175065257592499156894512, 277216370290369134634541096612802742842, 19440156632160492456126500068808, 19440307851126724525942956798755⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 277214993 12 128 ⟨277213412184559175065257592499156894512, 277216370290369134634541096612802742842, 19440156632160492456126500068808, 19440307851126724525942956798755⟩ = some ⟨278264175993887147965597375901989891175, 278267143866587056764958160527497700031, 19443932033484723932440914125035, 19444083252450956002257370855494⟩ := by decide +kernel
  have h9 : Step 277214992 ⟨277213412184559175065257592499156894512, 277216370290369134634541096612802742842, 19440156632160492456126500068808, 19440307851126724525942956798755⟩ 278263568 ⟨278264175993887147965597375901989891175, 278267143866587056764958160527497700031, 19443932033484723932440914125035, 19444083252450956002257370855494⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 278263569 12 128 ⟨278264175993887147965597375901989891175, 278267143866587056764958160527497700031, 19443932033484723932440914125035, 19444083252450956002257370855494⟩ = some ⟨279309141415208918477270656341596806421, 279312118993050366304452306820906793360, 19447693234747922183014392939003, 19447844453714154252830849669974⟩ := by decide +kernel
  have h10 : Step 278263568 ⟨278264175993887147965597375901989891175, 278267143866587056764958160527497700031, 19443932033484723932440914125035, 19444083252450956002257370855494⟩ 279312144 ⟨279309141415208918477270656341596806421, 279312118993050366304452306820906793360, 19447693234747922183014392939003, 19447844453714154252830849669974⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 279312145 12 128 ⟨279309141415208918477270656341596806421, 279312118993050366304452306820906793360, 19447693234747922183014392939003, 19447844453714154252830849669974⟩ = some ⟨280360875927333537126139395462424228365, 280363863265349632744312157835330467908, 19451440342368651474719230950551, 19451591561334883544535687682034⟩ := by decide +kernel
  have h11 : Step 279312144 ⟨279309141415208918477270656341596806421, 279312118993050366304452306820906793360, 19447693234747922183014392939003, 19447844453714154252830849669974⟩ 280360720 ⟨280360875927333537126139395462424228365, 280363863265349632744312157835330467908, 19451440342368651474719230950551, 19451591561334883544535687682034⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 280360721 12 128 ⟨280360875927333537126139395462424228365, 280363863265349632744312157835330467908, 19451440342368651474719230950551, 19451591561334883544535687682034⟩ = some ⟨281410196335984408414161411985451646283, 281413193404000577255076428830657761659, 19455173461573652332698121734506, 19455324680539884402514578466501⟩ := by decide +kernel
  have h12 : Step 280360720 ⟨280360875927333537126139395462424228365, 280363863265349632744312157835330467908, 19451440342368651474719230950551, 19451591561334883544535687682034⟩ 281409296 ⟨281410196335984408414161411985451646283, 281413193404000577255076428830657761659, 19455173461573652332698121734506, 19455324680539884402514578466501⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 281409297 12 128 ⟨281410196335984408414161411985451646283, 281413193404000577255076428830657761659, 19455173461573652332698121734506, 19455324680539884402514578466501⟩ = some ⟨282457849755284511093442456504789751573, 282460856530146488244325942034998487941, 19458892696415572312430041826686, 19459043915381804382246498559193⟩ := by decide +kernel
  have h13 : Step 281409296 ⟨281410196335984408414161411985451646283, 281413193404000577255076428830657761659, 19455173461573652332698121734506, 19455324680539884402514578466501⟩ 282457872 ⟨282457849755284511093442456504789751573, 282460856530146488244325942034998487941, 19458892696415572312430041826686, 19459043915381804382246498559193⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 282457873 12 128 ⟨282457849755284511093442456504789751573, 282460856530146488244325942034998487941, 19458892696415572312430041826686, 19459043915381804382246498559193⟩ = some ⟨283504644355658047627095115902337899338, 283507660821768737868109417999211637863, 19462598149790368267149648903246, 19462749368756600336966105636265⟩ := by decide +kernel
  have h14 : Step 282457872 ⟨282457849755284511093442456504789751573, 282460856530146488244325942034998487941, 19458892696415572312430041826686, 19459043915381804382246498559193⟩ 283506448 ⟨283504644355658047627095115902337899338, 283507660821768737868109417999211637863, 19462598149790368267149648903246, 19462749368756600336966105636265⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 283506449 12 128 ⟨283504644355658047627095115902337899338, 283507660821768737868109417999211637863, 19462598149790368267149648903246, 19462749368756600336966105636265⟩ = some ⟨284552307246174121269250810477457976186, 284555333403985761417265367001765617816, 19466289923454387387259246758916, 19466441142420619457075703492447⟩ := by decide +kernel
  have h15 : Step 283506448 ⟨283504644355658047627095115902337899338, 283507660821768737868109417999211637863, 19462598149790368267149648903246, 19462749368756600336966105636265⟩ 284555024 ⟨284552307246174121269250810477457976186, 284555333403985761417265367001765617816, 19466289923454387387259246758916, 19466441142420619457075703492447⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 284555025 12 128 ⟨284552307246174121269250810477457976186, 284555333403985761417265367001765617816, 19466289923454387387259246758916, 19466441142420619457075703492447⟩ = some ⟨285598698997855794025548145269033992994, 285601734828061382642043962788829897510, 19469968118041134101016608170935, 19470119337007366170833064904978⟩ := by decide +kernel
  have h16 : Step 284555024 ⟨284552307246174121269250810477457976186, 284555333403985761417265367001765617816, 19466289923454387387259246758916, 19466441142420619457075703492447⟩ 285603600 ⟨285598698997855794025548145269033992994, 285601734828061382642043962788829897510, 19469968118041134101016608170935, 19470119337007366170833064904978⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 285603601 12 128 ⟨285598698997855794025548145269033992994, 285601734828061382642043962788829897510, 19469968118041134101016608170935, 19470119337007366170833064904978⟩ = some ⟨286646482315340518277793043378984810724, 286649527823311809443436082838137833689, 19473632833077729743919079190748, 19473784052043961813735535925303⟩ := by decide +kernel
  have h17 : Step 285603600 ⟨285598698997855794025548145269033992994, 285601734828061382642043962788829897510, 19469968118041134101016608170935, 19470119337007366170833064904978⟩ 286652176 ⟨286646482315340518277793043378984810724, 286649527823311809443436082838137833689, 19473632833077729743919079190748, 19473784052043961813735535925303⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 286652177 12 128 ⟨286646482315340518277793043378984810724, 286649527823311809443436082838137833689, 19473632833077729743919079190748, 19473784052043961813735535925303⟩ = some ⟨287695653736513818007264368138603271206, 287698708927619484808730278314549633102, 19477284167001071727653905331765, 19477435385967303797470362066832⟩ := by decide +kernel
  have h18 : Step 286652176 ⟨286646482315340518277793043378984810724, 286649527823311809443436082838137833689, 19473632833077729743919079190748, 19473784052043961813735535925303⟩ 287700752 ⟨287695653736513818007264368138603271206, 287698708927619484808730278314549633102, 19477284167001071727653905331765, 19477435385967303797470362066832⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 287700753 12 128 ⟨287695653736513818007264368138603271206, 287698708927619484808730278314549633102, 19477284167001071727653905331765, 19477435385967303797470362066832⟩ = some ⟨288745226117689906657461052705322008452, 288748290988223101033451762448306785135, 19480922217173698768072679266706, 19481073436139930837889136002285⟩ := by decide +kernel
  have h19 : Step 287700752 ⟨287695653736513818007264368138603271206, 287698708927619484808730278314549633102, 19477284167001071727653905331765, 19477435385967303797470362066832⟩ 288749328 ⟨288745226117689906657461052705322008452, 288748290988223101033451762448306785135, 19480922217173698768072679266706, 19481073436139930837889136002285⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension9 : Step 288749328 ⟨288745226117689906657461052705322008452, 288748290988223101033451762448306785135, 19480922217173698768072679266706, 19481073436139930837889136002285⟩ 309720848 ⟨309723593530644227350049180293318197621, 309726850388031868527509792699290452877, 19551034684084769722984425573017, 19551185903051001792800882318836⟩ := by
  have c0 : checkSegKShared 47 50 288749329 12 128 ⟨288745226117689906657461052705322008452, 288748290988223101033451762448306785135, 19480922217173698768072679266706, 19481073436139930837889136002285⟩ = some ⟨289796140513986740634372371703360336069, 289799215068955912024374520918746127841, 19484547079899368565206574003057, 19484698298865600635023030739148⟩ := by decide +kernel
  have h0 : Step 288749328 ⟨288745226117689906657461052705322008452, 288748290988223101033451762448306785135, 19480922217173698768072679266706, 19481073436139930837889136002285⟩ 289797904 ⟨289796140513986740634372371703360336069, 289799215068955912024374520918746127841, 19484547079899368565206574003057, 19484698298865600635023030739148⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 289797905 12 128 ⟨289796140513986740634372371703360336069, 289799215068955912024374520918746127841, 19484547079899368565206574003057, 19484698298865600635023030739148⟩ = some ⟨290840510973489067684701200767292136748, 290843595145324584090979459443539927268, 19488158850438354166707012787160, 19488310069404586236523469523763⟩ := by decide +kernel
  have h1 : Step 289797904 ⟨289796140513986740634372371703360336069, 289799215068955912024374520918746127841, 19484547079899368565206574003057, 19484698298865600635023030739148⟩ 290846480 ⟨290840510973489067684701200767292136748, 290843595145324584090979459443539927268, 19488158850438354166707012787160, 19488310069404586236523469523763⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 290846481 12 128 ⟨290840510973489067684701200767292136748, 290843595145324584090979459443539927268, 19488158850438354166707012787160, 19488310069404586236523469523763⟩ = some ⟨291890989701790847294811523614548458168, 291894083539482711590273488067895572932, 19491757623022465089117869960933, 19491908841988697158934326698048⟩ := by decide +kernel
  have h2 : Step 290846480 ⟨290840510973489067684701200767292136748, 290843595145324584090979459443539927268, 19488158850438354166707012787160, 19488310069404586236523469523763⟩ 291895056 ⟨291890989701790847294811523614548458168, 291894083539482711590273488067895572932, 19491757623022465089117869960933, 19491908841988697158934326698048⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 291895057 12 128 ⟨291890989701790847294811523614548458168, 291894083539482711590273488067895572932, 19491757623022465089117869960933, 19491908841988697158934326698048⟩ = some ⟨292940355847758418428919543161584519810, 292943459333867891622612494474286735315, 19495343490869799118910014089938, 19495494709836031188726470827565⟩ := by decide +kernel
  have h3 : Step 291895056 ⟨291890989701790847294811523614548458168, 291894083539482711590273488067895572932, 19491757623022465089117869960933, 19491908841988697158934326698048⟩ 292943632 ⟨292940355847758418428919543161584519810, 292943459333867891622612494474286735315, 19495343490869799118910014089938, 19495494709836031188726470827565⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 292943633 12 128 ⟨292940355847758418428919543161584519810, 292943459333867891622612494474286735315, 19495343490869799118910014089938, 19495494709836031188726470827565⟩ = some ⟨293990655886432587205119907386465360558, 293993769022369590756795440428724715978, 19498916546199230567092180457452, 19499067765165462636908637195591⟩ := by decide +kernel
  have h4 : Step 292943632 ⟨292940355847758418428919543161584519810, 292943459333867891622612494474286735315, 19495343490869799118910014089938, 19495494709836031188726470827565⟩ 293992208 ⟨293990655886432587205119907386465360558, 293993769022369590756795440428724715978, 19498916546199230567092180457452, 19499067765165462636908637195591⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 293992209 12 128 ⟨293990655886432587205119907386465360558, 293993769022369590756795440428724715978, 19498916546199230567092180457452, 19499067765165462636908637195591⟩ = some ⟨295039914463965598145479305404200907221, 295043037233057451136158640942286916312, 19502476880244640607314135005212, 19502628099210872677130591743863⟩ := by decide +kernel
  have h5 : Step 293992208 ⟨293990655886432587205119907386465360558, 293993769022369590756795440428724715978, 19498916546199230567092180457452, 19499067765165462636908637195591⟩ 295040784 ⟨295039914463965598145479305404200907221, 295043037233057451136158640942286916312, 19502476880244640607314135005212, 19502628099210872677130591743863⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 295040785 12 128 ⟨295039914463965598145479305404200907221, 295043037233057451136158640942286916312, 19502476880244640607314135005212, 19502628099210872677130591743863⟩ = some ⟨296086502383169331494343197665693919740, 296089634753837742063698938014926455086, 19506024583268895187564161281947, 19506175802235127257380618021110⟩ := by decide +kernel
  have h6 : Step 295040784 ⟨295039914463965598145479305404200907221, 295043037233057451136158640942286916312, 19502476880244640607314135005212, 19502628099210872677130591743863⟩ 296089360 ⟨296086502383169331494343197665693919740, 296089634753837742063698938014926455086, 19506024583268895187564161281947, 19506175802235127257380618021110⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 296089361 12 128 ⟨296086502383169331494343197665693919740, 296089634753837742063698938014926455086, 19506024583268895187564161281947, 19506175802235127257380618021110⟩ = some ⟨297134499239403801891595556447887396784, 297137641217577655996079191645129333954, 19509559744577575869703123301284, 19509710963543807939519580040959⟩ := by decide +kernel
  have h7 : Step 296089360 ⟨296086502383169331494343197665693919740, 296089634753837742063698938014926455086, 19506024583268895187564161281947, 19506175802235127257380618021110⟩ 297137936 ⟨297134499239403801891595556447887396784, 297137641217577655996079191645129333954, 19509559744577575869703123301284, 19509710963543807939519580040959⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 297137937 12 128 ⟨297134499239403801891595556447887396784, 297137641217577655996079191645129333954, 19509559744577575869703123301284, 19509710963543807939519580040959⟩ = some ⟨298183856360254138387686040280426165098, 298187007951431058136436349897962018153, 19513082452532468819046365321576, 19513233671498700888862822061763⟩ := by decide +kernel
  have h8 : Step 297137936 ⟨297134499239403801891595556447887396784, 297137641217577655996079191645129333954, 19509559744577575869703123301284, 19509710963543807939519580040959⟩ 298186512 ⟨298183856360254138387686040280426165098, 298187007951431058136436349897962018153, 19513082452532468819046365321576, 19513233671498700888862822061763⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 298186513 12 128 ⟨298183856360254138387686040280426165098, 298187007951431058136436349897962018153, 19513082452532468819046365321576, 19513233671498700888862822061763⟩ = some ⟨299230124136023364926016083191212033542, 299233285304994940882409351423745498033, 19516592794564817037881540146057, 19516744013531049107697996886756⟩ := by decide +kernel
  have h9 : Step 298186512 ⟨298183856360254138387686040280426165098, 298187007951431058136436349897962018153, 19513082452532468819046365321576, 19513233671498700888862822061763⟩ 299235088 ⟨299230124136023364926016083191212033542, 299233285304994940882409351423745498033, 19516592794564817037881540146057, 19516744013531049107697996886756⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 299235089 12 128 ⟨299230124136023364926016083191212033542, 299233285304994940882409351423745498033, 19516592794564817037881540146057, 19516744013531049107697996886756⟩ = some ⟨300281361872958086241845064899825200108, 300284532658322553821623493107098542504, 19520090857188340812078377752250, 19520242076154572881894834493461⟩ := by decide +kernel
  have h10 : Step 299235088 ⟨299230124136023364926016083191212033542, 299233285304994940882409351423745498033, 19516592794564817037881540146057, 19516744013531049107697996886756⟩ 300283664 ⟨300281361872958086241845064899825200108, 300284532658322553821623493107098542504, 19520090857188340812078377752250, 19520242076154572881894834493461⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 300283665 12 128 ⟨300281361872958086241845064899825200108, 300284532658322553821623493107098542504, 19520090857188340812078377752250, 19520242076154572881894834493461⟩ = some ⟨301331079599306393148605164910767990704, 301334259980316369065997658670672248639, 19523576726012031218692752245990, 19523727944978263288509208987713⟩ := by decide +kernel
  have h11 : Step 300283664 ⟨300281361872958086241845064899825200108, 300284532658322553821623493107098542504, 19520090857188340812078377752250, 19520242076154572881894834493461⟩ 301332240 ⟨301331079599306393148605164910767990704, 301334259980316369065997658670672248639, 19523576726012031218692752245990, 19523727944978263288509208987713⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 301332241 12 128 ⟨301331079599306393148605164910767990704, 301334259980316369065997658670672248639, 19523576726012031218692752245990, 19523727944978263288509208987713⟩ = some ⟨302378856032019540459603673167731823105, 302382045984151289879222172939079592859, 19527050485752721424583427348989, 19527201704718953494399884091224⟩ := by decide +kernel
  have h12 : Step 301332240 ⟨301331079599306393148605164910767990704, 301334259980316369065997658670672248639, 19523576726012031218692752245990, 19523727944978263288509208987713⟩ 302380816 ⟨302378856032019540459603673167731823105, 302382045984151289879222172939079592859, 19527050485752721424583427348989, 19527201704718953494399884091224⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 302380817 12 128 ⟨302378856032019540459603673167731823105, 302382045984151289879222172939079592859, 19527050485752721424583427348989, 19527201704718953494399884091224⟩ = some ⟨303426808849376125105838276561279098612, 303430008367497477850710319688898007561, 19530512220247440391440573597188, 19530663439213672461257030339935⟩ := by decide +kernel
  have h13 : Step 302380816 ⟨302378856032019540459603673167731823105, 302382045984151289879222172939079592859, 19527050485752721424583427348989, 19527201704718953494399884091224⟩ 303429392 ⟨303426808849376125105838276561279098612, 303430008367497477850710319688898007561, 19530512220247440391440573597188, 19530663439213672461257030339935⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 303429393 12 128 ⟨303426808849376125105838276561279098612, 303430008367497477850710319688898007561, 19530512220247440391440573597188, 19530663439213672461257030339935⟩ = some ⟨304472906207114565967551320903680031179, 304476115267594368676360360479623299119, 19533962012465553491169190685728, 19534113231431785560985647428987⟩ := by decide +kernel
  have h14 : Step 303429392 ⟨303426808849376125105838276561279098612, 303430008367497477850710319688898007561, 19530512220247440391440573597188, 19530663439213672461257030339935⟩ 304477968 ⟨304472906207114565967551320903680031179, 304476115267594368676360360479623299119, 19533962012465553491169190685728, 19534113231431785560985647428987⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 304477969 12 128 ⟨304472906207114565967551320903680031179, 304476115267594368676360360479623299119, 19533962012465553491169190685728, 19534113231431785560985647428987⟩ = some ⟨305522632359430650019419957012787731821, 305525850988719338037464486867423795323, 19537399944520694427180057324113, 19537551163486926496996514067884⟩ := by decide +kernel
  have h15 : Step 304477968 ⟨304472906207114565967551320903680031179, 304476115267594368676360360479623299119, 19533962012465553491169190685728, 19534113231431785560985647428987⟩ 305526544 ⟨305522632359430650019419957012787731821, 305525850988719338037464486867423795323, 19537399944520694427180057324113, 19537551163486926496996514067884⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 305526545 12 128 ⟨305522632359430650019419957012787731821, 305525850988719338037464486867423795323, 19537399944520694427180057324113, 19537551163486926496996514067884⟩ = some ⟨306573552532661826929000930635130196101, 306576780735008395691410880962824431234, 19540826097682492751721243445381, 19540977316648724821537700189664⟩ := by decide +kernel
  have h16 : Step 305526544 ⟨305522632359430650019419957012787731821, 305525850988719338037464486867423795323, 19537399944520694427180057324113, 19537551163486926496996514067884⟩ 306575120 ⟨306573552532661826929000930635130196101, 306576780735008395691410880962824431234, 19540826097682492751721243445381, 19540977316648724821537700189664⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 306575121 12 128 ⟨306573552532661826929000930635130196101, 306576780735008395691410880962824431234, 19540826097682492751721243445381, 19540977316648724821537700189664⟩ = some ⟨307621813345720694848028655851726757933, 307625051090322831653421806449102151959, 19544240552388101166843258078568, 19544391771354333236659714823363⟩ := by decide +kernel
  have h17 : Step 306575120 ⟨306573552532661826929000930635130196101, 306576780735008395691410880962824431234, 19540826097682492751721243445381, 19540977316648724821537700189664⟩ 307623696 ⟨307621813345720694848028655851726757933, 307625051090322831653421806449102151959, 19544240552388101166843258078568, 19544391771354333236659714823363⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 307623697 12 128 ⟨307621813345720694848028655851726757933, 307625051090322831653421806449102151959, 19544240552388101166843258078568, 19544391771354333236659714823363⟩ = some ⟨308674244386528710292765012364842824536, 308677491704788900568521268496697512491, 19547643388253526696842379813485, 19547794607219758766658836558792⟩ := by decide +kernel
  have h18 : Step 307623696 ⟨307621813345720694848028655851726757933, 307625051090322831653421806449102151959, 19544240552388101166843258078568, 19544391771354333236659714823363⟩ 308672272 ⟨308674244386528710292765012364842824536, 308677491704788900568521268496697512491, 19547643388253526696842379813485, 19547794607219758766658836558792⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 308672273 12 128 ⟨308674244386528710292765012364842824536, 308677491704788900568521268496697512491, 19547643388253526696842379813485, 19547794607219758766658836558792⟩ = some ⟨309723593530644227350049180293318197621, 309726850388031868527509792699290452877, 19551034684084769722984425573017, 19551185903051001792800882318836⟩ := by decide +kernel
  have h19 : Step 308672272 ⟨308674244386528710292765012364842824536, 308677491704788900568521268496697512491, 19547643388253526696842379813485, 19547794607219758766658836558792⟩ 309720848 ⟨309723593530644227350049180293318197621, 309726850388031868527509792699290452877, 19551034684084769722984425573017, 19551185903051001792800882318836⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension10 : Step 309720848 ⟨309723593530644227350049180293318197621, 309726850388031868527509792699290452877, 19551034684084769722984425573017, 19551185903051001792800882318836⟩ 330692368 ⟨330686142026745979193434577468658227215, 330689588141108238731760855058596660173, 19616551824015851580632865782279, 19616703042982083650449322538338⟩ := by
  have c0 : checkSegKShared 47 50 309720849 12 128 ⟨309723593530644227350049180293318197621, 309726850388031868527509792699290452877, 19551034684084769722984425573017, 19551185903051001792800882318836⟩ = some ⟨310770530354735994446625688799440964591, 310773796722881163498080366111155352171, 19554414517888774776892837015034, 19554565736855006846709293761365⟩ := by decide +kernel
  have h0 : Step 309720848 ⟨309723593530644227350049180293318197621, 309726850388031868527509792699290452877, 19551034684084769722984425573017, 19551185903051001792800882318836⟩ 310769424 ⟨310770530354735994446625688799440964591, 310773796722881163498080366111155352171, 19554414517888774776892837015034, 19554565736855006846709293761365⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 310769425 12 128 ⟨310770530354735994446625688799440964591, 310773796722881163498080366111155352171, 19554414517888774776892837015034, 19554565736855006846709293761365⟩ = some ⟨311816595055338478969409101374002840118, 311819870919922016834084744797509655926, 19557782966884196897110954918862, 19557934185850428966927411665705⟩ := by decide +kernel
  have h1 : Step 310769424 ⟨310770530354735994446625688799440964591, 310773796722881163498080366111155352171, 19554414517888774776892837015034, 19554565736855006846709293761365⟩ 311818000 ⟨311816595055338478969409101374002840118, 311819870919922016834084744797509655926, 19557782966884196897110954918862, 19557934185850428966927411665705⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 311818001 12 128 ⟨311816595055338478969409101374002840118, 311819870919922016834084744797509655926, 19557782966884196897110954918862, 19557934185850428966927411665705⟩ = some ⟨312867934867082228980707467071609341671, 312871220269603393886231797069862610355, 19561140107511987263941833512872, 19561291326478219333758290260227⟩ := by decide +kernel
  have h2 : Step 311818000 ⟨311816595055338478969409101374002840118, 311819870919922016834084744797509655926, 19557782966884196897110954918862, 19557934185850428966927411665705⟩ 312866576 ⟨312867934867082228980707467071609341671, 312871220269603393886231797069862610355, 19561140107511987263941833512872, 19561291326478219333758290260227⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 312866577 12 128 ⟨312867934867082228980707467071609341671, 312871220269603393886231797069862610355, 19561140107511987263941833512872, 19561291326478219333758290260227⟩ = some ⟨313917303011243437862983413946474004782, 313920597927473429710005442534231903418, 19564486015445801740655614271430, 19564637234412033810472071019297⟩ := by decide +kernel
  have h3 : Step 312866576 ⟨312867934867082228980707467071609341671, 312871220269603393886231797069862610355, 19561140107511987263941833512872, 19561291326478219333758290260227⟩ 313915152 ⟨313917303011243437862983413946474004782, 313920597927473429710005442534231903418, 19564486015445801740655614271430, 19564637234412033810472071019297⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 313915153 12 128 ⟨313917303011243437862983413946474004782, 313920597927473429710005442534231903418, 19564486015445801740655614271430, 19564637234412033810472071019297⟩ = some ⟨314965647083401885133588586864554115691, 314968951497760897942132497548953752179, 19567820765602235864462505545000, 19567971984568467934278962293379⟩ := by decide +kernel
  have h4 : Step 313915152 ⟨313917303011243437862983413946474004782, 313920597927473429710005442534231903418, 19564486015445801740655614271430, 19564637234412033810472071019297⟩ 314963728 ⟨314965647083401885133588586864554115691, 314968951497760897942132497548953752179, 19567820765602235864462505545000, 19567971984568467934278962293379⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 314963729 12 128 ⟨314965647083401885133588586864554115691, 314968951497760897942132497548953752179, 19567820765602235864462505545000, 19567971984568467934278962293379⟩ = some ⟨316012829101827404862169906304873980230, 316016142997536805072462460898641491215, 19571144432150889748209361084851, 19571295651117121818025817833742⟩ := by decide +kernel
  have h5 : Step 314963728 ⟨314965647083401885133588586864554115691, 314968951497760897942132497548953752179, 19567820765602235864462505545000, 19567971984568467934278962293379⟩ 316012304 ⟨316012829101827404862169906304873980230, 316016142997536805072462460898641491215, 19571144432150889748209361084851, 19571295651117121818025817833742⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 316012305 12 128 ⟨316012829101827404862169906304873980230, 316016142997536805072462460898641491215, 19571144432150889748209361084851, 19571295651117121818025817833742⟩ = some ⟨317061803390223751714096663185535931618, 317065126777292537909727524271278379306, 19574457088524266273502577991439, 19574608307490498343319034740842⟩ := by decide +kernel
  have h6 : Step 316012304 ⟨316012829101827404862169906304873980230, 316016142997536805072462460898641491215, 19571144432150889748209361084851, 19571295651117121818025817833742⟩ 317060880 ⟨317061803390223751714096663185535931618, 317065126777292537909727524271278379306, 19574457088524266273502577991439, 19574608307490498343319034740842⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 317060881 12 128 ⟨317061803390223751714096663185535931618, 317065126777292537909727524271278379306, 19574457088524266273502577991439, 19574608307490498343319034740842⟩ = some ⟨318110103492166149133932781725439570536, 318113436358311419616954140720854797131, 19577758807427505877824620525735, 19577910026393737947641077275650⟩ := by decide +kernel
  have h7 : Step 317060880 ⟨317061803390223751714096663185535931618, 317065126777292537909727524271278379306, 19574457088524266273502577991439, 19574608307490498343319034740842⟩ 318109456 ⟨318110103492166149133932781725439570536, 318113436358311419616954140720854797131, 19577758807427505877824620525735, 19577910026393737947641077275650⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 318109457 12 128 ⟨318110103492166149133932781725439570536, 318113436358311419616954140720854797131, 19577758807427505877824620525735, 19577910026393737947641077275650⟩ = some ⟨319154161462997887031854159956963215086, 319157503763753046902594748099151089482, 19581049660847961162133134766227, 19581200879814193231949591516654⟩ := by decide +kernel
  have h8 : Step 318109456 ⟨318110103492166149133932781725439570536, 318113436358311419616954140720854797131, 19577758807427505877824620525735, 19577910026393737947641077275650⟩ 319158032 ⟨319154161462997887031854159956963215086, 319157503763753046902594748099151089482, 19581049660847961162133134766227, 19581200879814193231949591516654⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 319158033 12 128 ⟨319154161462997887031854159956963215086, 319157503763753046902594748099151089482, 19581049660847961162133134766227, 19581200879814193231949591516654⟩ = some ⟨320202480860784621211164733213542688010, 320205832628554936214923271227803433591, 19584329720064614471349623892464, 19584480939030846541166080643403⟩ := by decide +kernel
  have h9 : Step 319158032 ⟨319154161462997887031854159956963215086, 319157503763753046902594748099151089482, 19581049660847961162133134766227, 19581200879814193231949591516654⟩ 320206608 ⟨320202480860784621211164733213542688010, 320205832628554936214923271227803433591, 19584329720064614471349623892464, 19584480939030846541166080643403⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 320206609 12 128 ⟨320202480860784621211164733213542688010, 320205832628554936214923271227803433591, 19584329720064614471349623892464, 19584480939030846541166080643403⟩ = some ⟨321252708999482165518383821631310757469, 321256070245424052981339415234933344082, 19587599055657341528000263917280, 19587750274623573597816720668731⟩ := by decide +kernel
  have h10 : Step 320206608 ⟨320202480860784621211164733213542688010, 320205832628554936214923271227803433591, 19584329720064614471349623892464, 19584480939030846541166080643403⟩ 321255184 ⟨321252708999482165518383821631310757469, 321256070245424052981339415234933344082, 19587599055657341528000263917280, 19587750274623573597816720668731⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 321255185 12 128 ⟨321252708999482165518383821631310757469, 321256070245424052981339415234933344082, 19587599055657341528000263917280, 19587750274623573597816720668731⟩ = some ⟨322298185587867413633846012114777753623, 322301556263080542213448480544575687827, 19590857737516024129007828162627, 19591008956482256198824284914590⟩ := by decide +kernel
  have h11 : Step 321255184 ⟨321252708999482165518383821631310757469, 321256070245424052981339415234933344082, 19587599055657341528000263917280, 19587750274623573597816720668731⟩ 322303760 ⟨322298185587867413633846012114777753623, 322301556263080542213448480544575687827, 19590857737516024129007828162627, 19591008956482256198824284914590⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 322303761 12 128 ⟨322298185587867413633846012114777753623, 322301556263080542213448480544575687827, 19590857737516024129007828162627, 19591008956482256198824284914590⟩ = some ⟨323347607234118368304184445195042275948, 323350987368187226948529263725875730119, 19594105834849514847195874673470, 19594257053815746917012331425945⟩ := by decide +kernel
  have h12 : Step 322303760 ⟨322298185587867413633846012114777753623, 322301556263080542213448480544575687827, 19590857737516024129007828162627, 19591008956482256198824284914590⟩ 323352336 ⟨323347607234118368304184445195042275948, 323350987368187226948529263725875730119, 19594105834849514847195874673470, 19594257053815746917012331425945⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 323352337 12 128 ⟨323347607234118368304184445195042275948, 323350987368187226948529263725875730119, 19594105834849514847195874673470, 19594257053815746917012331425945⟩ = some ⟨324394214051631318053279266477296656833, 324397603613241770877793679055193807198, 19597343416194456612401133155698, 19597494635160688682217589908685⟩ := by decide +kernel
  have h13 : Step 323352336 ⟨323347607234118368304184445195042275948, 323350987368187226948529263725875730119, 19594105834849514847195874673470, 19594257053815746917012331425945⟩ 324400912 ⟨324394214051631318053279266477296656833, 324397603613241770877793679055193807198, 19597343416194456612401133155698, 19597494635160688682217589908685⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 324400913 12 128 ⟨324394214051631318053279266477296656833, 324397603613241770877793679055193807198, 19597343416194456612401133155698, 19597494635160688682217589908685⟩ = some ⟨325446001233003094047669831929515587515, 325449400262868773075333877148163291848, 19600570549423959982145922854031, 19600721768390192051962379607530⟩ := by decide +kernel
  have h14 : Step 324400912 ⟨324394214051631318053279266477296656833, 324397603613241770877793679055193807198, 19597343416194456612401133155698, 19597494635160688682217589908685⟩ 325449488 ⟨325446001233003094047669831929515587515, 325449400262868773075333877148163291848, 19600570549423959982145922854031, 19600721768390192051962379607530⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 325449489 12 128 ⟨325446001233003094047669831929515587515, 325449400262868773075333877148163291848, 19600570549423959982145922854031, 19600721768390192051962379607530⟩ = some ⟨326495364119814624080008555179302602681, 326498772590214759798919079721062808915, 19603787301756140848549612128542, 19603938520722372918366068882553⟩ := by decide +kernel
  have h15 : Step 325449488 ⟨325446001233003094047669831929515587515, 325449400262868773075333877148163291848, 19600570549423959982145922854031, 19600721768390192051962379607530⟩ 326498064 ⟨326495364119814624080008555179302602681, 326498772590214759798919079721062808915, 19603787301756140848549612128542, 19603938520722372918366068882553⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 326498065 12 128 ⟨326495364119814624080008555179302602681, 326498772590214759798919079721062808915, 19603787301756140848549612128542, 19603938520722372918366068882553⟩ = some ⟨327542791348818259406454178067042629610, 327546209236490383303241033908856579472, 19606993739762521266508364135044, 19607144958728753336324820889567⟩ := by decide +kernel
  have h16 : Step 326498064 ⟨326495364119814624080008555179302602681, 326498772590214759798919079721062808915, 19603787301756140848549612128542, 19603938520722372918366068882553⟩ 327546640 ⟨327542791348818259406454178067042629610, 327546209236490383303241033908856579472, 19606993739762521266508364135044, 19607144958728753336324820889567⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 327546641 12 128 ⟨327542791348818259406454178067042629610, 327546209236490383303241033908856579472, 19606993739762521266508364135044, 19607144958728753336324820889567⟩ = some ⟨328591546299756730815520093838783553296, 328594973610823907944072438230377576053, 19610189929376296028099012296736, 19610341148342528097915469051771⟩ := by decide +kernel
  have h17 : Step 327546640 ⟨327542791348818259406454178067042629610, 327546209236490383303241033908856579472, 19606993739762521266508364135044, 19607144958728753336324820889567⟩ 328595216 ⟨328591546299756730815520093838783553296, 328594973610823907944072438230377576053, 19610189929376296028099012296736, 19610341148342528097915469051771⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 328595217 12 128 ⟨328591546299756730815520093838783553296, 328594973610823907944072438230377576053, 19610189929376296028099012296736, 19610341148342528097915469051771⟩ = some ⟨329641188173320616546002030572373135950, 329644624909945480918247471715134100333, 19613375935900467549620673022702, 19613527154866699619437129778249⟩ := by decide +kernel
  have h18 : Step 328595216 ⟨328591546299756730815520093838783553296, 328594973610823907944072438230377576053, 19610189929376296028099012296736, 19610341148342528097915469051771⟩ 329643792 ⟨329641188173320616546002030572373135950, 329644624909945480918247471715134100333, 19613375935900467549620673022702, 19613527154866699619437129778249⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 329643793 12 128 ⟨329641188173320616546002030572373135950, 329644624909945480918247471715134100333, 19613375935900467549620673022702, 19613527154866699619437129778249⟩ = some ⟨330686142026745979193434577468658227215, 330689588141108238731760855058596660173, 19616551824015851580632865782279, 19616703042982083650449322538338⟩ := by decide +kernel
  have h19 : Step 329643792 ⟨329641188173320616546002030572373135950, 329644624909945480918247471715134100333, 19613375935900467549620673022702, 19613527154866699619437129778249⟩ 330692368 ⟨330686142026745979193434577468658227215, 330689588141108238731760855058596660173, 19616551824015851580632865782279, 19616703042982083650449322538338⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension11 : Step 330692368 ⟨330686142026745979193434577468658227215, 330689588141108238731760855058596660173, 19616551824015851580632865782279, 19616703042982083650449322538338⟩ 351663888 ⟨351658793114837571930115273625584393139, 351662425638635899311818902619612501260, 19678039138402170681252199589434, 19678190357368402751068656356245⟩ := by
  have c0 : checkSegKShared 47 50 330692369 12 128 ⟨330686142026745979193434577468658227215, 330689588141108238731760855058596660173, 19616551824015851580632865782279, 19616703042982083650449322538338⟩ = some ⟨331735152615104405235073328494341417927, 331738608137883509241826627695271179711, 19619717657788956188739092140629, 19619868876755188258555548897200⟩ := by decide +kernel
  have h0 : Step 330692368 ⟨330686142026745979193434577468658227215, 330689588141108238731760855058596660173, 19616551824015851580632865782279, 19616703042982083650449322538338⟩ 331740944 ⟨331735152615104405235073328494341417927, 331738608137883509241826627695271179711, 19619717657788956188739092140629, 19619868876755188258555548897200⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 331740945 12 128 ⟨331735152615104405235073328494341417927, 331738608137883509241826627695271179711, 19619717657788956188739092140629, 19619868876755188258555548897200⟩ = some ⟨332784401060102363419446800030789203974, 332787865987736148372068704166967950723, 19622873500679736419658983116850, 19623024719645968489475439873933⟩ := by decide +kernel
  have h1 : Step 331740944 ⟨331735152615104405235073328494341417927, 331738608137883509241826627695271179711, 19619717657788956188739092140629, 19619868876755188258555548897200⟩ 332789520 ⟨332784401060102363419446800030789203974, 332787865987736148372068704166967950723, 19622873500679736419658983116850, 19623024719645968489475439873933⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 332789521 12 128 ⟨332784401060102363419446800030789203974, 332787865987736148372068704166967950723, 19622873500679736419658983116850, 19623024719645968489475439873933⟩ = some ⟨333832679565034007399179826382244359942, 333836153883183994831758695057011390495, 19626019415549226979290506833446, 19626170634515459049106963591041⟩ := by decide +kernel
  have h2 : Step 332789520 ⟨332784401060102363419446800030789203974, 332787865987736148372068704166967950723, 19622873500679736419658983116850, 19623024719645968489475439873933⟩ 333838096 ⟨333832679565034007399179826382244359942, 333836153883183994831758695057011390495, 19626019415549226979290506833446, 19626170634515459049106963591041⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 333838097 12 128 ⟨333832679565034007399179826382244359942, 333836153883183994831758695057011390495, 19626019415549226979290506833446, 19626170634515459049106963591041⟩ = some ⟨334881557790806199728653266212357037511, 334885041499217841011309914418355178918, 19629155464667055232947831111461, 19629306683633287302764287869568⟩ := by decide +kernel
  have h3 : Step 333838096 ⟨333832679565034007399179826382244359942, 333836153883183994831758695057011390495, 19626019415549226979290506833446, 19626170634515459049106963591041⟩ 334886672 ⟨334881557790806199728653266212357037511, 334885041499217841011309914418355178918, 19629155464667055232947831111461, 19629306683633287302764287869568⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 334886673 12 128 ⟨334881557790806199728653266212357037511, 334885041499217841011309914418355178918, 19629155464667055232947831111461, 19629306683633287302764287869568⟩ = some ⟨335928895083869199072203747874141687494, 335932388163177951699700974160482330718, 19632281709718836766732957418146, 19632432928685068836549414176765⟩ := by decide +kernel
  have h4 : Step 334886672 ⟨334881557790806199728653266212357037511, 334885041499217841011309914418355178918, 19629155464667055232947831111461, 19629306683633287302764287869568⟩ 335935248 ⟨335928895083869199072203747874141687494, 335932388163177951699700974160482330718, 19632281709718836766732957418146, 19632432928685068836549414176765⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 335935249 12 128 ⟨335928895083869199072203747874141687494, 335932388163177951699700974160482330718, 19632281709718836766732957418146, 19632432928685068836549414176765⟩ = some ⟨336976173226610579680781445862392057434, 336979675670733858918437010997810907694, 19635398211813455707024044880746, 19635549430779687776840501639877⟩ := by decide +kernel
  have h5 : Step 335935248 ⟨335928895083869199072203747874141687494, 335932388163177951699700974160482330718, 19632281709718836766732957418146, 19632432928685068836549414176765⟩ 336983824 ⟨336976173226610579680781445862392057434, 336979675670733858918437010997810907694, 19635398211813455707024044880746, 19635549430779687776840501639877⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 336983825 12 128 ⟨336976173226610579680781445862392057434, 336979675670733858918437010997810907694, 19635398211813455707024044880746, 19635549430779687776840501639877⟩ = some ⟨338024442098648393023105080463786098136, 338027953910921967808197770433158618674, 19638505031490231946305410193355, 19638656250456464016121866952998⟩ := by decide +kernel
  have h6 : Step 336983824 ⟨336976173226610579680781445862392057434, 336979675670733858918437010997810907694, 19635398211813455707024044880746, 19635549430779687776840501639877⟩ 338032400 ⟨338024442098648393023105080463786098136, 338027953910921967808197770433158618674, 19638505031490231946305410193355, 19638656250456464016121866952998⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 338032401 11 256 ⟨338024442098648393023105080463786098136, 338027953910921967808197770433158618674, 19638505031490231946305410193355, 19638656250456464016121866952998⟩ = some ⟨339074389393663944810156348320006753257, 339077909936802130986463229653890369059, 19641602228725977376989589934260, 19641753447692209446806046694927⟩ := by decide +kernel
  have h7 : Step 338032400 ⟨338024442098648393023105080463786098136, 338027953910921967808197770433158618674, 19638505031490231946305410193355, 19638656250456464016121866952998⟩ 339080976 ⟨339074389393663944810156348320006753257, 339077909936802130986463229653890369059, 19641602228725977376989589934260, 19641753447692209446806046694927⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 339080977 12 128 ⟨339074389393663944810156348320006753257, 339077909936802130986463229653890369059, 19641602228725977376989589934260, 19641753447692209446806046694927⟩ = some ⟨340123539252943349131534375511909111278, 340127069161132768917100632115667496159, 19644689862941943189457702528868, 19644841081908175259274159290047⟩ := by decide +kernel
  have h8 : Step 339080976 ⟨339074389393663944810156348320006753257, 339077909936802130986463229653890369059, 19641602228725977376989589934260, 19641753447692209446806046694927⟩ 340129552 ⟨340123539252943349131534375511909111278, 340127069161132768917100632115667496159, 19644689862941943189457702528868, 19644841081908175259274159290047⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 340129553 12 128 ⟨340123539252943349131534375511909111278, 340127069161132768917100632115667496159, 19644689862941943189457702528868, 19644841081908175259274159290047⟩ = some ⟨341172765064974330446067848983936575575, 341176304333467702651104392866317127502, 19647767993010660246238776489704, 19647919211976892316055233251395⟩ := by decide +kernel
  have h9 : Step 340129552 ⟨340123539252943349131534375511909111278, 340127069161132768917100632115667496159, 19644689862941943189457702528868, 19644841081908175259274159290047⟩ 341178128 ⟨341172765064974330446067848983936575575, 341176304333467702651104392866317127502, 19647767993010660246238776489704, 19647919211976892316055233251395⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 341178129 12 128 ⟨341172765064974330446067848983936575575, 341176304333467702651104392866317127502, 19647767993010660246238776489704, 19647919211976892316055233251395⟩ = some ⟨342222783839817367231008662528132490395, 342226332470278655222771627619175132562, 19650836677262674501030826349798, 19650987896228906570847283112001⟩ := by decide +kernel
  have h10 : Step 341178128 ⟨341172765064974330446067848983936575575, 341176304333467702651104392866317127502, 19647767993010660246238776489704, 19647919211976892316055233251395⟩ 342226704 ⟨342222783839817367231008662528132490395, 342226332470278655222771627619175132562, 19650836677262674501030826349798, 19650987896228906570847283112001⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 342226705 12 128 ⟨342222783839817367231008662528132490395, 342226332470278655222771627619175132562, 19650836677262674501030826349798, 19650987896228906570847283112001⟩ = some ⟨343271119171274101120606143246651768458, 343274677143319285936959949008507362624, 19653895973493179389106309676808, 19654047192459411458922766439523⟩ := by decide +kernel
  have h11 : Step 342226704 ⟨342222783839817367231008662528132490395, 342226332470278655222771627619175132562, 19650836677262674501030826349798, 19650987896228906570847283112001⟩ 343275280 ⟨343271119171274101120606143246651768458, 343274677143319285936959949008507362624, 19653895973493179389106309676808, 19654047192459411458922766439523⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 343275281 12 128 ⟨343271119171274101120606143246651768458, 343274677143319285936959949008507362624, 19653895973493179389106309676808, 19654047192459411458922766439523⟩ = some ⟨344322536360140761844920743955000747511, 344326103695873776663152567128236950806, 19656945938968547074513152971992, 19657097157934779144329609735219⟩ := by decide +kernel
  have h12 : Step 343275280 ⟨343271119171274101120606143246651768458, 343274677143319285936959949008507362624, 19653895973493179389106309676808, 19654047192459411458922766439523⟩ 344323856 ⟨344322536360140761844920743955000747511, 344326103695873776663152567128236950806, 19656945938968547074513152971992, 19657097157934779144329609735219⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 344323857 12 128 ⟨344322536360140761844920743955000747511, 344326103695873776663152567128236950806, 19656945938968547074513152971992, 19657097157934779144329609735219⟩ = some ⟨345367910655496645812643005640307267698, 345371487295814837287188760903679306291, 19659986630432760399351639207652, 19660137849398992469168095971391⟩ := by decide +kernel
  have h13 : Step 344323856 ⟨344322536360140761844920743955000747511, 344326103695873776663152567128236950806, 19656945938968547074513152971992, 19657097157934779144329609735219⟩ 345372432 ⟨345367910655496645812643005640307267698, 345371487295814837287188760903679306291, 19659986630432760399351639207652, 19660137849398992469168095971391⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 345372433 12 128 ⟨345367910655496645812643005640307267698, 345371487295814837287188760903679306291, 19659986630432760399351639207652, 19660137849398992469168095971391⟩ = some ⟨346419702161869256286321765325251496397, 346423288158588189683292312174306720271, 19663018104113747341249806769136, 19663169323079979411066263533387⟩ := by decide +kernel
  have h14 : Step 345372432 ⟨345367910655496645812643005640307267698, 345371487295814837287188760903679306291, 19659986630432760399351639207652, 19660137849398992469168095971391⟩ 346421008 ⟨346419702161869256286321765325251496397, 346423288158588189683292312174306720271, 19663018104113747341249806769136, 19663169323079979411066263533387⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 346421009 12 128 ⟨346419702161869256286321765325251496397, 346423288158588189683292312174306720271, 19663018104113747341249806769136, 19663169323079979411066263533387⟩ = some ⟨347466011984179338614224384204778703760, 347469607283290948670918899784640245667, 19666040415729619746949145219888, 19666191634695851816765601984651⟩ := by decide +kernel
  have h15 : Step 346421008 ⟨346419702161869256286321765325251496397, 346423288158588189683292312174306720271, 19663018104113747341249806769136, 19663169323079979411066263533387⟩ 347469584 ⟨347466011984179338614224384204778703760, 347469607283290948670918899784640245667, 19666040415729619746949145219888, 19666191634695851816765601984651⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 347469585 12 128 ⟨347466011984179338614224384204778703760, 347469607283290948670918899784640245667, 19666040415729619746949145219888, 19666191634695851816765601984651⟩ = some ⟨348510643365417574411569406526410020139, 348514247946798525434100220237639717291, 19669053620494818072622611880280, 19669204839461050142439068645555⟩ := by decide +kernel
  have h16 : Step 347469584 ⟨347466011984179338614224384204778703760, 347469607283290948670918899784640245667, 19666040415729619746949145219888, 19666191634695851816765601984651⟩ 348518160 ⟨348510643365417574411569406526410020139, 348514247946798525434100220237639717291, 19669053620494818072622611880280, 19669204839461050142439068645555⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 348518161 12 128 ⟨348510643365417574411569406526410020139, 348514247946798525434100220237639717291, 19669053620494818072622611880280, 19669204839461050142439068645555⟩ = some ⟨349560312863125955927714591031920798074, 349563926766342494556479260689674678204, 19672057773126163825153430329102, 19672208992092395894969887094889⟩ := by decide +kernel
  have h17 : Step 348518160 ⟨348510643365417574411569406526410020139, 348514247946798525434100220237639717291, 19669053620494818072622611880280, 19669204839461050142439068645555⟩ 349566736 ⟨349560312863125955927714591031920798074, 349563926766342494556479260689674678204, 19672057773126163825153430329102, 19672208992092395894969887094889⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 349566737 12 128 ⟨349560312863125955927714591031920798074, 349563926766342494556479260689674678204, 19672057773126163825153430329102, 19672208992092395894969887094889⟩ = some ⟨350612345682196105427773985770325521857, 350615968923058700290120650546740340740, 19675052927848821363081609155262, 19675204146815053432898065921561⟩ := by decide +kernel
  have h18 : Step 349566736 ⟨349560312863125955927714591031920798074, 349563926766342494556479260689674678204, 19672057773126163825153430329102, 19672208992092395894969887094889⟩ 350615312 ⟨350612345682196105427773985770325521857, 350615968923058700290120650546740340740, 19675052927848821363081609155262, 19675204146815053432898065921561⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 350615313 12 128 ⟨350612345682196105427773985770325521857, 350615968923058700290120650546740340740, 19675052927848821363081609155262, 19675204146815053432898065921561⟩ = some ⟨351658793114837571930115273625584393139, 351662425638635899311818902619612501260, 19678039138402170681252199589434, 19678190357368402751068656356245⟩ := by decide +kernel
  have h19 : Step 350615312 ⟨350612345682196105427773985770325521857, 350615968923058700290120650546740340740, 19675052927848821363081609155262, 19675204146815053432898065921561⟩ 351663888 ⟨351658793114837571930115273625584393139, 351662425638635899311818902619612501260, 19678039138402170681252199589434, 19678190357368402751068656356245⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension12 : Step 351663888 ⟨351658793114837571930115273625584393139, 351662425638635899311818902619612501260, 19678039138402170681252199589434, 19678190357368402751068656356245⟩ 372635408 ⟨372622954416981030856132818387029084286, 372626766527196819130924552615828922889, 19735963765787875814529584593358, 19736114984754107884346041375017⟩ := by
  have c0 : checkSegKShared 47 50 351663889 12 128 ⟨351658793114837571930115273625584393139, 351662425638635899311818902619612501260, 19678039138402170681252199589434, 19678190357368402751068656356245⟩ = some ⟨352708051040064539950997234868858582837, 352711692866613334121608033827882052275, 19681016458045592769352254813810, 19681167677011824839168711581133⟩ := by decide +kernel
  have h0 : Step 351663888 ⟨351658793114837571930115273625584393139, 351662425638635899311818902619612501260, 19678039138402170681252199589434, 19678190357368402751068656356245⟩ 352712464 ⟨352708051040064539950997234868858582837, 352711692866613334121608033827882052275, 19681016458045592769352254813810, 19681167677011824839168711581133⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 352712465 12 128 ⟨352708051040064539950997234868858582837, 352711692866613334121608033827882052275, 19681016458045592769352254813810, 19681167677011824839168711581133⟩ = some ⟨353755061100953888515796547902648907729, 353758712205254442131177672033856999409, 19683984939564169101480197580326, 19684136158530401171296654348161⟩ := by decide +kernel
  have h1 : Step 352712464 ⟨352708051040064539950997234868858582837, 352711692866613334121608033827882052275, 19681016458045592769352254813810, 19681167677011824839168711581133⟩ 353761040 ⟨353755061100953888515796547902648907729, 353758712205254442131177672033856999409, 19683984939564169101480197580326, 19684136158530401171296654348161⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 353761041 12 128 ⟨353755061100953888515796547902648907729, 353758712205254442131177672033856999409, 19683984939564169101480197580326, 19684136158530401171296654348161⟩ = some ⟨354804571262374341483732597883561640239, 354808231661525393211690235997935647290, 19686944635274296781630435098815, 19687095854240528851446891867162⟩ := by decide +kernel
  have h2 : Step 353761040 ⟨353755061100953888515796547902648907729, 353758712205254442131177672033856999409, 19683984939564169101480197580326, 19684136158530401171296654348161⟩ 354809616 ⟨354804571262374341483732597883561640239, 354808231661525393211690235997935647290, 19686944635274296781630435098815, 19687095854240528851446891867162⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 354809617 12 128 ⟨354804571262374341483732597883561640239, 354808231661525393211690235997935647290, 19686944635274296781630435098815, 19687095854240528851446891867162⟩ = some ⟨355853431796871411125819768656541494456, 355857101480089088793385201820338851198, 19689895597029220838476801662390, 19690046815995452908293258431249⟩ := by decide +kernel
  have h3 : Step 354809616 ⟨354804571262374341483732597883561640239, 354808231661525393211690235997935647290, 19686944635274296781630435098815, 19687095854240528851446891867162⟩ 355858192 ⟨355853431796871411125819768656541494456, 355857101480089088793385201820338851198, 19689895597029220838476801662390, 19690046815995452908293258431249⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 355858193 12 128 ⟨355853431796871411125819768656541494456, 355857101480089088793385201820338851198, 19689895597029220838476801662390, 19690046815995452908293258431249⟩ = some ⟨356902800513334793953399440483090206437, 356906479480111137500754226589661906659, 19692837876224485132080592223152, 19692989095190717201897048992523⟩ := by decide +kernel
  have h4 : Step 355858192 ⟨355853431796871411125819768656541494456, 355857101480089088793385201820338851198, 19689895597029220838476801662390, 19690046815995452908293258431249⟩ 356906768 ⟨356902800513334793953399440483090206437, 356906479480111137500754226589661906659, 19692837876224485132080592223152, 19692989095190717201897048992523⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 356906769 12 128 ⟨356902800513334793953399440483090206437, 356906479480111137500754226589661906659, 19692837876224485132080592223152, 19692989095190717201897048992523⟩ = some ⟨357949660612809784033937754630710630111, 357953348835981953861520429617021657643, 19695771523803303305112997843597, 19695922742769535374929454613480⟩ := by decide +kernel
  have h5 : Step 356906768 ⟨356902800513334793953399440483090206437, 356906479480111137500754226589661906659, 19692837876224485132080592223152, 19692989095190717201897048992523⟩ 357955344 ⟨357949660612809784033937754630710630111, 357953348835981953861520429617021657643, 19695771523803303305112997843597, 19695922742769535374929454613480⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 357955345 12 128 ⟨357949660612809784033937754630710630111, 357953348835981953861520429617021657643, 19695771523803303305112997843597, 19695922742769535374929454613480⟩ = some ⟨358999453790404250777963972937571564078, 359003151290951431866706945901598402347, 19698696590261851181848662976486, 19698847809228083251665119746881⟩ := by decide +kernel
  have h6 : Step 357955344 ⟨357949660612809784033937754630710630111, 357953348835981953861520429617021657643, 19695771523803303305112997843597, 19695922742769535374929454613480⟩ 359003920 ⟨358999453790404250777963972937571564078, 359003151290951431866706945901598402347, 19698696590261851181848662976486, 19698847809228083251665119746881⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 359003921 12 128 ⟨358999453790404250777963972937571564078, 359003151290951431866706945901598402347, 19698696590261851181848662976486, 19698847809228083251665119746881⟩ = some ⟨360044723632458325297013640393422567237, 360048430365507365476003006333675747752, 19701613125654481989538405470393, 19701764344620714059354862241300⟩ := by decide +kernel
  have h7 : Step 359003920 ⟨358999453790404250777963972937571564078, 359003151290951431866706945901598402347, 19698696590261851181848662976486, 19698847809228083251665119746881⟩ 360052496 ⟨360044723632458325297013640393422567237, 360048430365507365476003006333675747752, 19701613125654481989538405470393, 19701764344620714059354862241300⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 360052497 11 256 ⟨360044723632458325297013640393422567237, 360048430365507365476003006333675747752, 19701613125654481989538405470393, 19701764344620714059354862241300⟩ = some ⟨361091192916246781303267730479296465865, 361094908284165084465554200768010425078, 19704521179598865748786960183212, 19704672398565097818603416955143⟩ := by decide +kernel
  have h8 : Step 360052496 ⟨360044723632458325297013640393422567237, 360048430365507365476003006333675747752, 19701613125654481989538405470393, 19701764344620714059354862241300⟩ 361101072 ⟨361091192916246781303267730479296465865, 361094908284165084465554200768010425078, 19704521179598865748786960183212, 19704672398565097818603416955143⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 361101073 11 256 ⟨361091192916246781303267730479296465865, 361094908284165084465554200768010425078, 19704521179598865748786960183212, 19704672398565097818603416955143⟩ = some ⟨362140397708462048252896463850422523551, 362144121730795960222425828087244008318, 19707420801281054152228532645527, 19707572020247286222044989418482⟩ := by decide +kernel
  have h9 : Step 361101072 ⟨361091192916246781303267730479296465865, 361094908284165084465554200768010425078, 19704521179598865748786960183212, 19704672398565097818603416955143⟩ 362149648 ⟨362140397708462048252896463850422523551, 362144121730795960222425828087244008318, 19707420801281054152228532645527, 19707572020247286222044989418482⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 362149649 11 256 ⟨362140397708462048252896463850422523551, 362144121730795960222425828087244008318, 19707420801281054152228532645527, 19707572020247286222044989418482⟩ = some ⟨363189766511290988570827132934629281856, 363193499186378228879061856184524159754, 19710312039460472224092089768577, 19710463258426704293908546542556⟩ := by decide +kernel
  have h10 : Step 362149648 ⟨362140397708462048252896463850422523551, 362144121730795960222425828087244008318, 19707420801281054152228532645527, 19707572020247286222044989418482⟩ 363198224 ⟨363189766511290988570827132934629281856, 363193499186378228879061856184524159754, 19710312039460472224092089768577, 19710463258426704293908546542556⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 363198225 12 128 ⟨363189766511290988570827132934629281856, 363193499186378228879061856184524159754, 19710312039460472224092089768577, 19710463258426704293908546542556⟩ = some ⟨364239337928849518492013080627258253710, 364243079854985482535209370360091168201, 19713194942474838027163266513826, 19713346161441070096979723288317⟩ := by decide +kernel
  have h11 : Step 363198224 ⟨363189766511290988570827132934629281856, 363193499186378228879061856184524159754, 19710312039460472224092089768577, 19710463258426704293908546542556⟩ 364246800 ⟨364239337928849518492013080627258253710, 364243079854985482535209370360091168201, 19713194942474838027163266513826, 19713346161441070096979723288317⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 364246801 11 256 ⟨364239337928849518492013080627258253710, 364243079854985482535209370360091168201, 19713194942474838027163266513826, 19713346161441070096979723288317⟩ = some ⟨365285682049300446816471529244883394572, 365289432597277799999091733565688670201, 19716069558245011658164598627551, 19716220777211243727981055403066⟩ := by decide +kernel
  have h12 : Step 364246800 ⟨364239337928849518492013080627258253710, 364243079854985482535209370360091168201, 19713194942474838027163266513826, 19713346161441070096979723288317⟩ 365295376 ⟨365285682049300446816471529244883394572, 365289432597277799999091733565688670201, 19716069558245011658164598627551, 19716220777211243727981055403066⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 365295377 11 256 ⟨365285682049300446816471529244883394572, 365289432597277799999091733565688670201, 19716069558245011658164598627551, 19716220777211243727981055403066⟩ = some ⟨366336861142695493666399926595289214497, 366340620349382875490891908654729478623, 19718935934279774747675026599819, 19719087153246006817491483376358⟩ := by decide +kernel
  have h13 : Step 365295376 ⟨365285682049300446816471529244883394572, 365289432597277799999091733565688670201, 19716069558245011658164598627551, 19716220777211243727981055403066⟩ 366343952 ⟨366336861142695493666399926595289214497, 366340620349382875490891908654729478623, 19718935934279774747675026599819, 19719087153246006817491483376358⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 366343953 12 128 ⟨366336861142695493666399926595289214497, 366340620349382875490891908654729478623, 19718935934279774747675026599819, 19719087153246006817491483376358⟩ = some ⟨367386841782553195548329877773855285880, 367390610229572695612343048754196938111, 19721794117680541656378221817282, 19721945336646773726194678594333⟩ := by decide +kernel
  have h14 : Step 366343952 ⟨366336861142695493666399926595289214497, 366340620349382875490891908654729478623, 19718935934279774747675026599819, 19719087153246006817491483376358⟩ 367392528 ⟨367386841782553195548329877773855285880, 367390610229572695612343048754196938111, 19721794117680541656378221817282, 19721945336646773726194678594333⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 367392529 12 128 ⟨367386841782553195548329877773855285880, 367390610229572695612343048754196938111, 19721794117680541656378221817282, 19721945336646773726194678594333⟩ = some ⟨368434124290504580847767141621359873829, 368437901949401267903097192256559836483, 19724644155146003535652657824034, 19724795374112235605469114601597⟩ := by decide +kernel
  have h15 : Step 367392528 ⟨367386841782553195548329877773855285880, 367390610229572695612343048754196938111, 19721794117680541656378221817282, 19721945336646773726194678594333⟩ 368441104 ⟨368434124290504580847767141621359873829, 368437901949401267903097192256559836483, 19724644155146003535652657824034, 19724795374112235605469114601597⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 368441105 11 256 ⟨368434124290504580847767141621359873829, 368437901949401267903097192256559836483, 19724644155146003535652657824034, 19724795374112235605469114601597⟩ = some ⟨369480907376669523960330526566161410705, 369484693649254800161437963244458823664, 19727486092976706397280298082672, 19727637311942938467096754861259⟩ := by decide +kernel
  have h16 : Step 368441104 ⟨368434124290504580847767141621359873829, 368437901949401267903097192256559836483, 19724644155146003535652657824034, 19724795374112235605469114601597⟩ 369489680 ⟨369480907376669523960330526566161410705, 369484693649254800161437963244458823664, 19727486092976706397280298082672, 19727637311942938467096754861259⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 369489681 11 256 ⟨369480907376669523960330526566161410705, 369484693649254800161437963244458823664, 19727486092976706397280298082672, 19727637311942938467096754861259⟩ = some ⟨370528501961303787646034717129313850486, 370532296851345064112465771858955549753, 19730319977079564314341509177222, 19730471196045796384157965956833⟩ := by decide +kernel
  have h17 : Step 369489680 ⟨369480907376669523960330526566161410705, 369484693649254800161437963244458823664, 19727486092976706397280298082672, 19727637311942938467096754861259⟩ 370538256 ⟨370528501961303787646034717129313850486, 370532296851345064112465771858955549753, 19730319977079564314341509177222, 19730471196045796384157965956833⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 370538257 11 256 ⟨370528501961303787646034717129313850486, 370532296851345064112465771858955549753, 19730319977079564314341509177222, 19730471196045796384157965956833⟩ = some ⟨371574707872545337682061416164272922644, 371578511365723965731921360162616283659, 19733145852972308853167937178131, 19733297071938540922984393958766⟩ := by decide +kernel
  have h18 : Step 370538256 ⟨370528501961303787646034717129313850486, 370532296851345064112465771858955549753, 19730319977079564314341509177222, 19730471196045796384157965956833⟩ 371586832 ⟨371574707872545337682061416164272922644, 371578511365723965731921360162616283659, 19733145852972308853167937178131, 19733297071938540922984393958766⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 371586833 11 256 ⟨371574707872545337682061416164272922644, 371578511365723965731921360162616283659, 19733145852972308853167937178131, 19733297071938540922984393958766⟩ = some ⟨372622954416981030856132818387029084286, 372626766527196819130924552615828922889, 19735963765787875814529584593358, 19736114984754107884346041375017⟩ := by decide +kernel
  have h19 : Step 371586832 ⟨371574707872545337682061416164272922644, 371578511365723965731921360162616283659, 19733145852972308853167937178131, 19733297071938540922984393958766⟩ 372635408 ⟨372622954416981030856132818387029084286, 372626766527196819130924552615828922889, 19735963765787875814529584593358, 19736114984754107884346041375017⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension13 : Step 372635408 ⟨372622954416981030856132818387029084286, 372626766527196819130924552615828922889, 19735963765787875814529584593358, 19736114984754107884346041375017⟩ 393606928 ⟨393603923152008431062462518940605770210, 393607916171847152542088937346021177663, 19790716049262338664869361018520, 19790867268228570734685817814003⟩ := by
  have c0 : checkSegKShared 47 50 372635409 10 512 ⟨372622954416981030856132818387029084286, 372626766527196819130924552615828922889, 19735963765787875814529584593358, 19736114984754107884346041375017⟩ = some ⟨373672197869064806571883211780455181557, 373676018309875898358145840576844763736, 19738773760278730341024541518180, 19738924979244962410840998301887⟩ := by decide +kernel
  have h0 : Step 372635408 ⟨372622954416981030856132818387029084286, 372626766527196819130924552615828922889, 19735963765787875814529584593358, 19736114984754107884346041375017⟩ 373683984 ⟨373672197869064806571883211780455181557, 373676018309875898358145840576844763736, 19738773760278730341024541518180, 19738924979244962410840998301887⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 373683985 10 512 ⟨373672197869064806571883211780455181557, 373676018309875898358145840576844763736, 19738773760278730341024541518180, 19738924979244962410840998301887⟩ = some ⟨374722799631492914958484177756769260884, 374726628411678852330071417378817007964, 19741575880821131426907457445648, 19741727099787363496723914231403⟩ := by decide +kernel
  have h1 : Step 373683984 ⟨373672197869064806571883211780455181557, 373676018309875898358145840576844763736, 19738773760278730341024541518180, 19738924979244962410840998301887⟩ 374732560 ⟨374722799631492914958484177756769260884, 374726628411678852330071417378817007964, 19741575880821131426907457445648, 19741727099787363496723914231403⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 374732561 11 256 ⟨374722799631492914958484177756769260884, 374726628411678852330071417378817007964, 19741575880821131426907457445648, 19741727099787363496723914231403⟩ = some ⟨375773569609106189379605456843590228576, 375777407018479284064388427901844334981, 19744370171419336846323933552068, 19744521390385568916140390338847⟩ := by decide +kernel
  have h2 : Step 374732560 ⟨374722799631492914958484177756769260884, 374726628411678852330071417378817007964, 19741575880821131426907457445648, 19741727099787363496723914231403⟩ 375781136 ⟨375773569609106189379605456843590228576, 375777407018479284064388427901844334981, 19744370171419336846323933552068, 19744521390385568916140390338847⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 375781137 12 128 ⟨375773569609106189379605456843590228576, 375777407018479284064388427901844334981, 19744370171419336846323933552068, 19744521390385568916140390338847⟩ = some ⟨376824290491257620040805922839495610589, 376828137105783122182389283965499868120, 19747156675709749496100946166795, 19747307894675981565917402954086⟩ := by decide +kernel
  have h3 : Step 375781136 ⟨375773569609106189379605456843590228576, 375777407018479284064388427901844334981, 19744370171419336846323933552068, 19744521390385568916140390338847⟩ 376829712 ⟨376824290491257620040805922839495610589, 376828137105783122182389283965499868120, 19747156675709749496100946166795, 19747307894675981565917402954086⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 376829713 12 128 ⟨376824290491257620040805922839495610589, 376828137105783122182389283965499868120, 19747156675709749496100946166795, 19747307894675981565917402954086⟩ = some ⟨377875287820014488563362206800711386389, 377879143637597282619192670856284301397, 19749935436965006129866880550203, 19750086655931238199683337338006⟩ := by decide +kernel
  have h4 : Step 376829712 ⟨376824290491257620040805922839495610589, 376828137105783122182389283965499868120, 19747156675709749496100946166795, 19747307894675981565917402954086⟩ 377878288 ⟨377875287820014488563362206800711386389, 377879143637597282619192670856284301397, 19749935436965006129866880550203, 19750086655931238199683337338006⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 377878289 12 128 ⟨377875287820014488563362206800711386389, 377879143637597282619192670856284301397, 19749935436965006129866880550203, 19750086655931238199683337338006⟩ = some ⟨378927321459898820316391407128778580173, 378931186485120292830161437209987551217, 19752706498098009441327773173981, 19752857717064241511144229962296⟩ := by decide +kernel
  have h5 : Step 377878288 ⟨377875287820014488563362206800711386389, 377879143637597282619192670856284301397, 19749935436965006129866880550203, 19750086655931238199683337338006⟩ 378926864 ⟨378927321459898820316391407128778580173, 378931186485120292830161437209987551217, 19752706498098009441327773173981, 19752857717064241511144229962296⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 378926865 12 128 ⟨378927321459898820316391407128778580173, 378931186485120292830161437209987551217, 19752706498098009441327773173981, 19752857717064241511144229962296⟩ = some ⟨379975640769697413391319093365995942976, 379979514965582821915113598919723478587, 19755469901665904435998247167255, 19755621120632136505814703956082⟩ := by decide +kernel
  have h6 : Step 378926864 ⟨378927321459898820316391407128778580173, 378931186485120292830161437209987551217, 19752706498098009441327773173981, 19752857717064241511144229962296⟩ 379975440 ⟨379975640769697413391319093365995942976, 379979514965582821915113598919723478587, 19755469901665904435998247167255, 19755621120632136505814703956082⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 379975441 12 128 ⟨379975640769697413391319093365995942976, 379979514965582821915113598919723478587, 19755469901665904435998247167255, 19755621120632136505814703956082⟩ = some ⟨381028008341526920067203984198754045012, 381031891739040293032347869045040402808, 19758225689874000012565990610078, 19758376908840232082382447399417⟩ := by decide +kernel
  have h7 : Step 379975440 ⟨379975640769697413391319093365995942976, 379979514965582821915113598919723478587, 19755469901665904435998247167255, 19755621120632136505814703956082⟩ 381024016 ⟨381028008341526920067203984198754045012, 381031891739040293032347869045040402808, 19758225689874000012565990610078, 19758376908840232082382447399417⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 381024017 12 128 ⟨381028008341526920067203984198754045012, 381031891739040293032347869045040402808, 19758225689874000012565990610078, 19758376908840232082382447399417⟩ = some ⟨382075217103760780117859195068151381173, 382079109653382275293074982105919338829, 19760973904579636657347367581608, 19761125123545868727163824371459⟩ := by decide +kernel
  have h8 : Step 381024016 ⟨381028008341526920067203984198754045012, 381031891739040293032347869045040402808, 19758225689874000012565990610078, 19758376908840232082382447399417⟩ 382072592 ⟨382075217103760780117859195068151381173, 382079109653382275293074982105919338829, 19760973904579636657347367581608, 19761125123545868727163824371459⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 382072593 12 128 ⟨382075217103760780117859195068151381173, 382079109653382275293074982105919338829, 19760973904579636657347367581608, 19761125123545868727163824371459⟩ = some ⟨383124626621306128372301965541110883021, 383128528337870273532176922839604181079, 19763714587296001137959040870388, 19763865806262233207775497660751⟩ := by decide +kernel
  have h9 : Step 382072592 ⟨382075217103760780117859195068151381173, 382079109653382275293074982105919338829, 19760973904579636657347367581608, 19761125123545868727163824371459⟩ 383121168 ⟨383124626621306128372301965541110883021, 383128528337870273532176922839604181079, 19763714587296001137959040870388, 19763865806262233207775497660751⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 383121169 12 128 ⟨383124626621306128372301965541110883021, 383128528337870273532176922839604181079, 19763714587296001137959040870388, 19763865806262233207775497660751⟩ = some ⟨384172540984577499840522185398605284820, 384176451850652999324833550413833577427, 19766447779195889065376765167206, 19766598998162121135193221958081⟩ := by decide +kernel
  have h10 : Step 383121168 ⟨383124626621306128372301965541110883021, 383128528337870273532176922839604181079, 19763714587296001137959040870388, 19763865806262233207775497660751⟩ 384169744 ⟨384172540984577499840522185398605284820, 384176451850652999324833550413833577427, 19766447779195889065376765167206, 19766598998162121135193221958081⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 384169745 12 128 ⟨384172540984577499840522185398605284820, 384176451850652999324833550413833577427, 19766447779195889065376765167206, 19766598998162121135193221958081⟩ = some ⟨385219529377971405599359229031396033749, 385223449381126380623499910040820542452, 19769173521115416176968483052371, 19769324740081648246784939843758⟩ := by decide +kernel
  have h11 : Step 384169744 ⟨384172540984577499840522185398605284820, 384176451850652999324833550413833577427, 19766447779195889065376765167206, 19766598998162121135193221958081⟩ 385218320 ⟨385219529377971405599359229031396033749, 385223449381126380623499910040820542452, 19769173521115416176968483052371, 19769324740081648246784939843758⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 385218321 12 128 ⟨385219529377971405599359229031396033749, 385223449381126380623499910040820542452, 19769173521115416176968483052371, 19769324740081648246784939843758⟩ = some ⟨386266279665516204471473373319531891187, 386270208799351604928867319902370268655, 19771891853557679176865478557823, 19772043072523911246681935349722⟩ := by decide +kernel
  have h12 : Step 385218320 ⟨385219529377971405599359229031396033749, 385223449381126380623499910040820542452, 19769173521115416176968483052371, 19769324740081648246784939843758⟩ 386266896 ⟨386266279665516204471473373319531891187, 386270208799351604928867319902370268655, 19771891853557679176865478557823, 19772043072523911246681935349722⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 386266897 12 128 ⟨386266279665516204471473373319531891187, 386270208799351604928867319902370268655, 19771891853557679176865478557823, 19772043072523911246681935349722⟩ = some ⟨387315635573973696669902034365236111592, 387319573856902293692886599897100494093, 19774602816696366954163815125682, 19774754035662599023980271918093⟩ := by decide +kernel
  have h13 : Step 386266896 ⟨386266279665516204471473373319531891187, 386270208799351604928867319902370268655, 19771891853557679176865478557823, 19772043072523911246681935349722⟩ 387315472 ⟨387315635573973696669902034365236111592, 387319573856902293692886599897100494093, 19774602816696366954163815125682, 19774754035662599023980271918093⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 387315473 12 128 ⟨387315635573973696669902034365236111592, 387319573856902293692886599897100494093, 19774602816696366954163815125682, 19774754035662599023980271918093⟩ = some ⟨388365620575891473623602443265809922221, 388369568009110430425811955686017750181, 19777306450379322983920044900540, 19777457669345555053736501693463⟩ := by decide +kernel
  have h14 : Step 387315472 ⟨387315635573973696669902034365236111592, 387319573856902293692886599897100494093, 19774602816696366954163815125682, 19774754035662599023980271918093⟩ 388364048 ⟨388365620575891473623602443265809922221, 388369568009110430425811955686017750181, 19777306450379322983920044900540, 19777457669345555053736501693463⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 388364049 12 128 ⟨388365620575891473623602443265809922221, 388369568009110430425811955686017750181, 19777306450379322983920044900540, 19777457669345555053736501693463⟩ = some ⟨389414254718023554898458732650947836893, 389418211285488374401587360242535667337, 19780002794132059700711893832752, 19780154013098291770528350626187⟩ := by decide +kernel
  have h15 : Step 388364048 ⟨388365620575891473623602443265809922221, 388369568009110430425811955686017750181, 19777306450379322983920044900540, 19777457669345555053736501693463⟩ 389412624 ⟨389414254718023554898458732650947836893, 389418211285488374401587360242535667337, 19780002794132059700711893832752, 19780154013098291770528350626187⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 389412625 12 128 ⟨389414254718023554898458732650947836893, 389418211285488374401587360242535667337, 19780002794132059700711893832752, 19780154013098291770528350626187⟩ = some ⟨390458036644458783171860755994431620758, 390462002299682782389229194774451611124, 19782691887161225619668195404464, 19782843106127457689484652198411⟩ := by decide +kernel
  have h16 : Step 389412624 ⟨389414254718023554898458732650947836893, 389418211285488374401587360242535667337, 19780002794132059700711893832752, 19780154013098291770528350626187⟩ 390461200 ⟨390458036644458783171860755994431620758, 390462002299682782389229194774451611124, 19782691887161225619668195404464, 19782843106127457689484652198411⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 390461201 12 128 ⟨390458036644458783171860755994431620758, 390462002299682782389229194774451611124, 19782691887161225619668195404464, 19782843106127457689484652198411⟩ = some ⟨391508647445651365640848212675952161972, 391512622243851838179361338434657388229, 19785373768358025965324875701450, 19785524987324258035141332495909⟩ := by decide +kernel
  have h17 : Step 390461200 ⟨390458036644458783171860755994431620758, 390462002299682782389229194774451611124, 19782691887161225619668195404464, 19782843106127457689484652198411⟩ 391509776 ⟨391508647445651365640848212675952161972, 391512622243851838179361338434657388229, 19785373768358025965324875701450, 19785524987324258035141332495909⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 391509777 12 128 ⟨391508647445651365640848212675952161972, 391512622243851838179361338434657388229, 19785373768358025965324875701450, 19785524987324258035141332495909⟩ = some ⟨392559093827911619886293652473461476082, 392563077763443827913325413318271530891, 19788048476301597554427605837885, 19788199695267829624244062632856⟩ := by decide +kernel
  have h18 : Step 391509776 ⟨391508647445651365640848212675952161972, 391512622243851838179361338434657388229, 19785373768358025965324875701450, 19785524987324258035141332495909⟩ 392558352 ⟨392559093827911619886293652473461476082, 392563077763443827913325413318271530891, 19788048476301597554427605837885, 19788199695267829624244062632856⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 392558353 12 128 ⟨392559093827911619886293652473461476082, 392563077763443827913325413318271530891, 19788048476301597554427605837885, 19788199695267829624244062632856⟩ = some ⟨393603923152008431062462518940605770210, 393607916171847152542088937346021177663, 19790716049262338664869361018520, 19790867268228570734685817814003⟩ := by decide +kernel
  have h19 : Step 392558352 ⟨392559093827911619886293652473461476082, 392563077763443827913325413318271530891, 19788048476301597554427605837885, 19788199695267829624244062632856⟩ 393606928 ⟨393603923152008431062462518940605770210, 393607916171847152542088937346021177663, 19790716049262338664869361018520, 19790867268228570734685817814003⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension14 : Step 393606928 ⟨393603923152008431062462518940605770210, 393607916171847152542088937346021177663, 19790716049262338664869361018520, 19790867268228570734685817814003⟩ 414578448 ⟨414578127928407266422513839203713059391, 414582302460094879695438058655354960164, 19842625498629802160046793632607, 19842776717596034229863250438330⟩ := by
  have c0 : checkSegKShared 47 50 393606929 12 128 ⟨393603923152008431062462518940605770210, 393607916171847152542088937346021177663, 19790716049262338664869361018520, 19790867268228570734685817814003⟩ = some ⟨394651621049710916134107829515237396052, 394655623174638383503982089234008031670, 19793376525205194609315284240775, 19793527744171426679131741036770⟩ := by decide +kernel
  have h0 : Step 393606928 ⟨393603923152008431062462518940605770210, 393607916171847152542088937346021177663, 19790716049262338664869361018520, 19790867268228570734685817814003⟩ 394655504 ⟨394651621049710916134107829515237396052, 394655623174638383503982089234008031670, 19793376525205194609315284240775, 19793527744171426679131741036770⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 394655505 12 128 ⟨394651621049710916134107829515237396052, 394655623174638383503982089234008031670, 19793376525205194609315284240775, 19793527744171426679131741036770⟩ = some ⟨395702392415005039874272423887495650695, 395706403667580819818761906402900535845, 19796029941792899718720865272118, 19796181160759131788537322068625⟩ := by decide +kernel
  have h1 : Step 394655504 ⟨394651621049710916134107829515237396052, 394655623174638383503982089234008031670, 19793376525205194609315284240775, 19793527744171426679131741036770⟩ 395704080 ⟨395702392415005039874272423887495650695, 395706403667580819818761906402900535845, 19796029941792899718720865272118, 19796181160759131788537322068625⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 395704081 12 128 ⟨395702392415005039874272423887495650695, 395706403667580819818761906402900535845, 19796029941792899718720865272118, 19796181160759131788537322068625⟩ = some ⟨396748295967729184511270832766092757414, 396752316301546855953592205979927081558, 19798676336389176427885617965219, 19798827555355408497702074762238⟩ := by decide +kernel
  have h2 : Step 395704080 ⟨395702392415005039874272423887495650695, 395706403667580819818761906402900535845, 19796029941792899718720865272118, 19796181160759131788537322068625⟩ 396752656 ⟨396748295967729184511270832766092757414, 396752316301546855953592205979927081558, 19798676336389176427885617965219, 19798827555355408497702074762238⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 396752657 12 128 ⟨396748295967729184511270832766092757414, 396752316301546855953592205979927081558, 19798676336389176427885617965219, 19798827555355408497702074762238⟩ = some ⟨397797388352244194969145597065823724729, 397801417790883932603362295762250131282, 19801315746061892142396459040491, 19801466965028124212212915838022⟩ := by decide +kernel
  have h3 : Step 396752656 ⟨396748295967729184511270832766092757414, 396752316301546855953592205979927081558, 19798676336389176427885617965219, 19798827555355408497702074762238⟩ 397801232 ⟨397797388352244194969145597065823724729, 397801417790883932603362295762250131282, 19801315746061892142396459040491, 19801466965028124212212915838022⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 397801233 12 128 ⟨397797388352244194969145597065823724729, 397801417790883932603362295762250131282, 19801315746061892142396459040491, 19801466965028124212212915838022⟩ = some ⟨398845451846064324135046257304268107842, 398849490376518816763572708812254498532, 19803948207586174553796323712014, 19804099426552406623612780510057⟩ := by decide +kernel
  have h4 : Step 397801232 ⟨397797388352244194969145597065823724729, 397801417790883932603362295762250131282, 19801315746061892142396459040491, 19801466965028124212212915838022⟩ 398849808 ⟨398845451846064324135046257304268107842, 398849490376518816763572708812254498532, 19803948207586174553796323712014, 19804099426552406623612780510057⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 398849809 12 128 ⟨398845451846064324135046257304268107842, 398849490376518816763572708812254498532, 19803948207586174553796323712014, 19804099426552406623612780510057⟩ = some ⟨399897259401988215484963853966095909330, 399901307052647210857283311477379005579, 19806573757447486057557834094486, 19806724976413718127374290893041⟩ := by decide +kernel
  have h5 : Step 398849808 ⟨398845451846064324135046257304268107842, 398849490376518816763572708812254498532, 19803948207586174553796323712014, 19804099426552406623612780510057⟩ 399898384 ⟨399897259401988215484963853966095909330, 399901307052647210857283311477379005579, 19806573757447486057557834094486, 19806724976413718127374290893041⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 399898385 12 128 ⟨399897259401988215484963853966095909330, 399901307052647210857283311477379005579, 19806573757447486057557834094486, 19806724976413718127374290893041⟩ = some ⟨400946036836170957542210121649272587330, 400950093576715837013602383393729860636, 19809192431844657916442867986860, 19809343650810889986259324785927⟩ := by decide +kernel
  have h6 : Step 399898384 ⟨399897259401988215484963853966095909330, 399901307052647210857283311477379005579, 19806573757447486057557834094486, 19806724976413718127374290893041⟩ 400946960 ⟨400946036836170957542210121649272587330, 400950093576715837013602383393729860636, 19809192431844657916442867986860, 19809343650810889986259324785927⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 400946961 12 128 ⟨400946036836170957542210121649272587330, 400950093576715837013602383393729860636, 19809192431844657916442867986860, 19809343650810889986259324785927⟩ = some ⟨401992328043256255790743886901203476306, 401996393848113773549133030816917177036, 19811804266692884800080623030099, 19811955485659116869897079829678⟩ := by decide +kernel
  have h7 : Step 400946960 ⟨400946036836170957542210121649272587330, 400950093576715837013602383393729860636, 19809192431844657916442867986860, 19809343650810889986259324785927⟩ 401995536 ⟨401992328043256255790743886901203476306, 401996393848113773549133030816917177036, 19811804266692884800080623030099, 19811955485659116869897079829678⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 401995537 12 128 ⟨401992328043256255790743886901203476306, 401996393848113773549133030816917177036, 19811804266692884800080623030099, 19811955485659116869897079829678⟩ = some ⟨403040866869135879654747025643162646961, 403044941753775844546657431592243603585, 19814409297626680320093356250464, 19814560516592912389909813050555⟩ := by decide +kernel
  have h8 : Step 401995536 ⟨401992328043256255790743886901203476306, 401996393848113773549133030816917177036, 19811804266692884800080623030099, 19811955485659116869897079829678⟩ 403044112 ⟨403040866869135879654747025643162646961, 403044941753775844546657431592243603585, 19814409297626680320093356250464, 19814560516592912389909813050555⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 403044113 12 128 ⟨403040866869135879654747025643162646961, 403044941753775844546657431592243603585, 19814409297626680320093356250464, 19814560516592912389909813050555⟩ = some ⟨404090709181751512046313237572038328123, 404094793153466867673938956963161524285, 19817007560002794168834676225178, 19817158778969026238651133025781⟩ := by decide +kernel
  have h9 : Step 403044112 ⟨403040866869135879654747025643162646961, 403044941753775844546657431592243603585, 19814409297626680320093356250464, 19814560516592912389909813050555⟩ 404092688 ⟨404090709181751512046313237572038328123, 404094793153466867673938956963161524285, 19817007560002794168834676225178, 19817158778969026238651133025781⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 404092689 12 128 ⟨404090709181751512046313237572038328123, 404094793153466867673938956963161524285, 19817007560002794168834676225178, 19817158778969026238651133025781⟩ = some ⟨405138997892446241333426843933210159996, 405143090933816628362738892032346276305, 19819599088903091458774497520639, 19819750307869323528590954321754⟩ := by decide +kernel
  have h10 : Step 404092688 ⟨404090709181751512046313237572038328123, 404094793153466867673938956963161524285, 19817007560002794168834676225178, 19817158778969026238651133025781⟩ 405141264 ⟨405138997892446241333426843933210159996, 405143090933816628362738892032346276305, 19819599088903091458774497520639, 19819750307869323528590954321754⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 405141265 12 128 ⟨405138997892446241333426843933210159996, 405143090933816628362738892032346276305, 19819599088903091458774497520639, 19819750307869323528590954321754⟩ = some ⟨406189405548684290920360346490337299281, 406193507674083757225381000806491192837, 19822183919137394848762101786846, 19822335138103626918578558588473⟩ := by decide +kernel
  have h11 : Step 405141264 ⟨405138997892446241333426843933210159996, 405143090933816628362738892032346276305, 19819599088903091458774497520639, 19819750307869323528590954321754⟩ 406189840 ⟨406189405548684290920360346490337299281, 406193507674083757225381000806491192837, 19822183919137394848762101786846, 19822335138103626918578558588473⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 406189841 12 128 ⟨406189405548684290920360346490337299281, 406193507674083757225381000806491192837, 19822183919137394848762101786846, 19822335138103626918578558588473⟩ = some ⟨407239226596382584028201703461347849041, 407243337796794532740910873987468371572, 19824762085246290032818894148149, 19824913304212522102635350950288⟩ := by decide +kernel
  have h12 : Step 406189840 ⟨406189405548684290920360346490337299281, 406193507674083757225381000806491192837, 19822183919137394848762101786846, 19822335138103626918578558588473⟩ 407238416 ⟨407239226596382584028201703461347849041, 407243337796794532740910873987468371572, 19824762085246290032818894148149, 19824913304212522102635350950288⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 407238417 12 128 ⟨407239226596382584028201703461347849041, 407243337796794532740910873987468371572, 19824762085246290032818894148149, 19824913304212522102635350950288⟩ = some ⟨408283642490069598957729325637111694562, 408287762714872888687942917609990820056, 19827333621503895156750240618797, 19827484840470127226566697421448⟩ := by decide +kernel
  have h13 : Step 407238416 ⟨407239226596382584028201703461347849041, 407243337796794532740910873987468371572, 19824762085246290032818894148149, 19824913304212522102635350950288⟩ 408286992 ⟨408283642490069598957729325637111694562, 408287762714872888687942917609990820056, 19827333621503895156750240618797, 19827484840470127226566697421448⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 408286993 12 128 ⟨408283642490069598957729325637111694562, 408287762714872888687942917609990820056, 19827333621503895156750240618797, 19827484840470127226566697421448⟩ = some ⟨409331445533685793064004535496620516657, 409335574808252818045428677922119512117, 19829898561920594717716197767962, 19830049780886826787532654571125⟩ := by decide +kernel
  have h14 : Step 408286992 ⟨408283642490069598957729325637111694562, 408287762714872888687942917609990820056, 19827333621503895156750240618797, 19827484840470127226566697421448⟩ 409335568 ⟨409331445533685793064004535496620516657, 409335574808252818045428677922119512117, 19829898561920594717716197767962, 19830049780886826787532654571125⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 409335569 12 128 ⟨409331445533685793064004535496620516657, 409335574808252818045428677922119512117, 19829898561920594717716197767962, 19830049780886826787532654571125⟩ = some ⟨410379234731775669355655375070639226801, 410383373052109368716574895290054573328, 19832456940245738491959103883690, 19832608159211970561775560687365⟩ := by decide +kernel
  have h15 : Step 409335568 ⟨409331445533685793064004535496620516657, 409335574808252818045428677922119512117, 19829898561920594717716197767962, 19830049780886826787532654571125⟩ 410384144 ⟨410379234731775669355655375070639226801, 410383373052109368716574895290054573328, 19832456940245738491959103883690, 19832608159211970561775560687365⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 410384145 12 128 ⟨410379234731775669355655375070639226801, 410383373052109368716574895290054573328, 19832456940245738491959103883690, 19832608159211970561775560687365⟩ = some ⟨411429588913313447496483019689573146508, 411433736297691989046228856943587185174, 19835008789970306026147120494555, 19835160008936538095963577298742⟩ := by decide +kernel
  have h16 : Step 410384144 ⟨410379234731775669355655375070639226801, 410383373052109368716574895290054573328, 19832456940245738491959103883690, 19832608159211970561775560687365⟩ 411432720 ⟨411429588913313447496483019689573146508, 411433736297691989046228856943587185174, 19835008789970306026147120494555, 19835160008936538095963577298742⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 411432721 12 128 ⟨411429588913313447496483019689573146508, 411433736297691989046228856943587185174, 19835008789970306026147120494555, 19835160008936538095963577298742⟩ = some ⟨412477142362852129583389785225524984203, 412481298783263361786449065448514459231, 19837554144329537218252244798014, 19837705363295769288068701602713⟩ := by decide +kernel
  have h17 : Step 411432720 ⟨411429588913313447496483019689573146508, 411433736297691989046228856943587185174, 19835008789970306026147120494555, 19835160008936538095963577298742⟩ 412481296 ⟨412477142362852129583389785225524984203, 412481298783263361786449065448514459231, 19837554144329537218252244798014, 19837705363295769288068701602713⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 412481297 12 128 ⟨412477142362852129583389785225524984203, 412481298783263361786449065448514459231, 19837554144329537218252244798014, 19837705363295769288068701602713⟩ = some ⟨413525574065940794090770492551107764126, 413529739526132062989661825272112937348, 19840093036305529504534525853817, 19840244255271761574350982659028⟩ := by decide +kernel
  have h18 : Step 412481296 ⟨412477142362852129583389785225524984203, 412481298783263361786449065448514459231, 19837554144329537218252244798014, 19837705363295769288068701602713⟩ 413529872 ⟨413525574065940794090770492551107764126, 413529739526132062989661825272112937348, 19840093036305529504534525853817, 19840244255271761574350982659028⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 413529873 12 128 ⟨413525574065940794090770492551107764126, 413529739526132062989661825272112937348, 19840093036305529504534525853817, 19840244255271761574350982659028⟩ = some ⟨414578127928407266422513839203713059391, 414582302460094879695438058655354960164, 19842625498629802160046793632607, 19842776717596034229863250438330⟩ := by decide +kernel
  have h19 : Step 413529872 ⟨413525574065940794090770492551107764126, 413529739526132062989661825272112937348, 19840093036305529504534525853817, 19840244255271761574350982659028⟩ 414578448 ⟨414578127928407266422513839203713059391, 414582302460094879695438058655354960164, 19842625498629802160046793632607, 19842776717596034229863250438330⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension15 : Step 414578448 ⟨414578127928407266422513839203713059391, 414582302460094879695438058655354960164, 19842625498629802160046793632607, 19842776717596034229863250438330⟩ 435549968 ⟨435544290172165624243183597616286077224, 435548644627751472571738606594386553955, 19891972809407704289909647725898, 19892124028373936359726104541861⟩ := by
  have c0 : checkSegKShared 47 50 414578449 12 128 ⟨414578127928407266422513839203713059391, 414582302460094879695438058655354960164, 19842625498629802160046793632607, 19842776717596034229863250438330⟩ = some ⟨415625636797032685588854296563202651430, 415629820352944782313768523089057175781, 19845151563785828211101845029409, 19845302782752060280918301835644⟩ := by decide +kernel
  have h0 : Step 414578448 ⟨414578127928407266422513839203713059391, 414582302460094879695438058655354960164, 19842625498629802160046793632607, 19842776717596034229863250438330⟩ 415627024 ⟨415625636797032685588854296563202651430, 415629820352944782313768523089057175781, 19845151563785828211101845029409, 19845302782752060280918301835644⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 415627025 12 128 ⟨415625636797032685588854296563202651430, 415629820352944782313768523089057175781, 19845151563785828211101845029409, 19845302782752060280918301835644⟩ = some ⟨416673715470218250467504975966363463889, 416677908051489698905250796689941730012, 19847671264011534449352528106557, 19847822482977766519168984913304⟩ := by decide +kernel
  have h1 : Step 415627024 ⟨415625636797032685588854296563202651430, 415629820352944782313768523089057175781, 19845151563785828211101845029409, 19845302782752060280918301835644⟩ 416675600 ⟨416673715470218250467504975966363463889, 416677908051489698905250796689941730012, 19847671264011534449352528106557, 19847822482977766519168984913304⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 416675601 12 128 ⟨416673715470218250467504975966363463889, 416677908051489698905250796689941730012, 19847671264011534449352528106557, 19847822482977766519168984913304⟩ = some ⟨417724666077885734169490116631813135324, 417728867705483920538076583311837546567, 19850184631301770028520433944000, 19850335850268002098336890751259⟩ := by decide +kernel
  have h2 : Step 416675600 ⟨416673715470218250467504975966363463889, 416677908051489698905250796689941730012, 19847671264011534449352528106557, 19847822482977766519168984913304⟩ 417724176 ⟨417724666077885734169490116631813135324, 417728867705483920538076583311837546567, 19850184631301770028520433944000, 19850335850268002098336890751259⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 417724177 12 128 ⟨417724666077885734169490116631813135324, 417728867705483920538076583311837546567, 19850184631301770028520433944000, 19850335850268002098336890751259⟩ = some ⟨418770225028797558324514304159082730284, 418774435652579168962980647872981471539, 19852691697410744116366955939206, 19852842916376976186183412746977⟩ := by decide +kernel
  have h3 : Step 417724176 ⟨417724666077885734169490116631813135324, 417728867705483920538076583311837546567, 19850184631301770028520433944000, 19850335850268002098336890751259⟩ 418772752 ⟨418770225028797558324514304159082730284, 418774435652579168962980647872981471539, 19852691697410744116366955939206, 19852842916376976186183412746977⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 418772753 12 128 ⟨418770225028797558324514304159082730284, 418774435652579168962980647872981471539, 19852691697410744116366955939206, 19852842916376976186183412746977⟩ = some ⟨419817311615687757765586372975163708656, 419821531245076690133210635929519007478, 19855192493854433066227420354428, 19855343712820665136043877162711⟩ := by decide +kernel
  have h4 : Step 418772752 ⟨418770225028797558324514304159082730284, 418774435652579168962980647872981471539, 19852691697410744116366955939206, 19852842916376976186183412746977⟩ 419821328 ⟨419817311615687757765586372975163708656, 419821531245076690133210635929519007478, 19855192493854433066227420354428, 19855343712820665136043877162711⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 419821329 12 128 ⟨419817311615687757765586372975163708656, 419821531245076690133210635929519007478, 19855192493854433066227420354428, 19855343712820665136043877162711⟩ = some ⟨420863805288503175509232832070827709197, 420868033914695911189568141933504957225, 19857687051912957564321037506565, 19857838270879189634137494315360⟩ := by decide +kernel
  have h5 : Step 419821328 ⟨419817311615687757765586372975163708656, 419821531245076690133210635929519007478, 19855192493854433066227420354428, 19855343712820665136043877162711⟩ 420869904 ⟨420863805288503175509232832070827709197, 420868033914695911189568141933504957225, 19857687051912957564321037506565, 19857838270879189634137494315360⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 420869905 12 128 ⟨420863805288503175509232832070827709197, 420868033914695911189568141933504957225, 19857687051912957564321037506565, 19857838270879189634137494315360⟩ = some ⟨421912634420394106081316679913427129775, 421916872059781689639058363705250565076, 19860175402632930201102872739119, 19860326621599162270919329548426⟩ := by decide +kernel
  have h6 : Step 420869904 ⟨420863805288503175509232832070827709197, 420868033914695911189568141933504957225, 19857687051912957564321037506565, 19857838270879189634137494315360⟩ 421918480 ⟨421912634420394106081316679913427129775, 421916872059781689639058363705250565076, 19860175402632930201102872739119, 19860326621599162270919329548426⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 421918481 12 128 ⟨421912634420394106081316679913427129775, 421916872059781689639058363705250565076, 19860175402632930201102872739119, 19860326621599162270919329548426⟩ = some ⟨422960899612464119841893162646899474192, 422965146256527617161956918390233724833, 19862657576829773907135284492057, 19862808795796005976951741301876⟩ := by decide +kernel
  have h7 : Step 421918480 ⟨421912634420394106081316679913427129775, 421916872059781689639058363705250565076, 19860175402632930201102872739119, 19860326621599162270919329548426⟩ 422967056 ⟨422960899612464119841893162646899474192, 422965146256527617161956918390233724833, 19862657576829773907135284492057, 19862808795796005976951741301876⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 422967057 12 128 ⟨422960899612464119841893162646899474192, 422965146256527617161956918390233724833, 19862657576829773907135284492057, 19862808795796005976951741301876⟩ = some ⟨424010990659802382970417513146474777199, 424015246320563117310952792205979316012, 19865133605090011686321806955744, 19865284824056243756138263766075⟩ := by decide +kernel
  have h8 : Step 422967056 ⟨422960899612464119841893162646899474192, 422965146256527617161956918390233724833, 19862657576829773907135284492057, 19862808795796005976951741301876⟩ 424015632 ⟨424010990659802382970417513146474777199, 424015246320563117310952792205979316012, 19865133605090011686321806955744, 19865284824056243756138263766075⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 424015633 12 128 ⟨424010990659802382970417513146474777199, 424015246320563117310952792205979316012, 19865133605090011686321806955744, 19865284824056243756138263766075⟩ = some ⟨425062189212703745340364775388039302156, 425066453896019435365934839372803929023, 19867603517773528071862837377585, 19867754736739760141679294188428⟩ := by decide +kernel
  have h9 : Step 424015632 ⟨424010990659802382970417513146474777199, 424015246320563117310952792205979316012, 19865133605090011686321806955744, 19865284824056243756138263766075⟩ 425064208 ⟨425062189212703745340364775388039302156, 425066453896019435365934839372803929023, 19867603517773528071862837377585, 19867754736739760141679294188428⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 425064209 12 128 ⟨425062189212703745340364775388039302156, 425066453896019435365934839372803929023, 19867603517773528071862837377585, 19867754736739760141679294188428⟩ = some ⟨426111948596928554065521481727533246750, 426116222286817832948557903867377757044, 19870067345015802722956377999076, 19870218563982034792772834810431⟩ := by decide +kernel
  have h10 : Step 425064208 ⟨425062189212703745340364775388039302156, 425066453896019435365934839372803929023, 19867603517773528071862837377585, 19867754736739760141679294188428⟩ 426112784 ⟨426111948596928554065521481727533246750, 426116222286817832948557903867377757044, 19870067345015802722956377999076, 19870218563982034792772834810431⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 426112785 12 128 ⟨426111948596928554065521481727533246750, 426116222286817832948557903867377757044, 19870067345015802722956377999076, 19870218563982034792772834810431⟩ = some ⟨427158599022613308357173779765073713061, 427162881688797259412482395640904091539, 19872525116730116573075216969039, 19872676335696348642891673780906⟩ := by decide +kernel
  have h11 : Step 426112784 ⟨426111948596928554065521481727533246750, 426116222286817832948557903867377757044, 19870067345015802722956377999076, 19870218563982034792772834810431⟩ 427161360 ⟨427158599022613308357173779765073713061, 427162881688797259412482395640904091539, 19872525116730116573075216969039, 19872676335696348642891673780906⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 427161361 12 128 ⟨427158599022613308357173779765073713061, 427162881688797259412482395640904091539, 19872525116730116573075216969039, 19872676335696348642891673780906⟩ = some ⟨428206859404886996573545942585031782400, 428211151057577551595406528246896371769, 19874976862609730933601128533531, 19875128081575963003417585345910⟩ := by decide +kernel
  have h12 : Step 427161360 ⟨427158599022613308357173779765073713061, 427162881688797259412482395640904091539, 19872525116730116573075216969039, 19872676335696348642891673780906⟩ 428209936 ⟨428206859404886996573545942585031782400, 428211151057577551595406528246896371769, 19874976862609730933601128533531, 19875128081575963003417585345910⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 428209937 12 128 ⟨428206859404886996573545942585031782400, 428211151057577551595406528246896371769, 19874976862609730933601128533531, 19875128081575963003417585345910⟩ = some ⟨429256381694495753191083690957985871937, 429260682340934336791692597708984819869, 19877422612130039949683825319072, 19877573831096272019500282131963⟩ := by decide +kernel
  have h13 : Step 428209936 ⟨428206859404886996573545942585031782400, 428211151057577551595406528246896371769, 19874976862609730933601128533531, 19875128081575963003417585345910⟩ 429258512 ⟨429256381694495753191083690957985871937, 429260682340934336791692597708984819869, 19877422612130039949683825319072, 19877573831096272019500282131963⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 429258513 12 128 ⟨429256381694495753191083690957985871937, 429260682340934336791692597708984819869, 19877422612130039949683825319072, 19877573831096272019500282131963⟩ = some ⟨430305585968306864385289299413461903504, 430309895602195513987343965705821340148, 19879862394550696798414475333481, 19880013613516928868230932146884⟩ := by decide +kernel
  have h14 : Step 429258512 ⟨429256381694495753191083690957985871937, 429260682340934336791692597708984819869, 19877422612130039949683825319072, 19877573831096272019500282131963⟩ 430307088 ⟨430305585968306864385289299413461903504, 430309895602195513987343965705821340148, 19879862394550696798414475333481, 19880013613516928868230932146884⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 430307089 12 128 ⟨430305585968306864385289299413461903504, 430309895602195513987343965705821340148, 19879862394550696798414475333481, 19880013613516928868230932146884⟩ = some ⟨431353099751958282525884891401987237220, 431357418355271904908039436025770926245, 19882296238917714012757647865652, 19882447457883946082574104679567⟩ := by decide +kernel
  have h15 : Step 430307088 ⟨430305585968306864385289299413461903504, 430309895602195513987343965705821340148, 19879862394550696798414475333481, 19880013613516928868230932146884⟩ 431355664 ⟨431353099751958282525884891401987237220, 431357418355271904908039436025770926245, 19882296238917714012757647865652, 19882447457883946082574104679567⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 431355665 12 128 ⟨431353099751958282525884891401987237220, 431357418355271904908039436025770926245, 19882296238917714012757647865652, 19882447457883946082574104679567⟩ = some ⟨432399399423139138986628021369400101530, 432403726981958781180754866065436823246, 19884724174065538308168691991844, 19884875393031770377985148806271⟩ := by decide +kernel
  have h16 : Step 431355664 ⟨431353099751958282525884891401987237220, 431357418355271904908039436025770926245, 19882296238917714012757647865652, 19882447457883946082574104679567⟩ 432404240 ⟨432399399423139138986628021369400101530, 432403726981958781180754866065436823246, 19884724174065538308168691991844, 19884875393031770377985148806271⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 432404241 12 128 ⟨432399399423139138986628021369400101530, 432403726981958781180754866065436823246, 19884724174065538308168691991844, 19884875393031770377985148806271⟩ = some ⟨433445637670525484332390260943675827728, 433449974180819444395111444937239375069, 19887146228619100282432964951331, 19887297447585332352249421766270⟩ := by decide +kernel
  have h17 : Step 432404240 ⟨432399399423139138986628021369400101530, 432403726981958781180754866065436823246, 19884724174065538308168691991844, 19884875393031770377985148806271⟩ 433452816 ⟨433445637670525484332390260943675827728, 433449974180819444395111444937239375069, 19887146228619100282432964951331, 19887297447585332352249421766270⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 433452817 12 128 ⟨433445637670525484332390260943675827728, 433449974180819444395111444937239375069, 19887146228619100282432964951331, 19887297447585332352249421766270⟩ = some ⟨434497280457715041790890667577618740576, 434501625962205705201863170252966464605, 19889562430995839352996269300190, 19889713649962071422812726115641⟩ := by decide +kernel
  have h18 : Step 433452816 ⟨433445637670525484332390260943675827728, 433449974180819444395111444937239375069, 19887146228619100282432964951331, 19887297447585332352249421766270⟩ 434501392 ⟨434497280457715041790890667577618740576, 434501625962205705201863170252966464605, 19889562430995839352996269300190, 19889713649962071422812726115641⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 434501393 12 128 ⟨434497280457715041790890667577618740576, 434501625962205705201863170252966464605, 19889562430995839352996269300190, 19889713649962071422812726115641⟩ = some ⟨435544290172165624243183597616286077224, 435548644627751472571738606594386553955, 19891972809407704289909647725898, 19892124028373936359726104541861⟩ := by decide +kernel
  have h19 : Step 434501392 ⟨434497280457715041790890667577618740576, 434501625962205705201863170252966464605, 19889562430995839352996269300190, 19889713649962071422812726115641⟩ 435549968 ⟨435544290172165624243183597616286077224, 435548644627751472571738606594386553955, 19891972809407704289909647725898, 19892124028373936359726104541861⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension16 : Step 435549968 ⟨435544290172165624243183597616286077224, 435548644627751472571738606594386553955, 19891972809407704289909647725898, 19892124028373936359726104541861⟩ 456521488 ⟨456523921094842296316823736744575442095, 456528454199291911254990528967723097249, 19938999052734206498497850717702, 19939150271700438568314307543905⟩ := by
  have c0 : checkSegKShared 47 50 435549969 12 128 ⟨435544290172165624243183597616286077224, 435548644627751472571738606594386553955, 19891972809407704289909647725898, 19892124028373936359726104541861⟩ = some ⟨436594261481404003055693404561119953289, 436598624909925477360864539001425618822, 19894377391863129696483707391653, 19894528610829361766300164208128⟩ := by decide +kernel
  have h0 : Step 435549968 ⟨435544290172165624243183597616286077224, 435548644627751472571738606594386553955, 19891972809407704289909647725898, 19892124028373936359726104541861⟩ 436598544 ⟨436594261481404003055693404561119953289, 436598624909925477360864539001425618822, 19894377391863129696483707391653, 19894528610829361766300164208128⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 436598545 12 128 ⟨436594261481404003055693404561119953289, 436598624909925477360864539001425618822, 19894377391863129696483707391653, 19894528610829361766300164208128⟩ = some ⟨437640280931974149840543938652071416447, 437644653296211613673668102665506524391, 19896776206168988783835349093926, 19896927425135220853651805910913⟩ := by decide +kernel
  have h1 : Step 436598544 ⟨436594261481404003055693404561119953289, 436598624909925477360864539001425618822, 19894377391863129696483707391653, 19894528610829361766300164208128⟩ 437647120 ⟨437640280931974149840543938652071416447, 437644653296211613673668102665506524391, 19896776206168988783835349093926, 19896927425135220853651805910913⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 437647121 12 128 ⟨437640280931974149840543938652071416447, 437644653296211613673668102665506524391, 19896776206168988783835349093926, 19896927425135220853651805910913⟩ = some ⟨438691898346650466467672427079689389744, 438696279690971573207866522013351168319, 19899169279932522779710668862848, 19899320498898754849527125680347⟩ := by decide +kernel
  have h2 : Step 437647120 ⟨437640280931974149840543938652071416447, 437644653296211613673668102665506524391, 19896776206168988783835349093926, 19896927425135220853651805910913⟩ 438695696 ⟨438691898346650466467672427079689389744, 438696279690971573207866522013351168319, 19899169279932522779710668862848, 19899320498898754849527125680347⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 438695697 12 128 ⟨438691898346650466467672427079689389744, 438696279690971573207866522013351168319, 19899169279932522779710668862848, 19899320498898754849527125680347⟩ = some ⟨439739303775595469679654406052452782043, 439743694060610221734611137010057987686, 19901556640563247306279448897008, 19901707859529479376095905715019⟩ := by decide +kernel
  have h3 : Step 438695696 ⟨438691898346650466467672427079689389744, 438696279690971573207866522013351168319, 19899169279932522779710668862848, 19899320498898754849527125680347⟩ 439744272 ⟨439739303775595469679654406052452782043, 439743694060610221734611137010057987686, 19901556640563247306279448897008, 19901707859529479376095905715019⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 439744273 12 128 ⟨439739303775595469679654406052452782043, 439743694060610221734611137010057987686, 19901556640563247306279448897008, 19901707859529479376095905715019⟩ = some ⟨440789598059346004085534318341199822119, 440793997306290403789553136015191955476, 19903938315274836056016686809407, 19904089534241068125833143627930⟩ := by decide +kernel
  have h4 : Step 439744272 ⟨439739303775595469679654406052452782043, 439743694060610221734611137010057987686, 19901556640563247306279448897008, 19901707859529479376095905715019⟩ 440792848 ⟨440789598059346004085534318341199822119, 440793997306290403789553136015191955476, 19903938315274836056016686809407, 19904089534241068125833143627930⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 440792849 12 128 ⟨440789598059346004085534318341199822119, 440793997306290403789553136015191955476, 19903938315274836056016686809407, 19904089534241068125833143627930⟩ = some ⟨441838368881442526752170138766199306774, 441842777073923512270658005185274234243, 19906314331086982089312709386041, 19906465550053214159129166205076⟩ := by decide +kernel
  have h5 : Step 440792848 ⟨440789598059346004085534318341199822119, 440793997306290403789553136015191955476, 19903938315274836056016686809407, 19904089534241068125833143627930⟩ 441841424 ⟨441838368881442526752170138766199306774, 441842777073923512270658005185274234243, 19906314331086982089312709386041, 19906465550053214159129166205076⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 441841425 12 128 ⟨441838368881442526752170138766199306774, 441842777073923512270658005185274234243, 19906314331086982089312709386041, 19906465550053214159129166205076⟩ = some ⟨442889802936074884042891856173979988979, 442894220093415933530209592649981786795, 19908684714827237072083316677076, 19908835933793469141899773496623⟩ := by decide +kernel
  have h6 : Step 441841424 ⟨441838368881442526752170138766199306774, 441842777073923512270658005185274234243, 19906314331086982089312709386041, 19906465550053214159129166205076⟩ 442890000 ⟨442889802936074884042891856173979988979, 442894220093415933530209592649981786795, 19908684714827237072083316677076, 19908835933793469141899773496623⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 442890001 12 128 ⟨442889802936074884042891856173979988979, 442894220093415933530209592649981786795, 19908684714827237072083316677076, 19908835933793469141899773496623⟩ = some ⟨443937588934469554837300021106690252520, 443942015022204175422385732028231639987, 19911049493132828766382895017481, 19911200712099060836199351837540⟩ := by decide +kernel
  have h7 : Step 442890000 ⟨442889802936074884042891856173979988979, 442894220093415933530209592649981786795, 19908684714827237072083316677076, 19908835933793469141899773496623⟩ 443938576 ⟨443937588934469554837300021106690252520, 443942015022204175422385732028231639987, 19911049493132828766382895017481, 19911200712099060836199351837540⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 443938577 12 128 ⟨443937588934469554837300021106690252520, 443942015022204175422385732028231639987, 19911049493132828766382895017481, 19911200712099060836199351837540⟩ = some ⟨444986733933783868484099212445350599352, 444991168960134034449261586599692436484, 19913408692452457081854366392603, 19913559911418689151670823213174⟩ := by decide +kernel
  have h8 : Step 443938576 ⟨443937588934469554837300021106690252520, 443942015022204175422385732028231639987, 19911049493132828766382895017481, 19911200712099060836199351837540⟩ 444987152 ⟨444986733933783868484099212445350599352, 444991168960134034449261586599692436484, 19913408692452457081854366392603, 19913559911418689151670823213174⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 444987153 12 128 ⟨444986733933783868484099212445350599352, 444991168960134034449261586599692436484, 19913408692452457081854366392603, 19913559911418689151670823213174⟩ = some ⟨446031751364244373087322277472318655361, 446036195290712703527287881448431126287, 19915762339048068990778100080612, 19915913558014301060594556901695⟩ := by decide +kernel
  have h9 : Step 444987152 ⟨444986733933783868484099212445350599352, 444991168960134034449261586599692436484, 19913408692452457081854366392603, 19913559911418689151670823213174⟩ 446035728 ⟨446031751364244373087322277472318655361, 446036195290712703527287881448431126287, 19915762339048068990778100080612, 19915913558014301060594556901695⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 446035729 12 128 ⟨446031751364244373087322277472318655361, 446036195290712703527287881448431126287, 19915762339048068990778100080612, 19915913558014301060594556901695⟩ = some ⟨447081841360174045910460141787832116491, 447086294226634238151077096972248527146, 19918110458996612604505443832869, 19918261677962844674321900654464⟩ := by decide +kernel
  have h10 : Step 446035728 ⟨446031751364244373087322277472318655361, 446036195290712703527287881448431126287, 19915762339048068990778100080612, 19915913558014301060594556901695⟩ 447084304 ⟨447081841360174045910460141787832116491, 447086294226634238151077096972248527146, 19918110458996612604505443832869, 19918261677962844674321900654464⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 447084305 12 128 ⟨447081841360174045910460141787832116491, 447086294226634238151077096972248527146, 19918110458996612604505443832869, 19918261677962844674321900654464⟩ = some ⟨448133140771868064491033693796388440941, 448137602585290318857269967905431293821, 19920453078191770704179327295670, 19920604297158002773995784117777⟩ := by decide +kernel
  have h11 : Step 447084304 ⟨447081841360174045910460141787832116491, 447086294226634238151077096972248527146, 19918110458996612604505443832869, 19918261677962844674321900654464⟩ 448132880 ⟨448133140771868064491033693796388440941, 448137602585290318857269967905431293821, 19920453078191770704179327295670, 19920604297158002773995784117777⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 448132881 12 128 ⟨448133140771868064491033693796388440941, 448137602585290318857269967905431293821, 19920453078191770704179327295670, 19920604297158002773995784117777⟩ = some ⟨449179762540077812162378568046373718195, 449184233257360990102418966665602218281, 19922790222345674013852488178895, 19922941441311906083668945001514⟩ := by decide +kernel
  have h12 : Step 448132880 ⟨448133140771868064491033693796388440941, 448137602585290318857269967905431293821, 19920453078191770704179327295670, 19920604297158002773995784117777⟩ 449181456 ⟨449179762540077812162378568046373718195, 449184233257360990102418966665602218281, 19922790222345674013852488178895, 19922941441311906083668945001514⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 449181457 12 128 ⟨449179762540077812162378568046373718195, 449184233257360990102418966665602218281, 19922790222345674013852488178895, 19922941441311906083668945001514⟩ = some ⟨450227154327558621432118852133930443839, 450231633951975439722223297330849920071, 19925121916990594499411355828279, 19925273135956826569227812651410⟩ := by decide +kernel
  have h13 : Step 449181456 ⟨449179762540077812162378568046373718195, 449184233257360990102418966665602218281, 19922790222345674013852488178895, 19922941441311906083668945001514⟩ 450230032 ⟨450227154327558621432118852133930443839, 450231633951975439722223297330849920071, 19925121916990594499411355828279, 19925273135956826569227812651410⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 450230033 12 128 ⟨450227154327558621432118852133930443839, 450231633951975439722223297330849920071, 19925121916990594499411355828279, 19925273135956826569227812651410⟩ = some ⟨451276671307303663844322728227942839513, 451281159853647375697418890886335170894, 19927448187480618972098625919008, 19927599406446851041915082742651⟩ := by decide +kernel
  have h14 : Step 450230032 ⟨450227154327558621432118852133930443839, 450231633951975439722223297330849920071, 19925121916990594499411355828279, 19925273135956826569227812651410⟩ 451278608 ⟨451276671307303663844322728227942839513, 451281159853647375697418890886335170894, 19927448187480618972098625919008, 19927599406446851041915082742651⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 451278609 12 128 ⟨451276671307303663844322728227942839513, 451281159853647375697418890886335170894, 19927448187480618972098625919008, 19927599406446851041915082742651⟩ = some ⟨452325762551822846465849985956729680889, 452330260013216201799619618443281113761, 19929769058993303270898245954085, 19929920277959535340714702778240⟩ := by decide +kernel
  have h15 : Step 451278608 ⟨451276671307303663844322728227942839513, 451281159853647375697418890886335170894, 19927448187480618972098625919008, 19927599406446851041915082742651⟩ 452327184 ⟨452325762551822846465849985956729680889, 452330260013216201799619618443281113761, 19929769058993303270898245954085, 19929920277959535340714702778240⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 452327185 12 128 ⟨452325762551822846465849985956729680889, 452330260013216201799619618443281113761, 19929769058993303270898245954085, 19929920277959535340714702778240⟩ = some ⟨453373222024749206484544456823816583039, 453377728384080827834544094937666545776, 19932084556531307293601118443350, 19932235775497539363417575268017⟩ := by decide +kernel
  have h16 : Step 452327184 ⟨452325762551822846465849985956729680889, 452330260013216201799619618443281113761, 19929769058993303270898245954085, 19929920277959535340714702778240⟩ 453375760 ⟨453373222024749206484544456823816583039, 453377728384080827834544094937666545776, 19932084556531307293601118443350, 19932235775497539363417575268017⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 453375761 12 128 ⟨453373222024749206484544456823816583039, 453377728384080827834544094937666545776, 19932084556531307293601118443350, 19932235775497539363417575268017⟩ = some ⟨454421091977350381920833962457273032667, 454425607234880228121119254905416790072, 19934394704924011142006572633434, 19934545923890243211823029458613⟩ := by decide +kernel
  have h17 : Step 453375760 ⟨453373222024749206484544456823816583039, 453377728384080827834544094937666545776, 19932084556531307293601118443350, 19932235775497539363417575268017⟩ 454424336 ⟨454421091977350381920833962457273032667, 454425607234880228121119254905416790072, 19934394704924011142006572633434, 19934545923890243211823029458613⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 454424337 12 128 ⟨454421091977350381920833962457273032667, 454425607234880228121119254905416790072, 19934394704924011142006572633434, 19934545923890243211823029458613⟩ = some ⟨455472648501622113853249246245764683561, 455477172685424249433669347834634322626, 19936699528829112642431852234550, 19936850747795344712248309060241⟩ := by decide +kernel
  have h18 : Step 454424336 ⟨454421091977350381920833962457273032667, 454425607234880228121119254905416790072, 19934394704924011142006572633434, 19934545923890243211823029458613⟩ 455472912 ⟨455472648501622113853249246245764683561, 455477172685424249433669347834634322626, 19936699528829112642431852234550, 19936850747795344712248309060241⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 455472913 12 128 ⟨455472648501622113853249246245764683561, 455477172685424249433669347834634322626, 19936699528829112642431852234550, 19936850747795344712248309060241⟩ = some ⟨456523921094842296316823736744575442095, 456528454199291911254990528967723097249, 19938999052734206498497850717702, 19939150271700438568314307543905⟩ := by decide +kernel
  have h19 : Step 455472912 ⟨455472648501622113853249246245764683561, 455477172685424249433669347834634322626, 19936699528829112642431852234550, 19936850747795344712248309060241⟩ 456521488 ⟨456523921094842296316823736744575442095, 456528454199291911254990528967723097249, 19938999052734206498497850717702, 19939150271700438568314307543905⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension17 : Step 456521488 ⟨456523921094842296316823736744575442095, 456528454199291911254990528967723097249, 19938999052734206498497850717702, 19939150271700438568314307543905⟩ 477493008 ⟨477490183850823620750237625825190101912, 477494894212548377058077668689861133047, 19983912799494769838678135686723, 19984064018461001908494592523166⟩ := by
  have c0 : checkSegKShared 47 50 456521489 12 128 ⟨456523921094842296316823736744575442095, 456528454199291911254990528967723097249, 19938999052734206498497850717702, 19939150271700438568314307543905⟩ = some ⟨457569432204123967361087937397307247172, 457573974177155256992361395411287016604, 19941293300958345329032470604287, 19941444519924577398848927431002⟩ := by decide +kernel
  have h0 : Step 456521488 ⟨456523921094842296316823736744575442095, 456528454199291911254990528967723097249, 19938999052734206498497850717702, 19939150271700438568314307543905⟩ 457570064 ⟨457569432204123967361087937397307247172, 457573974177155256992361395411287016604, 19941293300958345329032470604287, 19941444519924577398848927431002⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 457570065 12 128 ⟨457569432204123967361087937397307247172, 457573974177155256992361395411287016604, 19941293300958345329032470604287, 19941444519924577398848927431002⟩ = some ⟨458615731635502671902465548110888577738, 458620282480627674032762256061350357079, 19943582297653582839881699148138, 19943733516619814909698155975365⟩ := by decide +kernel
  have h1 : Step 457570064 ⟨457569432204123967361087937397307247172, 457573974177155256992361395411287016604, 19941293300958345329032470604287, 19941444519924577398848927431002⟩ 458618640 ⟨458615731635502671902465548110888577738, 458620282480627674032762256061350357079, 19943582297653582839881699148138, 19943733516619814909698155975365⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 458618641 12 128 ⟨458615731635502671902465548110888577738, 458620282480627674032762256061350357079, 19943582297653582839881699148138, 19943733516619814909698155975365⟩ = some ⟨459666479071100579713070105591451984916, 459671038822862030048142239194291749240, 19945866066806499374441226627332, 19946017285772731444257683455071⟩ := by decide +kernel
  have h2 : Step 458618640 ⟨458615731635502671902465548110888577738, 458620282480627674032762256061350357079, 19943582297653582839881699148138, 19943733516619814909698155975365⟩ 459667216 ⟨459666479071100579713070105591451984916, 459671038822862030048142239194291749240, 19945866066806499374441226627332, 19946017285772731444257683455071⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 459667217 12 128 ⟨459666479071100579713070105591451984916, 459671038822862030048142239194291749240, 19945866066806499374441226627332, 19946017285772731444257683455071⟩ = some ⟨460712659267507128689912179193111200335, 460717227884041255750965668109235873908, 19948144632239710083816667224597, 19948295851205942153633124052848⟩ := by decide +kernel
  have h3 : Step 459667216 ⟨459666479071100579713070105591451984916, 459671038822862030048142239194291749240, 19945866066806499374441226627332, 19946017285772731444257683455071⟩ 460715792 ⟨460712659267507128689912179193111200335, 460717227884041255750965668109235873908, 19948144632239710083816667224597, 19948295851205942153633124052848⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 460715793 12 128 ⟨460712659267507128689912179193111200335, 460717227884041255750965668109235873908, 19948144632239710083816667224597, 19948295851205942153633124052848⟩ = some ⟨461759327714040249237303667280831802006, 461763905196353899053573361014020456353, 19950418017613355953686692790844, 19950569236579588023503149619607⟩ := by decide +kernel
  have h4 : Step 460715792 ⟨460712659267507128689912179193111200335, 460717227884041255750965668109235873908, 19948144632239710083816667224597, 19948295851205942153633124052848⟩ 461764368 ⟨461759327714040249237303667280831802006, 461763905196353899053573361014020456353, 19950418017613355953686692790844, 19950569236579588023503149619607⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 461764369 12 128 ⟨461759327714040249237303667280831802006, 461763905196353899053573361014020456353, 19950418017613355953686692790844, 19950569236579588023503149619607⟩ = some ⟨462812157373421630820644855264540546666, 462816743770560283831920363230853957070, 19952686246426577921179206915763, 19952837465392809990995663745038⟩ := by decide +kernel
  have h5 : Step 461764368 ⟨461759327714040249237303667280831802006, 461763905196353899053573361014020456353, 19950418017613355953686692790844, 19950569236579588023503149619607⟩ 462812944 ⟨462812157373421630820644855264540546666, 462816743770560283831920363230853957070, 19952686246426577921179206915763, 19952837465392809990995663745038⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 462812945 12 128 ⟨462812157373421630820644855264540546666, 462816743770560283831920363230853957070, 19952686246426577921179206915763, 19952837465392809990995663745038⟩ = some ⟨463862206675123759961130748557307959734, 463866801960423816193696806506933618952, 19954949342018974311374653738131, 19955100560985206381191110567918⟩ := by decide +kernel
  have h6 : Step 462812944 ⟨462812157373421630820644855264540546666, 462816743770560283831920363230853957070, 19952686246426577921179206915763, 19952837465392809990995663745038⟩ 463861520 ⟨463862206675123759961130748557307959734, 463866801960423816193696806506933618952, 19954949342018974311374653738131, 19955100560985206381191110567918⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 463861521 12 128 ⟨463862206675123759961130748557307959734, 463866801960423816193696806506933618952, 19954949342018974311374653738131, 19955100560985206381191110567918⟩ = some ⟨464909381512955469673537367288543984638, 464913985658987373404082804522332612419, 19957207327572041819421287881005, 19957358546538273889237744711304⟩ := by decide +kernel
  have h7 : Step 463861520 ⟨463862206675123759961130748557307959734, 463866801960423816193696806506933618952, 19954949342018974311374653738131, 19955100560985206381191110567918⟩ 464910096 ⟨464909381512955469673537367288543984638, 464913985658987373404082804522332612419, 19957207327572041819421287881005, 19957358546538273889237744711304⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 464910097 12 128 ⟨464909381512955469673537367288543984638, 464913985658987373404082804522332612419, 19957207327572041819421287881005, 19957358546538273889237744711304⟩ = some ⟨465958520847566607664753331478393995758, 465963133867860771361643246255186340245, 19959460226110600260683375052577, 19959611445076832330499831883388⟩ := by decide +kernel
  have h8 : Step 464910096 ⟨464909381512955469673537367288543984638, 464913985658987373404082804522332612419, 19957207327572041819421287881005, 19957358546538273889237744711304⟩ 465958672 ⟨465958520847566607664753331478393995758, 465963133867860771361643246255186340245, 19959460226110600260683375052577, 19959611445076832330499831883388⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 465958673 12 128 ⟨465958520847566607664753331478393995758, 465963133867860771361643246255186340245, 19959460226110600260683375052577, 19959611445076832330499831883388⟩ = some ⟨467009405287450602308174647841194309233, 467014027193682476603354188012903494041, 19961708060504201307843523908546, 19961859279470433377659980739869⟩ := by decide +kernel
  have h9 : Step 465958672 ⟨465958520847566607664753331478393995758, 465963133867860771361643246255186340245, 19959460226110600260683375052577, 19959611445076832330499831883388⟩ 467007248 ⟨467009405287450602308174647841194309233, 467014027193682476603354188012903494041, 19961708060504201307843523908546, 19961859279470433377659980739869⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 467007249 12 128 ⟨467009405287450602308174647841194309233, 467014027193682476603354188012903494041, 19961708060504201307843523908546, 19961859279470433377659980739869⟩ = some ⟨468058681193010987622823697704682342372, 468063311968510235369668735918017893987, 19963950853468521430443375096197, 19964102072434753500259831928032⟩ := by decide +kernel
  have h10 : Step 467007248 ⟨467009405287450602308174647841194309233, 467014027193682476603354188012903494041, 19961708060504201307843523908546, 19961859279470433377659980739869⟩ 468055824 ⟨468058681193010987622823697704682342372, 468063311968510235369668735918017893987, 19963950853468521430443375096197, 19964102072434753500259831928032⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 468055825 12 128 ⟨468058681193010987622823697704682342372, 468063311968510235369668735918017893987, 19963950853468521430443375096197, 19964102072434753500259831928032⟩ = some ⟨469106567409403619184297922783601692656, 469111207039373753555322326174587060727, 19966188627566739248971428315914, 19966339846532971318787885148261⟩ := by decide +kernel
  have h11 : Step 468055824 ⟨468058681193010987622823697704682342372, 468063311968510235369668735918017893987, 19963950853468521430443375096197, 19964102072434753500259831928032⟩ 469104400 ⟨469106567409403619184297922783601692656, 469111207039373753555322326174587060727, 19966188627566739248971428315914, 19966339846532971318787885148261⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 469104401 12 128 ⟨469106567409403619184297922783601692656, 469111207039373753555322326174587060727, 19966188627566739248971428315914, 19966339846532971318787885148261⟩ = some ⟨470153822248328818839243193401378532116, 470158470724394914749851476466732010753, 19968421405210897512291636299999, 19968572624177129582108093132858⟩ := by decide +kernel
  have h12 : Step 469104400 ⟨469106567409403619184297922783601692656, 469111207039373753555322326174587060727, 19966188627566739248971428315914, 19966339846532971318787885148261⟩ 470152976 ⟨470153822248328818839243193401378532116, 470158470724394914749851476466732010753, 19968421405210897512291636299999, 19968572624177129582108093132858⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 470152977 12 128 ⟨470153822248328818839243193401378532116, 470158470724394914749851476466732010753, 19968421405210897512291636299999, 19968572624177129582108093132858⟩ = some ⟨471202971262135647112104471324363472172, 471207628597268575406516177067585257443, 19970649208663249903950326926036, 19970800427629481973766783759407⟩ := by decide +kernel
  have h13 : Step 470152976 ⟨470153822248328818839243193401378532116, 470158470724394914749851476466732010753, 19968421405210897512291636299999, 19968572624177129582108093132858⟩ 471201552 ⟨471202971262135647112104471324363472172, 471207628597268575406516177067585257443, 19970649208663249903950326926036, 19970800427629481973766783759407⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 471201553 12 128 ⟨471202971262135647112104471324363472172, 471207628597268575406516177067585257443, 19970649208663249903950326926036, 19970800427629481973766783759407⟩ = some ⟨472252846355360857611039676558583214145, 472257512552669415910216230568031568341, 19972872060037592879700849228254, 19973023279003824949517306062137⟩ := by decide +kernel
  have h14 : Step 471201552 ⟨471202971262135647112104471324363472172, 471207628597268575406516177067585257443, 19970649208663249903950326926036, 19970800427629481973766783759407⟩ 472250128 ⟨472252846355360857611039676558583214145, 472257512552669415910216230568031568341, 19972872060037592879700849228254, 19973023279003824949517306062137⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 472250129 12 128 ⟨472252846355360857611039676558583214145, 472257512552669415910216230568031568341, 19972872060037592879700849228254, 19973023279003824949517306062137⟩ = some ⟨473297215528579408868295951529804090465, 473301890538592489563928725283132737002, 19975089981300582735443920037435, 19975241200266814805260376871830⟩ := by decide +kernel
  have h15 : Step 472250128 ⟨472252846355360857611039676558583214145, 472257512552669415910216230568031568341, 19972872060037592879700849228254, 19973023279003824949517306062137⟩ 473298704 ⟨473297215528579408868295951529804090465, 473301890538592489563928725283132737002, 19975089981300582735443920037435, 19975241200266814805260376871830⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 473298705 12 128 ⟨473297215528579408868295951529804090465, 473301890538592489563928725283132737002, 19975089981300582735443920037435, 19975241200266814805260376871830⟩ = some ⟨474345036492190740356622850898387101142, 474349720341045486144247461369311604622, 19977302994273038101695845139604, 19977454213239270171512301974511⟩ := by decide +kernel
  have h16 : Step 473298704 ⟨473297215528579408868295951529804090465, 473301890538592489563928725283132737002, 19975089981300582735443920037435, 19975241200266814805260376871830⟩ 474347280 ⟨474345036492190740356622850898387101142, 474349720341045486144247461369311604622, 19977302994273038101695845139604, 19977454213239270171512301974511⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 474347281 12 128 ⟨474345036492190740356622850898387101142, 474349720341045486144247461369311604622, 19977302994273038101695845139604, 19977454213239270171512301974511⟩ = some ⟨475388658084687558013830639757009290518, 475393350733991784482427871868324484008, 19979511120631228057665496922483, 19979662339597460127481953757902⟩ := by decide +kernel
  have h17 : Step 474347280 ⟨474345036492190740356622850898387101142, 474349720341045486144247461369311604622, 19977302994273038101695845139604, 19977454213239270171512301974511⟩ 475395856 ⟨475388658084687558013830639757009290518, 475393350733991784482427871868324484008, 19979511120631228057665496922483, 19979662339597460127481953757902⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 475395857 12 128 ⟨475388658084687558013830639757009290518, 475393350733991784482427871868324484008, 19979511120631228057665496922483, 19979662339597460127481953757902⟩ = some ⟨476439637801789642400959004758663741844, 476444339310615588496373220466566351886, 19981714381908146055043068557603, 19981865600874378124859525393534⟩ := by decide +kernel
  have h18 : Step 475395856 ⟨475388658084687558013830639757009290518, 475393350733991784482427871868324484008, 19979511120631228057665496922483, 19979662339597460127481953757902⟩ 476444432 ⟨476439637801789642400959004758663741844, 476444339310615588496373220466566351886, 19981714381908146055043068557603, 19981865600874378124859525393534⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 476444433 12 128 ⟨476439637801789642400959004758663741844, 476444339310615588496373220466566351886, 19981714381908146055043068557603, 19981865600874378124859525393534⟩ = some ⟨477490183850823620750237625825190101912, 477494894212548377058077668689861133047, 19983912799494769838678135686723, 19984064018461001908494592523166⟩ := by decide +kernel
  have h19 : Step 476444432 ⟨476439637801789642400959004758663741844, 476444339310615588496373220466566351886, 19981714381908146055043068557603, 19981865600874378124859525393534⟩ 477493008 ⟨477490183850823620750237625825190101912, 477494894212548377058077668689861133047, 19983912799494769838678135686723, 19984064018461001908494592523166⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension18 : Step 477493008 ⟨477490183850823620750237625825190101912, 477494894212548377058077668689861133047, 19983912799494769838678135686723, 19984064018461001908494592523166⟩ 498464528 ⟨498469094392374030040364943082493661557, 498473980937950173529526888403184279149, 20026895712010793570851702008558, 20027046930977025640668158855241⟩ := by
  have c0 : checkSegKShared 47 50 477493009 12 128 ⟨477490183850823620750237625825190101912, 477494894212548377058077668689861133047, 19983912799494769838678135686723, 19984064018461001908494592523166⟩ = some ⟨478541344847993118657958729998170993250, 478546064064847092083010119352352166147, 19986106394641307548450406378132, 19986257613607539618266863215087⟩ := by decide +kernel
  have h0 : Step 477493008 ⟨477490183850823620750237625825190101912, 477494894212548377058077668689861133047, 19983912799494769838678135686723, 19984064018461001908494592523166⟩ 478541584 ⟨478541344847993118657958729998170993250, 478546064064847092083010119352352166147, 19986106394641307548450406378132, 19986257613607539618266863215087⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 478541585 12 128 ⟨478541344847993118657958729998170993250, 478546064064847092083010119352352166147, 19986106394641307548450406378132, 19986257613607539618266863215087⟩ = some ⟨479593350791243742432937367328115195128, 479598078867394858830767003633021940452, 19988295188458430183812717454877, 19988446407424662253629174292344⟩ := by decide +kernel
  have h1 : Step 478541584 ⟨478541344847993118657958729998170993250, 478546064064847092083010119352352166147, 19986106394641307548450406378132, 19986257613607539618266863215087⟩ 479590160 ⟨479593350791243742432937367328115195128, 479598078867394858830767003633021940452, 19988295188458430183812717454877, 19988446407424662253629174292344⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  have c2 : checkSegKShared 47 50 479590161 12 128 ⟨479593350791243742432937367328115195128, 479598078867394858830767003633021940452, 19988295188458430183812717454877, 19988446407424662253629174292344⟩ = some ⟨480641843587921280918999844451047090286, 480646580490863372477148552033913065696, 19990479201918490609711350925593, 19990630420884722679527807763572⟩ := by decide +kernel
  have h2 : Step 479590160 ⟨479593350791243742432937367328115195128, 479598078867394858830767003633021940452, 19988295188458430183812717454877, 19988446407424662253629174292344⟩ 480638736 ⟨480641843587921280918999844451047090286, 480646580490863372477148552033913065696, 19990479201918490609711350925593, 19990630420884722679527807763572⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c2) rfl rfl (by decide)
  have c3 : checkSegKShared 47 50 480638737 12 128 ⟨480641843587921280918999844451047090286, 480646580490863372477148552033913065696, 19990479201918490609711350925593, 19990630420884722679527807763572⟩ = some ⟨481690670847035693778862592981544903300, 481695416576666981943911884931844060364, 19992658455856729279862630479732, 19992809674822961349679087318223⟩ := by decide +kernel
  have h3 : Step 480638736 ⟨480641843587921280918999844451047090286, 480646580490863372477148552033913065696, 19990479201918490609711350925593, 19990630420884722679527807763572⟩ 481687312 ⟨481690670847035693778862592981544903300, 481695416576666981943911884931844060364, 19992658455856729279862630479732, 19992809674822961349679087318223⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c3) rfl rfl (by decide)
  have c4 : checkSegKShared 47 50 481687313 12 128 ⟨481690670847035693778862592981544903300, 481695416576666981943911884931844060364, 19992658455856729279862630479732, 19992809674822961349679087318223⟩ = some ⟨482737373015691406000903709799551104793, 482742127551230355043633128971694149315, 19994832970972466850686068196265, 19994984189938698920502525035268⟩ := by decide +kernel
  have h4 : Step 481687312 ⟨481690670847035693778862592981544903300, 481695416576666981943911884931844060364, 19992658455856729279862630479732, 19992809674822961349679087318223⟩ 482735888 ⟨482737373015691406000903709799551104793, 482742127551230355043633128971694149315, 19994832970972466850686068196265, 19994984189938698920502525035268⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c4) rfl rfl (by decide)
  have c5 : checkSegKShared 47 50 482735889 12 128 ⟨482737373015691406000903709799551104793, 482742127551230355043633128971694149315, 19994832970972466850686068196265, 19994984189938698920502525035268⟩ = some ⟨483787298237270170211815919098624730895, 483792061602938011990289945520603159627, 19997002767830283856562139650968, 19997153986796515926378596490483⟩ := by decide +kernel
  have h5 : Step 482735888 ⟨482737373015691406000903709799551104793, 482742127551230355043633128971694149315, 19994832970972466850686068196265, 19994984189938698920502525035268⟩ 483784464 ⟨483787298237270170211815919098624730895, 483792061602938011990289945520603159627, 19997002767830283856562139650968, 19997153986796515926378596490483⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c5) rfl rfl (by decide)
  have c6 : checkSegKShared 47 50 483784465 12 128 ⟨483787298237270170211815919098624730895, 483792061602938011990289945520603159627, 19997002767830283856562139650968, 19997153986796515926378596490483⟩ = some ⟨484837147374248235170034207726462329103, 484841919566519074482470207752941856678, 19999167866861187614496165437902, 19999319085827419684312622277929⟩ := by decide +kernel
  have h6 : Step 483784464 ⟨483787298237270170211815919098624730895, 483792061602938011990289945520603159627, 19997002767830283856562139650968, 19997153986796515926378596490483⟩ 484833040 ⟨484837147374248235170034207726462329103, 484841919566519074482470207752941856678, 19999167866861187614496165437902, 19999319085827419684312622277929⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c6) rfl rfl (by decide)
  have c7 : checkSegKShared 47 50 484833041 12 128 ⟨484837147374248235170034207726462329103, 484841919566519074482470207752941856678, 19999167866861187614496165437902, 19999319085827419684312622277929⟩ = some ⟨485884700118962313488664982130864329964, 485889481115660381951454249809915244423, 20001328288363766523727882264470, 20001479507329998593544339105009⟩ := by decide +kernel
  have h7 : Step 484833040 ⟨484837147374248235170034207726462329103, 484841919566519074482470207752941856678, 19999167866861187614496165437902, 19999319085827419684312622277929⟩ 485881616 ⟨485884700118962313488664982130864329964, 485889481115660381951454249809915244423, 20001328288363766523727882264470, 20001479507329998593544339105009⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c7) rfl rfl (by decide)
  have c8 : checkSegKShared 47 50 485881617 12 128 ⟨485884700118962313488664982130864329964, 485889481115660381951454249809915244423, 20001328288363766523727882264470, 20001479507329998593544339105009⟩ = some ⟨486932945778243076771947946878403484506, 486937735582339580469169431899652875018, 20003484052505331923328229866647, 20003635271471563993144686707698⟩ := by decide +kernel
  have h8 : Step 485881616 ⟨485884700118962313488664982130864329964, 485889481115660381951454249809915244423, 20001328288363766523727882264470, 20001479507329998593544339105009⟩ 486930192 ⟨486932945778243076771947946878403484506, 486937735582339580469169431899652875018, 20003484052505331923328229866647, 20003635271471563993144686707698⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c8) rfl rfl (by decide)
  have c9 : checkSegKShared 47 50 486930193 12 128 ⟨486932945778243076771947946878403484506, 486937735582339580469169431899652875018, 20003484052505331923328229866647, 20003635271471563993144686707698⟩ = some ⟨487982201301985669428023048477646943703, 487986999919112747832446666172149576093, 20005635179323047668369812309926, 20005786398289279738186269151489⟩ := by decide +kernel
  have h9 : Step 486930192 ⟨486932945778243076771947946878403484506, 486937735582339580469169431899652875018, 20003484052505331923328229866647, 20003635271471563993144686707698⟩ 487978768 ⟨487982201301985669428023048477646943703, 487986999919112747832446666172149576093, 20005635179323047668369812309926, 20005786398289279738186269151489⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c9) rfl rfl (by decide)
  have c10 : checkSegKShared 47 50 487978769 12 128 ⟨487982201301985669428023048477646943703, 487986999919112747832446666172149576093, 20005635179323047668369812309926, 20005786398289279738186269151489⟩ = some ⟨489026050916070937257546953676668192865, 489030858298001385517933310168108785645, 20007781688725047582844583297929, 20007932907691279652661040140004⟩ := by decide +kernel
  have h10 : Step 487978768 ⟨487982201301985669428023048477646943703, 487986999919112747832446666172149576093, 20005635179323047668369812309926, 20005786398289279738186269151489⟩ 489027344 ⟨489026050916070937257546953676668192865, 489030858298001385517933310168108785645, 20007781688725047582844583297929, 20007932907691279652661040140004⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c10) rfl rfl (by decide)
  have c11 : checkSegKShared 47 50 489027345 12 128 ⟨489026050916070937257546953676668192865, 489030858298001385517933310168108785645, 20007781688725047582844583297929, 20007932907691279652661040140004⟩ = some ⟨490078826294265373103754133517466258828, 490083642513108377618467593073342868128, 20009923600491540945130742199515, 20010074819457773014947199042102⟩ := by decide +kernel
  have h11 : Step 489027344 ⟨489026050916070937257546953676668192865, 489030858298001385517933310168108785645, 20007781688725047582844583297929, 20007932907691279652661040140004⟩ 490075920 ⟨490078826294265373103754133517466258828, 490083642513108377618467593073342868128, 20009923600491540945130742199515, 20010074819457773014947199042102⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c11) rfl rfl (by decide)
  have c12 : checkSegKShared 47 50 490075921 12 128 ⟨490078826294265373103754133517466258828, 490083642513108377618467593073342868128, 20009923600491540945130742199515, 20010074819457773014947199042102⟩ = some ⟨491127061739751761317137972549108775432, 491131886754584110171865599667407166521, 20012060934275906159479815290647, 20012212153242138229296272133746⟩ := by decide +kernel
  have h12 : Step 490075920 ⟨490078826294265373103754133517466258828, 490083642513108377618467593073342868128, 20009923600491540945130742199515, 20010074819457773014947199042102⟩ 491124496 ⟨491127061739751761317137972549108775432, 491131886754584110171865599667407166521, 20012060934275906159479815290647, 20012212153242138229296272133746⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c12) rfl rfl (by decide)
  have c13 : checkSegKShared 47 50 491124497 12 128 ⟨491127061739751761317137972549108775432, 491131886754584110171865599667407166521, 20012060934275906159479815290647, 20012212153242138229296272133746⟩ = some ⟨492174258219002433728738324065450343748, 492179092018306331700011780532010502025, 20014193709605772764703656817497, 20014344928572004834520113661108⟩ := by decide +kernel
  have h13 : Step 491124496 ⟨491127061739751761317137972549108775432, 491131886754584110171865599667407166521, 20012060934275906159479815290647, 20012212153242138229296272133746⟩ 492173072 ⟨492174258219002433728738324065450343748, 492179092018306331700011780532010502025, 20014193709605772764703656817497, 20014344928572004834520113661108⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c13) rfl rfl (by decide)
  have c14 : checkSegKShared 47 50 492173073 12 128 ⟨492174258219002433728738324065450343748, 492179092018306331700011780532010502025, 20014193709605772764703656817497, 20014344928572004834520113661108⟩ = some ⟨493221781308983088669382774461101270887, 493226623892707907992232800345540530430, 20016321945884091928988875115405, 20016473164850323998805331959528⟩ := by decide +kernel
  have h14 : Step 492173072 ⟨492174258219002433728738324065450343748, 492179092018306331700011780532010502025, 20014193709605772764703656817497, 20014344928572004834520113661108⟩ 493221648 ⟨493221781308983088669382774461101270887, 493226623892707907992232800345540530430, 20016321945884091928988875115405, 20016473164850323998805331959528⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c14) rfl rfl (by decide)
  have c15 : checkSegKShared 47 50 493221649 12 128 ⟨493221781308983088669382774461101270887, 493226623892707907992232800345540530430, 20016321945884091928988875115405, 20016473164850323998805331959528⟩ = some ⟨494270841905508535094473245904520190120, 494275693283762707545905520766966463083, 20018445662390195577552224535717, 20018596881356427647368681380352⟩ := by decide +kernel
  have h15 : Step 493221648 ⟨493221781308983088669382774461101270887, 493226623892707907992232800345540530430, 20016321945884091928988875115405, 20016473164850323998805331959528⟩ 494270224 ⟨494270841905508535094473245904520190120, 494275693283762707545905520766966463083, 20018445662390195577552224535717, 20018596881356427647368681380352⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c15) rfl rfl (by decide)
  have c16 : checkSegKShared 47 50 494270225 12 128 ⟨494270841905508535094473245904520190120, 494275693283762707545905520766966463083, 20018445662390195577552224535717, 20018596881356427647368681380352⟩ = some ⟨495322135845668117667220536621204921098, 495326996034391547991654468252181852191, 20020564878280844297674074513432, 20020716097247076367490531358579⟩ := by decide +kernel
  have h16 : Step 494270224 ⟨494270841905508535094473245904520190120, 494275693283762707545905520766966463083, 20018445662390195577552224535717, 20018596881356427647368681380352⟩ 495318800 ⟨495322135845668117667220536621204921098, 495326996034391547991654468252181852191, 20020564878280844297674074513432, 20020716097247076367490531358579⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c16) rfl rfl (by decide)
  have c17 : checkSegKShared 47 50 495318801 12 128 ⟨495322135845668117667220536621204921098, 495326996034391547991654468252181852191, 20020564878280844297674074513432, 20020716097247076367490531358579⟩ = some ⟨496371218366582709088066692744780018811, 496376087344480264328160908520840686891, 20022679612591264163507458360211, 20022830831557496233323915205870⟩ := by decide +kernel
  have h17 : Step 495318800 ⟨495322135845668117667220536621204921098, 495326996034391547991654468252181852191, 20020564878280844297674074513432, 20020716097247076367490531358579⟩ 496367376 ⟨496371218366582709088066692744780018811, 496376087344480264328160908520840686891, 20022679612591264163507458360211, 20022830831557496233323915205870⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c17) rfl rfl (by decide)
  have c18 : checkSegKShared 47 50 496367377 12 128 ⟨496371218366582709088066692744780018811, 496376087344480264328160908520840686891, 20022679612591264163507458360211, 20022830831557496233323915205870⟩ = some ⟨497421803269641996446343593636615197474, 497426681046541690059206980428597304143, 20024789884236172620956716971934, 20024941103202404690773173818105⟩ := by decide +kernel
  have h18 : Step 496367376 ⟨496371218366582709088066692744780018811, 496376087344480264328160908520840686891, 20022679612591264163507458360211, 20022830831557496233323915205870⟩ 497415952 ⟨497421803269641996446343593636615197474, 497426681046541690059206980428597304143, 20024789884236172620956716971934, 20024941103202404690773173818105⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c18) rfl rfl (by decide)
  have c19 : checkSegKShared 47 50 497415953 12 128 ⟨497421803269641996446343593636615197474, 497426681046541690059206980428597304143, 20024789884236172620956716971934, 20024941103202404690773173818105⟩ = some ⟨498469094392374030040364943082493661557, 498473980937950173529526888403184279149, 20026895712010793570851702008558, 20027046930977025640668158855241⟩ := by decide +kernel
  have h19 : Step 497415952 ⟨497421803269641996446343593636615197474, 497426681046541690059206980428597304143, 20024789884236172620956716971934, 20024941103202404690773173818105⟩ 498464528 ⟨498469094392374030040364943082493661557, 498473980937950173529526888403184279149, 20026895712010793570851702008558, 20027046930977025640668158855241⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c19) rfl rfl (by decide)
  exact ((((h0.comp h1).comp (h2.comp (h3.comp h4))).comp ((h5.comp h6).comp (h7.comp (h8.comp h9)))).comp (((h10.comp h11).comp (h12.comp (h13.comp h14))).comp ((h15.comp h16).comp (h17.comp (h18.comp h19)))))

set_option maxHeartbeats 40000000 in
private theorem extension19 : Step 498464528 ⟨498469094392374030040364943082493661557, 498473980937950173529526888403184279149, 20026895712010793570851702008558, 20027046930977025640668158855241⟩ 500000528 ⟨500003372132706944963722444541435988728, 500008271319841487127767160945108100367, 20029972437034765022875603059453, 20030123656000997092692059907124⟩ := by
  have c0 : checkSegKShared 47 50 498464529 12 128 ⟨498469094392374030040364943082493661557, 498473980937950173529526888403184279149, 20026895712010793570851702008558, 20027046930977025640668158855241⟩ = some ⟨499515594205917957883564369370653076370, 499520489510819997737616967994139485011, 20028997114591861786610219031215, 20029148333558093856426675878410⟩ := by decide +kernel
  have h0 : Step 498464528 ⟨498469094392374030040364943082493661557, 498473980937950173529526888403184279149, 20026895712010793570851702008558, 20027046930977025640668158855241⟩ 499513104 ⟨499515594205917957883564369370653076370, 499520489510819997737616967994139485011, 20028997114591861786610219031215, 20029148333558093856426675878410⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c0) rfl rfl (by decide)
  have c1 : checkSegKShared 47 50 499513105 11 119 ⟨499515594205917957883564369370653076370, 499520489510819997737616967994139485011, 20028997114591861786610219031215, 20029148333558093856426675878410⟩ = some ⟨500003372132706944963722444541435988728, 500008271319841487127767160945108100367, 20029972437034765022875603059453, 20030123656000997092692059907124⟩ := by decide +kernel
  have h1 : Step 499513104 ⟨499515594205917957883564369370653076370, 499520489510819997737616967994139485011, 20028997114591861786610219031215, 20029148333558093856426675878410⟩ 500000528 ⟨500003372132706944963722444541435988728, 500008271319841487127767160945108100367, 20029972437034765022875603059453, 20030123656000997092692059907124⟩ :=
    step_of_seg baseFacts (checkSegK_eq_some_of_shared c1) rfl rfl (by decide)
  exact (h0.comp h1)

private theorem fullRange : BoundOn 47 50 10000 500000528 :=
  (((((chain0.comp (chain1.comp chain2)).comp (chain3.comp (extension0.comp extension1))).comp ((extension2.comp (extension3.comp extension4)).comp (extension5.comp (extension6.comp extension7)))).comp (((extension8.comp (extension9.comp extension10)).comp (extension11.comp (extension12.comp extension13))).comp ((extension14.comp (extension15.comp extension16)).comp (extension17.comp (extension18.comp extension19))))) initialEnclosure).2

end PsiFinite500M.GoldbachChebyshev

theorem Conjectures.Cuts.Taskac32f304de34c2137a87dbe5 : (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x hx _ hx500
  have hlo : (10000 : ℝ) ≤ x := (by norm_num : (10000 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hx
  have hhi : x ≤ (500000528 : ℝ) := hx500.trans (by norm_num)
  have h := PsiFinite500M.GoldbachChebyshev.fullRange x (by simpa using hlo) (by simpa using hhi)
  exact ⟨h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x)), (by positivity : (0 : ℝ) ≤ 10000).trans hlo⟩
