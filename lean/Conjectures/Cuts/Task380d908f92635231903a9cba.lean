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

-- This file adapts Conjectures.Cuts.Task7297637066adea8289a754b2 of this repository
-- (contributor himentpear): same checker and soundness proofs, with one reusable comb
-- mask per base prime, a walk over several consecutive segments per check, a longer
-- base prime table and a tighter logarithm seed at 4096.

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
namespace PsiWalk380d908f

set_option maxRecDepth 1000000 in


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

end PsiWalk380d908f
end

-- Adapted from RSBounds.PsiFinite.Kernel
section
namespace PsiWalk380d908f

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



noncomputable def patK (L d : Nat) : Nat :=
  Nat.land (repK (Nat.succ (Nat.log2 (Nat.div (Nat.sub L 1) d))) 1 d)
    (Nat.sub (Nat.shiftLeft 1 L) 1)



noncomputable def combK (lo L d : Nat) : Nat :=
  let j0 := startPos lo d
  Bool.rec 0 (Nat.shiftLeft (patK L d) j0) (Nat.blt j0 L)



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

end PsiWalk380d908f
end

-- Adapted from RSBounds.PsiFinite.Bits
section
namespace PsiWalk380d908f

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

theorem patK_testBit {L d i : ℕ} (hd : 0 < d) :
    (patK L d).testBit i = true ↔ i < L ∧ d ∣ i := by
  unfold patK
  change ((repK (Nat.log2 ((L - 1) / d) + 1) 1 d) &&& (1 <<< L - 1)).testBit i = true ↔ _
  rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_iff, testBit_repK]
  constructor
  · rintro ⟨⟨t, -, hle, hbit⟩, hiL⟩
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_iff] at hbit
    exact ⟨hiL, ⟨t, by omega⟩⟩
  · rintro ⟨hiL, t, rfl⟩
    refine ⟨⟨t, ?_, le_rfl, ?_⟩, hiL⟩
    · have h1 : t ≤ (L - 1) / d := by
        rw [Nat.le_div_iff_mul_le hd, mul_comm]; omega
      exact lt_of_le_of_lt h1 Nat.lt_log2_self
    · rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_iff]; omega

theorem combK_testBit {lo L d i : ℕ} (hd : 0 < d) (hi : i < L) :
    (combK lo L d).testBit i = true ↔ startPos lo d ≤ i ∧ d ∣ i - startPos lo d := by
  unfold combK; dsimp only
  by_cases hjL : startPos lo d < L
  · rw [show Nat.blt (startPos lo d) L = true from by simpa using hjL]
    change ((patK L d) <<< (startPos lo d)).testBit i = true ↔ _
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, patK_testBit hd]
    constructor
    · rintro ⟨hle, -, hdvd⟩; exact ⟨hle, hdvd⟩
    · rintro ⟨hle, hdvd⟩; exact ⟨hle, by omega, hdvd⟩
  · rw [show Nat.blt (startPos lo d) L = false from by
      rw [Bool.eq_false_iff]; intro h'
      exact absurd (Nat.le_of_ble_eq_true h' : startPos lo d + 1 ≤ L) (by omega)]
    change (0 : ℕ).testBit i = true ↔ _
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

end PsiWalk380d908f
end

-- Adapted from RSBounds.PsiFinite.Swar
section
namespace PsiWalk380d908f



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

end PsiWalk380d908f
end

-- Adapted from RSBounds.PsiFinite.Pows
section
namespace PsiWalk380d908f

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

end PsiWalk380d908f
end

-- Adapted from RSBounds.PsiSieveEndpointReduction
section
namespace TernaryAux380d908f.RSBounds.PsiSieveEndpointReduction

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

end TernaryAux380d908f.RSBounds.PsiSieveEndpointReduction
end

-- Adapted from RSBounds.PsiSieveBlockReduction
section
namespace TernaryAux380d908f.RSBounds.PsiSieveBlockReduction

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

end TernaryAux380d908f.RSBounds.PsiSieveBlockReduction
end

-- Adapted from TernaryGoldbach.Prelim.RamareHarm
section
open Real Finset Filter Topology

namespace TernaryAux380d908f.Prelim.RamPf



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



end TernaryAux380d908f.Prelim.RamPf
end

-- Adapted from RSBounds.PsiFinite.LogBounds
section
namespace PsiWalk380d908f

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
  obtain ⟨hlo, hhi⟩ := TernaryAux380d908f.Prelim.RamPf.log_one_add_inv_bounds ha0 3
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

end PsiWalk380d908f
end

-- Adapted from RSBounds.PsiFinite.Block
section
namespace PsiWalk380d908f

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
    TernaryAux380d908f.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((up : ℤ) - (point : ℤ) * D) := by
  unfold guardUp at h
  unfold TernaryAux380d908f.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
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
    TernaryAux380d908f.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((point : ℤ) * D - low) := by
  unfold guardLow at h
  unfold TernaryAux380d908f.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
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
    refine TernaryAux380d908f.RSBounds.PsiSieveBlockReduction.psi_block_abs_le_of_guards (lowerAtA := s.plo) (upperAtB := phi')
      (by omega) hDn hnum hden hx1 hx2 ?_ ?_ (guardUp_safe hgu) (guardLow_safe hgl)
    · rw [div_le_iff₀ hD]; linarith
    · rw [le_div_iff₀ hD]; linarith

end PsiWalk380d908f
end

-- Adapted from RSBounds.PsiFinite.Segment
section
namespace PsiWalk380d908f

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

end PsiWalk380d908f
end

-- Adapted from RSBounds.PsiFinite.Chain
section
namespace PsiWalk380d908f



def Step (a : ℕ) (s : St) (b : ℕ) (t : St) : Prop := Encl a s → Encl b t ∧ BoundOn 47 50 a b

theorem Step.comp {a b c : ℕ} {s t u : St} (f : Step a s b t) (g : Step b t c u) : Step a s c u :=
  fun h => ⟨(g (f h).1).1, BoundOn.trans (f h).2 (g (f h).1).2⟩

theorem step_of_seg (hb : BaseFacts) {lo w B : ℕ} {s s' : St}
    (h : checkSegK 47 50 lo w B s = some s') {A A' : ℕ} (hA : lo - 1 = A)
    (hA' : A + 2 * 2 ^ w * B = A') (hB : 0 < B) : Step A s A' s' :=
  fun hs => seg_chain hb h hA hA' hB hs

end PsiWalk380d908f
end

-- Adapted from TernaryGoldbach.Prelim.LogWalk
section
open Finset Real

namespace TernaryAux380d908f.Prelim.LogWalk

open TernaryAux380d908f.Prelim.RamPf (log_one_add_inv_bounds)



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

end TernaryAux380d908f.Prelim.LogWalk
end

-- Adapted from RSBounds.PsiFinite.BaseCert
section
namespace PsiWalk380d908f

open TernaryAux380d908f.Prelim.LogWalk (isPr isPr_iff)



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

end PsiWalk380d908f
end

namespace PsiWalk380d908f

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

end PsiWalk380d908f

namespace PsiWalk380d908f

noncomputable def walkK (num den w B : Nat) (m : Nat) : Nat → St → Option St :=
  Nat.rec (motive := fun _ => Nat → St → Option St) (fun _ s => some s)
    (fun _ ih lo s =>
      Option.rec none
        (fun s' => brk (ih (Nat.add lo (Nat.mul 2 (Nat.mul (Nat.shiftLeft 1 w) B))) s'))
        (checkSegKShared num den lo w B s)) m

theorem walkK_sound (hb : BaseFacts) {num den w B : ℕ} (hnum : 0 < num) (hden : 0 < den)
    (hB : 0 < B) : ∀ (m lo : ℕ) (s t : St), 1 ≤ lo →
      walkK num den w B m lo s = some t → Encl (lo - 1) s →
      Encl (lo - 1 + m * (2 * 2 ^ w * B)) t ∧
        (0 < m → BoundOn num den (lo - 1) (lo - 1 + m * (2 * 2 ^ w * B))) := by
  intro m
  induction m with
  | zero =>
    intro lo s t _ h hs
    have h' : (some s : Option St) = some t := h
    have hst : s = t := Option.some.inj h'
    subst hst
    exact ⟨by simpa using hs, fun h0 => absurd h0 (by omega)⟩
  | succ m ih =>
    intro lo s t hlo h hs
    change Option.rec (motive := fun _ => Option St) none
      (fun s' => brk (walkK num den w B m
        (Nat.add lo (Nat.mul 2 (Nat.mul (Nat.shiftLeft 1 w) B))) s'))
      (checkSegKShared num den lo w B s) = some t at h
    cases hc : checkSegKShared num den lo w B s with
    | none => rw [hc] at h; cases h
    | some s' =>
      rw [hc] at h
      change walkK num den w B m
        (Nat.add lo (Nat.mul 2 (Nat.mul (Nat.shiftLeft 1 w) B))) s' = some t at h
      obtain ⟨he, hbd⟩ := checkSegK_sound hb hnum hden (checkSegK_eq_some_of_shared hc) hs
      have hlo' : Nat.add lo (Nat.mul 2 (Nat.mul (Nat.shiftLeft 1 w) B)) - 1 =
          lo - 1 + 2 * 2 ^ w * B := by
        have e1 : Nat.shiftLeft 1 w = 2 ^ w := Nat.one_shiftLeft w
        show lo + 2 * (Nat.shiftLeft 1 w * B) - 1 = _
        rw [e1, Nat.mul_assoc]; omega
      obtain ⟨he2, hbd2⟩ := ih _ s' t (by show 1 ≤ lo + _; omega) h (by rw [hlo']; exact he)
      rw [hlo'] at he2 hbd2
      have hend : lo - 1 + 2 * 2 ^ w * B + m * (2 * 2 ^ w * B) =
          lo - 1 + (m + 1) * (2 * 2 ^ w * B) := by ring
      rw [hend] at he2 hbd2
      refine ⟨he2, fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have h1 := hbd hB
        simpa using h1
      · exact BoundOn.trans (hbd hB) (hbd2 hm)

def EStep (a : ℕ) (s : St) (b : ℕ) (t : St) : Prop := Encl a s → Encl b t

theorem EStep.comp {a b c : ℕ} {s t u : St} (f : EStep a s b t) (g : EStep b t c u) :
    EStep a s c u := fun h => g (f h)

theorem estep_of_walk (hb : BaseFacts) {num den w B m lo : ℕ} {s t : St}
    (h : walkK num den w B m lo s = some t) {A A' : ℕ} (hA : lo = A + 1)
    (hA' : A + m * (2 * 2 ^ w * B) = A') (hB : 0 < B)
    (hnum : 0 < num := by decide) (hden : 0 < den := by decide) : EStep A s A' t := by
  subst hA hA'
  intro hs
  have h1 := walkK_sound hb hnum hden hB m (A + 1) s t (by omega) h (by simpa using hs)
  simpa using h1.1

theorem step_of_walk (hb : BaseFacts) {w B m lo : ℕ} {s t : St}
    (h : walkK 47 50 w B m lo s = some t) {A A' : ℕ} (hA : lo = A + 1)
    (hA' : A + m * (2 * 2 ^ w * B) = A') (hB : 0 < B) (hm : 0 < m) : Step A s A' t := by
  subst hA hA'
  intro hs
  have h1 := walkK_sound hb (by norm_num) (by norm_num) hB m (A + 1) s t (by omega) h
    (by simpa using hs)
  exact ⟨by simpa using h1.1, by simpa using h1.2 hm⟩

end PsiWalk380d908f

namespace PsiWalk380d908f.Cert

private theorem encl_two : Encl 2 ⟨693147180559900000000000000000, 693147180560000000000000000000, 693147180559900000000000000000, 693147180560000000000000000000⟩ := by
  have hpsi : Chebyshev.psi 2 = Real.log 2 := by
    have he : Finset.Ioc 0 2 = ({1, 2} : Finset ℕ) := by decide
    have h := psi_natCast 2
    rw [he] at h
    simpa [ArithmeticFunction.vonMangoldt_apply_one,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] using h
  have ⟨hlo, hhi⟩ := TernaryAux380d908f.Prelim.RamPf.log_one_add_inv_bounds (a := 1) (by norm_num) 16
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

theorem seedTight : Encl 4096 ⟨4103005615974022234543813961323295, 4109437749890526492092882677907622, 8317766166718800000000000000000, 8317766166720000000000000000000⟩ := by
  obtain ⟨h1, h2, -, -⟩ := seedEnclosure2
  obtain ⟨-, -, h3, h4⟩ := encl_two
  have hlog : Real.log ((4096 : ℕ) : ℝ) = 12 * Real.log ((2 : ℕ) : ℝ) := by
    have h : ((4096 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 12 := by norm_num
    rw [h, Real.log_pow]; norm_num
  have h3' : ((693147180559900000000000000000 : ℕ) : ℝ) ≤ D * Real.log ((2 : ℕ) : ℝ) := h3
  have h4' : D * Real.log ((2 : ℕ) : ℝ) ≤ ((693147180560000000000000000000 : ℕ) : ℝ) := h4
  refine ⟨h1, h2, ?_, ?_⟩
  · show ((8317766166718800000000000000000 : ℕ) : ℝ) ≤ D * Real.log ((4096 : ℕ) : ℝ)
    rw [hlog]; push_cast at h3' ⊢; linarith
  · show D * Real.log ((4096 : ℕ) : ℝ) ≤ ((8317766166720000000000000000000 : ℕ) : ℝ)
    rw [hlog]; push_cast at h4' ⊢; linarith

set_option maxHeartbeats 400000000 in
theorem mainRange : BoundOn 47 50 99614720 316669952 := by
  have pc0 : walkK 3 1 5 64 1 4097 ⟨4103005615974022234543813961323295, 4109437749890526492092882677907622, 8317766166718800000000000000000, 8317766166720000000000000000000⟩ = some ⟨8170750708451704957771598841809525, 8182271553908528277012543808732301, 9010913347278739982457598792169, 9010913347279945309472051715924⟩ := by
    decide +kernel
  have ps0 : EStep 4096 ⟨4103005615974022234543813961323295, 4109437749890526492092882677907622, 8317766166718800000000000000000, 8317766166720000000000000000000⟩ 8192 ⟨8170750708451704957771598841809525, 8182271553908528277012543808732301, 9010913347278739982457598792169, 9010913347279945309472051715924⟩ :=
    estep_of_walk baseFacts pc0 rfl rfl (by decide)
  have pc1 : walkK 3 1 5 128 1 8193 ⟨8170750708451704957771598841809525, 8182271553908528277012543808732301, 9010913347278739982457598792169, 9010913347279945309472051715924⟩ = some ⟨16399905304990717178058547345788737, 16416191142258933595824949056415486, 9704060527838685208616352788004, 9704060527839890618889498081762⟩ := by
    decide +kernel
  have ps1 : EStep 8192 ⟨8170750708451704957771598841809525, 8182271553908528277012543808732301, 9010913347278739982457598792169, 9010913347279945309472051715924⟩ 16384 ⟨16399905304990717178058547345788737, 16416191142258933595824949056415486, 9704060527838685208616352788004, 9704060527839890618889498081762⟩ :=
    estep_of_walk baseFacts pc1 rfl rfl (by decide)
  have pc2 : walkK 3 1 6 128 1 16385 ⟨16399905304990717178058547345788737, 16416191142258933595824949056415486, 9704060527838685208616352788004, 9704060527839890618889498081762⟩ = some ⟨32723954844193223412665504396204009, 32749037529236551000408086482704059, 10397207708398630434775106783839, 10397207708399835928306944447600⟩ := by
    decide +kernel
  have ps2 : EStep 16384 ⟨16399905304990717178058547345788737, 16416191142258933595824949056415486, 9704060527838685208616352788004, 9704060527839890618889498081762⟩ 32768 ⟨32723954844193223412665504396204009, 32749037529236551000408086482704059, 10397207708398630434775106783839, 10397207708399835928306944447600⟩ :=
    estep_of_walk baseFacts pc2 rfl rfl (by decide)
  have pc3 : walkK 3 1 6 256 1 32769 ⟨32723954844193223412665504396204009, 32749037529236551000408086482704059, 10397207708398630434775106783839, 10397207708399835928306944447600⟩ = some ⟨65449294154761692264399991819826007, 65482638519320002873469691878451035, 11090354888958575742891328522516, 11090354888959781237724177406574⟩ := by
    decide +kernel
  have ps3 : EStep 32768 ⟨32723954844193223412665504396204009, 32749037529236551000408086482704059, 10397207708398630434775106783839, 10397207708399835928306944447600⟩ 65536 ⟨65449294154761692264399991819826007, 65482638519320002873469691878451035, 11090354888958575742891328522516, 11090354888959781237724177406574⟩ :=
    estep_of_walk baseFacts pc3 rfl rfl (by decide)
  have pc4 : walkK 3 1 7 256 1 65537 ⟨65449294154761692264399991819826007, 65482638519320002873469691878451035, 11090354888958575742891328522516, 11090354888959781237724177406574⟩ = some ⟨131065645047638976816809160247732868, 131114534691879491322718857146470739, 11783502069518521051007550261193, 11783502069519726547141410365548⟩ := by
    decide +kernel
  have ps4 : EStep 65536 ⟨65449294154761692264399991819826007, 65482638519320002873469691878451035, 11090354888958575742891328522516, 11090354888959781237724177406574⟩ 131072 ⟨131065645047638976816809160247732868, 131114534691879491322718857146470739, 11783502069518521051007550261193, 11783502069519726547141410365548⟩ :=
    estep_of_walk baseFacts pc4 rfl rfl (by decide)
  have pc5 : walkK 3 1 7 512 1 131073 ⟨131065645047638976816809160247732868, 131114534691879491322718857146470739, 11783502069518521051007550261193, 11783502069519726547141410365548⟩ = some ⟨262002739529066218838615182235885064, 262066250804474844348553334234300687, 12476649250078466360404453717011, 12476649250079671856558642491276⟩ := by
    decide +kernel
  have ps5 : EStep 131072 ⟨131065645047638976816809160247732868, 131114534691879491322718857146470739, 11783502069518521051007550261193, 11783502069519726547141410365548⟩ 262144 ⟨262002739529066218838615182235885064, 262066250804474844348553334234300687, 12476649250078466360404453717011, 12476649250079671856558642491276⟩ :=
    estep_of_walk baseFacts pc5 rfl rfl (by decide)
  have pc6 : walkK 3 1 8 512 1 262145 ⟨262002739529066218838615182235885064, 262066250804474844348553334234300687, 12476649250078466360404453717011, 12476649250079671856558642491276⟩ = some ⟨524428239831041070387739230574214774, 524519463494124221809815745094628489, 13169796430638411669801357172829, 13169796430639617165975874617004⟩ := by
    decide +kernel
  have ps6 : EStep 262144 ⟨262002739529066218838615182235885064, 262066250804474844348553334234300687, 12476649250078466360404453717011, 12476649250079671856558642491276⟩ 524288 ⟨524428239831041070387739230574214774, 524519463494124221809815745094628489, 13169796430638411669801357172829, 13169796430639617165975874617004⟩ :=
    estep_of_walk baseFacts pc6 rfl rfl (by decide)
  have pc7 : walkK 3 1 8 1024 1 524289 ⟨524428239831041070387739230574214774, 524519463494124221809815745094628489, 13169796430638411669801357172829, 13169796430639617165975874617004⟩ = some ⟨1048371241401259770617854551026581364, 1048488708741324048583026645478404110, 13862943611198356979218271655893, 13862943611199562475393106740542⟩ := by
    decide +kernel
  have ps7 : EStep 524288 ⟨524428239831041070387739230574214774, 524519463494124221809815745094628489, 13169796430638411669801357172829, 13169796430639617165975874617004⟩ 1048576 ⟨1048371241401259770617854551026581364, 1048488708741324048583026645478404110, 13862943611198356979218271655893, 13862943611199562475393106740542⟩ :=
    estep_of_walk baseFacts pc7 rfl rfl (by decide)
  have pc8 : walkK 3 1 9 1024 1 1048577 ⟨1048371241401259770617854551026581364, 1048488708741324048583026645478404110, 13862943611198356979218271655893, 13862943611199562475393106740542⟩ = some ⟨2097127663699140241870720726357713845, 2097295103880203763178998525303675492, 14556090791758302288635186138957, 14556090791759507784810338864080⟩ := by
    decide +kernel
  have ps8 : EStep 1048576 ⟨1048371241401259770617854551026581364, 1048488708741324048583026645478404110, 13862943611198356979218271655893, 13862943611199562475393106740542⟩ 2097152 ⟨2097127663699140241870720726357713845, 2097295103880203763178998525303675492, 14556090791758302288635186138957, 14556090791759507784810338864080⟩ :=
    estep_of_walk baseFacts pc8 rfl rfl (by decide)
  have pc9 : walkK 3 1 9 1024 2 2097153 ⟨2097127663699140241870720726357713845, 2097295103880203763178998525303675492, 14556090791758302288635186138957, 14556090791759507784810338864080⟩ = some ⟨4194332853818279340837713844460009944, 4194547930750876075970757295592749567, 15249237972318247598052413294270, 15249237972319453094227570989613⟩ := by
    decide +kernel
  have ps9 : EStep 2097152 ⟨2097127663699140241870720726357713845, 2097295103880203763178998525303675492, 14556090791758302288635186138957, 14556090791759507784810338864080⟩ 4194304 ⟨4194332853818279340837713844460009944, 4194547930750876075970757295592749567, 15249237972318247598052413294270, 15249237972319453094227570989613⟩ :=
    estep_of_walk baseFacts pc9 rfl rfl (by decide)
  have pc10 : walkK 3 1 10 512 4 4194305 ⟨4194332853818279340837713844460009944, 4194547930750876075970757295592749567, 15249237972318247598052413294270, 15249237972319453094227570989613⟩ = some ⟨8388229988740434794612389681185297195, 8388536094892091859430566818624102723, 15942385152878192907469640449583, 15942385152879398403644803115146⟩ := by
    decide +kernel
  have ps10 : EStep 4194304 ⟨4194332853818279340837713844460009944, 4194547930750876075970757295592749567, 15249237972318247598052413294270, 15249237972319453094227570989613⟩ 8388608 ⟨8388229988740434794612389681185297195, 8388536094892091859430566818624102723, 15942385152878192907469640449583, 15942385152879398403644803115146⟩ :=
    estep_of_walk baseFacts pc10 rfl rfl (by decide)
  have pc11 : walkK 3 1 10 512 8 8388609 ⟨8388229988740434794612389681185297195, 8388536094892091859430566818624102723, 15942385152878192907469640449583, 15942385152879398403644803115146⟩ = some ⟨16776359160485497306039376810705035739, 16776752426810748161350733800282323984, 16635532333438138216886872487439, 16635532333439343713062035244924⟩ := by
    decide +kernel
  have ps11 : EStep 8388608 ⟨8388229988740434794612389681185297195, 8388536094892091859430566818624102723, 15942385152878192907469640449583, 15942385152879398403644803115146⟩ 16777216 ⟨16776359160485497306039376810705035739, 16776752426810748161350733800282323984, 16635532333438138216886872487439, 16635532333439343713062035244924⟩ :=
    estep_of_walk baseFacts pc11 rfl rfl (by decide)
  have pc12 : walkK 3 1 11 256 8 16777217 ⟨16776359160485497306039376810705035739, 16776752426810748161350733800282323984, 16635532333438138216886872487439, 16635532333439343713062035244924⟩ = some ⟨25165583960580050145690530903456817798, 25166075874085278111388445237313771327, 17040997441546302598864885528024, 17040997441547508095040048364537⟩ := by
    decide +kernel
  have ps12 : EStep 16777216 ⟨16776359160485497306039376810705035739, 16776752426810748161350733800282323984, 16635532333438138216886872487439, 16635532333439343713062035244924⟩ 25165824 ⟨25165583960580050145690530903456817798, 25166075874085278111388445237313771327, 17040997441546302598864885528024, 17040997441547508095040048364537⟩ :=
    estep_of_walk baseFacts pc12 rfl rfl (by decide)
  have pc13 : walkK 3 1 11 256 8 25165825 ⟨25165583960580050145690530903456817798, 25166075874085278111388445237313771327, 17040997441546302598864885528024, 17040997441547508095040048364537⟩ = some ⟨33556201103327921209888932941220870866, 33556761602363768421784042042747562087, 17328679513998083526304104525295, 17328679513999289022479267374702⟩ := by
    decide +kernel
  have ps13 : EStep 25165824 ⟨25165583960580050145690530903456817798, 25166075874085278111388445237313771327, 17040997441546302598864885528024, 17040997441547508095040048364537⟩ 33554432 ⟨33556201103327921209888932941220870866, 33556761602363768421784042042747562087, 17328679513998083526304104525295, 17328679513999289022479267374702⟩ :=
    estep_of_walk baseFacts pc13 rfl rfl (by decide)
  have pc14 : walkK 3 1 11 256 8 33554433 ⟨33556201103327921209888932941220870866, 33556761602363768421784042042747562087, 17328679513998083526304104525295, 17328679513999289022479267374702⟩ = some ⟨41942532439382926588020848213573250967, 41943145330015414291339177275840884716, 17551823065312293282070399611633, 17551823065313498778245562469232⟩ := by
    decide +kernel
  have ps14 : EStep 33554432 ⟨33556201103327921209888932941220870866, 33556761602363768421784042042747562087, 17328679513998083526304104525295, 17328679513999289022479267374702⟩ 41943040 ⟨41942532439382926588020848213573250967, 41943145330015414291339177275840884716, 17551823065312293282070399611633, 17551823065313498778245562469232⟩ :=
    estep_of_walk baseFacts pc14 rfl rfl (by decide)
  have pc15 : walkK 3 1 11 256 8 41943041 ⟨41942532439382926588020848213573250967, 41943145330015414291339177275840884716, 17551823065312293282070399611633, 17551823065313498778245562469232⟩ = some ⟨50332118155979523407489581126870382814, 50332773379731912487512881176881659962, 17734144622106247908282117633523, 17734144622107453404457280499314⟩ := by
    decide +kernel
  have ps15 : EStep 41943040 ⟨41942532439382926588020848213573250967, 41943145330015414291339177275840884716, 17551823065312293282070399611633, 17551823065313498778245562469232⟩ 50331648 ⟨50332118155979523407489581126870382814, 50332773379731912487512881176881659962, 17734144622106247908282117633523, 17734144622107453404457280499314⟩ :=
    estep_of_walk baseFacts pc15 rfl rfl (by decide)
  have pc16 : walkK 3 1 11 256 8 50331649 ⟨50332118155979523407489581126870382814, 50332773379731912487512881176881659962, 17734144622106247908282117633523, 17734144622107453404457280499314⟩ = some ⟨58719770518404312411310969060085968711, 58720461187783802901277210211783169280, 17888295301933506212574993015463, 17888295301934711708750155889446⟩ := by
    decide +kernel
  have ps16 : EStep 50331648 ⟨50332118155979523407489581126870382814, 50332773379731912487512881176881659962, 17734144622106247908282117633523, 17734144622107453404457280499314⟩ 58720256 ⟨58719770518404312411310969060085968711, 58720461187783802901277210211783169280, 17888295301933506212574993015463, 17888295301934711708750155889446⟩ :=
    estep_of_walk baseFacts pc16 rfl rfl (by decide)
  have pc17 : walkK 3 1 11 256 8 58720257 ⟨58719770518404312411310969060085968711, 58720461187783802901277210211783169280, 17888295301933506212574993015463, 17888295301934711708750155889446⟩ = some ⟨67108752417007761535865531200885053942, 67109473549270103422622614075955468210, 18021826694558028835721336633301, 18021826694559234331896499515476⟩ := by
    decide +kernel
  have ps17 : EStep 58720256 ⟨58719770518404312411310969060085968711, 58720461187783802901277210211783169280, 17888295301933506212574993015463, 17888295301934711708750155889446⟩ 67108864 ⟨67108752417007761535865531200885053942, 67109473549270103422622614075955468210, 18021826694558028835721336633301, 18021826694559234331896499515476⟩ :=
    estep_of_walk baseFacts pc17 rfl rfl (by decide)
  have pc18 : walkK 3 1 12 128 8 67108865 ⟨67108752417007761535865531200885053942, 67109473549270103422622614075955468210, 18021826694558028835721336633301, 18021826694559234331896499515476⟩ = some ⟨75499348412003329522845672594978951257, 75500122922440000687167321082615836665, 18139609730214412290260130740604, 18139609730215617786435293626875⟩ := by
    decide +kernel
  have ps18 : EStep 67108864 ⟨67108752417007761535865531200885053942, 67109473549270103422622614075955468210, 18021826694558028835721336633301, 18021826694559234331896499515476⟩ 75497472 ⟨75499348412003329522845672594978951257, 75500122922440000687167321082615836665, 18139609730214412290260130740604, 18139609730215617786435293626875⟩ :=
    estep_of_walk baseFacts pc18 rfl rfl (by decide)
  have pc19 : walkK 3 1 12 128 8 75497473 ⟨75499348412003329522845672594978951257, 75500122922440000687167321082615836665, 18139609730214412290260130740604, 18139609730215617786435293626875⟩ = some ⟨83886664595875863267771043057614797671, 83887486542503093085203363996744441359, 18244970245872238591487631719639, 18244970245873444087662794610006⟩ := by
    decide +kernel
  have ps19 : EStep 75497472 ⟨75499348412003329522845672594978951257, 75500122922440000687167321082615836665, 18139609730214412290260130740604, 18139609730215617786435293626875⟩ 83886080 ⟨83886664595875863267771043057614797671, 83887486542503093085203363996744441359, 18244970245872238591487631719639, 18244970245873444087662794610006⟩ :=
    estep_of_walk baseFacts pc19 rfl rfl (by decide)
  have pc20 : walkK 3 1 12 128 8 83886081 ⟨83886664595875863267771043057614797671, 83887486542503093085203363996744441359, 18244970245872238591487631719639, 18244970245873444087662794610006⟩ = some ⟨92272612187980399863555152459196046087, 92273476803688268605366996170355398169, 18340280425676563451531583841261, 18340280425677768947706746735724⟩ := by
    decide +kernel
  have ps20 : EStep 83886080 ⟨83886664595875863267771043057614797671, 83887486542503093085203363996744441359, 18244970245872238591487631719639, 18244970245873444087662794610006⟩ 92274688 ⟨92272612187980399863555152459196046087, 92273476803688268605366996170355398169, 18340280425676563451531583841261, 18340280425677768947706746735724⟩ :=
    estep_of_walk baseFacts pc20 rfl rfl (by decide)
  have pc21 : walkK 3 1 12 128 7 92274689 ⟨92272612187980399863555152459196046087, 92273476803688268605366996170355398169, 18340280425676563451531583841261, 18340280425677768947706746735724⟩ = some ⟨99612748848982514153833966187161512368, 99613647582133275389860201794149494571, 18416820502798897813827730662625, 18416820502800103310002893560672⟩ := by
    decide +kernel
  have ps21 : EStep 92274688 ⟨92272612187980399863555152459196046087, 92273476803688268605366996170355398169, 18340280425676563451531583841261, 18340280425677768947706746735724⟩ 99614720 ⟨99612748848982514153833966187161512368, 99613647582133275389860201794149494571, 18416820502798897813827730662625, 18416820502800103310002893560672⟩ :=
    estep_of_walk baseFacts pc21 rfl rfl (by decide)
  have hpre : Encl 99614720 ⟨99612748848982514153833966187161512368, 99613647582133275389860201794149494571, 18416820502798897813827730662625, 18416820502800103310002893560672⟩ :=
    (ps21 (ps20 (ps19 (ps18 (ps17 (ps16 (ps15 (ps14 (ps13 (ps12 (ps11 (ps10 (ps9 (ps8 (ps7 (ps6 (ps5 (ps4 (ps3 (ps2 (ps1 (ps0 seedTight))))))))))))))))))))))
  have mc0 : walkK 47 50 11 256 4 99614721 ⟨99612748848982514153833966187161512368, 99613647582133275389860201794149494571, 18416820502798897813827730662625, 18416820502800103310002893560672⟩ = some ⟨103808295151535922074919844766836620073, 103809203049786821761912479848302029988, 18458063461332946906070377947792, 18458063461334152402245540849935⟩ := by
    decide +kernel
  have ms0 : Step 99614720 ⟨99612748848982514153833966187161512368, 99613647582133275389860201794149494571, 18416820502798897813827730662625, 18416820502800103310002893560672⟩ 103809024 ⟨103808295151535922074919844766836620073, 103809203049786821761912479848302029988, 18458063461332946906070377947792, 18458063461334152402245540849935⟩ :=
    step_of_walk baseFacts mc0 rfl rfl (by decide) (by decide)
  have mc1 : walkK 47 50 11 256 4 103809025 ⟨103808295151535922074919844766836620073, 103809203049786821761912479848302029988, 18458063461332946906070377947792, 18458063461334152402245540849935⟩ = some ⟨108003980256564653889498268258948357302, 108004896937975728640610904657414907911, 18497672599427992749986546209512, 18497672599429198246161709115751⟩ := by
    decide +kernel
  have ms1 : Step 103809024 ⟨103808295151535922074919844766836620073, 103809203049786821761912479848302029988, 18458063461332946906070377947792, 18458063461334152402245540849935⟩ 108003328 ⟨108003980256564653889498268258948357302, 108004896937975728640610904657414907911, 18497672599427992749986546209512, 18497672599429198246161709115751⟩ :=
    step_of_walk baseFacts mc1 rfl rfl (by decide) (by decide)
  have mc2 : walkK 47 50 10 512 1 108003329 ⟨108003980256564653889498268258948357302, 108004896937975728640610904657414907911, 18497672599427992749986546209512, 18497672599429198246161709115751⟩ = some ⟨109055643543855199075115867308968846780, 109056561297878431153867242382380338200, 18507334510339729643523127699636, 18507334510340935139698290607923⟩ := by
    decide +kernel
  have ms2 : Step 108003328 ⟨108003980256564653889498268258948357302, 108004896937975728640610904657414907911, 18497672599427992749986546209512, 18497672599429198246161709115751⟩ 109051904 ⟨109055643543855199075115867308968846780, 109056561297878431153867242382380338200, 18507334510339729643523127699636, 18507334510340935139698290607923⟩ :=
    step_of_walk baseFacts mc2 rfl rfl (by decide) (by decide)
  have mc3 : walkK 47 50 9 1024 2 109051905 ⟨109055643543855199075115867308968846780, 109056561297878431153867242382380338200, 18507334510339729643523127699636, 18507334510340935139698290607923⟩ = some ⟨111152861851257069812242432074468076796, 111153780658704627693236605046529329447, 18526382705310424122779645151110, 18526382705311629618954808067589⟩ := by
    decide +kernel
  have ms3 : Step 109051904 ⟨109055643543855199075115867308968846780, 109056561297878431153867242382380338200, 18507334510339729643523127699636, 18507334510340935139698290607923⟩ 111149056 ⟨111152861851257069812242432074468076796, 111153780658704627693236605046529329447, 18526382705310424122779645151110, 18526382705311629618954808067589⟩ :=
    step_of_walk baseFacts mc3 rfl rfl (by decide) (by decide)
  have mc4 : walkK 47 50 11 256 1 111149057 ⟨111152861851257069812242432074468076796, 111153780658704627693236605046529329447, 18526382705310424122779645151110, 18526382705311629618954808067589⟩ = some ⟨112202341807978217851660944864983273522, 112203262692638265163191359487041572596, 18535772445660263152522342707272, 18535772445661468648697505624775⟩ := by
    decide +kernel
  have ms4 : Step 111149056 ⟨111152861851257069812242432074468076796, 111153780658704627693236605046529329447, 18526382705310424122779645151110, 18526382705311629618954808067589⟩ 112197632 ⟨112202341807978217851660944864983273522, 112203262692638265163191359487041572596, 18535772445660263152522342707272, 18535772445661468648697505624775⟩ :=
    step_of_walk baseFacts mc4 rfl rfl (by decide) (by decide)
  have mc5 : walkK 47 50 10 512 1 112197633 ⟨112202341807978217851660944864983273522, 112203262692638265163191359487041572596, 18535772445660263152522342707272, 18535772445661468648697505624775⟩ = some ⟨113250372073108909808813698094212271181, 113251293984779895460222321839743554763, 18545074838322576672238143843184, 18545074838323782168413306762735⟩ := by
    decide +kernel
  have ms5 : Step 112197632 ⟨112202341807978217851660944864983273522, 112203262692638265163191359487041572596, 18535772445660263152522342707272, 18535772445661468648697505624775⟩ 113246208 ⟨113250372073108909808813698094212271181, 113251293984779895460222321839743554763, 18545074838322576672238143843184, 18545074838323782168413306762735⟩ :=
    step_of_walk baseFacts mc5 rfl rfl (by decide) (by decide)
  have mc6 : walkK 47 50 11 256 4 113246209 ⟨113250372073108909808813698094212271181, 113251293984779895460222321839743554763, 18545074838322576672238143843184, 18545074838323782168413306762735⟩ = some ⟨117440354241832860306665686895709310149, 117441284169705628349794517344856285697, 18581442482493451521992225117239, 18581442482494657018167388040886⟩ := by
    decide +kernel
  have ms6 : Step 113246208 ⟨113250372073108909808813698094212271181, 113251293984779895460222321839743554763, 18545074838322576672238143843184, 18545074838323782168413306762735⟩ 117440512 ⟨117440354241832860306665686895709310149, 117441284169705628349794517344856285697, 18581442482493451521992225117239, 18581442482494657018167388040886⟩ :=
    step_of_walk baseFacts mc6 rfl rfl (by decide) (by decide)
  have mc7 : walkK 47 50 11 256 4 117440513 ⟨117440354241832860306665686895709310149, 117441284169705628349794517344856285697, 18581442482493451521992225117239, 18581442482494657018167388040886⟩ = some ⟨121631520871976392479834983642891436251, 121632458522138432951917107373289009026, 18616533802304721625235680161695, 18616533802305927121410843089438⟩ := by
    decide +kernel
  have ms7 : Step 117440512 ⟨117440354241832860306665686895709310149, 117441284169705628349794517344856285697, 18581442482493451521992225117239, 18581442482494657018167388040886⟩ 121634816 ⟨121631520871976392479834983642891436251, 121632458522138432951917107373289009026, 18616533802304721625235680161695, 18616533802305927121410843089438⟩ :=
    step_of_walk baseFacts mc7 rfl rfl (by decide) (by decide)
  have mc8 : walkK 47 50 10 512 1 121634817 ⟨121631520871976392479834983642891436251, 121632458522138432951917107373289009026, 18616533802304721625235680161695, 18616533802305927121410843089438⟩ = some ⟨122677983046320195056500975140283912941, 122678921638660017885045840056254631274, 18625117545996113098061921801064, 18625117545997318594237084730855⟩ := by
    decide +kernel
  have ms8 : Step 121634816 ⟨121631520871976392479834983642891436251, 121632458522138432951917107373289009026, 18616533802304721625235680161695, 18616533802305927121410843089438⟩ 122683392 ⟨122677983046320195056500975140283912941, 122678921638660017885045840056254631274, 18625117545996113098061921801064, 18625117545997318594237084730855⟩ :=
    step_of_walk baseFacts mc8 rfl rfl (by decide) (by decide)
  have mc9 : walkK 47 50 11 256 3 122683393 ⟨122677983046320195056500975140283912941, 122678921638660017885045840056254631274, 18625117545996113098061921801064, 18625117545997318594237084730855⟩ = some ⟨125828086014229296877921944510825431294, 125829030178401281213470271718432500129, 18650435353980402973465644819040, 18650435353981608469640807751903⟩ := by
    decide +kernel
  have ms9 : Step 122683392 ⟨122677983046320195056500975140283912941, 122678921638660017885045840056254631274, 18625117545996113098061921801064, 18625117545997318594237084730855⟩ 125829120 ⟨125828086014229296877921944510825431294, 125829030178401281213470271718432500129, 18650435353980402973465644819040, 18650435353981608469640807751903⟩ :=
    step_of_walk baseFacts mc9 rfl rfl (by decide) (by decide)
  have mc10 : walkK 47 50 12 128 1 125829121 ⟨125828086014229296877921944510825431294, 125829030178401281213470271718432500129, 18650435353980402973465644819040, 18650435353981608469640807751903⟩ = some ⟨126877358022113826547024321235300066677, 126878305833074659549916761368686263987, 18658734156795098067341831040260, 18658734156796303563516993973635⟩ := by
    decide +kernel
  have ms10 : Step 125829120 ⟨125828086014229296877921944510825431294, 125829030178401281213470271718432500129, 18650435353980402973465644819040, 18650435353981608469640807751903⟩ 126877696 ⟨126877358022113826547024321235300066677, 126878305833074659549916761368686263987, 18658734156795098067341831040260, 18658734156796303563516993973635⟩ :=
    step_of_walk baseFacts mc10 rfl rfl (by decide) (by decide)
  have mc11 : walkK 47 50 11 256 4 126877697 ⟨126877358022113826547024321235300066677, 126878305833074659549916761368686263987, 18658734156795098067341831040260, 18658734156796303563516993973635⟩ = some ⟨131074203476115052883710030299001646907, 131075158424724563461885943473955470423, 18691257348500658103020221882448, 18691257348501863599195384819919⟩ := by
    decide +kernel
  have ms11 : Step 126877696 ⟨126877358022113826547024321235300066677, 126878305833074659549916761368686263987, 18658734156795098067341831040260, 18658734156796303563516993973635⟩ 131072000 ⟨131074203476115052883710030299001646907, 131075158424724563461885943473955470423, 18691257348500658103020221882448, 18691257348501863599195384819919⟩ :=
    step_of_walk baseFacts mc11 rfl rfl (by decide) (by decide)
  have mc12 : walkK 47 50 11 256 3 131072001 ⟨131074203476115052883710030299001646907, 131075158424724563461885943473955470423, 18691257348500658103020221882448, 18691257348501863599195384819919⟩ = some ⟨134215632135850063654008958136476875037, 134216592271324260425429853844246460742, 18714973875117974145138568731830, 18714973875119179641313731672373⟩ := by
    decide +kernel
  have ms12 : Step 131072000 ⟨131074203476115052883710030299001646907, 131075158424724563461885943473955470423, 18691257348500658103020221882448, 18691257348501863599195384819919⟩ 134217728 ⟨134215632135850063654008958136476875037, 134216592271324260425429853844246460742, 18714973875117974145138568731830, 18714973875119179641313731672373⟩ :=
    step_of_walk baseFacts mc12 rfl rfl (by decide) (by decide)
  have mc13 : walkK 47 50 12 128 1 134217729 ⟨134215632135850063654008958136476875037, 134216592271324260425429853844246460742, 18714973875117974145138568731830, 18714973875119179641313731672373⟩ = some ⟨135266760316234878825909966113036208070, 135267723865738938472095220145607552735, 18722756015560029094086031631701, 18722756015561234590261194572756⟩ := by
    decide +kernel
  have ms13 : Step 134217728 ⟨134215632135850063654008958136476875037, 134216592271324260425429853844246460742, 18714973875117974145138568731830, 18714973875119179641313731672373⟩ 135266304 ⟨135266760316234878825909966113036208070, 135267723865738938472095220145607552735, 18722756015560029094086031631701, 18722756015561234590261194572756⟩ :=
    step_of_walk baseFacts mc13 rfl rfl (by decide) (by decide)
  have mc14 : walkK 47 50 11 256 4 135266305 ⟨135266760316234878825909966113036208070, 135267723865738938472095220145607552735, 18722756015560029094086031631701, 18722756015561234590261194572756⟩ = some ⟨139458049106977337436332544595835421910, 139459019326763829691667208308064263886, 18753292739420110744332324055212, 18753292739421316240507487000363⟩ := by
    decide +kernel
  have ms14 : Step 135266304 ⟨135266760316234878825909966113036208070, 135267723865738938472095220145607552735, 18722756015560029094086031631701, 18722756015561234590261194572756⟩ 139460608 ⟨139458049106977337436332544595835421910, 139459019326763829691667208308064263886, 18753292739420110744332324055212, 18753292739421316240507487000363⟩ :=
    step_of_walk baseFacts mc14 rfl rfl (by decide) (by decide)
  have mc15 : walkK 47 50 11 256 3 139460609 ⟨139458049106977337436332544595835421910, 139459019326763829691667208308064263886, 18753292739420110744332324055212, 18753292739421316240507487000363⟩ = some ⟨142604271739029344440080975881697808332, 142605246828568621166009199912528151784, 18775598496934408987719174860987, 18775598496935614483894337809210⟩ := by
    decide +kernel
  have ms15 : Step 139460608 ⟨139458049106977337436332544595835421910, 139459019326763829691667208308064263886, 18753292739420110744332324055212, 18753292739421316240507487000363⟩ 142606336 ⟨142604271739029344440080975881697808332, 142605246828568621166009199912528151784, 18775598496934408987719174860987, 18775598496935614483894337809210⟩ :=
    step_of_walk baseFacts mc15 rfl rfl (by decide) (by decide)
  have mc16 : walkK 47 50 12 128 1 142606337 ⟨142604271739029344440080975881697808332, 142605246828568621166009199912528151784, 18775598496934408987719174860987, 18775598496935614483894337809210⟩ = some ⟨143655586574846706597356239495535238730, 143656564868550632367796805975499175770, 18782924537026481894533134006528, 18782924537027687390708296955263⟩ := by
    decide +kernel
  have ms16 : Step 142606336 ⟨142604271739029344440080975881697808332, 142605246828568621166009199912528151784, 18775598496934408987719174860987, 18775598496935614483894337809210⟩ 143654912 ⟨143655586574846706597356239495535238730, 143656564868550632367796805975499175770, 18782924537026481894533134006528, 18782924537027687390708296955263⟩ :=
    step_of_walk baseFacts mc16 rfl rfl (by decide) (by decide)
  have mc17 : walkK 47 50 11 256 4 143654913 ⟨143655586574846706597356239495535238730, 143656564868550632367796805975499175770, 18782924537026481894533134006528, 18782924537027687390708296955263⟩ = some ⟨147850541679575606674137222058543274328, 147851526245303796621317122377509880829, 18811703501576525257434139783740, 18811703501577730753609302736571⟩ := by
    decide +kernel
  have ms17 : Step 143654912 ⟨143655586574846706597356239495535238730, 143656564868550632367796805975499175770, 18782924537026481894533134006528, 18782924537027687390708296955263⟩ 147849216 ⟨147850541679575606674137222058543274328, 147851526245303796621317122377509880829, 18811703501576525257434139783740, 18811703501577730753609302736571⟩ :=
    step_of_walk baseFacts mc17 rfl rfl (by decide) (by decide)
  have mc18 : walkK 47 50 11 256 1 147849217 ⟨147850541679575606674137222058543274328, 147851526245303796621317122377509880829, 18811703501576525257434139783740, 18811703501577730753609302736571⟩ = some ⟨148899804107305582149829275673134197174, 148900790212537712073614245698580597097, 18818770668799617709964630530631, 18818770668800823206139793484486⟩ := by
    decide +kernel
  have ms18 : Step 147849216 ⟨147850541679575606674137222058543274328, 147851526245303796621317122377509880829, 18811703501576525257434139783740, 18811703501577730753609302736571⟩ 148897792 ⟨148899804107305582149829275673134197174, 148900790212537712073614245698580597097, 18818770668799617709964630530631, 18818770668800823206139793484486⟩ :=
    step_of_walk baseFacts mc18 rfl rfl (by decide) (by decide)
  have mc19 : walkK 47 50 12 128 3 148897793 ⟨148899804107305582149829275673134197174, 148900790212537712073614245698580597097, 18818770668799617709964630530631, 18818770668800823206139793484486⟩ = some ⟨152040642181944590320361950286173267634, 152041637368894592179693822340792590307, 18839677353618931381001975241679, 18839677353620136877177138197070⟩ := by
    decide +kernel
  have ms19 : Step 148897792 ⟨148899804107305582149829275673134197174, 148900790212537712073614245698580597097, 18818770668799617709964630530631, 18818770668800823206139793484486⟩ 152043520 ⟨152040642181944590320361950286173267634, 152041637368894592179693822340792590307, 18839677353618931381001975241679, 18839677353620136877177138197070⟩ :=
    step_of_walk baseFacts mc19 rfl rfl (by decide) (by decide)
  have mc20 : walkK 47 50 11 256 4 152043521 ⟨152040642181944590320361950286173267634, 152041637368894592179693822340792590307, 18839677353618931381001975241679, 18839677353620136877177138197070⟩ = some ⟨156235989902419892679509061419011202704, 156236991002918485024422404373625208703, 18866889917143816120210372149666, 18866889917145021616385535109153⟩ := by
    decide +kernel
  have ms20 : Step 152043520 ⟨152040642181944590320361950286173267634, 152041637368894592179693822340792590307, 18839677353618931381001975241679, 18839677353620136877177138197070⟩ 156237824 ⟨156235989902419892679509061419011202704, 156236991002918485024422404373625208703, 18866889917143816120210372149666, 18866889917145021616385535109153⟩ :=
    step_of_walk baseFacts mc20 rfl rfl (by decide) (by decide)
  have mc21 : walkK 47 50 12 128 2 156237825 ⟨156235989902419892679509061419011202704, 156236991002918485024422404373625208703, 18866889917143816120210372149666, 18866889917145021616385535109153⟩ = some ⟨158333076397007461444282055544726261624, 158334083284718241335845657466387745410, 18880223448013281308014180173659, 18880223448014486804189343134170⟩ := by
    decide +kernel
  have ms21 : Step 156237824 ⟨156235989902419892679509061419011202704, 156236991002918485024422404373625208703, 18866889917143816120210372149666, 18866889917145021616385535109153⟩ 158334976 ⟨158333076397007461444282055544726261624, 158334083284718241335845657466387745410, 18880223448013281308014180173659, 18880223448014486804189343134170⟩ :=
    step_of_walk baseFacts mc21 rfl rfl (by decide) (by decide)
  have mc22 : walkK 47 50 11 256 2 158334977 ⟨158333076397007461444282055544726261624, 158334083284718241335845657466387745410, 18880223448013281308014180173659, 18880223448014486804189343134170⟩ = some ⟨160428914182737147656038005981208283503, 160429923922249987077633703765850582452, 18893381532590792442257968965136, 18893381532591997938433131927695⟩ := by
    decide +kernel
  have ms22 : Step 158334976 ⟨158333076397007461444282055544726261624, 158334083284718241335845657466387745410, 18880223448013281308014180173659, 18880223448014486804189343134170⟩ 160432128 ⟨160428914182737147656038005981208283503, 160429923922249987077633703765850582452, 18893381532590792442257968965136, 18893381532591997938433131927695⟩ :=
    step_of_walk baseFacts mc22 rfl rfl (by decide) (by decide)
  have mc23 : walkK 47 50 12 128 1 160432129 ⟨160428914182737147656038005981208283503, 160429923922249987077633703765850582452, 18893381532590792442257968965136, 18893381532591997938433131927695⟩ = some ⟨161477316719594418575239093142384590938, 161478329282899306401038846180442960755, 18899896213611986137802472316084, 18899896213613191633977635279155⟩ := by
    decide +kernel
  have ms23 : Step 160432128 ⟨160428914182737147656038005981208283503, 160429923922249987077633703765850582452, 18893381532590792442257968965136, 18893381532591997938433131927695⟩ 161480704 ⟨161477316719594418575239093142384590938, 161478329282899306401038846180442960755, 18899896213611986137802472316084, 18899896213613191633977635279155⟩ :=
    step_of_walk baseFacts mc23 rfl rfl (by decide) (by decide)
  have mc24 : walkK 47 50 11 256 2 161480705 ⟨161477316719594418575239093142384590938, 161478329282899306401038846180442960755, 18899896213611986137802472316084, 18899896213613191633977635279155⟩ = some ⟨163576579304165743335563424591299892688, 163577594665743522177274735839482027698, 18912799618447894025501140793865, 18912799618449099521676303758984⟩ := by
    decide +kernel
  have ms24 : Step 161480704 ⟨161477316719594418575239093142384590938, 161478329282899306401038846180442960755, 18899896213611986137802472316084, 18899896213613191633977635279155⟩ 163577856 ⟨163576579304165743335563424591299892688, 163577594665743522177274735839482027698, 18912799618447894025501140793865, 18912799618449099521676303758984⟩ :=
    step_of_walk baseFacts mc24 rfl rfl (by decide) (by decide)
  have mc25 : walkK 47 50 12 128 1 163577857 ⟨163576579304165743335563424591299892688, 163577594665743522177274735839482027698, 18912799618447894025501140793865, 18912799618449099521676303758984⟩ = some ⟨164625343919716138303545223498310738269, 164626362049040626719663648991806232752, 18919189416546665036642389108669, 18919189416547870532817552074300⟩ := by
    decide +kernel
  have ms25 : Step 163577856 ⟨163576579304165743335563424591299892688, 163577594665743522177274735839482027698, 18912799618447894025501140793865, 18912799618449099521676303758984⟩ 164626432 ⟨164625343919716138303545223498310738269, 164626362049040626719663648991806232752, 18919189416546665036642389108669, 18919189416547870532817552074300⟩ :=
    step_of_walk baseFacts mc25 rfl rfl (by decide) (by decide)
  have mc26 : walkK 47 50 11 256 3 164626433 ⟨164625343919716138303545223498310738269, 164626362049040626719663648991806232752, 18919189416546665036642389108669, 18919189416547870532817552074300⟩ = some ⟨167770050733339680985899247441019499241, 167771072957151991520983170805784259117, 18938117426432183900904863811609, 18938117426433389397080026780312⟩ := by
    decide +kernel
  have ms26 : Step 164626432 ⟨164625343919716138303545223498310738269, 164626362049040626719663648991806232752, 18919189416546665036642389108669, 18919189416547870532817552074300⟩ 167772160 ⟨167770050733339680985899247441019499241, 167771072957151991520983170805784259117, 18938117426432183900904863811609, 18938117426433389397080026780312⟩ :=
    step_of_walk baseFacts mc26 rfl rfl (by decide) (by decide)
  have mc27 : walkK 47 50 12 128 3 167772161 ⟨167770050733339680985899247441019499241, 167771072957151991520983170805784259117, 18938117426432183900904863811609, 18938117426433389397080026780312⟩ = some ⟨170917205355713538379521440764914381364, 170918235614791578932913661622024908385, 18956693812005119313282876236628, 18956693812006324809458039206867⟩ := by
    decide +kernel
  have ms27 : Step 167772160 ⟨167770050733339680985899247441019499241, 167771072957151991520983170805784259117, 18938117426432183900904863811609, 18938117426433389397080026780312⟩ 170917888 ⟨170917205355713538379521440764914381364, 170918235614791578932913661622024908385, 18956693812005119313282876236628, 18956693812006324809458039206867⟩ :=
    step_of_walk baseFacts mc27 rfl rfl (by decide) (by decide)
  have mc28 : walkK 47 50 11 256 1 170917889 ⟨170917205355713538379521440764914381364, 170918235614791578932913661622024908385, 18956693812005119313282876236628, 18956693812006324809458039206867⟩ = some ⟨171968579690388793975006752714572177150, 171969611274330057232476802259606604177, 18962810039022555401919171486081, 18962810039023760898094334457344⟩ := by
    decide +kernel
  have ms28 : Step 170917888 ⟨170917205355713538379521440764914381364, 170918235614791578932913661622024908385, 18956693812005119313282876236628, 18956693812006324809458039206867⟩ 171966464 ⟨171968579690388793975006752714572177150, 171969611274330057232476802259606604177, 18962810039022555401919171486081, 18962810039023760898094334457344⟩ :=
    step_of_walk baseFacts mc28 rfl rfl (by decide) (by decide)
  have mc29 : walkK 47 50 12 128 1 171966465 ⟨171968579690388793975006752714572177150, 171969611274330057232476802259606604177, 18962810039022555401919171486081, 18962810039023760898094334457344⟩ = some ⟨173016675588100669570689497931657115485, 173017709796593868444289831145673121307, 18968889085098937589275892018047, 18968889085100143085451054989822⟩ := by
    decide +kernel
  have ms29 : Step 171966464 ⟨171968579690388793975006752714572177150, 171969611274330057232476802259606604177, 18962810039022555401919171486081, 18962810039023760898094334457344⟩ 173015040 ⟨173016675588100669570689497931657115485, 173017709796593868444289831145673121307, 18968889085098937589275892018047, 18968889085100143085451054989822⟩ :=
    step_of_walk baseFacts mc29 rfl rfl (by decide) (by decide)
  have mc30 : walkK 47 50 11 256 4 173015041 ⟨173016675588100669570689497931657115485, 173017709796593868444289831145673121307, 18968889085098937589275892018047, 18968889085100143085451054989822⟩ = some ⟨177214530184817900226582919338832203475, 177215569566687868455612472945095904027, 18992842326121430451324918751524, 18992842326122635947500081727395⟩ := by
    decide +kernel
  have ms30 : Step 173015040 ⟨173016675588100669570689497931657115485, 173017709796593868444289831145673121307, 18968889085098937589275892018047, 18968889085100143085451054989822⟩ 177209344 ⟨177214530184817900226582919338832203475, 177215569566687868455612472945095904027, 18992842326121430451324918751524, 18992842326122635947500081727395⟩ :=
    step_of_walk baseFacts mc30 rfl rfl (by decide) (by decide)
  have mc31 : walkK 47 50 10 512 4 177209345 ⟨177214530184817900226582919338832203475, 177215569566687868455612472945095904027, 18992842326121430451324918751524, 18992842326122635947500081727395⟩ = some ⟨181407419643456064602736809832182569294, 181408461545399285383598320102974828361, 19016235205696135926151444253795, 19016235205697341422326607237858⟩ := by
    decide +kernel
  have ms31 : Step 177209344 ⟨177214530184817900226582919338832203475, 177215569566687868455612472945095904027, 18992842326121430451324918751524, 18992842326122635947500081727395⟩ 181403648 ⟨181407419643456064602736809832182569294, 181408461545399285383598320102974828361, 19016235205696135926151444253795, 19016235205697341422326607237858⟩ :=
    step_of_walk baseFacts mc31 rfl rfl (by decide) (by decide)
  have mc32 : walkK 47 50 11 256 1 181403649 ⟨181407419643456064602736809832182569294, 181408461545399285383598320102974828361, 19016235205696135926151444253795, 19016235205697341422326607237858⟩ = some ⟨182452899933792116765629154696985228941, 182453943073358326066323021017510333650, 19021998910412886007213693255712, 19021998910414091503388856240799⟩ := by
    decide +kernel
  have ms32 : Step 181403648 ⟨181407419643456064602736809832182569294, 181408461545399285383598320102974828361, 19016235205696135926151444253795, 19016235205697341422326607237858⟩ 182452224 ⟨182452899933792116765629154696985228941, 182453943073358326066323021017510333650, 19021998910412886007213693255712, 19021998910414091503388856240799⟩ :=
    step_of_walk baseFacts mc32 rfl rfl (by decide) (by decide)
  have mc33 : walkK 47 50 12 128 2 182452225 ⟨182452899933792116765629154696985228941, 182453943073358326066323021017510333650, 19021998910412886007213693255712, 19021998910414091503388856240799⟩ = some ⟨184551130006272315772061223636890443264, 184552178068719849257211594086296413660, 19033427606236508760948815928378, 19033427606237714257123978914489⟩ := by
    decide +kernel
  have ms33 : Step 182452224 ⟨182452899933792116765629154696985228941, 182453943073358326066323021017510333650, 19021998910412886007213693255712, 19021998910414091503388856240799⟩ 184549376 ⟨184551130006272315772061223636890443264, 184552178068719849257211594086296413660, 19033427606236508760948815928378, 19033427606237714257123978914489⟩ :=
    step_of_walk baseFacts mc33 rfl rfl (by decide) (by decide)
  have mc34 : walkK 47 50 11 256 4 184549377 ⟨184551130006272315772061223636890443264, 184552178068719849257211594086296413660, 19033427606236508760948815928378, 19033427606237714257123978914489⟩ = some ⟨188746270643813668121480091603245138490, 188747323540590271589974440367843989553, 19055900462088567355443657913025, 19055900462089772851618820903232⟩ := by
    decide +kernel
  have ms34 : Step 184549376 ⟨184551130006272315772061223636890443264, 184552178068719849257211594086296413660, 19033427606236508760948815928378, 19033427606237714257123978914489⟩ 188743680 ⟨188746270643813668121480091603245138490, 188747323540590271589974440367843989553, 19055900462088567355443657913025, 19055900462089772851618820903232⟩ :=
    step_of_walk baseFacts mc34 rfl rfl (by decide) (by decide)
  have mc35 : walkK 47 50 11 256 2 188743681 ⟨188746270643813668121480091603245138490, 188747323540590271589974440367843989553, 19055900462088567355443657913025, 19055900462089772851618820903232⟩ = some ⟨190843846452968981783287941564606979024, 190844901724673978700387656050842955103, 19066950298275152329794016168734, 19066950298276357825969179160989⟩ := by
    decide +kernel
  have ms35 : Step 188743680 ⟨188746270643813668121480091603245138490, 188747323540590271589974440367843989553, 19055900462088567355443657913025, 19055900462089772851618820903232⟩ 190840832 ⟨190843846452968981783287941564606979024, 190844901724673978700387656050842955103, 19066950298275152329794016168734, 19066950298276357825969179160989⟩ :=
    step_of_walk baseFacts mc35 rfl rfl (by decide) (by decide)
  have mc36 : walkK 47 50 12 128 3 190840833 ⟨190843846452968981783287941564606979024, 190844901724673978700387656050842955103, 19066950298275152329794016168734, 19066950298276357825969179160989⟩ = some ⟨193987922060833351879155283005481640450, 193988984350054327041737285059003604144, 19083299436276681798186798865972, 19083299436277887294361961859763⟩ := by
    decide +kernel
  have ms36 : Step 190840832 ⟨190843846452968981783287941564606979024, 190844901724673978700387656050842955103, 19066950298275152329794016168734, 19066950298276357825969179160989⟩ 193986560 ⟨193987922060833351879155283005481640450, 193988984350054327041737285059003604144, 19083299436276681798186798865972, 19083299436277887294361961859763⟩ :=
    step_of_walk baseFacts mc36 rfl rfl (by decide) (by decide)
  have mc37 : walkK 47 50 11 256 2 193986561 ⟨193987922060833351879155283005481640450, 193988984350054327041737285059003604144, 19083299436276681798186798865972, 19083299436277887294361961859763⟩ = some ⟨196086740836344001934675096563755724142, 196087805434708792552140198603063428846, 19094052228052943603529422056781, 19094052228054149099704585052620⟩ := by
    decide +kernel
  have ms37 : Step 193986560 ⟨193987922060833351879155283005481640450, 193988984350054327041737285059003604144, 19083299436276681798186798865972, 19083299436277887294361961859763⟩ 196083712 ⟨196086740836344001934675096563755724142, 196087805434708792552140198603063428846, 19094052228052943603529422056781, 19094052228054149099704585052620⟩ :=
    step_of_walk baseFacts mc37 rfl rfl (by decide) (by decide)
  have mc38 : walkK 47 50 12 128 1 196083713 ⟨196086740836344001934675096563755724142, 196087805434708792552140198603063428846, 19094052228052943603529422056781, 19094052228054149099704585052620⟩ = some ⟨197131655195740937381814272121638028239, 197132722073977790031681211621868698794, 19099385574028306184873358773443, 19099385574029511681048521769794⟩ := by
    decide +kernel
  have ms38 : Step 196083712 ⟨196086740836344001934675096563755724142, 196087805434708792552140198603063428846, 19094052228052943603529422056781, 19094052228054149099704585052620⟩ 197132288 ⟨197131655195740937381814272121638028239, 197132722073977790031681211621868698794, 19099385574028306184873358773443, 19099385574029511681048521769794⟩ :=
    step_of_walk baseFacts mc38 rfl rfl (by decide) (by decide)
  have mc39 : walkK 47 50 11 256 3 197132289 ⟨197131655195740937381814272121638028239, 197132722073977790031681211621868698794, 19099385574028306184873358773443, 19099385574029511681048521769794⟩ = some ⟨200277188613302074475874403206135000945, 200278258885053883187538575627899348192, 19115217039244986852067893811811, 19115217039246192348243056811234⟩ := by
    decide +kernel
  have ms39 : Step 197132288 ⟨197131655195740937381814272121638028239, 197132722073977790031681211621868698794, 19099385574028306184873358773443, 19099385574029511681048521769794⟩ 200278016 ⟨200277188613302074475874403206135000945, 200278258885053883187538575627899348192, 19115217039244986852067893811811, 19115217039246192348243056811234⟩ :=
    step_of_walk baseFacts mc39 rfl rfl (by decide) (by decide)
  have mc40 : walkK 47 50 12 128 4 200278017 ⟨200277188613302074475874403206135000945, 200278258885053883187538575627899348192, 19115217039244986852067893811811, 19115217039246192348243056811234⟩ = some ⟨204469545337170178692740848634994504978, 204470624482324316248392033114384012766, 19135943169762103781267435870539, 19135943169763309277442598872010⟩ := by
    decide +kernel
  have ms40 : Step 200278016 ⟨200277188613302074475874403206135000945, 200278258885053883187538575627899348192, 19115217039244986852067893811811, 19115217039246192348243056811234⟩ 204472320 ⟨204469545337170178692740848634994504978, 204470624482324316248392033114384012766, 19135943169762103781267435870539, 19135943169763309277442598872010⟩ :=
    step_of_walk baseFacts mc40 rfl rfl (by decide) (by decide)
  have mc41 : walkK 47 50 12 128 4 204472321 ⟨204469545337170178692740848634994504978, 204470624482324316248392033114384012766, 19135943169762103781267435870539, 19135943169763309277442598872010⟩ = some ⟨208664061349112754832043953239078405764, 208665149182716346390657209660029179757, 19156248435922849374628065149953, 19156248435924054870803228153472⟩ := by
    decide +kernel
  have ms41 : Step 204472320 ⟨204469545337170178692740848634994504978, 204470624482324316248392033114384012766, 19135943169762103781267435870539, 19135943169763309277442598872010⟩ 208666624 ⟨208664061349112754832043953239078405764, 208665149182716346390657209660029179757, 19156248435922849374628065149953, 19156248435924054870803228153472⟩ :=
    step_of_walk baseFacts mc41 rfl rfl (by decide) (by decide)
  have mc42 : walkK 47 50 12 128 4 208666625 ⟨208664061349112754832043953239078405764, 208665149182716346390657209660029179757, 19156248435922849374628065149953, 19156248435924054870803228153472⟩ = some ⟨212857157362276537690669733750522860089, 212858253699629080368188159966596756231, 19176149590240144311506568633136, 19176149590241349807681731638703⟩ := by
    decide +kernel
  have ms42 : Step 208666624 ⟨208664061349112754832043953239078405764, 208665149182716346390657209660029179757, 19156248435922849374628065149953, 19156248435924054870803228153472⟩ 212860928 ⟨212857157362276537690669733750522860089, 212858253699629080368188159966596756231, 19176149590240144311506568633136, 19176149590241349807681731638703⟩ :=
    step_of_walk baseFacts mc42 rfl rfl (by decide) (by decide)
  have mc43 : walkK 47 50 12 128 1 212860929 ⟨212857157362276537690669733750522860089, 212858253699629080368188159966596756231, 19176149590240144311506568633136, 19176149590241349807681731638703⟩ = some ⟨213904662719032042177431805507523283653, 213905761153245800916315917020915863536, 19181063605042573369697187954849, 19181063605043778865872350960928⟩ := by
    decide +kernel
  have ms43 : Step 212860928 ⟨212857157362276537690669733750522860089, 212858253699629080368188159966596756231, 19176149590240144311506568633136, 19176149590241349807681731638703⟩ 213909504 ⟨213904662719032042177431805507523283653, 213905761153245800916315917020915863536, 19181063605042573369697187954849, 19181063605043778865872350960928⟩ :=
    step_of_walk baseFacts mc43 rfl rfl (by decide) (by decide)
  have mc44 : walkK 47 50 11 256 1 213909505 ⟨213904662719032042177431805507523283653, 213905761153245800916315917020915863536, 19181063605042573369697187954849, 19181063605043778865872350960928⟩ = some ⟨214956196157507728641022724089270218844, 214957295638756005398568439821213870274, 19185953590336765157685466563030, 19185953590337970653860629570133⟩ := by
    decide +kernel
  have ms44 : Step 213909504 ⟨213904662719032042177431805507523283653, 213905761153245800916315917020915863536, 19181063605042573369697187954849, 19181063605043778865872350960928⟩ 214958080 ⟨214956196157507728641022724089270218844, 214957295638756005398568439821213870274, 19185953590336765157685466563030, 19185953590337970653860629570133⟩ :=
    step_of_walk baseFacts mc44 rfl rfl (by decide) (by decide)
  have mc45 : walkK 47 50 12 128 4 214958081 ⟨214956196157507728641022724089270218844, 214957295638756005398568439821213870274, 19185953590336765157685466563030, 19185953590337970653860629570133⟩ = some ⟨219148613394698876552498952605265355125, 219149721119166163337617859049805537123, 19205277863163167983288914865836, 19205277863164373479464077874987⟩ := by
    decide +kernel
  have ms45 : Step 214958080 ⟨214956196157507728641022724089270218844, 214957295638756005398568439821213870274, 19185953590336765157685466563030, 19185953590337970653860629570133⟩ 219152384 ⟨219148613394698876552498952605265355125, 219149721119166163337617859049805537123, 19205277863163167983288914865836, 19205277863164373479464077874987⟩ :=
    step_of_walk baseFacts mc45 rfl rfl (by decide) (by decide)
  have mc46 : walkK 47 50 11 256 4 219152385 ⟨219148613394698876552498952605265355125, 219149721119166163337617859049805537123, 19205277863163167983288914865836, 19205277863164373479464077874987⟩ = some ⟨223344344443629871488831578474868728145, 223345456210681141072447378556298042619, 19224235776907782091942643623865, 19224235776908987588117806637112⟩ := by
    decide +kernel
  have ms46 : Step 219152384 ⟨219148613394698876552498952605265355125, 219149721119166163337617859049805537123, 19205277863163167983288914865836, 19205277863164373479464077874987⟩ 223346688 ⟨223344344443629871488831578474868728145, 223345456210681141072447378556298042619, 19224235776907782091942643623865, 19224235776908987588117806637112⟩ :=
    step_of_walk baseFacts mc46 rfl rfl (by decide) (by decide)
  have mc47 : walkK 47 50 12 128 4 223346689 ⟨223344344443629871488831578474868728145, 223345456210681141072447378556298042619, 19224235776907782091942643623865, 19224235776908987588117806637112⟩ = some ⟨227538485250292548000454873263329612457, 227539604941426713269238393009780382135, 19242840964738816530252460921657, 19242840964740022026427623936952⟩ := by
    decide +kernel
  have ms47 : Step 223346688 ⟨223344344443629871488831578474868728145, 223345456210681141072447378556298042619, 19224235776907782091942643623865, 19224235776908987588117806637112⟩ 227540992 ⟨227538485250292548000454873263329612457, 227539604941426713269238393009780382135, 19242840964738816530252460921657, 19242840964740022026427623936952⟩ :=
    step_of_walk baseFacts mc47 rfl rfl (by decide) (by decide)
  have mc48 : walkK 47 50 11 256 1 227540993 ⟨227538485250292548000454873263329612457, 227539604941426713269238393009780382135, 19242840964738816530252460921657, 19242840964740022026427623936952⟩ = some ⟨228584352630585150124266770097888960019, 228585473297730945814953624955356512528, 19247438673987445989012492426953, 19247438673988651485187655443272⟩ := by
    decide +kernel
  have ms48 : Step 227540992 ⟨227538485250292548000454873263329612457, 227539604941426713269238393009780382135, 19242840964738816530252460921657, 19242840964740022026427623936952⟩ 228589568 ⟨228584352630585150124266770097888960019, 228585473297730945814953624955356512528, 19247438673987445989012492426953, 19247438673988651485187655443272⟩ :=
    step_of_walk baseFacts mc48 rfl rfl (by decide) (by decide)
  have mc49 : walkK 47 50 12 128 1 228589569 ⟨228584352630585150124266770097888960019, 228585473297730945814953624955356512528, 19247438673987445989012492426953, 19247438673988651485187655443272⟩ = some ⟨229632089055641422386621133005004331240, 229633211668908148702094863631250433934, 19252015341014857799705297947454, 19252015341016063295880460964285⟩ := by
    decide +kernel
  have ms49 : Step 228589568 ⟨228584352630585150124266770097888960019, 228585473297730945814953624955356512528, 19247438673987445989012492426953, 19247438673988651485187655443272⟩ 229638144 ⟨229632089055641422386621133005004331240, 229633211668908148702094863631250433934, 19252015341014857799705297947454, 19252015341016063295880460964285⟩ :=
    step_of_walk baseFacts mc49 rfl rfl (by decide) (by decide)
  have mc50 : walkK 47 50 11 256 1 229638145 ⟨229632089055641422386621133005004331240, 229633211668908148702094863631250433934, 19252015341014857799705297947454, 19252015341016063295880460964285⟩ = some ⟨230684351838551145071180930560042715619, 230685475424392764470568948417526912356, 19256571157550718516715111006823, 19256571157551924012890274024678⟩ := by
    decide +kernel
  have ms50 : Step 229638144 ⟨229632089055641422386621133005004331240, 229633211668908148702094863631250433934, 19252015341014857799705297947454, 19252015341016063295880460964285⟩ 230686720 ⟨230684351838551145071180930560042715619, 230685475424392764470568948417526912356, 19256571157550718516715111006823, 19256571157551924012890274024678⟩ :=
    step_of_walk baseFacts mc50 rfl rfl (by decide) (by decide)
  have mc51 : walkK 47 50 12 128 2 230686721 ⟨230684351838551145071180930560042715619, 230685475424392764470568948417526912356, 19256571157550718516715111006823, 19256571157551924012890274024678⟩ = some ⟨232781132527707534507588970800641556819, 232782259961896737303221392016324130445, 19265620993070636424398516881749, 19265620993071841920573679900628⟩ := by
    decide +kernel
  have ms51 : Step 230686720 ⟨230684351838551145071180930560042715619, 230685475424392764470568948417526912356, 19256571157550718516715111006823, 19256571157551924012890274024678⟩ 232783872 ⟨232781132527707534507588970800641556819, 232782259961896737303221392016324130445, 19265620993070636424398516881749, 19265620993071841920573679900628⟩ :=
    step_of_walk baseFacts mc51 rfl rfl (by decide) (by decide)
  have mc52 : walkK 47 50 11 256 2 232783873 ⟨232781132527707534507588970800641556819, 232782259961896737303221392016324130445, 19265620993070636424398516881749, 19265620993071841920573679900628⟩ = some ⟨234875726131859534683120982320301144471, 234876855470063828641997225474758685943, 19274589663053396831409457202301, 19274589663054602327584620223228⟩ := by
    decide +kernel
  have ms52 : Step 232783872 ⟨232781132527707534507588970800641556819, 232782259961896737303221392016324130445, 19265620993070636424398516881749, 19265620993071841920573679900628⟩ 234881024 ⟨234875726131859534683120982320301144471, 234876855470063828641997225474758685943, 19274589663053396831409457202301, 19274589663054602327584620223228⟩ :=
    step_of_walk baseFacts mc52 rfl rfl (by decide) (by decide)
  have mc53 : walkK 47 50 12 128 4 234881025 ⟨234875726131859534683120982320301144471, 234876855470063828641997225474758685943, 19274589663053396831409457202301, 19274589663054602327584620223228⟩ = some ⟨239075750681523050895331393709030074278, 239076887549139342005710933006607444245, 19292289240152797749456680762523, 19292289240154003245631843785498⟩ := by
    decide +kernel
  have ms53 : Step 234881024 ⟨234875726131859534683120982320301144471, 234876855470063828641997225474758685943, 19274589663053396831409457202301, 19274589663054602327584620223228⟩ 239075328 ⟨239075750681523050895331393709030074278, 239076887549139342005710933006607444245, 19292289240152797749456680762523, 19292289240154003245631843785498⟩ :=
    step_of_walk baseFacts mc53 rfl rfl (by decide) (by decide)
  have mc54 : walkK 47 50 12 128 1 239075329 ⟨239075750681523050895331393709030074278, 239076887549139342005710933006607444245, 19292289240152797749456680762523, 19292289240154003245631843785498⟩ = some ⟨240124703811026716053494270176261196602, 240125842537420671633952291266525504529, 19296665614752596627659179454535, 19296665614753802123834342478022⟩ := by
    decide +kernel
  have ms54 : Step 239075328 ⟨239075750681523050895331393709030074278, 239076887549139342005710933006607444245, 19292289240152797749456680762523, 19292289240154003245631843785498⟩ 240123904 ⟨240124703811026716053494270176261196602, 240125842537420671633952291266525504529, 19296665614752596627659179454535, 19296665614753802123834342478022⟩ :=
    step_of_walk baseFacts mc54 rfl rfl (by decide) (by decide)
  have mc55 : walkK 47 50 11 256 1 240123905 ⟨240124703811026716053494270176261196602, 240125842537420671633952291266525504529, 19296665614752596627659179454535, 19296665614753802123834342478022⟩ = some ⟨241176248978543536472644109907126085072, 241177388632358210219830144479812012418, 19301022920121552354042688136721, 19301022920122757850217851161232⟩ := by
    decide +kernel
  have ms55 : Step 240123904 ⟨240124703811026716053494270176261196602, 240125842537420671633952291266525504529, 19296665614752596627659179454535, 19296665614753802123834342478022⟩ 241172480 ⟨241176248978543536472644109907126085072, 241177388632358210219830144479812012418, 19301022920121552354042688136721, 19301022920122757850217851161232⟩ :=
    step_of_walk baseFacts mc55 rfl rfl (by decide) (by decide)
  have mc56 : walkK 47 50 12 128 4 241172481 ⟨241176248978543536472644109907126085072, 241177388632358210219830144479812012418, 19301022920121552354042688136721, 19301022920122757850217851161232⟩ = some ⟨245370106961117387401540487507361597021, 245371253928786198227124519822593822289, 19318264726556058407479153886327, 19318264726557263903654316912886⟩ := by
    decide +kernel
  have ms56 : Step 241172480 ⟨241176248978543536472644109907126085072, 241177388632358210219830144479812012418, 19301022920121552354042688136721, 19301022920122757850217851161232⟩ 245366784 ⟨245370106961117387401540487507361597021, 245371253928786198227124519822593822289, 19318264726556058407479153886327, 19318264726557263903654316912886⟩ :=
    step_of_walk baseFacts mc56 rfl rfl (by decide) (by decide)
  have mc57 : walkK 47 50 12 128 4 245366785 ⟨245370106961117387401540487507361597021, 245371253928786198227124519822593822289, 19318264726556058407479153886327, 19318264726557263903654316912886⟩ = some ⟨249563432382873954885705844163447719034, 249564586533211386155337766395801554348, 19335214284869831673990063331476, 19335214284871037170165226360083⟩ := by
    decide +kernel
  have ms57 : Step 245366784 ⟨245370106961117387401540487507361597021, 245371253928786198227124519822593822289, 19318264726556058407479153886327, 19318264726557263903654316912886⟩ 249561088 ⟨249563432382873954885705844163447719034, 249564586533211386155337766395801554348, 19335214284869831673990063331476, 19335214284871037170165226360083⟩ :=
    step_of_walk baseFacts mc57 rfl rfl (by decide) (by decide)
  have mc58 : walkK 47 50 12 128 4 249561089 ⟨249563432382873954885705844163447719034, 249564586533211386155337766395801554348, 19335214284869831673990063331476, 19335214284871037170165226360083⟩ = some ⟨253755824911459267573804347958496113537, 253756986117099880181589764679081761129, 19351881337355043376759063125328, 19351881337356248872934226155983⟩ := by
    decide +kernel
  have ms58 : Step 249561088 ⟨249563432382873954885705844163447719034, 249564586533211386155337766395801554348, 19335214284869831673990063331476, 19335214284871037170165226360083⟩ 253755392 ⟨253755824911459267573804347958496113537, 253756986117099880181589764679081761129, 19351881337355043376759063125328, 19351881337356248872934226155983⟩ :=
    step_of_walk baseFacts mc58 rfl rfl (by decide) (by decide)
  have mc59 : walkK 47 50 12 128 4 253755393 ⟨253755824911459267573804347958496113537, 253756986117099880181589764679081761129, 19351881337355043376759063125328, 19351881337356248872934226155983⟩ = some ⟨257951841577096443230487566043376643456, 257953009722456601838527741728051992032, 19368275147130719783897184578591, 19368275147131925280072347611294⟩ := by
    decide +kernel
  have ms59 : Step 253755392 ⟨253755824911459267573804347958496113537, 253756986117099880181589764679081761129, 19351881337355043376759063125328, 19351881337356248872934226155983⟩ 257949696 ⟨257951841577096443230487566043376643456, 257953009722456601838527741728051992032, 19368275147130719783897184578591, 19368275147131925280072347611294⟩ :=
    step_of_walk baseFacts mc59 rfl rfl (by decide) (by decide)
  have mc60 : walkK 47 50 12 128 4 257949697 ⟨257951841577096443230487566043376643456, 257953009722456601838527741728051992032, 19368275147130719783897184578591, 19368275147131925280072347611294⟩ = some ⟨262148550604286575002341398817050144844, 262149725572766889236104264224313423668, 19384404529060603412437453967516, 19384404529061808908612617002267⟩ := by
    decide +kernel
  have ms60 : Step 257949696 ⟨257951841577096443230487566043376643456, 257953009722456601838527741728051992032, 19368275147130719783897184578591, 19368275147131925280072347611294⟩ 262144000 ⟨262148550604286575002341398817050144844, 262149725572766889236104264224313423668, 19384404529060603412437453967516, 19384404529061808908612617002267⟩ :=
    step_of_walk baseFacts mc60 rfl rfl (by decide) (by decide)
  have mc61 : walkK 47 50 11 256 2 262144001 ⟨262148550604286575002341398817050144844, 262149725572766889236104264224313423668, 19384404529060603412437453967516, 19384404529061808908612617002267⟩ = some ⟨264242279106250516616650574793723861915, 264243455755353799847473616471462426884, 19392372698709780285948251305821, 19392372698710985782123414342620⟩ := by
    decide +kernel
  have ms61 : Step 262144000 ⟨262148550604286575002341398817050144844, 262149725572766889236104264224313423668, 19384404529060603412437453967516, 19384404529061808908612617002267⟩ 264241152 ⟨264242279106250516616650574793723861915, 264243455755353799847473616471462426884, 19392372698709780285948251305821, 19392372698710985782123414342620⟩ :=
    step_of_walk baseFacts mc61 rfl rfl (by decide) (by decide)
  have mc62 : walkK 47 50 12 128 1 264241153 ⟨264242279106250516616650574793723861915, 264243455755353799847473616471462426884, 19392372698709780285948251305821, 19392372698710985782123414342620⟩ = some ⟨265291260783415450400515947662302123285, 265292439106002487289391557947546585999, 19396333099925877214086640255199, 19396333099927082710261803292510⟩ := by
    decide +kernel
  have ms62 : Step 264241152 ⟨264242279106250516616650574793723861915, 264243455755353799847473616471462426884, 19392372698709780285948251305821, 19392372698710985782123414342620⟩ 265289728 ⟨265291260783415450400515947662302123285, 265292439106002487289391557947546585999, 19396333099925877214086640255199, 19396333099927082710261803292510⟩ :=
    step_of_walk baseFacts mc62 rfl rfl (by decide) (by decide)
  have mc63 : walkK 47 50 11 256 1 265289729 ⟨265291260783415450400515947662302123285, 265292439106002487289391557947546585999, 19396333099925877214086640255199, 19396333099927082710261803292510⟩ = some ⟨266343527654268996728657956894215058736, 266344706812743251579606865699634639308, 19400277878216893561682616774209, 19400277878218099057857779812544⟩ := by
    decide +kernel
  have ms63 : Step 265289728 ⟨265291260783415450400515947662302123285, 265292439106002487289391557947546585999, 19396333099925877214086640255199, 19396333099927082710261803292510⟩ 266338304 ⟨266343527654268996728657956894215058736, 266344706812743251579606865699634639308, 19400277878216893561682616774209, 19400277878218099057857779812544⟩ :=
    step_of_walk baseFacts mc63 rfl rfl (by decide) (by decide)
  have mc64 : walkK 47 50 12 128 4 266338305 ⟨266343527654268996728657956894215058736, 266344706812743251579606865699634639308, 19400277878216893561682616774209, 19400277878218099057857779812544⟩ = some ⟨270532310452979291985169161496617087836, 270533496198067812494630483723098005920, 19415903196119974403503263715994, 19415903196121179899678426756377⟩ := by
    decide +kernel
  have ms64 : Step 266338304 ⟨266343527654268996728657956894215058736, 266344706812743251579606865699634639308, 19400277878216893561682616774209, 19400277878218099057857779812544⟩ 270532608 ⟨270532310452979291985169161496617087836, 270533496198067812494630483723098005920, 19415903196119974403503263715994, 19415903196121179899678426756377⟩ :=
    step_of_walk baseFacts mc64 rfl rfl (by decide) (by decide)
  have mc65 : walkK 47 50 12 128 4 270532609 ⟨270532310452979291985169161496617087836, 270533496198067812494630483723098005920, 19415903196119974403503263715994, 19415903196121179899678426756377⟩ = some ⟨274727884669627019262146397186994836005, 274729076905281047847255566812613392144, 19431288114959453832784599976133, 19431288114960659328959763018564⟩ := by
    decide +kernel
  have ms65 : Step 270532608 ⟨270532310452979291985169161496617087836, 270533496198067812494630483723098005920, 19415903196119974403503263715994, 19415903196121179899678426756377⟩ 274726912 ⟨274727884669627019262146397186994836005, 274729076905281047847255566812613392144, 19431288114959453832784599976133, 19431288114960659328959763018564⟩ :=
    step_of_walk baseFacts mc65 rfl rfl (by decide) (by decide)
  have mc66 : walkK 47 50 12 128 4 274726913 ⟨274727884669627019262146397186994836005, 274729076905281047847255566812613392144, 19431288114959453832784599976133, 19431288114960659328959763018564⟩ = some ⟨278920591741815594454104407135885111889, 278921790360396082540889136583752726277, 19446439919980056053749556139505, 19446439919981261549924719183984⟩ := by
    decide +kernel
  have ms66 : Step 274726912 ⟨274727884669627019262146397186994836005, 274729076905281047847255566812613392144, 19431288114959453832784599976133, 19431288114960659328959763018564⟩ 278921216 ⟨278920591741815594454104407135885111889, 278921790360396082540889136583752726277, 19446439919980056053749556139505, 19446439919981261549924719183984⟩ :=
    step_of_walk baseFacts mc66 rfl rfl (by decide) (by decide)
  have mc67 : walkK 47 50 12 128 4 278921217 ⟨278920591741815594454104407135885111889, 278921790360396082540889136583752726277, 19446439919980056053749556139505, 19446439919981261549924719183984⟩ = some ⟨283117335184883266268880790283445281329, 283118540092315796353599966484831823356, 19461365570196731737421671007408, 19461365570197937233596834053935⟩ := by
    decide +kernel
  have ms67 : Step 278921216 ⟨278920591741815594454104407135885111889, 278921790360396082540889136583752726277, 19446439919980056053749556139505, 19446439919981261549924719183984⟩ 283115520 ⟨283117335184883266268880790283445281329, 283118540092315796353599966484831823356, 19461365570196731737421671007408, 19461365570197937233596834053935⟩ :=
    step_of_walk baseFacts mc67 rfl rfl (by decide) (by decide)
  have mc68 : walkK 47 50 12 128 4 283115521 ⟨283117335184883266268880790283445281329, 283118540092315796353599966484831823356, 19461365570196731737421671007408, 19461365570197937233596834053935⟩ = some ⟨287307731755591628182230759001365357556, 287308942845254335806513464823082301153, 19476071717586427203950366090630, 19476071717587632700125529139205⟩ := by
    decide +kernel
  have ms68 : Step 283115520 ⟨283117335184883266268880790283445281329, 283118540092315796353599966484831823356, 19461365570196731737421671007408, 19461365570197937233596834053935⟩ 287309824 ⟨287307731755591628182230759001365357556, 287308942845254335806513464823082301153, 19476071717586427203950366090630, 19476071717587632700125529139205⟩ :=
    step_of_walk baseFacts mc68 rfl rfl (by decide) (by decide)
  have mc69 : walkK 47 50 12 128 4 287309825 ⟨287307731755591628182230759001365357556, 287308942845254335806513464823082301153, 19476071717586427203950366090630, 19476071717587632700125529139205⟩ = some ⟨291501298815526102342781531253181998215, 291502515997890173695072085099495437406, 19490564724888994045823960880776, 19490564724890199541999123931399⟩ := by
    decide +kernel
  have ms69 : Step 287309824 ⟨287307731755591628182230759001365357556, 287308942845254335806513464823082301153, 19476071717586427203950366090630, 19476071717587632700125529139205⟩ 291504128 ⟨291501298815526102342781531253181998215, 291502515997890173695072085099495437406, 19490564724888994045823960880776, 19490564724890199541999123931399⟩ :=
    step_of_walk baseFacts mc69 rfl rfl (by decide) (by decide)
  have mc70 : walkK 47 50 12 128 4 291504129 ⟨291501298815526102342781531253181998215, 291502515997890173695072085099495437406, 19490564724888994045823960880776, 19490564724890199541999123931399⟩ = some ⟨295697131644579799969979998626432172956, 295698354831445231391868552574251375994, 19504850682136470566851371867842, 19504850682137676063026534920513⟩ := by
    decide +kernel
  have ms70 : Step 291504128 ⟨291501298815526102342781531253181998215, 291502515997890173695072085099495437406, 19490564724888994045823960880776, 19490564724890199541999123931399⟩ 295698432 ⟨295697131644579799969979998626432172956, 295698354831445231391868552574251375994, 19504850682136470566851371867842, 19504850682137676063026534920513⟩ :=
    step_of_walk baseFacts mc70 rfl rfl (by decide) (by decide)
  have mc71 : walkK 47 50 12 128 4 295698433 ⟨295697131644579799969979998626432172956, 295698354831445231391868552574251375994, 19504850682136470566851371867842, 19504850682137676063026534920513⟩ = some ⟨299891818383827774155032526863563207895, 299893047484665008724347906278125126251, 19518935422018209568750606979912, 19518935422019415064925770034631⟩ := by
    decide +kernel
  have ms71 : Step 295698432 ⟨295697131644579799969979998626432172956, 295698354831445231391868552574251375994, 19504850682136470566851371867842, 19504850682137676063026534920513⟩ 299892736 ⟨299891818383827774155032526863563207895, 299893047484665008724347906278125126251, 19518935422018209568750606979912, 19518935422019415064925770034631⟩ :=
    step_of_walk baseFacts mc71 rfl rfl (by decide) (by decide)
  have mc72 : walkK 47 50 12 128 4 299892737 ⟨299891818383827774155032526863563207895, 299893047484665008724347906278125126251, 19518935422018209568750606979912, 19518935422019415064925770034631⟩ = some ⟨304082529832125629429175331325223612102, 304083764755140340918587424115161617371, 19532824534178876690419207325216, 19532824534180082186594370381983⟩ := by
    decide +kernel
  have ms72 : Step 299892736 ⟨299891818383827774155032526863563207895, 299893047484665008724347906278125126251, 19518935422018209568750606979912, 19518935422019415064925770034631⟩ 304087040 ⟨304082529832125629429175331325223612102, 304083764755140340918587424115161617371, 19532824534178876690419207325216, 19532824534180082186594370381983⟩ :=
    step_of_walk baseFacts mc72 rfl rfl (by decide) (by decide)
  have mc73 : walkK 47 50 12 128 4 304087041 ⟨304082529832125629429175331325223612102, 304083764755140340918587424115161617371, 19532824534178876690419207325216, 19532824534180082186594370381983⟩ = some ⟨308284670361314268725858615954487174313, 308285911038304021637693754221273227191, 19546523378537038590241126682676, 19546523378538244086416289741491⟩ := by
    decide +kernel
  have ms73 : Step 304087040 ⟨304082529832125629429175331325223612102, 304083764755140340918587424115161617371, 19532824534178876690419207325216, 19532824534180082186594370381983⟩ 308281344 ⟨308284670361314268725858615954487174313, 308285911038304021637693754221273227191, 19546523378537038590241126682676, 19546523378538244086416289741491⟩ :=
    step_of_walk baseFacts mc73 rfl rfl (by decide) (by decide)
  have mc74 : walkK 47 50 12 128 4 308281345 ⟨308284670361314268725858615954487174313, 308285911038304021637693754221273227191, 19546523378537038590241126682676, 19546523378538244086416289741491⟩ = some ⟨312479637679829613200363395261374518996, 312480884019403461665327531673923075361, 19560037097703761429627604233203, 19560037097704966925802767294066⟩ := by
    decide +kernel
  have ms74 : Step 308281344 ⟨308284670361314268725858615954487174313, 308285911038304021637693754221273227191, 19546523378537038590241126682676, 19546523378538244086416289741491⟩ 312475648 ⟨312479637679829613200363395261374518996, 312480884019403461665327531673923075361, 19560037097703761429627604233203, 19560037097704966925802767294066⟩ :=
    step_of_walk baseFacts mc74 rfl rfl (by decide) (by decide)
  have mc75 : walkK 47 50 12 128 4 312475649 ⟨312479637679829613200363395261374518996, 312480884019403461665327531673923075361, 19560037097703761429627604233203, 19560037097704966925802767294066⟩ = some ⟨316672508356368129717225778892411747150, 316673760276400236477507654884927498839, 19573370628573226617431412256812, 19573370628574432113606575319723⟩ := by
    decide +kernel
  have ms75 : Step 312475648 ⟨312479637679829613200363395261374518996, 312480884019403461665327531673923075361, 19560037097703761429627604233203, 19560037097704966925802767294066⟩ 316669952 ⟨316672508356368129717225778892411747150, 316673760276400236477507654884927498839, 19573370628573226617431412256812, 19573370628574432113606575319723⟩ :=
    step_of_walk baseFacts mc75 rfl rfl (by decide) (by decide)
  exact ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((ms0.comp ms1).comp ms2).comp ms3).comp ms4).comp ms5).comp ms6).comp ms7).comp ms8).comp ms9).comp ms10).comp ms11).comp ms12).comp ms13).comp ms14).comp ms15).comp ms16).comp ms17).comp ms18).comp ms19).comp ms20).comp ms21).comp ms22).comp ms23).comp ms24).comp ms25).comp ms26).comp ms27).comp ms28).comp ms29).comp ms30).comp ms31).comp ms32).comp ms33).comp ms34).comp ms35).comp ms36).comp ms37).comp ms38).comp ms39).comp ms40).comp ms41).comp ms42).comp ms43).comp ms44).comp ms45).comp ms46).comp ms47).comp ms48).comp ms49).comp ms50).comp ms51).comp ms52).comp ms53).comp ms54).comp ms55).comp ms56).comp ms57).comp ms58).comp ms59).comp ms60).comp ms61).comp ms62).comp ms63).comp ms64).comp ms65).comp ms66).comp ms67).comp ms68).comp ms69).comp ms70).comp ms71).comp ms72).comp ms73).comp ms74).comp ms75) hpre).2

end PsiWalk380d908f.Cert

theorem Conjectures.Cuts.Task380d908f92635231903a9cba : (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ √((10 : ℝ) ^ (8 : ℕ) * (10 : ℝ) ^ (9 : ℕ)) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x hxLower hxUpper0
  have hs : √((10 : ℝ) ^ (8 : ℕ) * (10 : ℝ) ^ (9 : ℕ)) ≤ (316227767 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hxUpper : x ≤ (316227767 : ℝ) := hxUpper0.trans hs
  have hLower : ((99614720 : ℕ) : ℝ) ≤ x := le_trans (by norm_num) hxLower
  have hUpper : x ≤ ((316669952 : ℕ) : ℝ) := hxUpper.trans (by norm_num)
  have h := PsiWalk380d908f.Cert.mainRange x hLower hUpper
  have hb : |Chebyshev.psi x - x| ≤ 0.94 * √x :=
    h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x))
  exact ⟨hb, le_trans (by positivity) hxLower⟩
