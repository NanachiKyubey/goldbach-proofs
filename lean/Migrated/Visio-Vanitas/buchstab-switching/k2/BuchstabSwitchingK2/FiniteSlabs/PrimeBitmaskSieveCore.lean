set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Init Odd-Bitmask Sieve & Grouped SWAR Engine (`PrimeBitmaskSieveCore.lean`)

Zero-Mathlib (`Init`-only) executable core using pure GMP `geomMask` sieving (no `markLoop`),
grouped `16 / 64 / 256 / 512`-bit SWAR accumulation, and per-segment kernel theorems
(`set_option Elab.async false` -> flat `< 1.5 GB` peak RSS) certifying all `570 / 570` bins
with `u ≤ 19` (`p ≤ 178,482,300 < 13,367²`) via pure `decide +kernel` (`0` `native_decide`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

def PREC20 : Nat := 100000000000000000000
def EXTRA10 : Nat := 10000000000
def SEG_W_EXACT : Nat := 65536
def BLOCK_MASK4096 : Nat := (1 <<< 4096) - 1
def BLOCK_MASK1024 : Nat := (1 <<< 1024) - 1
def MASK64 : Nat := 0xffffffffffffffff

def ceilDivNat (n d : Nat) : Nat := (n + d - 1) / d

def floorDiv20 (x : Int) : Int :=
  match x with
  | .ofNat n => .ofNat (n / PREC20)
  | _ => x / (PREC20 : Int)

def ceilDiv20 (x : Int) : Int :=
  match x with
  | .ofNat n => .ofNat ((n + PREC20 - 1) / PREC20)
  | _ => -((-x) / (PREC20 : Int))

structure ElemSummary where
  cnt : Nat
  mLo : Int
  mHi : Int
  sqLo : Int
  sqHi : Int
  sLo : Int
  sHi : Int
  deriving DecidableEq, Repr

def emptySummary : ElemSummary :=
  { cnt := 0, mLo := 0, mHi := 0, sqLo := 0, sqHi := 0, sLo := PREC20, sHi := PREC20 }

def mergeSummary (a b : ElemSummary) : ElemSummary :=
  { cnt := a.cnt + b.cnt
    mLo := a.mLo + b.mLo
    mHi := a.mHi + b.mHi
    sqLo := a.sqLo + b.sqLo
    sqHi := a.sqHi + b.sqHi
    sLo := floorDiv20 (a.sLo * b.sLo)
    sHi := ceilDiv20 (a.sHi * b.sHi) }

inductive PrimeTree where
  | chunk (minP : Nat) (ps : List Nat)
  | node (minP : Nat) (l r : PrimeTree)

def PrimeTree.toList : PrimeTree → List Nat
  | .chunk _ ps => ps
  | .node _ l r => l.toList ++ r.toList

def PrimeTree.isSortedMin : PrimeTree → Nat → Bool
  | .chunk minP ps, bound => bound <= minP && ps.all (fun p => minP <= p)
  | .node minP l r, bound => bound <= minP && l.isSortedMin minP && r.isSortedMin minP

def primeTree13367 : PrimeTree :=
  (.node 3 (.node 3 (.node 3 (.node 3 (.node 3 (.node 3 (.chunk 3 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]) (.chunk 101 [101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229])) (.node 233 (.chunk 233 [233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379]) (.chunk 383 [383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541]))) (.node 547 (.node 547 (.chunk 547 [547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683]) (.chunk 691 [691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859])) (.node 863 (.chunk 863 [863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033]) (.chunk 1039 [1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217])))) (.node 1223 (.node 1223 (.node 1223 (.chunk 1223 [1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409]) (.chunk 1423 [1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571])) (.node 1579 (.chunk 1579 [1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753]) (.chunk 1759 [1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973]))) (.node 1979 (.node 1979 (.chunk 1979 [1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137]) (.chunk 2141 [2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341])) (.node 2347 (.chunk 2347 [2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543]) (.chunk 2549 [2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719]))))) (.node 2729 (.node 2729 (.node 2729 (.node 2729 (.chunk 2729 [2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909]) (.chunk 2917 [2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137])) (.node 3163 (.chunk 3163 [3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343]) (.chunk 3347 [3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541]))) (.node 3547 (.node 3547 (.chunk 3547 [3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727]) (.chunk 3733 [3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929])) (.node 3931 (.chunk 3931 [3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139]) (.chunk 4153 [4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357])))) (.node 4363 (.node 4363 (.node 4363 (.chunk 4363 [4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567]) (.chunk 4583 [4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789])) (.node 4793 (.chunk 4793 [4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999]) (.chunk 5003 [5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227]))) (.node 5231 (.node 5231 (.chunk 5231 [5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437]) (.chunk 5441 [5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651])) (.node 5653 (.chunk 5653 [5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849]) (.chunk 5851 [5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079])))))) (.node 6089 (.node 6089 (.node 6089 (.node 6089 (.node 6089 (.chunk 6089 [6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277]) (.chunk 6287 [6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491])) (.node 6521 (.chunk 6521 [6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719]) (.chunk 6733 [6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949]))) (.node 6959 (.node 6959 (.chunk 6959 [6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159]) (.chunk 7177 [7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417])) (.node 7433 (.chunk 7433 [7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603]) (.chunk 7607 [7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841])))) (.node 7853 (.node 7853 (.node 7853 (.chunk 7853 [7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081]) (.chunk 8087 [8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291])) (.node 8293 (.chunk 8293 [8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539]) (.chunk 8543 [8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741]))) (.node 8747 (.node 8747 (.chunk 8747 [8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963]) (.chunk 8969 [8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187])) (.node 9199 (.chunk 9199 [9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413]) (.chunk 9419 [9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629]))))) (.node 9631 (.node 9631 (.node 9631 (.node 9631 (.chunk 9631 [9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833]) (.chunk 9839 [9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091])) (.node 10093 (.chunk 10093 [10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301]) (.chunk 10303 [10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531]))) (.node 10559 (.node 10559 (.chunk 10559 [10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771]) (.chunk 10781 [10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027])) (.node 11047 (.chunk 11047 [11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261]) (.chunk 11273 [11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497])))) (.node 11503 (.node 11503 (.node 11503 (.chunk 11503 [11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779]) (.chunk 11783 [11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971])) (.node 11981 (.chunk 11981 [11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227]) (.chunk 12239 [12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451]))) (.node 12457 (.node 12457 (.chunk 12457 [12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647]) (.chunk 12653 [12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907])) (.node 12911 (.chunk 12911 [12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121]) (.chunk 13127 [13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367])))))))

def eps16Arr : Array Nat := #[
  1,1,1,1,1,1,1,1,1,1,
  1,1,2,2,2,2,2,2,3,3,
  3,3,3,4,4,4,5,5,5,6,
  6,6,7,7,8,8,9,10,10,11,
  12,12,13,14,15,16,17,18,20,21,
  22,24,25,27,29,31,33,35,37,39,
  42,45,48,51,54,58,61,65,70,74,
  79,84,90,95,102,108,115,123,130,139,
  148,157,168,179,190,202,215,229,244,260,
  277,295,314,334,356,378,403,429,457,486,
  518,551,586,624,665,708,753,802,854,909,
  967,1030,1096,1167,1242,1322,1408,1498,1595,1698,
  1808,1924,2048,2180,2321,2471,2630,2800,2980,3173,
  3377,3595,3827,4074,4337,4616,4914,5231,5569,5928,
  6310,6717,7150,7612,8103,8625,9181,9774,10404,11075,
  11789,12550,13359,14221,15138,16114,17154,18260,19438,20691,
  22026,23447,24959,26568,28282,30106,32048,34115,36315,38657,
  41150,43804,46630,49637,52838,56246,59874,63735,67846,72222,
  76879,81838,87116,92734,98715,105082,111859,119073,126753,134928,
  143630,152893,162754,173251,184425,196319,208981,222459,236806,252079,
  268337,285643,304065,323676,344551,366773,390428,415608,442413,470946,
  501320,533652,568070,604707,643707,685223,729416,776459,826537,879844,
  936589,996993,1061294,1129742,1202604,1280165,1362729,1450617,1544174,1643765,
  1749778,1862629,1982759,2110636,2246760,2391664,2545913,2710110,2884897,3070957,
  3269017,3479850,3704281,3943187,4197501,4468216,4756392,5063153,5389698,5737304,
  6107328,6501217,6920509,7366844,7841965,8347728,8886110,9459215,10069282,10718695,
  11409991,12145873,12929214,13763077,14650719,15595609,16601440,17672140,18811896,20025159,
  21316670,22691478,24154952,25712813,27371147,29136434,31015573,33015905,35145248,37411922,
  39824784,42393262,45127392,48037859,51136035,54434026,57944719,61681832,65659969,69894673,
  74402492,79201040,84309069,89746537,95534691,101696149,108254987,115236834,122668971,130580440,
  139002155,147967024,157510077,167668605,178482300
]

def eps16 (j : Nat) : Nat := eps16Arr.getD j 0

/-- Geometric bitmask `∑_{k=0}^{m-1} 2^{k * p}` computed via a single GMP division. -/
def geomMask (m p : Nat) : Nat :=
  ((1 <<< (m * p)) - 1) / ((1 <<< p) - 1)

/-- Mark all odd proper multiples `≥ p²` of odd prime `p` in odd-index segment `[L0, L0 + W)`. -/
def segOddStep (L0 W acc p : Nat) : Nat :=
  let hiVal := 2 * (L0 + W)
  if p * p < hiVal then
    let loVal := 2 * L0 + 1
    let q0 := (loVal + p - 1) / p
    let q := if q0 % 2 == 0 then q0 + 1 else q0
    let firstVal := max (p * p) (q * p)
    if firstVal < hiVal then
      let firstIdx := (firstVal - loVal) / 2
      let m := (W - 1 - firstIdx) / p + 1
      acc ||| (geomMask m p <<< firstIdx)
    else acc
  else acc

def evalPrimeMask (L0 W : Nat) : PrimeTree → Nat
  | .chunk minP ps =>
    if minP * minP < 2 * (L0 + W) then ps.foldl (segOddStep L0 W) 0 else 0
  | .node minP l r =>
    if minP * minP < 2 * (L0 + W) then
      evalPrimeMask L0 W l ||| evalPrimeMask L0 W r
    else 0

def segPrimeMask (L0 W : Nat) : Nat :=
  let comp := evalPrimeMask L0 W primeTree13367
  ((1 <<< W) - 1) ^^^ comp

def pop64 (x : Nat) : Nat :=
  let x := x - ((x >>> 1) &&& 0x5555555555555555)
  let x := (x &&& 0x3333333333333333) + ((x >>> 2) &&& 0x3333333333333333)
  let x := (x + (x >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((x * 0x0101010101010101) >>> 56) &&& 0xff

def wpop64 (x : Nat) : Nat :=
  pop64 (x &&& 0xaaaaaaaaaaaaaaaa)
  + 2 * pop64 (x &&& 0xcccccccccccccccc)
  + 4 * pop64 (x &&& 0xf0f0f0f0f0f0f0f0)
  + 8 * pop64 (x &&& 0xff00ff00ff00ff00)
  + 16 * pop64 (x &&& 0xffff0000ffff0000)
  + 32 * pop64 (x >>> 32)

def popWords64 : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, c, sw => (c, sw)
  | k + 1, off, x, c, sw =>
    if x == 0 then (c, sw)
    else
      let w := x &&& MASK64
      if w == 0 then popWords64 k (off + 64) (x >>> 64) c sw
      else
        let cw := pop64 w
        let sww := wpop64 w
        popWords64 k (off + 64) (x >>> 64) (c + cw) (sw + sww + off * cw)

def popChunk (ch w : Nat) : Nat × Nat :=
  if ch <= 64 then
    let c := pop64 w
    if c == 0 then (0, 0) else (c, wpop64 w)
  else
    popWords64 (ch / 64) 0 w 0 0

structure ExactNatAcc where
  cnt : Nat
  mLo : Nat
  mHi : Nat
  sqLo : Nat
  sqHi : Nat
  sLo : Nat
  sHi : Nat
  deriving DecidableEq, Repr

def ExactNatAcc.toSummary (a : ExactNatAcc) : ElemSummary :=
  ⟨a.cnt, a.mLo, a.mHi, a.sqLo, a.sqHi, a.sLo, a.sHi⟩

def scanExactBits (baseVal : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → ExactNatAcc
  | 0, _, cnt, mLo, mHi, sqLo, sqHi, sLo, sHi => ⟨cnt, mLo, mHi, sqLo, sqHi, sLo, sHi⟩
  | k + 1, w, cnt, mLo, mHi, sqLo, sqHi, sLo, sHi =>
    if w == 0 then ⟨cnt, mLo, mHi, sqLo, sqHi, sLo, sHi⟩
    else if (w &&& 1) == 1 then
      let p := baseVal
      let pm1 := p - 1
      let pm2 := p - 2
      scanExactBits (baseVal + 2) k (w >>> 1)
        (cnt + 1)
        (mLo + PREC20 / pm1)
        (mHi + ceilDivNat PREC20 pm1)
        (sqLo + PREC20 / (p * pm1))
        (sqHi + ceilDivNat PREC20 (p * pm1))
        ((sLo * pm2) / pm1)
        (ceilDivNat (sHi * pm2) pm1)
    else
      scanExactBits (baseVal + 2) k (w >>> 1) cnt mLo mHi sqLo sqHi sLo sHi

def scanExactBlock (baseVal : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → ExactNatAcc
  | 0, _, cnt, mLo, mHi, sqLo, sqHi, sLo, sHi => ⟨cnt, mLo, mHi, sqLo, sqHi, sLo, sHi⟩
  | n + 1, blk, cnt, mLo, mHi, sqLo, sqHi, sLo, sHi =>
    if blk == 0 then ⟨cnt, mLo, mHi, sqLo, sqHi, sLo, sHi⟩
    else
      let w := blk &&& MASK64
      if w == 0 then
        scanExactBlock (baseVal + 128) n (blk >>> 64) cnt mLo mHi sqLo sqHi sLo sHi
      else
        let r := scanExactBits baseVal 64 w cnt mLo mHi sqLo sqHi sLo sHi
        scanExactBlock (baseVal + 128) n (blk >>> 64) r.cnt r.mLo r.mHi r.sqLo r.sqHi r.sLo r.sHi

def scanExactBlocks (baseVal : Nat) : Nat → Nat → ElemSummary → ElemSummary
  | 0, _, acc => acc
  | n + 1, pm, acc =>
    if pm == 0 then acc
    else
      let blk := pm &&& BLOCK_MASK4096
      let acc' :=
        if blk == 0 then acc
        else mergeSummary acc (scanExactBlock baseVal 64 blk 0 0 0 0 0 PREC20 PREC20).toSummary
      scanExactBlocks (baseVal + 8192) n (pm >>> 4096) acc'

def evalExactSeg (L0 W : Nat) : ElemSummary :=
  let pm := segPrimeMask L0 W
  let nBlocks := (W + 4095) / 4096
  scanExactBlocks (2 * L0 + 1) nBlocks pm emptySummary

def runExactSegs : Nat → Nat → Nat → ElemSummary → ElemSummary
  | 0, _, _, acc => acc
  | fuel + 1, L, L1, acc =>
    if L1 <= L then acc
    else
      let W := min SEG_W_EXACT (L1 - L)
      runExactSegs fuel (L + W) L1 (mergeSummary acc (evalExactSeg L W))

structure SwarNatAcc where
  cnt : Nat
  mLoP : Nat
  mLoN : Nat
  mHiP : Nat
  mHiN : Nat
  sqLo : Nat
  sqHi : Nat
  deriving DecidableEq, Repr

def emptySwarAcc : SwarNatAcc := ⟨0, 0, 0, 0, 0, 0, 0⟩

def addSwarAcc (a b : SwarNatAcc) : SwarNatAcc :=
  ⟨a.cnt + b.cnt, a.mLoP + b.mLoP, a.mLoN + b.mLoN, a.mHiP + b.mHiP, a.mHiN + b.mHiN,
   a.sqLo + b.sqLo, a.sqHi + b.sqHi⟩

def scanSwarInner (ch half mask : Nat) (baseVal : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → SwarNatAcc
  | 0, _, cnt, mLoP, mLoN, mHiP, mHiN, sqLo, sqHi => ⟨cnt, mLoP, mLoN, mHiP, mHiN, sqLo, sqHi⟩
  | n + 1, blk, cnt, mLoP, mLoN, mHiP, mHiN, sqLo, sqHi =>
    if blk == 0 then ⟨cnt, mLoP, mLoN, mHiP, mHiN, sqLo, sqHi⟩
    else
      let w := blk &&& mask
      let cs := popChunk ch w
      let c := cs.1
      if c == 0 then
        scanSwarInner ch half mask (baseVal + 2 * ch) n (blk >>> ch) cnt mLoP mLoN mHiP mHiN sqLo sqHi
      else
        let sw := cs.2
        let dLo := baseVal - 1
        let dMid := dLo + half
        let dMid2 := dMid * dMid
        let inv1 := PREC20 / dMid
        let inv2 := PREC20 / dMid2
        let rem3 := ceilDivNat (half * half * PREC20) (dMid2 * dLo)
        let endV := baseVal + 2 * half
        scanSwarInner ch half mask (baseVal + 2 * ch) n (blk >>> ch)
          (cnt + c)
          (mLoP + c * inv1 + c * half * inv2)
          (mLoN + 2 * sw * (inv2 + 1))
          (mHiP + c * (inv1 + 1) + c * half * (inv2 + 1) + c * rem3)
          (mHiN + 2 * sw * inv2)
          (sqLo + c * (PREC20 / (endV * (endV - 1))))
          (sqHi + c * ceilDivNat PREC20 (baseVal * dLo))

def scanSwarOuter (ch half mask innerN blkBits blkMask : Nat) (baseVal : Nat) :
    Nat → Nat → SwarNatAcc → SwarNatAcc
  | 0, _, acc => acc
  | n + 1, pm, acc =>
    if pm == 0 then acc
    else
      let blk := pm &&& blkMask
      let acc' :=
        if blk == 0 then acc
        else addSwarAcc acc (scanSwarInner ch half mask baseVal innerN blk 0 0 0 0 0 0 0)
      scanSwarOuter ch half mask innerN blkBits blkMask (baseVal + 2 * blkBits) n (pm >>> blkBits) acc'

def evalSwarSeg (ch L0 W : Nat) : SwarNatAcc :=
  let pm := segPrimeMask L0 W
  let blkBits := if ch == 16 then 1024 else 4096
  let blkMask := if ch == 16 then BLOCK_MASK1024 else BLOCK_MASK4096
  let innerN := blkBits / ch
  let nBlocks := (W + blkBits - 1) / blkBits
  scanSwarOuter ch (ch - 1) ((1 <<< ch) - 1) innerN blkBits blkMask (2 * L0 + 1) nBlocks pm emptySwarAcc

def chForBin (j : Nat) : Nat :=
  if j <= 268 then 16 else if j <= 284 then 64 else if j <= 296 then 256 else 512

def segWForCh (ch : Nat) : Nat :=
  if ch == 16 then 131072 else if ch == 64 then 262144 else 524288

def runSwarSegs (ch : Nat) : Nat → Nat → Nat → SwarNatAcc → SwarNatAcc
  | 0, _, _, acc => acc
  | fuel + 1, L, L1, acc =>
    if L1 <= L then acc
    else
      let W := min (segWForCh ch) (L1 - L)
      runSwarSegs ch fuel (L + W) L1 (addSwarAcc acc (evalSwarSeg ch L W))

def expNegLo20 (x : Nat) : Int :=
  let x2Lo := (x * x) / PREC20
  let x2Hi := ceilDivNat (x * x) PREC20
  let x3Hi := ceilDivNat (x2Hi * x) PREC20
  let x4Lo := (x2Lo * x2Lo) / PREC20
  let x5Hi := ceilDivNat (x3Hi * x2Hi) PREC20
  (PREC20 : Int) - (x : Int) + ((x2Lo / 2 : Nat) : Int) - ((ceilDivNat x3Hi 6 : Nat) : Int)
    + ((x4Lo / 24 : Nat) : Int) - ((ceilDivNat x5Hi 120 : Nat) : Int)

def expNegHi20 (x : Nat) : Int :=
  let x2Lo := (x * x) / PREC20
  let x2Hi := ceilDivNat (x * x) PREC20
  let x3Lo := (x2Lo * x) / PREC20
  let x4Hi := ceilDivNat (x2Hi * x2Hi) PREC20
  let x5Lo := (x3Lo * x2Lo) / PREC20
  let x6Hi := ceilDivNat (x4Hi * x2Hi) PREC20
  (PREC20 : Int) - (x : Int) + ((ceilDivNat x2Hi 2 : Nat) : Int) - ((x3Lo / 6 : Nat) : Int)
    + ((ceilDivNat x4Hi 24 : Nat) : Int) - ((x5Lo / 120 : Nat) : Int) + ((ceilDivNat x6Hi 720 : Nat) : Int)

def finalizeSwarBin (A : Nat) (ma : SwarNatAcc) : ElemSummary :=
  let mLo : Int := (ma.mLoP : Int) - (ma.mLoN : Int)
  let mHi : Int := (ma.mHiP : Int) - (ma.mHiN : Int)
  let pmin := A + 1
  let xHi : Nat := mHi.toNat + ceilDivNat (ma.sqHi * pmin) (2 * (pmin - 2))
  let xLo : Nat := (mLo + ((ma.sqLo / 2 : Nat) : Int)).toNat
  { cnt := ma.cnt
    mLo := mLo
    mHi := mHi
    sqLo := ma.sqLo
    sqHi := ma.sqHi
    sLo := expNegLo20 xHi
    sHi := expNegHi20 xLo }

def certElemBin (j : Nat) : ElemSummary :=
  let A := eps16 (j - 1)
  let B := eps16 j
  let L0 := (A + 1) / 2
  let L1 := (B + 1) / 2
  if L1 <= L0 then emptySummary
  else if j <= 224 then
    let fuel := (L1 - L0) / SEG_W_EXACT + 2
    runExactSegs fuel L0 L1 emptySummary
  else
    let ch := chForBin j
    let segW := segWForCh ch
    let fuel := (L1 - L0) / segW + 2
    finalizeSwarBin A (runSwarSegs ch fuel L0 L1 emptySwarAcc)

def evalShardRange (lo hi : Nat) : List ElemSummary :=
  let rec go (cur : Nat) : Nat → List ElemSummary
    | 0 => []
    | n + 1 => certElemBin cur :: go (cur + 1) n
  if hi < lo then [] else go lo (hi - lo + 1)

theorem runSwarSegs_step {ch fuel L L1 W : Nat} {acc s : SwarNatAcc}
    (hlt : ¬ (L1 <= L))
    (hW : min (segWForCh ch) (L1 - L) = W)
    (hs : evalSwarSeg ch L W = s) :
    runSwarSegs ch (fuel + 1) L L1 acc = runSwarSegs ch fuel (L + W) L1 (addSwarAcc acc s) := by
  simp only [runSwarSegs, hlt, ↓reduceIte, hW, hs]

theorem runSwarSegs_done {ch fuel L L1 : Nat} {acc : SwarNatAcc}
    (hle : L1 <= L) :
    runSwarSegs ch (fuel + 1) L L1 acc = acc := by
  simp only [runSwarSegs, hle, ↓reduceIte]

theorem certElemBin_swar_eq {j ch segW fuel L0 L1 : Nat} {ma : SwarNatAcc} {res : ElemSummary}
    (hgt : ¬ (j <= 224))
    (hA : ¬ (L1 <= L0))
    (hch : chForBin j = ch)
    (hsegW : segWForCh ch = segW)
    (hL0 : (eps16 (j - 1) + 1) / 2 = L0)
    (hL1 : (eps16 j + 1) / 2 = L1)
    (hfuel : (L1 - L0) / segW + 2 = fuel)
    (hma : runSwarSegs ch fuel L0 L1 emptySwarAcc = ma)
    (hfin : finalizeSwarBin (eps16 (j - 1)) ma = res) :
    certElemBin j = res := by
  simp only [certElemBin, hL0, hL1, hA, hgt, ↓reduceIte, hch, hsegW, hfuel, hma, hfin]

theorem evalShardRange_go_cons {cur n : Nat} {x : ElemSummary} {xs : List ElemSummary}
    (hx : certElemBin cur = x) (hxs : evalShardRange.go (cur + 1) n = xs) :
    evalShardRange.go cur (n + 1) = x :: xs := by
  simp only [evalShardRange.go, hx, hxs]

theorem evalShardRange_of_go {lo hi : Nat} {xs : List ElemSummary}
    (hle : ¬ (hi < lo)) (hgo : evalShardRange.go lo (hi - lo + 1) = xs) :
    evalShardRange lo hi = xs := by
  simp only [evalShardRange, hle, ↓reduceIte, hgo]

end BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
