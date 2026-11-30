import Mathlib
import Conjectures.Cuts.Task68e1f26148efbfab14490b00

/-!
Periodic masks and packed count and moment proofs are adapted from
Conjectures/Cuts/Task16e69cc98eb5e79078b13618.lean (Apache-2.0).
The real-to-integer bridge follows
Conjectures/Cuts/Cut91ccdadb8083834216d7f350.lean (Apache-2.0).
-/

namespace MertensLowerPeriodic

def pp (i : ℕ) : ℕ := (2 ^ 128) ^ (i / 128) * 2 ^ Nat.mod i 128

theorem pp_eq (i : ℕ) : pp i = 2 ^ i := by
  rw [pp, ← pow_mul, ← pow_add]
  exact congrArg (fun j : ℕ => (2 : ℕ) ^ j) (Nat.div_add_mod i 128)

def prepMask (w d : ℕ) : ℕ :=
  (pp (d * (2 + w / d)) - 1) / (pp d - 1) * (pp d - 2)

private def digits (d n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range n, (2 ^ d : ℕ) ^ k) * (2 ^ d - 2)

private theorem prepMask_eq (w d : ℕ) (hd : 2 ≤ d) :
    prepMask w d = digits d (2 + w / d) := by
  have hb : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  simp only [prepMask, pp_eq, pow_mul, digits]
  rw [← geom_sum_mul_of_one_le hb.le, Nat.mul_div_cancel _ (by omega)]

private theorem digits_succ (d n : ℕ) :
    digits d (n + 1) = 2 ^ d * digits d n + (2 ^ d - 2) := by
  simp only [digits, geom_sum_succ]
  ring

private theorem digits_bit (d n j : ℕ) (hd : 2 ≤ d) (hj : j < d * n)
    (hn : ¬ d ∣ j) : (digits d n).testBit j = true := by
  have hb : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [digits_succ, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with h
    · have hpos : j ≠ 0 := fun he => hn (he ▸ dvd_zero d)
      have hbit : (1 : ℕ).testBit j = false :=
        Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hpos)
      rw [show (2 : ℕ) = 1 + 1 by decide, Nat.testBit_two_pow_sub_succ hb, hbit]
      simp [h]
    · apply ih (j - d)
      · rw [Nat.mul_succ] at hj
        omega
      · intro hm
        exact hn (Nat.sub_add_cancel (by omega : d ≤ j) ▸ dvd_add hm (dvd_refl d))

theorem prepMask_nondiv_bit (w l i d : ℕ) (hi : i < w)
    (hd : 2 ≤ d) (hn : ¬d ∣ l+i) :
    (prepMask w d >>> Nat.mod l d).testBit i = true := by
  rw [Nat.testBit_shiftRight, prepMask_eq w d hd]
  apply digits_bit d _ _ hd
  · have h₁ : Nat.mod l d < d := Nat.mod_lt l (by omega : 0 < d)
    have h₂ := Nat.mod_lt w (by omega : 0 < d)
    have h₃ := Nat.div_add_mod w d
    rw [Nat.mul_add, Nat.mul_two]
    omega
  · intro h
    exact hn (Nat.dvd_of_mod_eq_zero ((Nat.mod_add_mod l d i).symm.trans (Nat.mod_eq_zero_of_dvd h)))

theorem prepMask_prime_bit (w l i d : ℕ) (hi : i < w) (hp : (l+i).Prime)
    (hd : 2 ≤ d) (hlt : d < l+i) :
    (prepMask w d >>> Nat.mod l d).testBit i = true := by
  rw [Nat.testBit_shiftRight, prepMask_eq w d hd]
  apply digits_bit d _ _ hd
  · have h₁ : Nat.mod l d < d := Nat.mod_lt l (by omega : 0 < d)
    have h₂ := Nat.mod_lt w (by omega : 0 < d)
    have h₃ := Nat.div_add_mod w d
    rw [Nat.mul_add, Nat.mul_two]
    omega
  · intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    have he : Nat.mod (l + i) d = 0 := (Nat.mod_add_mod l d i).symm.trans hm
    have hdiv := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero he)
    omega

theorem fold_land_bit (masks : List ℕ) (acc i : ℕ) (ha : acc.testBit i = true)
    (hs : ∀ m ∈ masks, m.testBit i = true) :
    (masks.foldl Nat.land acc).testBit i = true := by
  induction masks generalizing acc with
  | nil => exact ha
  | cons m ms ih =>
    apply ih
    · change ((acc &&& m).testBit i) = true
      simp [Nat.testBit_and, ha, hs m (by simp)]
    · exact fun x hx => hs x (by simp [hx])

theorem fold_masks_prime_bit (w l i : ℕ) (ds : List ℕ) (hi : i < w)
    (hp : (l+i).Prime) (hs : ∀ d ∈ ds, 2 ≤ d ∧ d < l+i) :
    ((ds.map (fun d => prepMask w d >>> Nat.mod l d)).foldl Nat.land (pp w - 1)).testBit i =
      true := by
  apply fold_land_bit
  · simp [pp_eq, hi]
  · intro m h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact prepMask_prime_bit w l i d hi hp (hs d hd).1 (hs d hd).2


private theorem digits_zero_bit (d n j : ℕ) (hd : 2 ≤ d) (hj : j < d * n)
    (hn : d ∣ j) : (digits d n).testBit j = false := by
  have hb : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [digits_succ, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with h
    · have hj0 : j = 0 := by
        obtain ⟨k, hk⟩ := hn
        by_contra! hnz
        have hk0 : 1 ≤ k := by
          by_contra! hbad
          have : k = 0 := by omega
          simp_all
        have := Nat.mul_le_mul_left d hk0
        omega
      subst j
      rw [show (2 : ℕ) = 1 + 1 by decide, Nat.testBit_two_pow_sub_succ hb]
      simp [h]
    · apply ih (j - d)
      · rw [Nat.mul_succ] at hj
        omega
      · exact Nat.dvd_sub hn (dvd_refl d)

theorem prepMask_composite_bit (w l i d : ℕ) (hi : i < w)
    (hd : 2 ≤ d) (hdiv : d ∣ l+i) :
    (prepMask w d >>> Nat.mod l d).testBit i = false := by
  rw [Nat.testBit_shiftRight, prepMask_eq w d hd]
  apply digits_zero_bit d _ _ hd
  · have h₁ : Nat.mod l d < d := Nat.mod_lt l (by omega : 0 < d)
    have h₂ := Nat.mod_lt w (by omega : 0 < d)
    have h₃ := Nat.div_add_mod w d
    rw [Nat.mul_add, Nat.mul_two]
    omega
  · apply Nat.dvd_of_mod_eq_zero
    exact (Nat.mod_add_mod l d i).trans (Nat.mod_eq_zero_of_dvd hdiv)

theorem fold_land_bit_iff (masks : List ℕ) (acc i : ℕ) :
    (masks.foldl Nat.land acc).testBit i = true ↔
      acc.testBit i = true ∧ ∀ m ∈ masks, m.testBit i = true := by
  induction masks generalizing acc with
  | nil => simp
  | cons m ms ih =>
    rw [List.foldl_cons, ih]
    change ((acc &&& m).testBit i = true ∧ _) ↔ _
    simp only [Nat.testBit_and, Bool.and_eq_true, List.mem_cons]
    constructor
    · rintro ⟨⟨ha, hm⟩, hs⟩
      exact ⟨ha, fun x hx => hx.elim (fun e => e ▸ hm) (hs x)⟩
    · rintro ⟨ha, hs⟩
      exact ⟨⟨ha, hs m (Or.inl rfl)⟩, fun x hx => hs x (Or.inr hx)⟩

end MertensLowerPeriodic

open Finset

namespace MertensLowerPacked

def mask (w h : ℕ) : ℕ := ((2^w)^h-1)/(2^w-1)

def bit (v i : ℕ) : ℕ := (v.testBit i).toNat

def countSpec (v w h : ℕ) := ∑ j ∈ range h, bit v (w*j)

def momentSpec (v w h : ℕ) := ∑ j ∈ range h, j * bit v (w*j)

private def unpack (v lanes u u2 : ℕ) : ℕ × ℕ :=
  let z := Nat.mod (v &&& lanes) u2
  (Nat.mod z u, z / u)

def decode (v w h : ℕ) : ℕ × ℕ :=
  let u := 2^w-1
  unpack v (mask w h) u (u^2)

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

private theorem pow_lift (u j : ℕ) : ∃ t : ℕ, (1+u)^j = 1 + u*j + u^2*t := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨j+t*(1+u), ?_⟩
    rw [pow_succ,ht]
    ring

private theorem packed_lift {w : ℕ} (hw : 0 < w) (h v : ℕ) :
    ∃ t : ℕ, (v &&& mask w h) = countSpec v w h + (2^w-1)*momentSpec v w h + (2^w-1)^2*t := by
  induction h with
  | zero => exact ⟨0, by simp [mask,countSpec,momentSpec]⟩
  | succ h ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨s,hs⟩ := pow_lift (2^w-1) h
    have hb : 1+(2^w-1) = 2^w := by have := Nat.one_lt_two_pow hw.ne'; omega
    rw [hb,←pow_mul] at hs
    refine ⟨t+s*bit v (w*h), ?_⟩
    rw [packed_add hw, ht, hs]
    simp only [countSpec,momentSpec,sum_range_succ]
    ring

theorem decode_eq {w h v : ℕ} (hw : 0 < w) (hc : countSpec v w h < 2^w-1)
    (hm : momentSpec v w h < 2^w-1) :
    decode v w h = (countSpec v w h, momentSpec v w h) := by
  obtain ⟨t,ht⟩ := packed_lift hw h v
  let u := 2^w-1
  let c := countSpec v w h
  let m := momentSpec v w h
  change c < u at hc
  change m < u at hm
  change (v &&& mask w h) = c + u*m + u^2*t at ht
  have hu : 0 < u := by omega
  have hs : c + u*m < u^2 := by
    calc
      c + u*m < u + u*m := Nat.add_lt_add_right hc _
      _ = u*(m+1) := by ring
      _ ≤ u*u := Nat.mul_le_mul_left _ hm
      _ = u^2 := by ring
  change (HMod.hMod (HMod.hMod (v &&& mask w h) (u^2)) u, HMod.hMod (v &&& mask w h) (u^2)/u) = _
  rw [ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hc,Nat.add_mul_div_left _ _ hu,Nat.div_eq_of_lt hc,zero_add]

private theorem bit_le (v i : ℕ) : bit v i ≤ 1 := by
  unfold bit
  cases v.testBit i <;> decide

private theorem count_le (v w h : ℕ) : countSpec v w h ≤ h := by
  calc
    _ ≤ ∑ _j ∈ range h, 1 := sum_le_sum (fun j _ => bit_le v (w*j))
    _ = _ := by simp

private theorem moment_le (v w h : ℕ) : momentSpec v w h ≤ h*h := by
  calc
    _ ≤ ∑ _j ∈ range h, h := by
      apply sum_le_sum
      intro j hj
      exact (Nat.mul_le_mul_left j (bit_le v (w*j))).trans (by simpa using (mem_range.mp hj).le)
    _ = _ := by simp

private theorem range_grid (f : ℕ → ℕ) (w h : ℕ) :
    ∑ i ∈ range (w*h), f i = ∑ r ∈ range w, ∑ j ∈ range h, f (w*j+r) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]

-- 每列使用相同的掩码和模数。
def block (v w h : ℕ) : ℕ × ℕ :=
  let lanes := mask w h
  let u := 2^w-1
  let u2 := u^2
  (List.range w).foldl (fun acc r =>
    let cm := unpack (v >>> r) lanes u u2
    (acc.1+cm.1, acc.2+r*cm.1+w*cm.2)) (0,0)

private theorem fold_pair (f g : ℕ → ℕ) (w : ℕ) (c m : ℕ) :
    (List.range w).foldl (fun (acc : ℕ × ℕ) r => (acc.1+f r, acc.2+g r)) (c,m) =
    (c + ∑ r ∈ range w, f r, m + ∑ r ∈ range w, g r) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ,List.foldl_append]
    simp [ih,sum_range_succ,Nat.add_assoc]

theorem block_eq (v w h : ℕ) (hw : 0 < w) (hc : h < 2^w-1) (hm : h*h < 2^w-1) :
    block v w h = (∑ i ∈ range (w*h), bit v i, ∑ i ∈ range (w*h), i * bit v i) := by
  have spec (r : ℕ) := decode_eq (v := v >>> r) hw ((count_le _ _ _).trans_lt hc) ((moment_le _ _ _).trans_lt hm)
  change (List.range w).foldl (fun acc r => (acc.1+(decode (v >>> r) w h).1,
    acc.2+r*(decode (v >>> r) w h).1+w*(decode (v >>> r) w h).2)) (0,0) = _
  simp_rw [spec]
  simp only [Nat.add_assoc]
  rw [fold_pair,range_grid (fun i => bit v i),range_grid (fun i => i*bit v i)]
  simp only [Nat.zero_add,Prod.mk.injEq]
  constructor
  · simp [countSpec,bit,Nat.testBit_shiftRight,Nat.add_comm]
  · apply sum_congr rfl
    intro r _
    simp only [countSpec,momentSpec,Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [bit,Nat.testBit_shiftRight,Nat.add_comm r (w*j)]
    ring

-- 任意起点的区块；下标和相对于区块左端点。
theorem block_shift_eq (v s w h : ℕ) (hw : 0 < w) (hc : h < 2^w-1)
    (hm : h*h < 2^w-1) :
    block (v >>> s) w h = (∑ i ∈ range (w*h), bit v (s+i),
      ∑ i ∈ range (w*h), i*bit v (s+i)) := by
  simpa only [bit,Nat.testBit_shiftRight] using block_eq (v >>> s) w h hw hc hm

end MertensLowerPacked



namespace MertensLowerCertificate

open MertensLowerPeriodic MertensLowerPacked SmallRangeInputs.GoldbachGridLog

abbrev width : ℕ := 262144

-- 分三段计算二次幂，每段指数小，内核可以共享已算出的幂。
private def power (i : ℕ) : ℕ :=
  ((2^128:ℕ)^128)^(i/16384) * (2^128)^((HMod.hMod i 16384)/128) *
    2^(HMod.hMod (HMod.hMod i 16384) 128)

private theorem power_eq (i : ℕ) : power i = 2^i := by
  simp only [power, ← pow_mul, ← pow_add]
  apply congrArg (fun j : ℕ => 2^j)
  have h := Nat.div_add_mod i 16384
  have g := Nat.div_add_mod (HMod.hMod i 16384) 128
  omega

private def prep (d : ℕ) : ℕ × ℕ :=
  (d,(power (d*(2+width/d))-1)/(power d-1)*(power d-2))

private theorem prep_eq (d : ℕ) : (prep d).2 = prepMask width d := by
  simp [prep, prepMask, power_eq, pp_eq]

private def ds0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds0_eq : ds0 = (List.range' 0 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds1 : List ℕ := [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds1_eq : ds1 = (List.range' 512 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds2 : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds2_eq : ds2 = (List.range' 1024 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds3 : List ℕ := [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds3_eq : ds3 = (List.range' 1536 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds4 : List ℕ := [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds4_eq : ds4 = (List.range' 2048 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds5 : List ℕ := [2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds5_eq : ds5 = (List.range' 2560 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds6 : List ℕ := [3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds6_eq : ds6 = (List.range' 3072 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds7 : List ℕ := [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds7_eq : ds7 = (List.range' 3584 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds8 : List ℕ := [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds8_eq : ds8 = (List.range' 4096 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds9 : List ℕ := [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds9_eq : ds9 = (List.range' 4608 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds10 : List ℕ := [5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds10_eq : ds10 = (List.range' 5120 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds11 : List ℕ := [5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds11_eq : ds11 = (List.range' 5632 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds12 : List ℕ := [6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds12_eq : ds12 = (List.range' 6144 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds13 : List ℕ := [6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds13_eq : ds13 = (List.range' 6656 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds14 : List ℕ := [7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds14_eq : ds14 = (List.range' 7168 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds15 : List ℕ := [7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds15_eq : ds15 = (List.range' 7680 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds16 : List ℕ := [8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds16_eq : ds16 = (List.range' 8192 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds17 : List ℕ := [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds17_eq : ds17 = (List.range' 8704 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds18 : List ℕ := [9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds18_eq : ds18 = (List.range' 9216 512).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds19 : List ℕ := [9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ds19_eq : ds19 = (List.range' 9728 273).filter SmallRangeInputs.GoldbachGridPrimes.fastPrime := by decide +kernel

private def ds := ds0 ++ ds1 ++ ds2 ++ ds3 ++ ds4 ++ ds5 ++ ds6 ++ ds7 ++ ds8 ++ ds9 ++ ds10 ++ ds11 ++ ds12 ++ ds13 ++ ds14 ++ ds15 ++ ds16 ++ ds17 ++ ds18 ++ ds19

private theorem mem_ds {d : ℕ} : d ∈ ds ↔ d ≤ 10000 ∧ d.Prime := by
  have aux : d ∈ ds ↔ d ≤ 10000 ∧ SmallRangeInputs.GoldbachGridPrimes.fastPrime d = true := by
    by_cases hp : SmallRangeInputs.GoldbachGridPrimes.fastPrime d = true
    · simp only [ds, ds0_eq, ds1_eq, ds2_eq, ds3_eq, ds4_eq, ds5_eq, ds6_eq, ds7_eq, ds8_eq, ds9_eq, ds10_eq, ds11_eq, ds12_eq, ds13_eq, ds14_eq, ds15_eq, ds16_eq, ds17_eq, ds18_eq, ds19_eq, List.mem_append, List.mem_filter, List.mem_range'_1, hp, and_true]
      omega
    · simp only [ds, ds0_eq, ds1_eq, ds2_eq, ds3_eq, ds4_eq, ds5_eq, ds6_eq, ds7_eq, ds8_eq, ds9_eq, ds10_eq, ds11_eq, ds12_eq, ds13_eq, ds14_eq, ds15_eq, ds16_eq, ds17_eq, ds18_eq, ds19_eq, List.mem_append, List.mem_filter, hp]
      simp
  rw [aux]
  constructor
  · rintro ⟨hd, hp⟩
    exact ⟨hd, (SmallRangeInputs.GoldbachGridPrimes.fastPrime_spec (by omega)).mp hp⟩
  · rintro ⟨hd, hp⟩
    exact ⟨hd, (SmallRangeInputs.GoldbachGridPrimes.fastPrime_spec (by omega)).mpr hp⟩

private def selected (l : ℕ) := ds.filter (fun d => decide (d*d ≤ l+width))

private def seg (l : ℕ) : ℕ :=
  ((selected l).map (fun d => (prep d).2 >>> Nat.mod l d)).foldl Nat.land (power width-1)

private theorem seg_bit {l i : ℕ} (hl : 22027 ≤ l) (hi : i < width)
    (hcap : l+i ≤ 100000000) : (seg l).testBit i = true ↔ (l+i).Prime := by
  constructor
  · intro hb
    by_contra hn
    let d := (l+i).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hs : d*d ≤ l+i := by
      simpa only [pow_two, d] using Nat.minFac_sq_le_self (by omega : 0 < l+i) hn
    have hsmall : d ≤ 10000 := by
      by_contra! h
      have hh : 10001 ≤ d := by omega
      have hsq := Nat.mul_le_mul hh hh
      omega
    have hds : d ∈ selected l := by
      apply List.mem_filter.mpr
      exact ⟨mem_ds.mpr ⟨hsmall, hd⟩, decide_eq_true (by omega)⟩
    have hmem : (prep d).2 >>> Nat.mod l d ∈
        (selected l).map (fun e => (prep e).2 >>> Nat.mod l e) := List.mem_map.mpr ⟨d,hds,rfl⟩
    have ht := (fold_land_bit_iff _ _ _).mp hb |>.2 _ hmem
    rw [prep_eq, prepMask_composite_bit width l i d hi hd.two_le (Nat.minFac_dvd _)] at ht
    contradiction
  · intro hp
    have h := fold_masks_prime_bit width l i (selected l) hi hp (by
      intro d hd
      have hd' := mem_ds.mp (List.mem_filter.mp hd).1
      exact ⟨hd'.2.two_le, by omega⟩)
    simpa only [seg, prep_eq, power_eq, pp_eq] using h

private def prepOdd (d : ℕ) : ℕ :=
  (power (d*(2+(width/2)/d))-1)/(power d-1)*(power d-2)

private theorem prepOdd_eq (d : ℕ) : prepOdd d = prepMask (width/2) d := by
  simp [prepOdd,prepMask,power_eq,pp_eq]

private def selectedOdd (l : ℕ) := (selected l).filter (fun d => decide (d≠2))

private def oddSeg (l : ℕ) : ℕ :=
  ((selectedOdd l).map
    (fun d => prepOdd d >>> Nat.mod (l/2+(d+1)/2) d)).foldl Nat.land (power (width/2)-1)

private theorem selectedOdd_spec {l d : ℕ} (hd : d ∈ selectedOdd l) :
    d.Prime ∧ d ≤ 10000 ∧ d ≠ 2 := by
  obtain ⟨hm, hne⟩ := List.mem_filter.mp hd
  obtain ⟨hdd, hpr⟩ := mem_ds.mp (List.mem_filter.mp hm).1
  exact ⟨hpr,hdd,of_decide_eq_true hne⟩

private theorem odd_dvd_iff {l i d : ℕ} (hl : Nat.mod l 2 = 0) (hd : d.Prime) (hd2 : d ≠ 2) :
    d ∣ (l/2+(d+1)/2+i) ↔ d ∣ l+2*i+1 := by
  obtain ⟨k,hk⟩ := hd.odd_of_ne_two hd2
  change HMod.hMod l 2 = 0 at hl
  have he : 2*(l/2+(d+1)/2+i) = l+2*i+1+d := by omega
  have hnd : ¬d ∣ 2 := by
    intro hh
    have h := Nat.prime_two.eq_one_or_self_of_dvd d hh
    have := hd.two_le
    omega
  constructor
  · intro hh
    have hm : d ∣ 2*(l/2+(d+1)/2+i) := dvd_mul_of_dvd_right hh 2
    rw [he] at hm
    exact (Nat.dvd_add_iff_left (dvd_refl d)).mpr hm
  · intro hh
    have hm : d ∣ 2*(l/2+(d+1)/2+i) := by
      rw [he]
      exact dvd_add hh (dvd_refl d)
    exact (hd.dvd_mul.mp hm).resolve_left hnd

private theorem oddSeg_bit {l i : ℕ} (hl : 22027 ≤ l) (heven : Nat.mod l 2 = 0)
    (hi : i < width/2) (hcap : l+2*i+1 ≤ 100000000) :
    (oddSeg l).testBit i = true ↔ (l+2*i+1).Prime := by
  constructor
  · intro hb
    by_contra hn
    let d := (l+2*i+1).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hdiv : d ∣ l+2*i+1 := Nat.minFac_dvd _
    have hd2 : d ≠ 2 := by
      intro h
      have h' : 2 ∣ l+2*i+1 := h ▸ hdiv
      have hh := Nat.mod_eq_zero_of_dvd h'
      change HMod.hMod (l+2*i+1) 2 = 0 at hh
      change HMod.hMod l 2 = 0 at heven
      omega
    have hs : d*d ≤ l+2*i+1 := by
      simpa only [pow_two,d] using Nat.minFac_sq_le_self (by omega : 0 < l+2*i+1) hn
    have hsmall : d ≤ 10000 := by
      by_contra! h
      have hh : 10001 ≤ d := by omega
      have hsq := Nat.mul_le_mul hh hh
      omega
    have hm : d ∈ selected l := List.mem_filter.mpr
      ⟨mem_ds.mpr ⟨hsmall,hd⟩, decide_eq_true (by omega)⟩
    have hds : d ∈ selectedOdd l := List.mem_filter.mpr ⟨hm,decide_eq_true hd2⟩
    have hmem : prepOdd d >>> Nat.mod (l/2+(d+1)/2) d ∈
        (selectedOdd l).map (fun e => prepOdd e >>> Nat.mod (l/2+(e+1)/2) e) :=
      List.mem_map.mpr ⟨d,hds,rfl⟩
    have ht := (fold_land_bit_iff _ _ _).mp hb |>.2 _ hmem
    rw [prepOdd_eq, prepMask_composite_bit (width/2) (l/2+(d+1)/2) i d hi hd.two_le
      ((odd_dvd_iff heven hd hd2).mpr hdiv)] at ht
    contradiction
  · intro hp
    apply fold_land_bit
    · simp [power_eq, hi]
    · intro m hm
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hpr,hsmall,hne⟩ := selectedOdd_spec hd
      rw [prepOdd_eq]
      apply prepMask_nondiv_bit (width/2) (l/2+(d+1)/2) i d hi hpr.two_le
      intro he
      have hh := hp.eq_one_or_self_of_dvd d ((odd_dvd_iff heven hpr hne).mp he)
      have := hpr.two_le
      omega

private def segment (small : Bool) (l : ℕ) : ℕ :=
  if small then seg l else oddSeg l

private def window (v s h : ℕ) : ℕ :=
  (v >>> s) &&& (power h-1)

private theorem window_bit {v s i h : ℕ} (hi : i<h) :
    (window v s h).testBit i = v.testBit (s+i) := by
  simp [window,power_eq,Nat.testBit_shiftRight,hi]


private abbrev D : ℕ := 18446744073709551616

private noncomputable def f (p : ℕ) : ℝ := if p.Prime then 1/(p:ℝ) else 0

private noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ range n, f p

private noncomputable def main (n : ℕ) : ℝ :=
  Real.log (Real.log (n:ℝ)) + 0.261498 - 2964e-9 / Real.log (n:ℝ)

private theorem S_eq (n : ℕ) : S n = ∑ p ∈ (range n).filter Nat.Prime, 1/(p:ℝ) := by
  rw [sum_filter]
  rfl

private theorem S_mono : Monotone S := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg (range_mono hab)
  intro p _ _
  unfold f
  split <;> positivity

private theorem S_extend (a h : ℕ) : S (a+h) = S a + ∑ i ∈ range h, f (a+i) := by
  simpa only [S, Nat.add_comm a] using (sum_range_add f a h)

private theorem main_mono {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) : main a ≤ main b := by
  have hm := Conjectures.Cuts.Task68e1f26148efbfab14490b00_aux.main_term_mono
    (x := (a:ℝ)) (y := (b:ℝ)) (by exact_mod_cast (by omega : 1 < a)) (by exact_mod_cast hab)
  unfold main
  linarith

private def checkBounds (u ll q : ℕ) : Bool :=
  decide (D*(ll+261498000) ≤ 1000000000*q + D*(2964*scale/u))

private theorem checkBounds_sound {b q u ll : ℕ} (hb : 3 ≤ b)
    (hlog : Real.log (b:ℝ) ≤ (u:ℝ)/1000000000)
    (hloglog : Real.log (Real.log (b:ℝ)) ≤ (ll:ℝ)/1000000000)
    (hg : checkBounds u ll q = true) : main b ≤ (q:ℝ)/D := by
  let k := 2964*scale/u
  have hpos : 0 < Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hmul : (k:ℝ)*(u:ℝ) ≤ 2964*1000000000 := by
    have h := Nat.div_mul_le_self (2964*scale) u
    change k*u ≤ _ at h
    exact_mod_cast h
  have hc : (k:ℝ)/1000000000 ≤ 2964e-9 / Real.log (b:ℝ) := by
    apply (le_div_iff₀ hpos).mpr
    have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)
    linarith only [h, hmul, show (k:ℝ)*((u:ℝ)/1000000000) = (k:ℝ)*u/1000000000 by ring,
      show (k:ℝ)/1000000000 * Real.log (b:ℝ) = (k:ℝ)*Real.log (b:ℝ)/1000000000 by ring]
  have hn : D*(ll+261498000) ≤ 1000000000*q + D*k := of_decide_eq_true hg
  have hr : (D:ℝ)*((ll:ℝ)+261498000) ≤ 1000000000*(q:ℝ)+(D:ℝ)*k := by
    exact_mod_cast hn
  unfold main
  norm_num [D] at hr ⊢
  linarith only [hr,hloglog,hc]

private def checkGrid (b q : ℕ) : Bool :=
  checkBounds (logUpper b 1) (logLogUpper b) q

private theorem checkGrid_sound {b q : ℕ} (hb : 3 ≤ b)
    (hg : checkGrid b q = true) : main b ≤ (q:ℝ)/D := by
  apply checkBounds_sound hb _ _ hg
  · simpa [scale] using log_le_logUpper b 1 (by decide) (by omega)
  · simpa [scale] using log_log_le_logLogUpper b hb

private def up (x y : ℕ) : ℕ := x/y+1

private theorem up_ge (x y : ℕ) (hy : 0 < y) : (x:ℝ)/y ≤ (up x y:ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hy)).mpr
  exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (x/y)) hy).le

private theorem log_affine {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y ≤ Real.log x+(y-x)/x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  rw [sub_div, div_self hx.ne']
  linarith

private def anchorUpper (a u b : ℕ) : ℕ := u+up (1000000000*(b-a)) a

private def anchorLogLog (a u ll b : ℕ) : ℕ :=
  ll+up (1000000000*1000000000*(b-a)) (a*u)

private def checkAnchor (a u ll b q : ℕ) : Bool :=
  checkBounds (anchorUpper a u b) (anchorLogLog a u ll b) q

private theorem anchor_bounds {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log (b:ℝ) ≤ (anchorUpper a (logUpper a 1) b:ℝ)/1000000000 ∧
    Real.log (Real.log (b:ℝ)) ≤
      (anchorLogLog a (logUpper a 1) (logLogUpper a) b:ℝ)/1000000000 := by
  let u := logUpper a 1
  let ll := logLogUpper a
  let x := (u:ℝ)/1000000000
  let e := ((b:ℝ)-a)/(a:ℝ)
  have haR : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbR : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hloga : Real.log (a:ℝ) ≤ x := by
    simpa [x,u,scale] using log_le_logUpper a 1 (by decide) (by omega)
  have hlpos : 0 < Real.log (a:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hx : 0 < x := hlpos.trans_le hloga
  have hu : 0 < u := by
    have he : (0:ℝ) < u := by dsimp [x] at hx; linarith
    exact_mod_cast he
  have he : 0 ≤ e := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) haR.le
  have hlogb : Real.log (b:ℝ) ≤ x+e := by
    have h := log_affine haR hbR
    dsimp [e]
    linarith
  have hlogbpos : 0 < Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hloglogb : Real.log (Real.log (b:ℝ)) ≤ Real.log x+e/x := by
    calc
      _ ≤ Real.log (x+e) := Real.log_le_log hlogbpos hlogb
      _ ≤ _ := by
        have h := log_affine hx (by linarith : 0 < x+e)
        convert h using 1; ring
  have hlog3 : (1:ℝ) < Real.log 3 := (by norm_num : (1:ℝ) < 1.0986122885).trans Real.log_three_gt_d9
  have h1 : 1 < x := hlog3.trans_le ((Real.log_le_log (by norm_num)
    (by exact_mod_cast ha : (3:ℝ) ≤ a)).trans hloga)
  have hunat : scale ≤ u := by
    have h : (1000000000:ℝ) ≤ (u:ℝ) := by dsimp [x] at h1; linarith
    exact_mod_cast h
  have hlogx : Real.log x ≤ (ll:ℝ)/1000000000 := by
    simpa [x,ll,u,logLogUpper,scale] using log_le_logUpper u scale (by decide) hunat
  have hE : e ≤ (up (1000000000*(b-a)) a:ℝ)/1000000000 := by
    calc
      e = (((1000000000*(b-a):ℕ):ℝ)/(a:ℝ))/1000000000 := by
        dsimp [e]
        push_cast [Nat.cast_sub hab]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (up_ge _ _ (by omega)) (by norm_num)
  have hE2 : e/x ≤ (up (1000000000*1000000000*(b-a)) (a*u):ℝ)/1000000000 := by
    calc
      e/x = (((1000000000*1000000000*(b-a):ℕ):ℝ)/((a*u:ℕ):ℝ))/1000000000 := by
        dsimp [e,x]
        push_cast [Nat.cast_sub hab]
        field_simp [haR.ne', Nat.cast_ne_zero.mpr hu.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (up_ge _ _ (Nat.mul_pos (by omega) hu)) (by norm_num)
  constructor
  · change _ ≤ (anchorUpper a u b:ℝ)/1000000000
    unfold anchorUpper
    push_cast
    dsimp [x] at hlogb
    linarith [hlogb,hE]
  · change _ ≤ (anchorLogLog a u ll b:ℝ)/1000000000
    unfold anchorLogLog
    push_cast
    linarith [hloglogb,hlogx,hE2]

private theorem checkAnchor_sound {a b q : ℕ} (ha : 3 ≤ a) (hab : a ≤ b)
    (hc : checkAnchor a (logUpper a 1) (logLogUpper a) b q = true) :
    main b ≤ (q:ℝ)/D := by
  have hb := anchor_bounds ha hab
  exact checkBounds_sound (by omega) hb.1 hb.2 hc

private def sumNat (h : ℕ) (g : ℕ → ℕ) : ℕ :=
  (List.range h).foldl (fun acc i => acc+g i) 0

private theorem sumNat_eq (h : ℕ) (g : ℕ → ℕ) :
    sumNat h g = ∑ i ∈ range h, g i := by
  unfold sumNat
  have aux (a : ℕ) : (List.range h).foldl (fun acc i => acc+g i) a =
      a + ∑ i ∈ range h, g i := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [List.range_succ,List.foldl_append,ih]
      simp [sum_range_succ, Nat.add_assoc]
  simpa using aux 0

private theorem charge_div {p : ℕ} (hp : 0 < p) : ((D/p:ℕ):ℝ)/D ≤ 1/(p:ℝ) := by
  apply (div_le_div_iff₀ (by norm_num [D]) (by exact_mod_cast hp)).mpr
  have h := Nat.div_mul_le_self D p
  exact_mod_cast (by simpa using h : (D/p)*p ≤ D)

private def exactCharge (v a h : ℕ) : ℕ :=
  sumNat h (fun i => if v.testBit i then D/(a+i) else 0)

private theorem exactCharge_sound {v a h : ℕ}
    (hs : ∀ i < h, v.testBit i = true ↔ (a+i).Prime) :
    (exactCharge v a h:ℝ)/D ≤ ∑ i ∈ range h, f (a+i) := by
  rw [exactCharge, sumNat_eq, Nat.cast_sum, sum_div]
  apply sum_le_sum
  intro i hi
  have hv := hs i (mem_range.mp hi)
  by_cases hp : (a+i).Prime
  · rw [ite_eq_left (hv.mpr hp), f, ite_eq_left hp]
    exact charge_div hp.pos
  · have hh : v.testBit i = false := Bool.eq_false_iff.mpr (fun h => hp (hv.mp h))
    simp [hh, f, hp]

-- Removing the largest set bit gives a finite sum of distinct rounded reciprocals.
private def exactBits (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, v =>
    if v=0 then 0 else
      let i := v.log2
      D/(a+i)+exactBits a fuel (Nat.mod v (2^i))

private theorem exactBits_le (a h fuel v : ℕ)
    (hv : ∀ i, v.testBit i = true → i < h) :
    exactBits a fuel v ≤ ∑ i ∈ range h, if v.testBit i then D/(a+i) else 0 := by
  induction fuel generalizing v with
  | zero => simp [exactBits]
  | succ fuel ih =>
    by_cases hz : v=0
    · simp [exactBits,hz]
    · let k := v.log2
      let w := Nat.mod v (2^k)
      have hkbit : v.testBit k = true := Nat.testBit_log2 hz
      have hk := hv k hkbit
      have hw (i : ℕ) (hi : w.testBit i = true) : v.testBit i = true := by
        have he : w.testBit i = (decide (i < k) && v.testBit i) := Nat.testBit_mod_two_pow v k i
        rw [he, Bool.and_eq_true] at hi
        exact hi.2
      have hrec := ih w (fun i hi => hv i (hw i hi))
      simp only [exactBits, ite_eq_right hz]
      calc
        _ ≤ D/(a+k) + ∑ i ∈ range h, if w.testBit i then D/(a+i) else 0 :=
          Nat.add_le_add_left hrec _
        _ = (∑ i ∈ range h, if i=k then D/(a+k) else 0) +
            ∑ i ∈ range h, if w.testBit i then D/(a+i) else 0 := by
          simp [mem_range.mpr hk]
        _ = ∑ i ∈ range h, ((if i=k then D/(a+k) else 0) +
            (if w.testBit i then D/(a+i) else 0)) := by rw [sum_add_distrib]
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          by_cases hik : i=k
          · subst i
            have he : w.testBit k = (decide (k < k) && v.testBit k) := Nat.testBit_mod_two_pow v k k
            simp [he, hkbit]
          · simp only [ite_eq_right hik, zero_add]
            by_cases hiw : w.testBit i = true
            · simp [hiw, hw i hiw]
            · simp [Bool.eq_false_iff.mpr hiw]

private theorem exactBits_sound {v a h : ℕ}
    (hb : ∀ i, v.testBit i = true → i < h)
    (hs : ∀ i < h, v.testBit i = true ↔ (a+i).Prime) :
    (exactBits a h v:ℝ)/D ≤ ∑ i ∈ range h, f (a+i) := by
  have hh := exactBits_le a h h v hb
  have hn : exactBits a h v ≤ exactCharge v a h := by
    rwa [exactCharge, sumNat_eq]
  have hr : (exactBits a h v:ℝ) ≤ (exactCharge v a h:ℝ) := by exact_mod_cast hn
  exact (div_le_div_of_nonneg_right hr (by norm_num [D])).trans (exactCharge_sound hs)

private theorem tangent_one {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (2*b-p)/b^2 ≤ 1/p := by
  apply (div_le_div_iff₀ (by positivity) hp).mpr
  nlinarith [sq_nonneg (p-b)]

private def oddCharge (a h c m : ℕ) : ℕ :=
  D*((a+2*h-1)*c-2*m)/((a+h)^2)

private theorem oddCharge_sound {v a h c m : ℕ} (ha : 0 < a)
    (hc : c = ∑ i ∈ range (h/2), bit v i)
    (hm : m = ∑ i ∈ range (h/2), i*bit v i)
    (hs : ∀ i < h/2, v.testBit i = true ↔ (a+2*i+1).Prime) :
    (oddCharge a h c m:ℝ)/D ≤ ∑ i ∈ range h, f (a+i) := by
  have hmc : 2*m ≤ (a+2*h-1)*c := by
    rw [hc,hm,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by have := mem_range.mp hi; omega)
  let b := a+h
  let z := (a+2*h-1)*c-2*m
  have hbp : 0 < (b:ℝ) := by dsimp [b]; positivity
  have hfloor : (oddCharge a h c m:ℝ)/D ≤ (z:ℝ)/(b:ℝ)^2 := by
    apply (div_le_div_iff₀ (by norm_num [D]) (by positivity)).mpr
    have h := Nat.div_mul_le_self (D*z) (b^2)
    change (D*z/b^2:ℕ)*b^2 ≤ D*z at h
    rw [mul_comm (z:ℝ)]
    exact_mod_cast h
  have hz : (z:ℝ) = ∑ i ∈ range (h/2), (2*(b:ℝ)-(a+2*i+1:ℕ))*(bit v i:ℝ) := by
    dsimp [z,b]
    rw [Nat.cast_sub hmc,hc,hm]
    simp only [Nat.cast_mul, Nat.cast_sum, mul_sum, ←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    push_cast [Nat.cast_sub (by omega : 1 ≤ a+2*h)]
    ring
  have hf : (z:ℝ)/(b:ℝ)^2 ≤ ∑ i ∈ range (h/2), f (a+2*i+1) := by
    rw [hz, sum_div]
    apply sum_le_sum
    intro i hi
    have hv := hs i (mem_range.mp hi)
    by_cases hp : (a+2*i+1).Prime
    · simp only [bit, hv.mpr hp, Bool.toNat_true, Nat.cast_one, mul_one, f, ite_eq_left hp]
      exact tangent_one (by exact_mod_cast hp.pos) hbp
    · have hh : v.testBit i = false := Bool.eq_false_iff.mpr (fun h => hp (hv.mp h))
      simp [hh, bit, f, hp]
  apply hfloor.trans (hf.trans ?_)
  calc
    _ = ∑ j ∈ (range (h/2)).image (fun i => 2*i+1), f (a+j) := by
      rw [sum_image]
      · simp only [Nat.add_assoc]
      · intro i _ j _ hij
        change 2*i+1=2*j+1 at hij
        omega
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (by have := mem_range.mp hi; omega)
      · intro i _ _
        unfold f
        split <;> positivity

private structure St where
  a : ℕ
  s : ℕ
deriving DecidableEq

private structure Valid (q : St) : Prop where
  start : 22027 ≤ q.a
  mass : (q.s:ℝ)/D ≤ S q.a
  cover : ∀ n : ℕ, 22027 ≤ n → n < q.a → main n ≤ S n

private def delta (v l a h : ℕ) (small : Bool) : ℕ :=
  if small then exactBits a h (window v (a-l) h) else
    let z := block (window v ((a-l)/2) (h/2)) 16 (h/32)
    oddCharge a h z.1 z.2

private def step (v l : ℕ) (small : Bool) (a u ll h : ℕ) (q : St) : Option St :=
  if 0 < h ∧ l ≤ q.a ∧ a ≤ q.a ∧ q.a+h ≤ l+width ∧ q.a+h ≤ 100000000 ∧
      (small = true ∨ h = 32*(h/32) ∧ h ≤ 8160 ∧ Nat.mod l 2 = 0 ∧ Nat.mod q.a 2 = 0) ∧
      checkAnchor a u ll (q.a+h-1) q.s = true then
    some ⟨q.a+h, q.s+delta v l q.a h small⟩
  else none

private theorem step_sound {l a : ℕ} (hl : 22027 ≤ l) (ha : 3 ≤ a)
    {small : Bool} {h : ℕ} {q t : St} (hq : Valid q)
    (hr : step (segment small l) l small a (logUpper a 1) (logLogUpper a) h q = some t) : Valid t := by
  simp only [step] at hr
  split at hr
  next hg =>
    obtain ⟨hh, hla, hac, hw, hcap, hmode, hcheck⟩ := hg
    have hm : (delta (segment small l) l q.a h small:ℝ)/D ≤ ∑ i ∈ range h, f (q.a+i) := by
      cases small with
      | true =>
        change (exactBits q.a h (window (seg l) (q.a-l) h):ℝ)/D ≤ _
        apply exactBits_sound
        · intro i hi
          simp only [window, power_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
            Bool.and_eq_true, decide_eq_true_eq] at hi
          exact hi.2
        · intro i hi
          rw [window_bit hi, seg_bit hl (by omega) (by omega), show l+(q.a-l+i)=q.a+i by omega]
      | false =>
        obtain ⟨hlen, hmax, hle, hqe⟩ := hmode.resolve_left (by decide)
        change HMod.hMod l 2 = 0 at hle
        change HMod.hMod q.a 2 = 0 at hqe
        let v := window (oddSeg l) ((q.a-l)/2) (h/2)
        have hs : ∀ i < h/2, v.testBit i = true ↔ (q.a+2*i+1).Prime := by
          intro i hi
          change (window (oddSeg l) ((q.a-l)/2) (h/2)).testBit i = true ↔ _
          have he : l+2*((q.a-l)/2+i)+1 = q.a+2*i+1 := by omega
          rw [window_bit hi, oddSeg_bit hl hle (by omega) (by omega), he]
        have hrows : h/32 ≤ 255 := by omega
        have hc : h/32 < 2^16-1 := by omega
        have hm : (h/32)*(h/32) < 2^16-1 := by
          have hh := Nat.mul_le_mul hrows hrows
          omega
        have hz := block_eq v 16 (h/32) (by decide) hc hm
        rw [show 16*(h/32)=h/2 by omega] at hz
        change (oddCharge q.a h (block v 16 (h/32)).1 (block v 16 (h/32)).2:ℝ)/D ≤ _
        exact oddCharge_sound (by have := hq.start; omega)
          (congrArg Prod.fst hz) (congrArg Prod.snd hz) hs
    have ht := Option.some.inj hr
    subst t
    refine ⟨by have := hq.start; dsimp; omega, ?_, ?_⟩
    · change ((q.s+delta (segment small l) l q.a h small:ℕ):ℝ)/D ≤ S (q.a+h)
      rw [Nat.cast_add,add_div,S_extend]
      exact add_le_add hq.mass hm
    · intro n hn hnb
      by_cases hna : n < q.a
      · exact hq.cover n hn hna
      · change n < q.a+h at hnb
        calc
          main n ≤ main (q.a+h-1) := main_mono (by omega) (by omega)
          _ ≤ (q.s:ℝ)/D := checkAnchor_sound ha (by omega) hcheck
          _ ≤ S q.a := hq.mass
          _ ≤ S n := S_mono (by omega)
  next => contradiction

private def walk (v l : ℕ) (small : Bool) (a u ll : ℕ) : List ℕ → St → Option St
  | [], q => some q
  | h::hs, q => (step v l small a u ll h q).bind (walk v l small a u ll hs)

private theorem walk_sound {l a : ℕ} (hl : 22027 ≤ l) (ha : 3 ≤ a) (small : Bool)
    (plan : List ℕ) (q t : St) (hq : Valid q)
    (hr : walk (segment small l) l small a (logUpper a 1) (logLogUpper a) plan q = some t) : Valid t := by
  induction plan generalizing q with
  | nil => simpa [walk] using (show some q = some t → Valid t from fun h => Option.some.inj h ▸ hq) hr
  | cons h hs ih =>
    simp only [walk] at hr
    cases he : step (segment small l) l small a (logUpper a 1) (logLogUpper a) h q with
    | none => simp [he] at hr
    | some z =>
      exact ih z (step_sound hl ha hq he) (by simpa [he] using hr)

private def walkGroups (v l : ℕ) (small : Bool) : List (List ℕ) → St → Option St
  | [], q => some q
  | xs::gs, q =>
    (walk v l small q.a (logUpper q.a 1) (logLogUpper q.a) xs q).bind (walkGroups v l small gs)

private theorem walkGroups_sound {l : ℕ} (hl : 22027 ≤ l) (small : Bool)
    (plan : List (List ℕ)) (q t : St) (hq : Valid q)
    (hr : walkGroups (segment small l) l small plan q = some t) : Valid t := by
  induction plan generalizing q with
  | nil =>
    simp [walkGroups] at hr
    exact hr ▸ hq
  | cons xs gs ih =>
    simp only [walkGroups] at hr
    cases he : walk (segment small l) l small q.a (logUpper q.a 1) (logLogUpper q.a) xs q with
    | none => simp [he] at hr
    | some z =>
      exact ih z (walk_sound hl (by have := hq.start; omega) small xs q z hq he)
        (by simpa [he] using hr)

private def tile (small : Bool) (plan : List (List ℕ)) (q : St) : Option St :=
  walkGroups (segment small q.a) q.a small plan q

private theorem tile_sound {small : Bool} {plan : List (List ℕ)} {q t : St}
    (hq : Valid q) (hr : tile small plan q = some t) : Valid t :=
  walkGroups_sound hq.start small plan q t hq hr

private def seedCharge (a h : ℕ) : ℕ :=
  sumNat h (fun i => if SmallRangeInputs.GoldbachGridPrimes.fastPrime (a+i) then D/(a+i) else 0)

private theorem seedCharge_sound {a h : ℕ} (ha : a+h ≤ 22027) :
    (seedCharge a h:ℝ)/D ≤ ∑ i ∈ range h, f (a+i) := by
  rw [seedCharge, sumNat_eq, Nat.cast_sum, sum_div]
  apply sum_le_sum
  intro i hi
  have hv := SmallRangeInputs.GoldbachGridPrimes.fastPrime_spec (n:=a+i)
    (by have := mem_range.mp hi; omega)
  by_cases hp : (a+i).Prime
  · rw [ite_eq_left (hv.mpr hp), f, ite_eq_left hp]
    exact charge_div hp.pos
  · have hh : SmallRangeInputs.GoldbachGridPrimes.fastPrime (a+i) = false :=
      Bool.eq_false_iff.mpr (fun h => hp (hv.mp h))
    simp [hh, f, hp]

private theorem seed_extend {a h q r : ℕ} (ha : a+h ≤ 22027)
    (hq : (q:ℝ)/D ≤ S a) (hr : seedCharge a h = r) :
    ((q+r:ℕ):ℝ)/D ≤ S (a+h) := by
  rw [Nat.cast_add,add_div,S_extend,← hr]
  exact add_le_add hq (seedCharge_sound ha)


private def oddMasks : List (ℕ × ℕ) :=
  (ds.filter (fun d => decide (d≠2))).map (fun d => (d, prepOdd d))

private def oddSegPrepared (ms : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  (ms.filter (fun p => decide (p.1*p.1 ≤ l+width))).foldl
    (fun acc p => Nat.land acc (p.2 >>> Nat.mod (l/2+(p.1+1)/2) p.1)) (power (width/2)-1)

private def tilePrepared (ms : List (ℕ × ℕ)) (plan : List (List ℕ)) (q : St) : Option St :=
  walkGroups (oddSegPrepared ms q.a) q.a false plan q

private def batch (ms : List (ℕ × ℕ)) : List (List (List ℕ)) → St → Option St
  | [], q => some q
  | p::ps, q => (tilePrepared ms p q).bind (batch ms ps)

private theorem oddSegPrepared_eq (l : ℕ) : oddSegPrepared oddMasks l = oddSeg l := by
  simp only [oddSegPrepared,oddMasks,oddSeg,selectedOdd,selected,List.filter_map,List.foldl_map,
    List.filter_filter, Function.comp_def]
  simp only [Bool.and_comm]

private theorem tilePrepared_eq (plan : List (List ℕ)) (q : St) :
    tilePrepared oddMasks plan q = tile false plan q := by
  simp [tilePrepared,tile,segment,oddSegPrepared_eq]

private theorem batch_sound {plan : List (List (List ℕ))} {q t : St} (hq : Valid q)
    (hr : batch oddMasks plan q = some t) : Valid t := by
  induction plan generalizing q with
  | nil =>
    simp [batch] at hr
    exact hr ▸ hq
  | cons p ps ih =>
    simp only [batch] at hr
    cases he : tilePrepared oddMasks p q with
    | none => simp [he] at hr
    | some z =>
      exact ih (tile_sound hq (by simpa only [tilePrepared_eq] using he))
        (by simpa [he] using hr)



-- The initial sum is accumulated with individually rounded reciprocals.
private theorem empty_mass : (0:ℝ)/D ≤ S 0 := by simp [S]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert0 : seedCharge 0 512 = 38750379113072110135 := by decide +kernel

private theorem seedMass0 : (38750379113072110135:ℝ)/D ≤ S 512 := by
  exact seed_extend (a := 0) (h := 512) (q := 0) (r := 38750379113072110135) (by decide) empty_mass seedCert0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert1 : seedCharge 512 512 = 1869704785746991573 := by decide +kernel

private theorem seedMass1 : (40620083898819101708:ℝ)/D ≤ S 1024 := by
  exact seed_extend (a := 512) (h := 512) (q := 38750379113072110135) (r := 1869704785746991573) (by decide) seedMass0 seedCert1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert2 : seedCharge 1024 512 = 1025282439458542808 := by decide +kernel

private theorem seedMass2 : (41645366338277644516:ℝ)/D ≤ S 1536 := by
  exact seed_extend (a := 1024) (h := 512) (q := 40620083898819101708) (r := 1025282439458542808) (by decide) seedMass1 seedCert2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert3 : seedCharge 1536 512 = 697611424161319862 := by decide +kernel

private theorem seedMass3 : (42342977762438964378:ℝ)/D ≤ S 2048 := by
  exact seed_extend (a := 1536) (h := 512) (q := 41645366338277644516) (r := 697611424161319862) (by decide) seedMass2 seedCert3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert4 : seedCharge 2048 512 = 531073528038240520 := by decide +kernel

private theorem seedMass4 : (42874051290477204898:ℝ)/D ≤ S 2560 := by
  exact seed_extend (a := 2048) (h := 512) (q := 42342977762438964378) (r := 531073528038240520) (by decide) seedMass3 seedCert4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert5 : seedCharge 2560 512 = 420744307424495371 := by decide +kernel

private theorem seedMass5 : (43294795597901700269:ℝ)/D ≤ S 3072 := by
  exact seed_extend (a := 2560) (h := 512) (q := 42874051290477204898) (r := 420744307424495371) (by decide) seedMass4 seedCert5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert6 : seedCharge 3072 512 = 348131399677862033 := by decide +kernel

private theorem seedMass6 : (43642926997579562302:ℝ)/D ≤ S 3584 := by
  exact seed_extend (a := 3072) (h := 512) (q := 43294795597901700269) (r := 348131399677862033) (by decide) seedMass5 seedCert6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert7 : seedCharge 3584 512 = 298086419702516585 := by decide +kernel

private theorem seedMass7 : (43941013417282078887:ℝ)/D ≤ S 4096 := by
  exact seed_extend (a := 3584) (h := 512) (q := 43642926997579562302) (r := 298086419702516585) (by decide) seedMass6 seedCert7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert8 : seedCharge 4096 512 = 250400258172771716 := by decide +kernel

private theorem seedMass8 : (44191413675454850603:ℝ)/D ≤ S 4608 := by
  exact seed_extend (a := 4096) (h := 512) (q := 43941013417282078887) (r := 250400258172771716) (by decide) seedMass7 seedCert8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert9 : seedCharge 4608 512 = 234790281596919035 := by decide +kernel

private theorem seedMass9 : (44426203957051769638:ℝ)/D ≤ S 5120 := by
  exact seed_extend (a := 4608) (h := 512) (q := 44191413675454850603) (r := 234790281596919035) (by decide) seedMass8 seedCert9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert10 : seedCharge 5120 512 = 185159600665609614 := by decide +kernel

private theorem seedMass10 : (44611363557717379252:ℝ)/D ≤ S 5632 := by
  exact seed_extend (a := 5120) (h := 512) (q := 44426203957051769638) (r := 185159600665609614) (by decide) seedMass9 seedCert10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert11 : seedCharge 5632 512 = 194794385650141290 := by decide +kernel

private theorem seedMass11 : (44806157943367520542:ℝ)/D ≤ S 6144 := by
  exact seed_extend (a := 5632) (h := 512) (q := 44611363557717379252) (r := 194794385650141290) (by decide) seedMass10 seedCert11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert12 : seedCharge 6144 512 = 161798917914594962 := by decide +kernel

private theorem seedMass12 : (44967956861282115504:ℝ)/D ≤ S 6656 := by
  exact seed_extend (a := 6144) (h := 512) (q := 44806157943367520542) (r := 161798917914594962) (by decide) seedMass11 seedCert12

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert13 : seedCharge 6656 512 = 157878715563677663 := by decide +kernel

private theorem seedMass13 : (45125835576845793167:ℝ)/D ≤ S 7168 := by
  exact seed_extend (a := 6656) (h := 512) (q := 44967956861282115504) (r := 157878715563677663) (by decide) seedMass12 seedCert13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert14 : seedCharge 7168 512 = 141507454114300059 := by decide +kernel

private theorem seedMass14 : (45267343030960093226:ℝ)/D ≤ S 7680 := by
  exact seed_extend (a := 7168) (h := 512) (q := 45125835576845793167) (r := 141507454114300059) (by decide) seedMass13 seedCert14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert15 : seedCharge 7680 512 = 127969643832957528 := by decide +kernel

private theorem seedMass15 : (45395312674793050754:ℝ)/D ≤ S 8192 := by
  exact seed_extend (a := 7680) (h := 512) (q := 45267343030960093226) (r := 127969643832957528) (by decide) seedMass14 seedCert15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert16 : seedCharge 8192 512 = 122234130498870748 := by decide +kernel

private theorem seedMass16 : (45517546805291921502:ℝ)/D ≤ S 8704 := by
  exact seed_extend (a := 8192) (h := 512) (q := 45395312674793050754) (r := 122234130498870748) (by decide) seedMass15 seedCert16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert17 : seedCharge 8704 512 = 119516331328365207 := by decide +kernel

private theorem seedMass17 : (45637063136620286709:ℝ)/D ≤ S 9216 := by
  exact seed_extend (a := 8704) (h := 512) (q := 45517546805291921502) (r := 119516331328365207) (by decide) seedMass16 seedCert17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert18 : seedCharge 9216 512 = 111107090250115707 := by decide +kernel

private theorem seedMass18 : (45748170226870402416:ℝ)/D ≤ S 9728 := by
  exact seed_extend (a := 9216) (h := 512) (q := 45637063136620286709) (r := 111107090250115707) (by decide) seedMass17 seedCert18

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert19 : seedCharge 9728 512 = 101789882232903809 := by decide +kernel

private theorem seedMass19 : (45849960109103306225:ℝ)/D ≤ S 10240 := by
  exact seed_extend (a := 9728) (h := 512) (q := 45748170226870402416) (r := 101789882232903809) (by decide) seedMass18 seedCert19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert20 : seedCharge 10240 512 = 98530484135295757 := by decide +kernel

private theorem seedMass20 : (45948490593238601982:ℝ)/D ≤ S 10752 := by
  exact seed_extend (a := 10240) (h := 512) (q := 45849960109103306225) (r := 98530484135295757) (by decide) seedMass19 seedCert20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert21 : seedCharge 10752 512 = 87101981639630949 := by decide +kernel

private theorem seedMass21 : (46035592574878232931:ℝ)/D ≤ S 11264 := by
  exact seed_extend (a := 10752) (h := 512) (q := 45948490593238601982) (r := 87101981639630949) (by decide) seedMass20 seedCert21

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert22 : seedCharge 11264 512 = 75386608033297108 := by decide +kernel

private theorem seedMass22 : (46110979182911530039:ℝ)/D ≤ S 11776 := by
  exact seed_extend (a := 11264) (h := 512) (q := 46035592574878232931) (r := 75386608033297108) (by decide) seedMass21 seedCert22

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert23 : seedCharge 11776 512 = 92099251527123649 := by decide +kernel

private theorem seedMass23 : (46203078434438653688:ℝ)/D ≤ S 12288 := by
  exact seed_extend (a := 11776) (h := 512) (q := 46110979182911530039) (r := 92099251527123649) (by decide) seedMass22 seedCert23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert24 : seedCharge 12288 512 = 83821138601838881 := by decide +kernel

private theorem seedMass24 : (46286899573040492569:ℝ)/D ≤ S 12800 := by
  exact seed_extend (a := 12288) (h := 512) (q := 46203078434438653688) (r := 83821138601838881) (by decide) seedMass23 seedCert24

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert25 : seedCharge 12800 512 = 76329367890678437 := by decide +kernel

private theorem seedMass25 : (46363228940931171006:ℝ)/D ≤ S 13312 := by
  exact seed_extend (a := 12800) (h := 512) (q := 46286899573040492569) (r := 76329367890678437) (by decide) seedMass24 seedCert25

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert26 : seedCharge 13312 512 = 72038577194771812 := by decide +kernel

private theorem seedMass26 : (46435267518125942818:ℝ)/D ≤ S 13824 := by
  exact seed_extend (a := 13312) (h := 512) (q := 46363228940931171006) (r := 72038577194771812) (by decide) seedMass25 seedCert26

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert27 : seedCharge 13824 512 = 62972626827809533 := by decide +kernel

private theorem seedMass27 : (46498240144953752351:ℝ)/D ≤ S 14336 := by
  exact seed_extend (a := 13824) (h := 512) (q := 46435267518125942818) (r := 62972626827809533) (by decide) seedMass26 seedCert27

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert28 : seedCharge 14336 512 = 73284706637915065 := by decide +kernel

private theorem seedMass28 : (46571524851591667416:ℝ)/D ≤ S 14848 := by
  exact seed_extend (a := 14336) (h := 512) (q := 46498240144953752351) (r := 73284706637915065) (by decide) seedMass27 seedCert28

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert29 : seedCharge 14848 512 = 67118137978754307 := by decide +kernel

private theorem seedMass29 : (46638642989570421723:ℝ)/D ≤ S 15360 := by
  exact seed_extend (a := 14848) (h := 512) (q := 46571524851591667416) (r := 67118137978754307) (by decide) seedMass28 seedCert29

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert30 : seedCharge 15360 512 = 63823745987581897 := by decide +kernel

private theorem seedMass30 : (46702466735558003620:ℝ)/D ≤ S 15872 := by
  exact seed_extend (a := 15360) (h := 512) (q := 46638642989570421723) (r := 63823745987581897) (by decide) seedMass29 seedCert30

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert31 : seedCharge 15872 512 = 59523506206841453 := by decide +kernel

private theorem seedMass31 : (46761990241764845073:ℝ)/D ≤ S 16384 := by
  exact seed_extend (a := 15872) (h := 512) (q := 46702466735558003620) (r := 59523506206841453) (by decide) seedMass30 seedCert31

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert32 : seedCharge 16384 512 = 53223659730679094 := by decide +kernel

private theorem seedMass32 : (46815213901495524167:ℝ)/D ≤ S 16896 := by
  exact seed_extend (a := 16384) (h := 512) (q := 46761990241764845073) (r := 53223659730679094) (by decide) seedMass31 seedCert32

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert33 : seedCharge 16896 512 = 58082967452417909 := by decide +kernel

private theorem seedMass33 : (46873296868947942076:ℝ)/D ≤ S 17408 := by
  exact seed_extend (a := 16896) (h := 512) (q := 46815213901495524167) (r := 58082967452417909) (by decide) seedMass32 seedCert33

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert34 : seedCharge 17408 512 = 53292300840062312 := by decide +kernel

private theorem seedMass34 : (46926589169788004388:ℝ)/D ≤ S 17920 := by
  exact seed_extend (a := 17408) (h := 512) (q := 46873296868947942076) (r := 53292300840062312) (by decide) seedMass33 seedCert34

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert35 : seedCharge 17920 512 = 57882524936749493 := by decide +kernel

private theorem seedMass35 : (46984471694724753881:ℝ)/D ≤ S 18432 := by
  exact seed_extend (a := 17920) (h := 512) (q := 46926589169788004388) (r := 57882524936749493) (by decide) seedMass34 seedCert35

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert36 : seedCharge 18432 512 = 43488094102477972 := by decide +kernel

private theorem seedMass36 : (47027959788827231853:ℝ)/D ≤ S 18944 := by
  exact seed_extend (a := 18432) (h := 512) (q := 46984471694724753881) (r := 43488094102477972) (by decide) seedMass35 seedCert36

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert37 : seedCharge 18944 512 = 48955134097229278 := by decide +kernel

private theorem seedMass37 : (47076914922924461131:ℝ)/D ≤ S 19456 := by
  exact seed_extend (a := 18944) (h := 512) (q := 47027959788827231853) (r := 48955134097229278) (by decide) seedMass36 seedCert37

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert38 : seedCharge 19456 512 = 48688185791263942 := by decide +kernel

private theorem seedMass38 : (47125603108715725073:ℝ)/D ≤ S 19968 := by
  exact seed_extend (a := 19456) (h := 512) (q := 47076914922924461131) (r := 48688185791263942) (by decide) seedMass37 seedCert38

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert39 : seedCharge 19968 512 = 50193501821165327 := by decide +kernel

private theorem seedMass39 : (47175796610536890400:ℝ)/D ≤ S 20480 := by
  exact seed_extend (a := 19968) (h := 512) (q := 47125603108715725073) (r := 50193501821165327) (by decide) seedMass38 seedCert39

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert40 : seedCharge 20480 512 = 42685044904448785 := by decide +kernel

private theorem seedMass40 : (47218481655441339185:ℝ)/D ≤ S 20992 := by
  exact seed_extend (a := 20480) (h := 512) (q := 47175796610536890400) (r := 42685044904448785) (by decide) seedMass39 seedCert40

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert41 : seedCharge 20992 512 = 46017240387345902 := by decide +kernel

private theorem seedMass41 : (47264498895828685087:ℝ)/D ≤ S 21504 := by
  exact seed_extend (a := 20992) (h := 512) (q := 47218481655441339185) (r := 46017240387345902) (by decide) seedMass40 seedCert41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert42 : seedCharge 21504 512 = 44954857577759726 := by decide +kernel

private theorem seedMass42 : (47309453753406444813:ℝ)/D ≤ S 22016 := by
  exact seed_extend (a := 21504) (h := 512) (q := 47264498895828685087) (r := 44954857577759726) (by decide) seedMass41 seedCert42

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedCert43 : seedCharge 22016 11 = 0 := by decide +kernel

private theorem seedMass43 : (47309453753406444813:ℝ)/D ≤ S 22027 := by
  exact seed_extend (a := 22016) (h := 11) (q := 47309453753406444813) (r := 0) (by decide) seedMass42 seedCert43


private theorem initial : Valid ⟨22027, 47309453753406444813⟩ :=
  ⟨by decide, seedMass43, by intro n hn hlt; exact (not_lt_of_ge hn hlt).elim⟩

-- The grid checks cover all integers below the right end of each tile.

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem covered : Valid ⟨100000000, 58567952938662386369⟩ := by
  have hinit := initial

  have h0 : Valid ⟨54795, 48914693328296442797⟩ := by
    have hc : tile true [[99], [133], [115], [128], [123], [113], [128], [130], [116], [152], [136], [141], [109], [136], [140], [167], [179], [191], [161], [147], [127], [115], [113], [112], [112], [121], [130], [100], [118], [113], [113], [129], [116], [121], [131], [124], [99], [143], [152], [145], [136], [126], [108], [95], [77], [89], [133], [134], [134], [117], [106], [96], [101], [136], [151], [154], [131], [150], [138], [143], [137], [119], [106], [96], [102], [112], [113], [89], [93], [68], [80], [83], [91], [93], [85], [83], [100], [120], [115], [107], [96], [102], [88], [59], [53], [44], [75], [65], [72], [72], [106], [105], [130], [126], [134], [119], [140], [137], [137], [136], [195], [182], [162], [150], [165], [176], [178], [187], [147], [173], [161], [159], [150], [123], [125], [143], [130], [144], [131], [127], [144], [164], [193], [166], [161], [201], [176], [155], [141], [138], [155], [99], [105], [148], [132], [128], [145], [148], [165], [144], [140], [172], [146], [157], [125], [119], [117], [92], [103], [115], [108], [107], [149], [141], [131], [154], [125], [162], [161], [178], [224], [216], [241], [229], [184], [165], [188], [150], [184], [183], [175], [172], [190], [202], [178], [191], [159], [161], [162], [127], [129], [138], [122], [128], [138], [131], [139], [105], [116], [93], [105], [90], [113], [118], [144], [142], [123], [111], [101], [98], [114], [110], [100], [124], [111], [127], [155], [144], [141], [142], [150], [169], [172], [174], [183], [158], [137], [131], [140], [123], [112], [144], [160], [171], [183], [176], [175], [149], [152], [161], [146], [142], [177], [167], [138], [159], [146], [169], [147], [118], [154], [180], [33]]
      ⟨22027, 47309453753406444813⟩ = some ⟨54795, 48914693328296442797⟩ := by decide +kernel
    exact tile_sound hinit hc
  clear hinit

  have h1 : Valid ⟨87563, 49688723824988879029⟩ := by
    have hc : tile true [[176], [149], [162], [146], [134], [115], [137], [141], [178], [176], [158], [146], [187], [187], [222], [247], [235], [223], [247], [253], [271], [249], [227], [275], [285], [304], [265], [275], [232], [268], [257], [194], [216], [256], [219], [231], [197], [208], [183], [179], [169], [167], [193], [243], [227], [214], [185], [162], [157], [156], [147], [171], [159], [165], [220], [205], [201], [148], [154], [165], [157], [165], [158], [193], [190], [199], [218], [223], [196], [183], [161], [158], [165], [150], [146], [163], [114], [94], [99], [100], [92], [99], [127], [124], [123], [132], [125], [106], [137], [135], [135], [170], [196], [182], [189], [227], [225], [198], [210], [222], [206], [176], [171], [196], [174], [161], [176], [197], [193], [200], [212], [195], [202], [211], [214], [205], [204], [185], [190], [174], [170], [151], [184], [190], [246], [221], [226], [190], [201], [194], [174], [171], [179], [162], [205], [204], [177], [207], [196], [211], [205], [259], [252], [223], [226], [272], [264], [280], [265], [254], [242], [267], [226], [209], [215], [252], [233], [211], [233], [220], [226], [219], [181], [209], [242], [213], [189], [184], [183], [9]]
      ⟨54795, 48914693328296442797⟩ = some ⟨87563, 49688723824988879029⟩ := by decide +kernel
    exact tile_sound h0 hc
  clear h0

  have h2 : Valid ⟨100000, 49903463536611440148⟩ := by
    have hc : tile true [[211], [244], [249], [188], [138], [119], [106], [140], [137], [155], [159], [151], [158], [187], [184], [229], [238], [240], [204], [206], [215], [217], [209], [197], [186], [184], [230], [220], [283], [277], [285], [268], [256], [254], [271], [257], [272], [312], [321], [331], [315], [322], [313], [312], [284], [260], [273], [239], [251], [235], [278], [268], [266], [133]]
      ⟨87563, 49688723824988879029⟩ = some ⟨100000, 49903463536611440148⟩ := by decide +kernel
    exact tile_sound h1 hc
  clear h1

  have h3 : Valid ⟨362144, 51855083983167745929⟩ := by
    have hc : batch oddMasks [[[256], [224], [224], [256], [224], [224], [224], [256], [256], [320], [320], [320], [288], [224], [224], [192], [224], [224], [224], [224], [256], [224], [256], [256], [224], [192], [224], [256], [256], [288], [288], [192], [192], [192], [224], [192], [192], [192], [224], [224], [256], [256], [256], [192], [160], [224], [192], [224], [224], [192], [192], [224], [192], [224], [224], [192], [160], [192], [256], [224], [192], [192], [192], [192], [160], [160], [192], [160], [160], [160], [160], [160], [192], [224], [192], [192], [192], [160], [160], [192], [160], [160], [160], [192], [224], [192], [192], [160], [192], [192], [192], [192], [128], [128], [160], [160], [192], [160], [160], [128], [160], [192], [224], [192], [224], [256], [192], [224], [256], [256], [256], [224], [192], [256], [288], [224], [288], [224], [256], [256], [256], [224], [256], [256], [288], [256], [224], [192], [224], [192], [256], [224], [224], [224], [256], [224], [288], [256], [288], [256], [256], [288], [288], [256], [256], [224], [256], [256], [224], [256], [256], [256], [288], [256], [256], [256], [256], [224], [192], [192], [192], [224], [256], [256], [224], [256], [320], [320], [320], [352], [320], [320], [352], [352], [256], [320], [288], [288], [320], [352], [320], [352], [384], [384], [352], [352], [320], [320], [288], [256], [256], [256], [224], [224], [192], [256], [256], [288], [288], [256], [256], [256], [288], [288], [256], [224], [224], [224], [256], [288], [320], [288], [352], [320], [320], [320], [320], [384], [416], [416], [448], [384], [384], [384], [352], [384], [352], [384], [384], [352], [352], [320], [384], [384], [320], [320], [320], [288], [288], [320], [320], [320], [320], [352], [320], [320], [352], [288], [288], [320], [320], [288], [320], [320], [352], [320], [256], [224], [256], [256], [224], [224], [192], [192], [224], [288], [256], [256], [224], [192], [160, 160], [160, 128], [128, 128], [128, 128], [128, 160], [160, 160], [160, 160], [192], [192], [224], [224], [192], [160, 192], [224], [192], [192], [224], [256], [224], [224], [192], [192], [224], [192], [224], [224], [224], [224], [224], [128, 128], [96, 96], [128, 128], [128, 160], [160, 192], [256], [256], [224], [192], [192], [160, 160], [160, 160], [160, 160], [160, 224], [224], [224], [288], [288], [320], [320], [320], [224], [224], [192], [192], [192], [256], [224], [256], [256], [256], [256], [288], [224], [256], [256], [256], [256], [288], [256], [288], [352], [352], [352], [320], [384], [352], [288], [320], [320], [320], [288], [352], [384], [352], [320], [320], [288], [320], [320], [352], [352], [384], [352], [352], [416], [320], [320], [352], [352], [320], [352], [320], [320], [320], [320], [352], [320], [384], [352], [352], [320], [352], [352], [320], [288], [288], [288], [288], [352], [320], [288], [320], [288], [288], [256], [288], [256], [256], [224], [256], [256], [288], [256], [288], [320], [256], [256], [256], [320], [320], [320], [352], [320], [352], [384], [416], [480], [448], [480], [448], [448], [384], [352], [384], [352], [384], [384], [416], [352], [320], [320], [288], [288], [288], [288], [320], [288], [288], [256], [288], [288], [288], [288], [352], [384], [352], [384], [384], [352], [384], [384], [320], [384], [416], [352], [352], [384], [352], [384], [384], [384], [352], [384], [352], [416], [320], [320], [384], [416], [416], [480], [544], [512], [480], [512], [448], [448], [416], [384], [320], [352], [384], [416], [384], [352], [288], [288], [320], [288], [256], [224, 224], [256], [288], [288], [288], [256], [256], [256], [288], [288], [256], [256], [256], [288], [320], [320], [320], [352], [320], [288], [320], [288], [288], [320], [384], [320], [352], [352], [352], [352], [384], [320], [352], [352], [416], [448], [448], [448], [448], [320], [352], [416], [448], [416], [416], [416], [320], [384], [448], [352], [352], [448], [448], [448], [416], [384], [352], [352], [320], [352], [416], [384], [352], [352], [352], [352], [320], [288], [288], [288], [288], [288], [288], [256], [256, 288], [256, 288], [288], [256, 288], [288], [288], [288], [288], [320], [288], [320], [320], [384], [512], [352], [416], [448], [448], [416], [448], [480], [448], [448], [512], [448], [480], [384], [416], [352], [416], [384], [416], [448], [480], [448], [416], [384], [416], [416], [416], [384], [352], [384], [384], [416], [384], [448], [448], [448], [448], [416], [384], [416], [512], [448], [480], [352], [416], [352], [384], [352], [256, 256], [256, 256], [320], [320], [320], [352], [352], [384], [384], [352], [352], [320], [352], [288], [320], [256, 224], [224, 288], [256, 256], [256, 256], [192, 224], [224, 224], [192, 256], [256, 224], [224, 224], [192, 192], [192, 192], [192, 192], [160, 128, 128], [160, 128, 128], [128, 128, 96], [128, 128, 128], [128, 160, 160], [192, 192], [192, 192], [192, 192], [160, 128, 96], [128, 96, 96], [128, 160, 160], [192, 192], [224, 192], [224, 224], [256, 256], [320], [320], [320], [288, 288], [288, 352], [352], [352], [288, 256], [288, 256], [256, 288], [288, 256], [224, 224], [224, 256], [224, 224], [192, 192], [160, 160], [192, 192], [192, 224], [192, 192], [192, 224], [224, 256], [288, 288], [256, 256], [224, 256], [256, 224], [256, 256], [288, 288], [320], [320], [320], [384], [384], [384], [448], [480], [480], [448], [480], [480], [480], [480], [448], [448], [384], [448], [512], [512], [544], [512], [480], [544], [544], [512], [512], [544], [576], [576], [544], [576], [576], [512], [544], [544], [576], [544], [544], [512], [544], [576], [576], [608], [576], [544], [480], [480], [544], [512], [544], [512], [512], [544], [544], [544], [480], [512], [576], [576], [544], [576], [576], [576], [608], [544], [576], [576], [576], [640], [608], [640], [672], [672], [672], [576], [576], [608], [576], [640], [672], [576], [512], [512], [96]]]
      ⟨100000, 49903463536611440148⟩ = some ⟨362144, 51855083983167745929⟩ := by decide +kernel
    exact batch_sound h2 hc
  clear h2

  have h4 : Valid ⟨624288, 52623271697741457215⟩ := by
    have hc : batch oddMasks [[[512], [512], [480], [544], [512], [544], [512], [576], [576], [576], [608], [608], [608], [544], [448], [448], [448], [352, 384], [320, 320], [320, 384], [384], [384], [352, 352], [320, 384], [448], [448], [416], [448], [448], [448], [384], [384], [384], [384], [416], [416], [448], [384], [384], [384], [384], [320, 352], [352, 320], [352, 384], [416], [384], [384], [416], [416], [448], [416], [384], [352, 288], [288, 288], [288, 320], [320, 320], [352, 384], [384], [416], [384], [416], [480], [512], [576], [576], [576], [608], [544], [512], [480], [480], [480], [512], [512], [512], [544], [512], [448], [416], [384, 384], [416], [416], [352, 352], [384, 416], [288, 288], [288, 320], [320, 256], [288, 224], [224, 224], [224, 256], [256, 288], [288, 288], [256, 288], [288, 320], [320, 352], [320, 320], [352, 384], [384, 320], [352, 288], [224, 224], [256, 288], [352, 384], [320, 352], [352, 384], [288, 288], [288, 288], [320, 352], [352, 352], [384, 384], [352, 384], [352, 352], [384, 352], [352, 320], [352, 384], [384, 416], [384, 416], [416], [384, 352], [288, 320], [288, 352], [288, 352], [320, 320], [256, 256], [320, 384], [352, 288], [384, 416], [384, 448], [512], [512], [544], [512], [544], [576], [640], [608], [576], [576], [480], [512], [480], [480], [480], [512], [544], [512], [544], [544], [608], [672], [704], [704], [640], [608], [576], [512], [512], [416, 448], [480], [480], [544], [608], [608], [544], [480], [448], [416, 448], [416, 384], [448], [480], [384, 448], [448], [448], [416, 384], [448], [416, 352], [320, 288], [288, 320], [320, 256], [224, 224, 224], [256, 224], [128, 192, 192], [192, 224, 224], [256, 256], [288, 352], [320, 320], [320, 288], [256, 224], [192, 160, 192], [288, 288], [288, 320], [352, 320], [320, 320], [352, 416], [416, 384], [416, 448], [416, 384], [416, 384], [416, 448], [448, 448], [576], [576], [512], [448, 448], [480], [512], [544], [544], [512], [576], [544], [512], [608], [544], [576], [544], [448, 384], [320, 320], [352, 384], [352, 352], [416, 480], [480], [448, 480], [512], [480], [480], [512], [480], [480, 480], [448, 448], [480, 512], [608], [576], [512], [544], [576], [512], [544], [576], [576], [576], [704], [608], [544], [480, 480], [512], [480, 512], [576], [544], [576], [544], [544], [544], [480, 480], [512], [544], [480, 544], [544], [416, 448], [512], [512], [544], [576], [416, 448], [448, 512], [576], [608], [608], [608], [640], [576], [608], [640], [672], [704], [640], [640], [576], [640], [672], [736], [800], [704], [672], [672], [736], [736], [640], [672], [704], [640], [672], [640], [576], [640], [704], [640], [640], [672], [608], [576], [608], [544], [576], [576], [576], [640], [640], [576], [512, 512], [480, 480], [480, 480], [480, 512], [512, 544], [512, 576], [544], [576], [512, 544], [576], [544], [576], [544], [416, 416], [544], [512, 512], [448, 448], [448, 448], [544, 576], [544, 416], [384, 448], [544, 480], [416, 448], [416, 448], [448, 416], [448, 416], [352, 384], [384, 352], [384, 352], [384, 448], [480, 480], [448, 480], [480, 544], [544, 512], [480, 480], [480, 512], [512, 544], [544, 512], [544, 512], [576], [512, 512], [576], [576], [544, 576], [576], [576], [544, 544], [576], [576], [640], [736], [768], [736], [704], [640], [608], [576, 576], [608], [672], [608], [640], [736], [704], [704], [704], [640], [672], [640], [640], [640], [640], [672], [704], [672], [672], [704], [736], [672], [672], [704], [704], [704], [768], [672], [736], [704], [704], [736], [768], [736], [704], [768], [864], [896], [800], [800], [800], [800], [800], [768], [608]]]
      ⟨362144, 51855083983167745929⟩ = some ⟨624288, 52623271697741457215⟩ := by decide +kernel
    exact batch_sound h3 hc
  clear h3

  have h5 : Valid ⟨1148576, 53445863172821897655⟩ := by
    have hc : batch oddMasks [[[800], [768], [736], [640], [704], [640], [608, 576], [544, 576], [512, 480], [576, 608], [608, 576], [576, 608], [640], [672], [640], [640], [640], [544, 448], [448, 448], [448, 448], [416, 416], [448, 320], [352, 320], [352, 320], [384, 416], [448, 416], [448, 416], [416, 416], [480, 512], [480, 448], [512, 480], [448, 416], [448, 416], [416, 480], [448, 416], [448, 480], [512, 544], [416, 416], [416, 416], [416, 384], [416, 416], [384, 416], [448, 480], [544, 480], [448, 448], [480, 416], [448, 448], [544, 544], [512, 512], [512, 480], [512, 384], [384, 384], [352, 416], [416, 416], [416, 416], [448, 448], [448, 480], [480, 448], [448, 480], [448, 480], [416, 480], [448, 320], [320, 416], [416, 448], [480, 544], [512, 544], [576, 544], [448, 416], [512, 480], [480, 512], [480, 512], [448, 544], [576, 544], [544, 576], [544, 512], [448, 416], [512, 512], [512, 480], [512, 576], [512, 576], [512, 544], [544, 576], [576, 480], [544, 448], [448, 448], [416, 448], [416, 480], [448, 448], [480, 512], [608, 512], [576, 608], [576, 608], [672, 608], [640, 640], [736], [704], [704], [704], [704], [576, 640], [672, 640], [640, 576], [544, 480], [480, 480], [544, 512], [608, 576], [576, 608], [640, 608], [672, 640], [640, 672], [640, 608], [672, 672], [640, 640], [608, 672], [640, 640], [640, 640], [704, 736], [640, 640], [672, 640], [736], [736], [672, 672], [672, 608], [608, 512], [480, 448], [384, 384], [416, 384], [384, 352], [384, 352], [352, 416], [416, 384], [416, 320], [320, 352, 384], [448, 448], [448, 384], [416, 448], [480, 480], [512, 448], [416, 384], [320, 320, 320], [320, 320, 352], [352, 384, 384], [416, 416], [448, 512], [480, 448], [448, 448], [480, 480], [448, 544], [544, 608], [608, 576], [576, 608], [608, 608], [640, 640], [640, 608], [608, 576], [640, 608], [576, 544], [512, 544], [544, 544], [608, 512], [544, 480], [544, 608], [672, 576], [576, 576], [640, 608], [640, 608], [608, 576], [608, 640], [608, 608], [640, 640], [608, 672], [640, 672], [736, 704], [704, 704], [736, 800], [736, 704], [736, 832], [736, 704], [672, 672], [672, 800], [800], [672, 704], [672, 608], [608, 640], [736, 704], [736, 672], [640, 672], [640, 672], [640, 672], [640, 704], [576, 672], [672, 672], [672, 704], [768, 832], [800, 864], [864], [896], [896], [864], [832], [832], [768, 832], [960], [896], [864], [832], [800, 800], [736, 800], [736, 704], [768, 672], [768, 768], [768, 768], [736, 704], [736, 704], [704, 736], [736, 704], [736, 736], [704, 608], [640, 608], [608, 640], [640, 704], [672, 640], [640, 672], [640, 640], [704, 768], [672, 736], [704, 736], [800, 768], [800, 800], [896], [928], [864], [832, 800], [768, 704], [768, 832], [864], [768, 768], [832, 896], [928], [896], [864], [928], [864], [864], [32]],
      [[896], [896], [896], [928], [864, 800], [864, 896], [928], [896], [896], [928], [864, 896], [928], [800, 800], [800, 768], [736, 704], [640, 736], [736, 768], [800, 864], [960], [1056], [928], [1024], [960], [800, 768], [768, 800], [736, 800], [832, 864], [800, 832], [800, 896], [864, 896], [992], [992], [992], [928], [928], [960], [896, 896], [896, 864], [928], [960], [896, 832], [896, 864], [800, 832], [928], [896, 960], [928], [864, 864], [800, 800], [768, 704], [736, 800], [800, 768], [800, 736], [704, 768], [736, 640], [576, 576], [608, 576], [608, 544], [640, 704], [672, 672], [736, 736], [736, 672], [736, 640], [672, 672], [672, 672], [640, 768], [800, 800], [736, 768], [832, 800], [736, 672], [704, 672], [640, 544], [544, 576], [544, 544], [512, 544], [480, 512], [480, 480, 512], [512, 576], [480, 480, 480], [416, 384, 448], [448, 384, 448], [448, 480, 448], [416, 416, 384], [384, 384, 416], [384, 384, 384], [384, 384, 480], [448, 480, 448], [480, 448, 416], [416, 448, 512], [480, 512], [576, 576], [576, 544], [544, 544], [576, 576], [576, 672], [640, 736], [704, 672], [672, 672], [800, 704], [736, 704], [736, 736], [704, 704], [608, 672], [736, 704], [864, 800], [800, 800], [736, 800], [800, 832], [832, 800], [800, 832], [800, 736], [672, 672], [736, 768], [768, 736], [768, 704], [736, 704], [576, 608], [608, 672], [704, 640], [608, 672], [704, 768], [672, 608], [672, 672], [608, 672], [672, 608], [576, 576], [576, 512], [512, 512, 512], [480, 448, 512], [512, 448, 448], [448, 480, 480], [480, 448, 544], [416, 384, 448], [320, 288, 256, 320], [320, 352, 384], [384, 384, 384], [352, 352, 352], [320, 320, 288, 320], [320, 384, 384], [352, 352, 384], [416, 480, 384], [448, 448, 384], [288, 320, 384, 352], [352, 320, 320, 384], [448, 448, 480], [512, 416, 416], [416, 288, 320, 352], [384, 416, 480], [512, 576], [544, 544], [480, 512, 480], [480, 512, 448], [416, 480, 448], [384, 384, 448], [448, 448, 384], [320, 256, 256, 224, 256], [320, 416, 448], [416, 416, 448], [480, 512, 576], [576, 608], [544, 576], [576, 576], [544, 416, 480], [512, 544, 480], [512, 480, 544], [576, 544], [544, 576], [576, 640], [640, 640], [640, 672], [704, 704], [704, 768], [768, 864], [800, 768], [800, 832], [768, 768], [832, 768], [672, 736], [832, 736], [640, 640], [640, 608], [640, 544], [608, 608], [608, 608], [704, 704], [640, 672], [736, 704], [768, 800], [768, 768], [832, 800], [768, 704], [704, 672], [640, 736], [672, 672], [640, 576], [608, 640], [544, 480, 576], [640, 256]]]
      ⟨624288, 52623271697741457215⟩ = some ⟨1148576, 53445863172821897655⟩ := by decide +kernel
    exact batch_sound h4 hc
  clear h4

  have h6 : Valid ⟨1935008, 54123122045573621351⟩ := by
    have hc : batch oddMasks [[[480, 512, 512], [512, 512, 576], [672, 608], [544, 608], [544, 608], [544, 480, 576], [640, 672], [640, 704], [704, 672], [640, 736], [704, 832], [960, 896], [864, 896], [896, 896], [896, 896], [928, 864], [896, 800], [832, 800], [896, 832], [864, 960], [992, 1024], [1088, 1088], [1120, 1184], [1216], [1152, 1216], [1248], [1184], [1248], [1216], [1216], [1216], [1216], [1248], [1152, 1152], [1152, 1120], [1120, 992], [992, 960], [896, 800], [832, 800], [800, 896], [992, 992], [1024, 960], [1088, 1088], [1024, 1056], [992, 928], [992, 992], [960, 960], [960, 896], [928, 928], [864, 1024], [896, 864], [736, 736], [704, 672], [672, 672], [704, 704], [736, 672], [736, 704], [640, 608], [672, 736], [640, 704], [736, 768], [832, 864], [864, 864], [768, 736], [672, 704], [736, 800], [736, 800], [768, 896], [896, 864], [896, 832], [832, 864], [800, 896], [1024, 992], [992, 1024], [992, 1088], [1056, 1088], [1024, 896], [928, 928], [896, 896], [928, 864], [928, 992], [928, 864], [928, 960], [992, 1056], [1120, 1056], [960, 960], [928, 928], [896, 928], [992, 864], [896, 832], [864, 896], [832, 928], [928, 800], [864, 896], [800, 832], [832, 896], [928, 896], [832, 832], [768, 800], [768, 800], [832, 864], [800, 736], [704, 832], [928, 992], [960, 896], [928, 896], [832, 832], [832, 768], [832, 832], [800, 800], [736, 704], [736, 736], [768, 768], [800, 800], [832, 864], [928, 928], [896, 832], [800, 800], [768, 768], [736, 640], [672, 704], [704, 704], [672, 704], [640, 672, 768], [832, 672], [704, 672], [640, 704], [736, 704], [736, 736], [768, 704], [704, 608, 704], [672, 736], [736, 736], [736, 736], [672, 640, 672], [608, 608, 672], [672, 704], [640, 736], [800, 832], [896, 864], [928, 832], [736, 704], [736, 832], [832, 768], [800, 736], [736, 768], [800, 704], [672, 704], [736, 736], [768, 832], [896, 1024], [1024, 1120], [1056, 1024], [960, 928], [928, 800], [832, 896], [864, 864], [64]],
      [[832, 864], [928, 992], [928, 768], [704, 672, 672], [672, 576, 576], [576, 544, 576], [544, 576, 512], [480, 576, 544], [608, 608, 576], [704, 704], [736, 640, 640], [704, 640, 736], [736, 768], [800, 800], [896, 896], [864, 928], [864, 928], [896, 928], [896, 864], [832, 832], [864, 896], [992, 864], [832, 896], [960, 832], [896, 864], [928, 1056], [1024, 928], [992, 864], [896, 928], [1024, 1024], [1056, 1056], [1088, 1152], [992, 992], [896, 896], [928, 960], [960, 864], [800, 864], [928, 896], [992, 1024], [992, 992], [1088, 1056], [992, 992], [960, 960], [1088, 1088], [1088, 1088], [1184, 1184], [1216, 1184], [1088, 992], [1120, 1120], [1088, 1120], [1312, 1344], [1280, 1344], [1408, 1408], [1408, 1440], [1344, 1408], [1344, 1280], [1248, 1152], [1280, 1312], [1248, 1216], [1152, 1184], [1056, 992], [992, 960], [960, 992], [1024, 1088], [992, 992], [1024, 1056], [928, 896], [896, 960], [896, 992], [992, 1024], [1024, 896], [992, 960], [928, 1056], [1088, 960], [1088, 1152], [1056, 992], [960, 960], [1024, 1056], [1056, 992], [960, 928], [928, 992], [1024, 1024], [992, 960], [992, 992], [896, 896], [960, 896], [800, 800], [864, 832], [800, 768], [704, 736, 736], [864, 800], [704, 672, 640], [672, 672, 704], [704, 736, 640], [672, 672, 672], [544, 608, 576], [640, 704, 736], [832, 928], [896, 832], [896, 896], [864, 800], [832, 896], [832, 768], [672, 704, 704], [704, 736, 640], [672, 736, 704], [704, 704, 736], [704, 736, 672], [704, 640, 672], [768, 832], [864, 864], [928, 896], [832, 800], [928, 960], [1024, 1056], [1056, 960], [800, 800], [768, 640, 640], [736, 672, 768], [768, 736, 800], [800, 768, 672], [672, 736, 768], [736, 640, 768], [736, 768, 864], [928, 960], [832, 800], [768, 736, 704], [704, 736, 768], [704, 608, 576], [640, 672, 736], [864, 864], [928, 928], [896, 256]],
      [[768, 800, 768], [896, 960], [928, 864], [992, 1024], [1024, 1024], [992, 864], [768, 864, 896], [896, 896], [864, 800], [800, 800, 832], [800, 768, 832], [768, 800, 768], [832, 864], [896, 928], [960, 1024], [992, 896], [960, 896], [896, 928], [928, 896], [960, 896], [928, 800], [768, 832, 832], [896, 832], [864, 800, 864], [832, 864], [832, 672, 608], [736, 704, 704], [768, 800, 768], [768, 736, 704], [672, 576, 640], [704, 704, 640], [608, 576, 608], [576, 576, 544], [608, 672, 704], [704, 672, 544], [608, 576, 576], [608, 544, 576], [576, 640, 672], [672, 672, 832], [832, 832, 832], [960, 960], [928, 896], [864, 832, 832], [736, 672, 576], [576, 512, 480, 480], [448, 448, 480, 512], [512, 448, 448, 448], [448, 480, 512, 512], [544, 512, 480, 480], [480, 512, 416, 416], [416, 416, 416, 544], [544, 512, 512, 544], [544, 512, 448, 512], [576, 576, 576, 640], [640, 640, 608], [672, 672, 640], [640, 640, 576], [608, 672, 608], [608, 544, 480, 480], [544, 544, 544, 608], [576, 576, 576, 640], [640, 672, 608], [576, 544, 608, 704], [704, 704, 704], [704, 608, 608], [672, 576, 608], [640, 672, 736], [736, 672, 704], [768, 832, 800], [768, 768, 704], [736, 704, 800], [768, 704, 640], [640, 576, 576], [608, 640, 608], [576, 544, 640, 608], [704, 768, 800], [832, 832, 896], [864, 864, 928], [1024, 896], [960, 960], [864, 768, 736], [704, 608, 608], [576, 576, 576, 576], [608, 736, 704], [704, 704, 704], [736, 768, 736], [736, 768, 672], [608, 768, 800], [736, 736, 832], [864, 864, 896], [896, 928], [928, 960], [928, 864, 960], [928, 1024], [1056, 1120], [1120, 1056], [1056, 1024], [1056, 960], [992, 1024], [1088, 1056], [1024, 960], [1120, 1120], [1088, 992], [1088, 1056], [1056, 992], [1056, 1120], [1120, 1184], [1216, 1152], [1184, 1120], [1152, 1056], [992, 992], [960, 960], [960, 896, 928], [960, 960], [1024, 1024], [1056, 1120], [1152, 1120], [1216, 1280], [1216, 1088], [1152, 1056], [1120, 1088], [1088, 1184], [1280, 1280], [1344, 1344], [1280, 576]]]
      ⟨1148576, 53445863172821897655⟩ = some ⟨1935008, 54123122045573621351⟩ := by decide +kernel
    exact batch_sound h5 hc
  clear h5

  have h7 : Valid ⟨2983584, 54666437376532706259⟩ := by
    have hc : batch oddMasks [[[1248, 1216], [1184, 1152], [1280, 1248], [1312, 1312], [1312, 1376], [1408, 1440], [1344, 1280], [1248, 1344], [1376, 1344], [1216, 1184], [1184, 1344], [1344, 1216], [1184, 1216], [1152, 1088], [1056, 992], [928, 928, 864], [832, 736, 832], [800, 800, 896], [800, 928, 896], [928, 992, 960], [928, 896, 960], [928, 928, 896], [896, 928, 928], [960, 928, 928], [1056, 1120], [1152, 1120], [1088, 1120], [1088, 1056], [1152, 1152], [1248, 1280], [1312, 1248], [1184, 1312], [1376, 1408], [1312, 1312], [1344, 1408], [1408, 1248], [1280, 1312], [1344, 1376], [1312, 1440], [1472, 1504], [1504, 1408], [1472, 1344], [1440, 1408], [1344, 1408], [1280, 1216], [1248, 1184], [1184, 1184], [1120, 1184], [1248, 1280], [1280, 1248], [1216, 1408], [1344, 1344], [1312, 1376], [1312, 1344], [1280, 1280], [1216, 1120], [1120, 1248], [1184, 1088], [1184, 1120], [1120, 1184], [1184, 1248], [1248, 1216], [1248, 1216], [1152, 1056], [1120, 1088], [1088, 1120], [1120, 1216], [1184, 1184], [1248, 1248], [1280, 1248], [1248, 1152], [1184, 1216], [1248, 1312], [1216, 1248], [1152, 1184], [1184, 1056], [1152, 1216], [1216, 1344], [1216, 1280], [1248, 1120], [1120, 1248], [1248, 1184], [1216, 1280], [1248, 1312], [1376, 1376], [1344, 1280], [1248, 1280], [1280, 1280], [1344, 1408], [1536, 1568], [1536, 1568], [1472, 1376], [1312, 1376], [1408, 1376], [1472, 1376], [1408, 1504], [1472, 1440], [1376, 1280], [1376, 1344], [1312, 1344], [1408, 1376], [1376, 1440], [1184]],
      [[1344, 1312], [1152, 1184], [1152, 1152], [1184, 1184], [1184, 1280], [1248, 1472], [1344, 1312], [1152, 1184], [1184, 1120], [1088, 1056, 992], [992, 992, 960], [992, 992, 1056], [1184, 1184], [1216, 1152], [1088, 1184], [1184, 1280], [1184, 1216], [1120, 1216], [1056, 1088, 1088], [1152, 1088], [1152, 1216], [1056, 992, 928], [960, 992, 1056], [1120, 1152], [1280, 1184], [1344, 1248], [1248, 1344], [1312, 1344], [1376, 1440], [1568, 1600], [1696, 1632], [1664, 1536], [1504, 1408], [1312, 1312], [1280, 1312], [1280, 1312], [1312, 1312], [1280, 1312], [1216, 1280], [1376, 1472], [1440, 1408], [1344, 1216], [1344, 1440], [1440, 1376], [1280, 1312], [1248, 1120], [1184, 1216], [1152, 1056, 1088], [1088, 960, 992], [1056, 1152, 1088], [960, 960, 960], [992, 1056, 1088], [1024, 1056, 1024], [960, 1024, 992], [1024, 1024, 992], [960, 832, 864], [896, 864, 864], [896, 864, 832], [768, 800, 896], [736, 768, 768, 800], [896, 896, 864], [832, 864, 896], [960, 1024, 992], [992, 1024, 1024], [1024, 896, 928], [1088, 928, 832], [832, 864, 832], [832, 800, 768], [896, 896, 992], [928, 896, 768], [896, 992, 992], [960, 1088, 1120], [1056, 960, 992], [832, 832, 928], [1024, 1056, 1120], [992, 928, 992], [992, 1024, 960], [992, 928, 864], [800, 864, 800], [768, 800, 896], [896, 832, 896], [896, 992, 928], [928, 960, 992], [992, 960, 864], [896, 960, 960], [928, 896, 896], [896, 832, 800], [800, 832, 896], [864, 800, 736], [704, 608, 704, 832], [768, 704, 672, 800], [800, 864, 800], [736, 768, 800, 768], [768, 736, 832, 896], [960, 928, 896], [864, 864, 832], [192]],
      [[896, 960, 1024], [960, 896, 896], [1056, 1024, 960], [928, 928, 800], [832, 896, 896], [928, 800, 832], [768, 800, 832, 736], [736, 768, 736, 800], [768, 704, 640, 672], [704, 704, 736, 800], [896, 928, 832], [832, 832, 800], [736, 704, 672, 768], [704, 736, 704, 768], [768, 736, 800, 736], [736, 832, 800, 768], [864, 864, 832], [832, 832, 768, 768], [768, 800, 832, 832], [864, 896, 928], [864, 768, 672, 672], [704, 704, 704, 672], [640, 672, 768, 864], [960, 928, 992], [864, 832, 960], [1024, 1056, 1056], [960, 960, 960], [960, 864, 928], [960, 864, 832], [864, 768, 800, 832], [832, 896, 768], [640, 704, 800, 800], [672, 704, 704, 736], [800, 800, 896], [864, 768, 704, 736], [672, 736, 800, 832], [800, 800, 832, 864], [736, 736, 704, 736], [832, 800, 704, 832], [768, 832, 832, 768], [832, 864, 864], [928, 1024, 1024], [928, 1120, 1184], [1184, 1152, 1120], [1152, 1120, 1184], [1216, 1088, 1088], [1056, 1120, 1120], [1184, 1152, 1120], [1184, 1088, 1088], [1024, 1024, 1024], [928, 864, 896], [960, 864, 896], [992, 896, 992], [1024, 1088, 1120], [1088, 992, 992], [896, 928, 960], [992, 960, 896], [896, 896, 832], [928, 960, 992], [1120, 1184, 1152], [1056, 1024, 960], [896, 928, 960], [1024, 1024, 1088], [1024, 1184, 1088], [1184, 1120, 1152], [1184, 1120, 1152], [1184, 1216, 1312], [1376, 1312], [1280, 1184, 1248], [1408, 1312], [1280, 1248, 1088], [1024, 992, 992], [928, 1056, 1088], [1024, 960, 1056], [1088, 1056, 1024], [1056, 1088, 1056], [1088, 1056, 1088], [1184, 1184, 1120], [1184, 1216, 1184], [1184, 1312, 1280], [1280, 1216, 1152], [1312, 1312, 1280], [1376, 1344], [1280, 1344, 1344], [1376, 1344], [1472, 1536]],
      [[1472, 1280], [1440, 1312], [1248, 1152, 1184], [1120, 1184, 1248], [1152, 1120, 1024], [992, 992, 960], [1024, 1024, 1088], [1120, 1152, 1088], [1056, 1152, 1056], [960, 992, 1024], [1024, 992, 864], [864, 992, 928], [896, 928, 928], [992, 1088, 1056], [1024, 1056, 1056], [1120, 1120, 1088], [992, 1088, 1056], [1056, 1088, 1056], [1024, 1056, 928], [992, 992, 992], [928, 992, 1024], [992, 1056, 992], [928, 896, 832, 864], [928, 896, 896, 928], [800, 768, 736, 800], [896, 992, 928], [928, 992, 1152], [1120, 1120, 992], [1088, 1216, 1184], [1280, 1408, 1440], [1376, 1440], [1408, 1440], [1568, 1568], [1568, 1504], [1312, 1344, 1376], [1440, 1568], [1664, 1664], [1792, 1760], [1664, 1792], [1632, 1632], [1728, 1760], [1696, 1696], [1760, 1600], [1568, 1504], [1536, 1504], [1504, 1664], [1696, 1536], [1472, 1504], [1536, 1376], [1408, 1312, 1312], [1376, 1344, 1280], [1344, 1376, 1376], [1408, 1408, 1312], [1344, 1376, 1248], [1248, 1152, 1312], [1312, 1248, 1216], [1280, 1280, 1280], [1344, 1344, 1312], [1248, 1280, 1248], [1216, 1120, 1280], [1376, 1248, 1408], [1344, 1408, 1376], [1248, 1248, 1312], [1248, 1184, 1152], [1184, 1248, 1344], [1376, 1280, 1216], [1088, 1152, 1056], [1152, 992, 1056], [1120, 1152, 1248], [1120, 1120, 1152], [992, 928, 896, 896], [992, 960, 1024], [1056, 1056, 1152], [1088, 1120, 1184], [1184, 1184, 1056], [1056, 1056, 1088], [1088, 1024, 992], [1056, 1120, 1152], [96]]]
      ⟨1935008, 54123122045573621351⟩ = some ⟨2983584, 54666437376532706259⟩ := by decide +kernel
    exact batch_sound h6 hc
  clear h6

  have h8 : Valid ⟨4294304, 55111324747911908905⟩ := by
    have hc : batch oddMasks [[[1216, 1216, 1280], [1248, 1216, 1120], [1024, 1088, 1152], [1152, 1088, 1120], [1120, 1216, 1216], [1184, 1216, 1312], [1312, 1312, 1248], [1280, 1216, 1248], [1376, 1344, 1312], [1248, 1216, 1152], [1120, 1216, 1184], [1088, 992, 1056], [1088, 1152, 1184], [1024, 1088, 1056], [1056, 1056, 992], [928, 896, 1024, 960], [864, 928, 960, 928], [1024, 1056, 992], [928, 1024, 928, 864], [864, 800, 768, 864], [896, 864, 832, 832], [768, 736, 832, 832], [800, 832, 928, 800], [768, 704, 544, 608, 544], [608, 576, 640, 640, 672], [704, 736, 800, 832], [768, 832, 928, 928], [992, 1024, 1024], [992, 992, 1088], [992, 960, 928, 1056], [992, 1024, 1120], [1216, 1152, 1216], [1248, 1184, 1152], [1216, 1088, 1088], [960, 832, 832, 992], [960, 992, 1088], [1024, 1024, 1056], [1056, 1120, 1056], [1024, 1056, 1088], [1088, 1088, 1248], [1216, 1280, 1184], [1216, 1152, 1120], [1088, 1152, 1120], [1216, 1248, 1152], [1216, 1184, 1184], [1088, 1056, 1152], [1024, 960, 1120], [992, 1024, 1024, 1056], [992, 992, 1024, 960], [1120, 1120, 1312], [1216, 1216, 1248], [1120, 1120, 1088], [960, 1056, 1024, 1120], [1280, 1184, 1120], [1120, 1184, 1312], [1312, 1216, 1184], [1184, 1216, 1056], [1088, 1088, 1184], [1248, 1248, 1248], [1216, 1376, 1312], [1312, 1376, 1376], [1376, 1376, 1472], [1568, 1664], [1728, 1568], [1696, 1728], [1760, 1856], [1664, 1760], [1792, 1824], [1792, 1824], [1824, 1792], [1856, 1792], [1792, 1888], [1952, 2048], [2112, 1984], [1792]],
      [[1856, 1952], [1856, 1888], [1888, 1728], [1824, 1856], [1920, 1920], [1888, 1952], [1984, 1920], [1888, 1792], [1888, 2080], [2016, 1984], [1952, 1920], [1952, 1952], [2016, 1952], [1952, 1984], [1888, 1728], [1632, 1632], [1728, 1728], [1856, 1856], [1856, 1920], [1952, 1824], [1696, 1824], [1824, 1920], [1856, 1888], [1824, 1792], [1696, 1664], [1696, 1696], [1856, 1792], [1760, 1728], [1792, 1856], [1728, 1632], [1568, 1504, 1312], [1344, 1312, 1152], [1312, 1504, 1472], [1536, 1568, 1600], [1504, 1504, 1472], [1632, 1664, 1568], [1536, 1504, 1600], [1696, 1664], [1728, 1536, 1568], [1632, 1696], [1632, 1600, 1728], [1856, 1824], [1728, 1824], [1856, 1984], [1920, 1856], [1888, 1920], [1856, 1856], [1920, 1920], [1856, 1920], [1952, 1920], [2144, 2144], [2144, 2240], [2208, 2176], [2336, 2112], [2208, 2144], [2016, 1984], [1920, 1856], [1856, 1920], [1760, 1824], [1856, 1632], [1600, 1600, 1568], [1408, 1472, 1376], [1344, 1248, 1248], [1312, 1312, 1376], [1344, 1344, 1216], [1248, 1216, 1152], [1056, 1280, 1280], [1280]],
      [[1152, 1120, 1088, 1120], [1248, 1312, 1248], [1280, 1152, 1056], [1152, 1120, 1088, 1056], [960, 1024, 896, 800], [768, 864, 832, 736, 736], [864, 832, 800, 832, 864], [992, 928, 864, 800], [704, 768, 704, 672, 672], [672, 672, 672, 576, 704, 704], [704, 736, 768, 736, 704], [576, 608, 608, 608, 640, 576], [576, 544, 640, 608, 672, 672], [640, 672, 672, 704, 736, 672], [608, 576, 640, 672, 640, 704], [768, 672, 704, 800, 768], [800, 800, 832, 832, 704], [704, 704, 672, 640, 672, 672], [640, 704, 672, 576, 544, 576], [544, 608, 544, 576, 512, 640, 640], [608, 544, 608, 640, 736, 736], [672, 608, 704, 672, 576, 448], [512, 480, 480, 512, 544, 608, 544], [576, 640, 672, 704, 736, 704], [704, 800, 768, 768, 672], [736, 768, 800, 736, 864], [960, 928, 1056, 992], [992, 1152, 1216, 1152], [1152, 1216, 1184], [1120, 1184, 1312], [1312, 1408, 1376], [1376, 1440, 1376], [1376, 1472, 1408], [1344, 1216, 1248], [1280, 1280, 1312], [1248, 1184, 1248], [1216, 1120, 1024, 992], [832, 864, 800, 736, 736], [832, 896, 960, 960], [896, 896, 800, 736, 896], [832, 864, 928, 896, 832], [800, 864, 896, 864, 864], [960, 1024, 960, 928], [1024, 1120, 1216, 1376], [1248, 1152, 1152, 1184], [1088, 1184, 1120, 1120], [1056, 1184, 1216, 1088], [1184, 1280, 1312], [1280, 1408, 1344], [1376, 1408, 1408], [1216, 1312, 1344], [1184, 1216, 1312], [1280, 1280, 1280], [1312, 1344, 1376], [1408, 1344, 1472], [1504, 1536, 1696], [1696, 1760, 1664], [1760, 1792, 1664], [1600, 1568, 1472], [1504, 1408, 1536], [1600, 1664, 1760], [1664, 1696, 1696], [1536, 1376, 1344], [1216, 1280, 1344], [960]],
      [[1312, 1248, 1088, 1152], [1216, 1248, 1184, 1280], [1248, 1280, 1216], [1184, 1280, 1248], [1312, 1312, 1216], [1152, 1152, 1216, 1088], [1056, 1056, 1088, 1152], [1184, 1152, 1184, 1120], [1216, 1280, 1216, 1184], [1024, 1280, 1248, 1248], [1152, 1344, 1408], [1472, 1440, 1472], [1632, 1600, 1664], [1408, 1472, 1632], [1568, 1536, 1408], [1440, 1472, 1408], [1472, 1600, 1536], [1600, 1600, 1632], [1664, 1504, 1504], [1536, 1472, 1504], [1632, 1536, 1568], [1472, 1472, 1408], [1504, 1408, 1376], [1248, 1344, 1376], [1312, 1280, 1280], [1312, 1312, 1376], [1216, 1216, 1344, 1344], [1312, 1344, 1440], [1536, 1600, 1600], [1632, 1504, 1504], [1376, 1344, 1280], [1408, 1504, 1600], [1632, 1472, 1440], [1504, 1408, 1440], [1472, 1440, 1408], [1536, 1504, 1568], [1664, 1664, 1696], [1600, 1568, 1632], [1568, 1728, 1632], [1664, 1632, 1760], [1888, 1888, 1728], [1632, 1664, 1664], [1632, 1568, 1472], [1472, 1376, 1344], [1312, 1376, 1408], [1344, 1408, 1472], [1536, 1568, 1536], [1536, 1472, 1344], [1216, 1344, 1248, 1216], [1152, 1184, 1248, 1184], [1216, 1088, 992, 1024], [1056, 1120, 1152, 1120], [1024, 960, 1024, 1120], [1152, 1088, 1152, 1184], [1056, 1088, 1152, 1152], [1152, 1120, 1056, 1024], [1120, 1184, 1216, 1152], [1248, 1184, 1152, 1184], [576]],
      [[1216, 1248, 1248, 1344], [1376, 1408, 1440], [1568, 1568, 1600], [1664, 1760, 1792], [1728, 1696, 1632], [1504, 1568, 1664], [1600, 1536, 1568], [1536, 1504, 1568], [1504, 1472, 1536], [1632, 1632, 1664], [1696, 1728, 1536], [1536, 1632, 1728], [1664, 1632, 1696], [1760, 1760, 1696], [1760, 1632, 1632], [1632, 1728, 1664], [1824, 1824, 1696], [1664, 1696, 1504], [1536, 1536, 1408], [1440, 1440, 1408], [1472, 1440, 1312], [1248, 1152, 1152, 1152], [1088, 1120, 1152, 1152], [1152, 1184, 1184, 1184], [1056, 1088, 1120, 1248], [1248, 1216, 1152, 1216], [1280, 1312, 1248, 1280], [1376, 1536, 1568], [1600, 1568, 1440], [1440, 1440, 1408], [1408, 1408, 1280], [1376, 1376, 1312, 1472], [1472, 1600, 1536], [1600, 1632, 1696], [1568, 1600, 1632], [1536, 1568, 1568], [1600, 1600, 1760], [1696, 1696, 1696], [1664, 1632, 1600], [1664, 1504, 1696], [1696, 1760, 1696], [1632, 1632, 1632], [1504, 1664, 1440], [1440, 1312, 1408], [1472, 1504, 1504], [1344, 1344, 1344, 1504], [1536, 1632, 1536], [1536, 1504, 1504], [1504, 1504, 1504], [1568, 1440, 1440], [1344, 1472, 1440], [1472, 1408, 1344], [1312, 1408, 1344, 1408], [1280, 1248, 1184, 1248], [1088, 1120, 1056, 1152], [480]]]
      ⟨2983584, 54666437376532706259⟩ = some ⟨4294304, 55111324747911908905⟩ := by decide +kernel
    exact batch_sound h7 hc
  clear h7

  have h9 : Valid ⟨5867168, 55484332696549785551⟩ := by
    have hc : batch oddMasks [[[1024, 1056, 960, 992, 928], [1024, 1088, 1120, 1088], [1216, 1184, 1088, 1024], [1152, 1120, 1088, 1088], [1152, 1248, 1088, 1056], [1056, 1216, 1216, 1216], [1120, 1024, 960, 896, 960], [1056, 1120, 1120, 1120], [1056, 1088, 1120, 1024], [960, 928, 1088, 1088, 1088], [1120, 1120, 1024, 992], [1024, 1024, 928, 928, 928], [928, 864, 896, 800, 864], [928, 928, 832, 832, 832], [768, 736, 736, 736, 704, 704], [800, 832, 768, 768, 704, 640], [736, 640, 768, 768, 736, 704], [736, 768, 928, 1024, 960], [928, 864, 832, 768, 768, 928], [864, 864, 960, 992, 928], [960, 928, 928, 864, 768], [864, 864, 928, 896, 832], [768, 736, 704, 800, 768, 736], [672, 672, 704, 640, 576, 640, 736], [704, 672, 704, 736, 704, 608, 576], [544, 576, 544, 544, 576, 608, 608, 576], [576, 736, 800, 672, 672, 704, 704], [736, 736, 768, 864, 800, 864], [928, 928, 992, 992, 1056], [1024, 1120, 1152, 1152], [1184, 1120, 1088, 1056], [1056, 1152, 1184, 1216], [1312, 1408, 1440, 1376], [1440, 1440, 1376, 1472], [1472, 1472, 1536], [1472, 1504, 1536], [1504, 1568, 1472], [1504, 1536, 1600], [1600, 1472, 1472], [1504, 1504, 1568], [1536, 1504, 1536], [1568, 1728, 1824], [1888, 1824, 1792], [1824, 1824, 1760], [1696, 1664, 1760], [1824, 1824, 1696], [1632, 1632, 1536], [1600, 1568, 1536], [1568, 1504, 1472], [1408, 1344, 1440, 1376], [1408, 1376, 1344, 1344], [1248, 1280, 1184, 1152], [1248, 1216, 1216, 1216], [1248, 1312, 1312, 1152], [1152, 1152, 1184, 1344], [1056]],
      [[1408, 1344, 1248, 1120], [1184, 1248, 1408, 1408], [1376, 1472, 1536, 1440], [1312, 1312, 1344, 1312], [1344, 1408, 1408, 1376], [1376, 1504, 1440, 1472], [1344, 1344, 1472, 1472], [1536, 1600, 1472], [1408, 1408, 1344, 1344], [1376, 1280, 1376, 1472], [1472, 1536, 1568], [1504, 1376, 1408, 1568], [1568, 1408, 1472, 1568], [1600, 1408, 1440, 1472], [1376, 1408, 1408, 1440], [1408, 1472, 1504, 1376], [1312, 1280, 1376, 1440], [1472, 1440, 1280, 1280], [1280, 1152, 1088, 1088], [1024, 1088, 1120, 1056, 1152], [1184, 1088, 1056, 1152, 1248], [1184, 1216, 1152, 1248], [1312, 1280, 1280, 1312], [1376, 1472, 1472, 1440], [1632, 1728, 1600], [1472, 1440, 1376, 1472], [1632, 1632, 1568], [1632, 1600, 1664], [1472, 1504, 1472, 1472], [1472, 1376, 1408, 1536], [1568, 1632, 1600], [1536, 1472, 1536, 1568], [1440, 1536, 1664], [1664, 1728, 1792], [1728, 1632, 1696], [1728, 1632, 1600], [1568, 1568, 1440, 1408], [1504, 1376, 1344, 1472], [1504, 1440, 1344, 1440], [1472, 1504, 1472, 1472], [1312, 1248, 1440, 1344], [1344, 1280, 1312, 1344], [1376, 1280, 1248, 1248], [1312, 1312, 1152, 1152], [1120, 1088, 1088, 1152, 1184], [1152, 1184, 1184, 1216], [1376, 1344, 1344, 1376], [1344, 1184, 1216, 1216], [1280, 1216, 1184, 544]],
      [[1312, 1312, 1312, 1376], [1344, 1312, 1152, 1088], [1120, 1120, 1088, 1024, 1152], [1056, 1184, 1312, 1472], [1504, 1440, 1376, 1312], [1280, 1248, 1184, 1280], [1280, 1344, 1408, 1312], [1376, 1248, 1184, 1216], [1280, 1248, 1216, 1312], [1280, 1376, 1472, 1440], [1408, 1536, 1472, 1472], [1280, 1312, 1216, 1344], [1472, 1408, 1440, 1472], [1440, 1472, 1632, 1696], [1760, 1792, 1856], [1888, 2048, 2016], [1888, 1984, 2048], [1920, 1856, 1920], [1824, 1760, 1760], [1856, 1856, 1856], [1888, 1824, 1824], [1888, 1856, 1856], [1856, 1888, 1760], [1920, 1984, 1888], [1856, 1920, 2016], [1984, 2080, 1824], [2016, 2048, 2272], [2272, 2144, 2144], [2016, 2176, 2304], [2240, 2176, 2272], [2400, 2496], [2560, 2464], [2272, 2336, 2304], [2272, 2272, 2176], [2240, 2144, 2208], [2112, 2240, 2048], [2112, 2240, 2240], [2240, 2208, 2272], [2112, 2176, 2144], [2144, 2048, 1984], [1920, 1952, 2112], [2112, 2304, 2208], [2176, 2016, 2016], [2016, 2176, 2016], [2080, 2080, 992]],
      [[2176, 2176, 2176], [2240, 2176, 2144], [2272, 2112, 2240], [2112, 2112, 2144], [1920, 2016, 1984], [1952, 2016, 1920], [1920, 1952, 2016], [2144, 2208, 2048], [1952, 2048, 2144], [2144, 2080, 2240], [2176, 2176, 2112], [2080, 2144, 2048], [2016, 2016, 2016], [2112, 2016, 2048], [2048, 2016, 2144], [2048, 1952, 1856], [1824, 1856, 1792], [1856, 1760, 1792], [1824, 1664, 1728], [1792, 1728, 1792], [1824, 1888, 1952], [2112, 1984, 1888], [1984, 2048, 1952], [1952, 2016, 1952], [2048, 1984, 2016], [2080, 1984, 1952], [1888, 2048, 2080], [2144, 2080, 2144], [2368, 2336, 2368], [2304, 2176, 2144], [2240, 2304, 2272], [2240, 2400, 2432], [2336, 2272, 2208], [2112, 1952, 2016], [2176, 2240, 2304], [2272, 2208, 2304], [2304, 2400, 2368], [2208, 2144, 2144], [2240, 2208, 2016], [2112, 2208, 2240], [2208, 2240, 2304], [2208, 2208, 1184]],
      [[2304, 2240, 2464], [2208, 2176, 2176], [2272, 2240, 2304], [2272, 2208, 2112], [2144, 2016, 2080], [2208, 2336, 2240], [2400, 2528, 2528], [2400, 2464, 2304], [2272, 2336, 2304], [2240, 2112, 2144], [2208, 2176, 2208], [2272, 2080, 2208], [2272, 2240, 2240], [2336, 2272, 2176], [2272, 2336, 2272], [2144, 2176, 2272], [2400, 2304, 2272], [2304, 2400, 2464], [2432, 2336, 2368], [2304, 2336, 2272], [2112, 2240, 2208], [2272, 2176, 2112], [2080, 2144, 2144], [2176, 2176, 2208], [2208, 2368, 2208], [2208, 2080, 2144], [2176, 1952, 1952], [1952, 1888, 1824], [1792, 1664, 1824, 2048], [2048, 2048, 2048], [1888, 1824, 1760], [1856, 1728, 1728, 1792], [1664, 1632, 1632, 1632], [1696, 1568, 1632, 1792], [1856, 1984, 1984], [1856, 1824, 1568, 1792], [1760, 1792, 1824, 1856], [1632, 1696, 1696, 1760], [1792, 1728, 1824, 1760], [1472]],
      [[1600, 1600, 1696, 1728], [1792, 1696, 1632, 1696], [1696, 1664, 1536, 1536], [1600, 1504, 1600, 1504], [1632, 1600, 1664, 1696], [1664, 1600, 1568, 1472], [1408, 1472, 1344, 1472], [1312, 1408, 1440, 1344, 1376], [1344, 1248, 1312, 1280, 1344], [1440, 1408, 1280, 1248, 1216], [1152, 1248, 1184, 1248, 1184], [1248, 1248, 1248, 1184, 1120], [1120, 1088, 1088, 1152, 1152], [1152, 1120, 1056, 1152, 1344], [1248, 1376, 1248, 1376, 1440], [1472, 1536, 1504, 1568], [1536, 1504, 1440, 1408], [1376, 1440, 1568, 1568], [1600, 1792, 1696, 1760], [1664, 1632, 1728, 1632], [1632, 1696, 1536, 1504], [1472, 1440, 1504, 1472], [1632, 1536, 1504, 1536], [1536, 1600, 1568, 1632], [1632, 1632, 1504, 1472], [1568, 1440, 1440, 1408], [1344, 1248, 1312, 1280, 1408], [1376, 1376, 1216, 1216, 1152], [1152, 1152, 1216, 1184, 1120], [1056, 1056, 1056, 1088, 1056, 1088], [1088, 1120, 1056, 992, 1088, 1088], [1056, 960, 1024, 1024, 992, 1120], [1152, 1152, 1216, 1184, 1344], [1248, 1184, 1120, 1216, 1216], [1120, 1056, 1088, 1216, 1120, 1184], [1088, 1024, 928, 928, 928, 960], [992, 896, 1088, 928, 1024, 1056], [960, 864, 864, 832, 928, 992, 864], [896, 992, 992, 864, 992, 1088], [1088, 1120, 1024, 1184, 1216, 1120], [1088, 1152, 1088, 1056, 928, 992], [1024, 896, 832, 896, 896, 832]]]
      ⟨4294304, 55111324747911908905⟩ = some ⟨5867168, 55484332696549785551⟩ := by decide +kernel
    exact batch_sound h8 hc
  clear h8

  have h10 : Valid ⟨7702176, 55803881859123375958⟩ := by
    have hc : batch oddMasks [[[896, 928, 800, 896, 896, 896, 928], [1024, 928, 832, 960, 896, 960, 896], [864, 896, 960, 1088, 1184, 1248], [1216, 1312, 1280, 1248, 1152], [1184, 1312, 1280, 1408, 1344], [1280, 1280, 1344, 1376, 1312], [1408, 1312, 1408, 1376, 1440], [1472, 1568, 1632, 1664], [1792, 1824, 1792, 1824], [1824, 1920, 1888, 1760], [1824, 1888, 1824, 1920], [1888, 1952, 1952, 1856], [1952, 1824, 1792, 1792], [1856, 1760, 1760, 1728], [1824, 1824, 1888, 1728], [1728, 1664, 1632, 1600], [1440, 1600, 1600, 1536], [1440, 1408, 1568, 1600], [1696, 1696, 1728, 1536], [1536, 1376, 1376, 1472, 1472], [1472, 1504, 1504, 1536], [1632, 1696, 1728, 1664], [1728, 1632, 1728, 1664], [1632, 1792, 1920, 1952], [1984, 2016, 1856, 1600], [1504, 1536, 1440, 1504], [1600, 1536, 1536, 1408], [1312, 1376, 1536, 1504, 1568], [1600, 1600, 1632, 1536], [1440, 1408, 1440, 1408, 1344], [1344, 1376, 1536, 1408, 1536], [1536, 1536, 1504, 1472], [1376, 1376, 1152, 1184, 1312], [1376, 1440, 1408, 1344, 1216], [1312, 1312, 1376, 1504, 1536], [1536, 1536, 1536, 1440], [1536, 1504, 1600, 1536], [1568, 1568, 1632, 1568], [1536, 1504, 1472, 1472], [1376]],
      [[1536, 1504, 1440, 1376, 1376], [1408, 1440, 1472, 1536, 1536], [1440, 1376, 1376, 1312, 1440], [1504, 1504, 1632, 1536], [1472, 1568, 1536, 1632], [1472, 1536, 1536, 1632], [1696, 1696, 1696, 1632], [1664, 1600, 1632, 1632], [1536, 1408, 1440, 1376, 1376], [1376, 1280, 1216, 1152, 1184], [1248, 1376, 1440, 1504, 1536], [1600, 1568, 1536, 1472], [1472, 1568, 1376, 1408, 1344], [1408, 1248, 1184, 1152, 1184], [1248, 1152, 1216, 1056, 1120, 1184], [1312, 1216, 1152, 1152, 1216, 1344], [1312, 1248, 1216, 1216, 1344], [1216, 1184, 1184, 1184, 1152, 1056], [1152, 1184, 1184, 1152, 1248, 1216], [1216, 1344, 1280, 1280, 1312], [1408, 1440, 1376, 1408, 1344], [1440, 1440, 1504, 1440, 1408], [1376, 1376, 1408, 1600, 1664], [1632, 1632, 1728, 1600], [1696, 1568, 1728, 1824], [1984, 1952, 2080, 2112], [2208, 2048, 2112], [1952, 1856, 1952, 1952], [2048, 1984, 2048, 2112], [2080, 2240, 2176], [2080, 2144, 2080], [1984, 2048, 1952, 1856], [1952, 1952, 1952, 1888], [1952, 2016, 1856, 1792], [1856, 1952, 1824, 1760], [1632, 1632, 1632, 1504], [1440, 1472, 1472, 1472, 1472], [1440, 1280, 1184, 1088]],
      [[1248, 1184, 1248, 1248, 1216, 1280], [1376, 1408, 1280, 1312, 1280], [1344, 1376, 1344, 1344, 1376], [1280, 1312, 1216, 1184, 1280], [1344, 1344, 1344, 1312, 1344], [1376, 1440, 1408, 1344, 1312], [1280, 1248, 1152, 1152, 1024, 1056], [1088, 1024, 1056, 1088, 992, 1024, 1056], [1088, 1024, 1024, 992, 1024, 1152], [1088, 1184, 1216, 1184, 1216, 1120], [1216, 1184, 1248, 1120, 1152, 1184], [1248, 1216, 1152, 1120, 1184, 1120], [1024, 1056, 1024, 1056, 1120, 1088], [1024, 992, 1088, 1056, 1152, 1088], [1056, 928, 960, 960, 1024, 1024, 1088], [992, 960, 960, 992, 992, 1024, 1056], [1152, 1184, 1280, 1312, 1248, 1088], [1120, 1120, 1120, 1120, 1184, 1184], [1152, 1056, 1152, 1248, 1152, 1184], [1152, 1152, 1088, 1184, 1152, 1056], [1024, 1120, 1152, 1312, 1216, 1152], [1024, 1088, 1184, 1152, 1120, 1056], [1088, 1120, 1152, 1088, 1216, 1216], [1248, 1248, 1088, 1152, 1088, 1120], [1120, 1024, 1024, 1088, 1216, 1344], [1344, 1280, 1184, 1184, 1184, 1248], [1184, 1312, 1216, 1184, 1184, 1312], [1248, 1248, 1216, 1280, 1408, 1536], [1568, 1536, 1504, 1504, 1344], [1408, 1408, 1408, 1344, 1344], [1440, 1440, 1504, 1440, 1504], [1536, 1504, 1536, 1568, 1696], [1632, 1792, 1792, 1760], [1696, 1600, 1568, 1536, 1568], [1536, 1568, 1504, 1408, 1472], [1408, 1376, 1376, 1504, 1472], [1504, 1504, 1536, 1440, 1312], [1312, 416]],
      [[1280, 1280, 1280, 1248, 1152, 1120], [1120, 1184, 1184, 1152, 1184, 1152], [1184, 1216, 1216, 1152, 1120, 1184], [1248, 1216, 1184, 1120, 1152, 1088], [1152, 1056, 1088, 960, 992, 960, 928], [928, 896, 896, 992, 1088, 1088, 1024], [1024, 1024, 1120, 1120, 1088, 1152, 1152], [1120, 1120, 1088, 1152, 1248, 1280], [1312, 1408, 1280, 1408, 1504], [1472, 1376, 1312, 1440, 1504], [1440, 1536, 1536, 1472, 1472], [1440, 1472, 1504, 1536, 1568], [1440, 1408, 1376, 1344, 1440], [1472, 1504, 1504, 1536, 1504], [1536, 1664, 1632, 1760, 1856], [1696, 1728, 1664, 1568], [1600, 1600, 1568, 1568, 1536], [1536, 1568, 1568, 1504, 1472], [1536, 1472, 1504, 1504, 1312], [1184, 1248, 1184, 1216, 1152, 1248], [1280, 1344, 1248, 1440, 1376], [1376, 1408, 1408, 1312, 1440], [1440, 1536, 1440, 1408, 1536], [1600, 1632, 1472, 1408, 1472], [1504, 1536, 1440, 1472, 1504], [1536, 1408, 1504, 1440, 1408], [1504, 1600, 1536, 1568, 1504], [1408, 1472, 1472, 1568, 1664], [1696, 1760, 1792, 1920], [1920, 2112, 2048, 1984], [1984, 1984, 1952, 2016], [1984, 2048, 2176, 2144], [2112, 2176, 2112, 2272], [2144, 2016, 2080, 1920], [2016, 1984, 2048, 2016], [1248]],
      [[1920, 1920, 2144, 2144], [2080, 2016, 1888, 1888], [1984, 1984, 2112, 2048], [2176, 2144, 2112, 2048], [2208, 2208, 2400], [2496, 2432, 2208], [2304, 2400, 2464], [2368, 2400, 2368], [2464, 2368, 2336], [2272, 2176, 2272, 2272], [2208, 2272, 2240, 2368], [2240, 2304, 2208, 2272], [2240, 2144, 2048, 2144], [2240, 2304, 2272, 2272], [2432, 2432, 2464], [2624, 2624, 2720], [2720, 2784, 2880], [2912, 2880, 2848], [2848, 2624, 2592], [2496, 2496, 2624], [2592, 2688, 2560], [2592, 2656, 2720], [2816, 2688, 2656], [2784, 2976, 2976], [2976, 2944, 3040], [2976, 2784, 2816], [2720, 2624, 2464], [2400, 2496, 2304], [2432, 2528, 2432], [2368, 2496, 2528], [2432, 2592, 2496], [2432, 2464, 2592], [2624, 2560, 1120]],
      [[2272, 2304, 2336, 2304], [2336, 2240, 2336, 2240], [2240, 2272, 2432, 2304], [2400, 2400, 2272], [2336, 2304, 2368, 2304], [2336, 2400, 2432], [2400, 2208, 2208, 2240], [2240, 2240, 2304, 2400], [2400, 2432, 2432], [2464, 2336, 2208, 2336], [2464, 2464, 2464], [2400, 2496, 2624], [2560, 2432, 2528], [2432, 2560, 2592], [2688, 2656, 2688], [2528, 2528, 2496], [2592, 2400, 2272], [2528, 2496, 2592], [2464, 2496, 2624], [2464, 2464, 2560], [2336, 2272, 2176, 2240], [2176, 2176, 2208, 2272], [2336, 2304, 2400, 2336], [2368, 2400, 2304, 2336], [2464, 2528, 2560], [2656, 2560, 2432], [2432, 2272, 2240, 2272], [2272, 2240, 2240, 2144], [2112, 2112, 2144, 2272], [2176, 2272, 2304, 2176], [2336, 2272, 2304, 2336], [2368, 1440]],
      [[2240, 2304, 2368, 2368], [2592, 2528, 2528], [2432, 2400, 2272, 2240], [2112, 2016, 2048, 1920], [1984, 2176, 2240, 2272], [2240, 2208, 2304, 2240], [2240, 2112, 1888, 1984], [1984, 1952, 1952, 2080], [2016, 1952, 1792, 1920], [1888, 2080, 1888, 1888], [1824, 1792, 1632, 1536, 1696], [1824, 1792, 1760, 1792, 1664], [1792, 1888, 1856, 1888], [1952, 1984, 2080, 2016], [2016, 2112, 2112, 2048], [2016, 1888, 1760, 2016], [1952, 1824, 1728, 1728, 1728], [1728, 1600, 1664, 1536, 1728], [1728, 1696, 1696, 1824, 1824], [1856, 1920, 1952, 1984], [2112, 2176, 2272, 2240], [2112, 2048, 2048, 1952], [1792, 2048, 2176, 2272], [2272, 2112, 2144, 2080], [2016, 2048, 2080, 2016], [2112, 2080, 2112, 2176], [2080, 2176, 2208, 2080], [2144, 2144, 2144, 2208], [2304, 2144, 2112, 2112], [2144, 2080, 2112, 2208], [2304, 2336, 2368, 2368], [1792]]]
      ⟨5867168, 55484332696549785551⟩ = some ⟨7702176, 55803881859123375958⟩ := by decide +kernel
    exact batch_sound h9 hc
  clear h9

  have h11 : Valid ⟨9799328, 56081803015996719820⟩ := by
    have hc : batch oddMasks [[[2400, 2304, 2240, 2176], [2176, 2208, 2144, 2240], [2368, 2400, 2464, 2304], [2272, 2240, 2112, 2272], [2112, 2080, 2080, 2048], [1920, 1952, 1888, 1984], [1952, 1952, 1984, 1888], [1952, 1984, 1856, 1856], [1664, 1792, 1952, 2016, 1760], [1856, 1952, 1984, 1920], [1728, 1632, 1664, 1600, 1568], [1568, 1664, 1568, 1696, 1664], [1536, 1664, 1760, 1760, 1760], [1760, 2016, 1920, 1920, 1792], [1760, 1792, 1888, 1760, 1696], [1696, 1760, 1600, 1632, 1696], [1760, 1824, 1824, 1984, 2112], [2208, 2048, 2112, 2112], [2112, 2048, 2048, 2144], [2208, 2144, 2048, 2016], [2112, 2208, 2080, 2304], [2272, 2432, 2272, 2400], [2400, 2464, 2368, 2304], [2240, 2144, 2048, 2176], [2240, 2272, 2304, 2304], [2240, 2240, 2176, 2144], [2272, 2208, 2176, 2240], [2272, 2208, 2272, 2176], [2304, 2400, 2400, 2336], [2272, 2144, 2016, 2144], [1184]],
      [[2176, 2144, 2016, 2144], [2144, 2112, 2240, 2304], [2176, 2240, 2304, 2400], [2208, 2176, 2176, 2240], [2144, 2144, 2080, 2144], [2144, 2240, 2112, 2016], [2048, 2016, 1888, 2048], [1984, 2080, 2048, 1952], [1888, 1792, 1760, 1760, 1664], [1760, 1792, 1920, 2016, 1856], [1728, 1760, 1888, 1856, 2112], [2048, 2144, 2176, 2176], [2112, 2112, 2208, 2080], [2016, 1984, 1952, 1824, 1824], [1824, 1888, 1824, 1664, 1664], [1728, 1632, 1536, 1568, 1568], [1504, 1376, 1440, 1440, 1504, 1472], [1536, 1472, 1376, 1536, 1568, 1536], [1504, 1568, 1760, 1952, 1984], [1760, 1824, 1696, 1760, 1696], [1504, 1504, 1504, 1472, 1504, 1344], [1280, 1280, 1440, 1568, 1536, 1568], [1664, 1728, 1632, 1600, 1760], [1792, 1792, 1728, 1632, 1600], [1600, 1504, 1504, 1536, 1600, 1696], [1760, 1888, 1824, 1760, 1888], [1728, 1696, 1632, 1760, 1600], [1696, 1760, 1696, 1728, 1888], [1888, 1920, 1920, 2048, 2016], [1952, 1856, 1920, 1792]],
      [[1728, 2016, 1824, 1856, 2016], [1952, 2016, 1984, 2080, 2176], [2176, 2048, 2048, 2048], [2016, 1984, 1952, 1888, 1824], [1760, 1728, 1696, 1760, 1760], [1792, 1792, 1824, 1760, 1792], [1856, 1856, 2144, 1984, 1920], [1888, 1824, 1824, 1888, 1856], [1824, 1888, 1920, 1920, 1760], [1792, 1888, 1984, 1984, 1888], [2016, 1952, 1952, 1856, 1856], [1952, 1824, 1792, 1792, 1792], [1856, 1792, 1920, 1952, 1952], [2048, 2176, 2208, 2176], [2112, 2080, 2048, 1920], [1792, 1888, 1888, 1856, 1760], [1696, 1792, 1696, 1888, 1888], [1856, 1888, 2016, 1856, 1920], [1952, 1952, 1888, 1856, 1856], [2048, 1920, 1824, 1792, 1856], [1760, 1888, 1888, 1952, 1920], [1888, 1952, 1952, 1760, 1728], [1728, 1568, 1760, 1536, 1632, 1696], [1632, 1504, 1376, 1344, 1216, 1216], [1376, 1312, 1280, 1280, 1312, 1376, 1408], [1408, 1504, 1408, 1472, 1504, 1440], [1408, 1280, 1248, 1280, 1184, 1184, 1280], [1248, 1280, 1248, 1376, 1408, 1504, 1376], [1504, 1632, 896]],
      [[1504, 1536, 1600, 1568, 1632, 1632], [1600, 1568, 1600, 1600, 1568, 1632], [1504, 1664, 1632, 1728, 1792], [1696, 1792, 1728, 1728, 1792], [1856, 1984, 2016, 1888, 1920], [1952, 1984, 1888, 1952, 1984], [2080, 1952, 1984, 1792, 1952], [2176, 2208, 2080, 2016], [1952, 1952, 1856, 1856, 1952], [2080, 2176, 2176, 2400], [2336, 2432, 2304, 2272], [2240, 2272, 2240, 2272], [2272, 2272, 2336, 2272], [2304, 2496, 2528, 2528], [2496, 2464, 2528, 2464], [2496, 2304, 2304, 2336], [2464, 2528, 2464, 2304], [2240, 2208, 2336, 2464], [2656, 2560, 2688, 2560], [2496, 2592, 2560, 2432], [2368, 2240, 2240, 2304], [2464, 2464, 2368, 2496], [2432, 2464, 2464, 2496], [2528, 2528, 2464, 2592], [2656, 2656, 2752, 2688], [2816, 2752, 2912, 2752], [2752, 2752, 2752, 2624], [1888]],
      [[2624, 2656, 2528, 2656], [2848, 2944, 2912], [3072, 2976, 2976], [2816, 2912, 3168], [3232, 3040, 2976], [3008, 2976, 2912], [2912, 2848, 2816, 2816], [2880, 2720, 2656, 2784], [2912, 2912, 2752, 2688], [2656, 2688, 2560, 2688], [2752, 2688, 2784, 2560], [2464, 2560, 2400, 2336], [2304, 2464, 2528, 2560], [2592, 2496, 2368, 2560], [2400, 2368, 2528, 2496], [2528, 2368, 2176, 2240], [2336, 2368, 2432, 2528], [2560, 2432, 2528, 2752], [2752, 2560, 2688, 2784], [2880, 2688, 2720, 2752], [2720, 2816, 2752, 2560], [2496, 2592, 2592, 2400], [2464, 2336, 2496, 2368], [2464, 2496, 2560, 2688], [2624, 2688, 2784, 2784], [2496, 2400, 2496, 2208], [64]],
      [[2240, 2208, 2112, 2112, 2272], [2304, 2208, 1984, 2016, 2080], [2080, 2016, 2080, 2080, 1984], [2016, 2144, 2144, 2048, 1920], [1824, 1984, 1792, 1824, 1888], [1920, 1856, 1920, 1952, 2016], [1920, 1856, 1888, 1888, 1792], [1984, 2016, 2112, 2144, 2144], [2112, 2112, 2048, 2080, 2208], [2304, 2240, 2208, 2080, 2016], [1920, 1824, 1824, 1952, 1856], [1824, 1760, 1824, 1728, 1664, 1760], [1696, 1856, 1984, 2080, 2048], [2112, 2208, 1984, 1984, 2080], [1952, 1888, 1856, 1888, 1824], [1792, 1888, 1888, 1920, 1792], [1888, 1792, 1952, 2048, 2048], [1984, 1984, 2144, 2112, 2112], [2080, 2112, 2208, 2240, 2144], [1952, 1920, 2016, 1984, 2080], [2176, 2112, 2144, 2272, 2304], [2368, 2368, 2464, 2432], [2496, 2432, 2496, 2496], [2464, 2304, 2432, 2528], [2464, 2624, 2624, 2496], [2464, 2368, 2496, 2496], [192]],
      [[2560, 2496, 2528, 2560], [2464, 2464, 2368, 2304], [2336, 2368, 2528, 2624], [2592, 2496, 2528, 2560], [2624, 2592, 2464, 2304], [2400, 2400, 2432, 2400], [2432, 2400, 2528, 2272], [2336, 2496, 2592, 2656], [2592, 2624, 2720, 2560], [2720, 2688, 2720, 2688], [2688, 2464, 2496, 2464], [2496, 2496, 2624, 2560], [2496, 2400, 2496, 2432], [2400, 2496, 2304, 2400], [2496, 2432, 2464, 2368], [2368, 2272, 2272, 2208, 2080], [2048, 2048, 2080, 2112, 2176], [1984, 2080, 2240, 2240, 2144], [2016, 1888, 1952, 2016, 1952], [1888, 1952, 2016, 2048, 2080], [2080, 1984, 2016, 1888, 1824], [1888, 2016, 1920, 1952, 2016], [2016, 1920, 1824, 1984, 1984], [2176, 2048, 2208, 2144, 2144], [2080, 1952, 1952, 2112, 2016], [2048, 1824, 1888, 1952, 2144], [96]],
      [[2016, 1920, 1952, 2048, 1984], [2112, 2048, 1984, 1920, 2048], [2048, 2144, 2048, 2048, 1856], [1824, 1856, 1920, 2016, 1984], [2080, 2048, 2112, 2368, 2496], [2624, 2528, 2624, 2528], [2624, 2592, 2432, 2432], [2368, 2336, 2208, 2304, 2496], [2432, 2336, 2528, 2464], [2496, 2432, 2368, 2400], [2368, 2272, 2336, 2464], [2560, 2528, 2464, 2496], [2464, 2528, 2496, 2624], [2752, 2688, 2688, 2592], [2720, 2752, 2656, 2592], [2688, 2624, 2528, 2400], [2368, 2272, 2304, 2400, 2368], [2464, 2368, 2240, 2144, 2208], [2336, 2272, 2400, 2592], [2464, 2560, 2592, 2560], [2592, 2720, 2624, 2528], [2560, 2400, 2464, 2656], [2432, 2272, 2304, 2240, 2208], [2272, 2272, 2176, 2144, 2208], [2080, 2176, 2272, 2272, 2368], [1280]]]
      ⟨7702176, 55803881859123375958⟩ = some ⟨9799328, 56081803015996719820⟩ := by decide +kernel
    exact batch_sound h10 hc
  clear h10

  have h12 : Valid ⟨11896480, 56302674888647352334⟩ := by
    have hc : batch oddMasks [[[2336, 2400, 2432, 2560], [2432, 2368, 2336, 2304, 2464], [2656, 2624, 2464, 2528], [2560, 2592, 2496, 2464], [2400, 2176, 2176, 2272, 2112], [2112, 1984, 2112, 2080, 2144], [2304, 2208, 2240, 2112, 2080], [2112, 2080, 1984, 2016, 2080], [1920, 1888, 1856, 1952, 1984, 1984], [2112, 2112, 2016, 2048, 1984], [1984, 1888, 1888, 1856, 1760, 1760], [1856, 1824, 1856, 1728, 1728, 1696], [1664, 1728, 1632, 1728, 1824, 1888], [1792, 1920, 1888, 1888, 1824, 1792], [1664, 1792, 1728, 1824, 1728, 1632], [1632, 1568, 1632, 1536, 1568, 1696, 1632], [1632, 1568, 1568, 1568, 1568, 1632, 1600], [1344, 1344, 1408, 1408, 1312, 1248, 1152, 1184], [1056, 1152, 1248, 1184, 1152, 1248, 1120, 1024, 1056], [1120, 1120, 1088, 1184, 1120, 1056, 1088, 1088, 1056], [1088, 1088, 1184, 1184, 1088, 1152, 1056, 1120, 1216], [1280, 1312, 1344, 1344, 1312, 1312, 1216, 1120], [1248, 1280, 1280, 1312, 1312, 1376, 1344, 1312], [1440, 1408, 1568, 1472, 1408, 1504, 1536], [1536, 1632, 1440, 1632, 1312]],
      [[1600, 1664, 1760, 1728, 1536, 1472, 1472], [1504, 1440, 1504, 1504, 1440, 1536, 1600], [1696, 1728, 1600, 1632, 1632, 1568], [1536, 1632, 1568, 1600, 1568, 1696, 1568], [1504, 1408, 1504, 1568, 1600, 1536, 1600], [1600, 1536, 1504, 1472, 1536, 1568, 1536], [1696, 1600, 1568, 1664, 1568, 1408, 1376], [1472, 1536, 1600, 1632, 1664, 1824, 1728], [1760, 1792, 1856, 1856, 1664, 1664], [1664, 1696, 1824, 1632, 1664, 1600], [1568, 1600, 1504, 1408, 1504, 1568, 1472], [1440, 1440, 1536, 1408, 1440, 1504, 1440], [1344, 1344, 1280, 1216, 1024, 1184, 1152, 1152, 1088], [1056, 1056, 1088, 1216, 1216, 1152, 1120, 1152, 1120], [960, 992, 960, 960, 992, 960, 864, 864, 800, 800, 768, 800], [768, 832, 832, 960, 1056, 960, 1024, 1088, 1184, 1152, 1248], [1184, 1152, 1216, 1248, 1280, 1088, 1184, 1056, 992], [928, 1024, 1056, 1088, 1056, 1024, 1024, 960, 960, 960], [992, 1120, 1152, 1056, 1056, 1056, 1056, 1152, 1184, 1312], [1248, 1248, 1280, 1280, 1568, 1376, 1376, 1376], [1472, 1440, 1568, 1472, 1344, 1312, 1248, 1344], [1152, 1248, 1216, 1248, 1376, 1344, 1248, 1280], [1280, 1216, 1280, 1216, 1152, 1088, 1088, 1088, 1088], [1056, 1120, 1152, 1088, 1088, 992, 896, 864, 896, 928], [960, 1024, 1120, 1120, 1056, 960, 768]],
      [[1056, 1056, 1088, 1088, 1120, 1056, 1184, 1120, 1248, 1280], [1184, 1184, 1216, 1248, 1312, 1376, 1472, 1312], [1152, 1024, 1024, 960, 1056, 1024, 1056, 1088, 1120, 992], [1024, 1056, 992, 1024, 1120, 1120, 1184, 1088, 1120, 1152], [1024, 1024, 1120, 1248, 1280, 1344, 1280, 1216, 1088], [1152, 1056, 1024, 928, 1024, 1056, 1024, 1056, 1184, 1152], [1248, 1088, 1152, 1152, 1088, 1152, 1312, 1312, 1376], [1408, 1376, 1472, 1536, 1504, 1376, 1344, 1344], [1248, 1216, 1408, 1408, 1504, 1568, 1568, 1536], [1504, 1536, 1536, 1472, 1568, 1536, 1568], [1632, 1536, 1504, 1600, 1568, 1632, 1536], [1376, 1472, 1600, 1632, 1504, 1568, 1440], [1440, 1632, 1600, 1600, 1536, 1504, 1504], [1536, 1568, 1728, 1792, 1760, 1824, 1792], [1792, 1760, 1760, 1664, 1760, 1760], [1760, 1728, 1888, 2016, 1824, 1920], [1952, 1856, 1920, 1920, 1920, 2080], [2048, 2016, 2048, 2144, 1952, 1952], [1824, 1920, 1920, 1824, 1696, 1696], [1696, 1664, 1696, 1696, 1696, 1664, 1664], [1696, 1696, 1888, 1920, 1920, 1888], [1920, 1920, 1888, 1920, 1984, 2048], [2144, 2080, 2112, 2048, 1952], [1856, 1920, 1952, 1760, 448]],
      [[1952, 1888, 1984, 1824, 1920, 2048], [1888, 2016, 1824, 1824, 1760, 1888], [1856, 1792, 1792, 1760, 1856, 1728], [1632, 1696, 1696, 1824, 1824, 1824], [1856, 1792, 1888, 1856, 1760, 1760], [1824, 1856, 1824, 1824, 1952, 2080], [2080, 1888, 1952, 1856, 1920, 1952], [1952, 1888, 1856, 1856, 2112, 2240], [2272, 2368, 2304, 2400, 2368], [2496, 2560, 2464, 2592, 2432], [2368, 2464, 2400, 2496, 2560], [2624, 2656, 2848, 2880], [2816, 2752, 2752, 2592], [2560, 2496, 2560, 2720, 2720], [2560, 2560, 2656, 2528, 2368], [2496, 2368, 2336, 2400, 2176], [2112, 2048, 2144, 2144, 2208], [2240, 2144, 2144, 1984, 1952, 2016], [1952, 1984, 1952, 2016, 2080, 2080], [2112, 2048, 2016, 2144, 2112, 2176], [2048, 2048, 1920, 1888, 1984, 1952], [1856, 1856, 1984, 2016, 1952, 2240], [2240, 2304, 160]],
      [[2272, 2336, 2336, 2176, 2272], [2208, 2272, 2304, 2336, 2240], [2432, 2272, 2240, 2240, 2080], [2048, 1984, 1952, 2048, 2048, 2080], [2048, 2048, 2112, 2208, 2208, 2400], [2336, 2176, 2336, 2208, 2080], [2080, 2144, 2112, 2176, 2368], [2432, 2368, 2272, 2208, 2304], [2400, 2368, 2528, 2496, 2624], [2464, 2560, 2528, 2464, 2624], [2560, 2592, 2528, 2304, 2336], [2432, 2400, 2432, 2592, 2432], [2336, 2432, 2464, 2432, 2336], [2464, 2432, 2368, 2272, 2240], [2240, 2080, 2048, 2016, 2048, 2016], [2112, 2080, 2080, 2112, 2016, 1952], [2048, 2048, 2016, 2144, 2112, 2144], [2144, 2208, 2240, 2368, 2400], [2368, 2368, 2368, 2432, 2336], [2368, 2464, 2624, 2560, 2528], [2496, 2464, 2592, 2688, 2720], [2752, 2688, 2656, 1760]],
      [[2720, 2880, 2848, 2752], [2720, 2592, 2432, 2336, 2304], [2176, 2240, 2208, 2240, 2208], [2272, 2144, 2368, 2400, 2368], [2432, 2368, 2432, 2560, 2528], [2528, 2464, 2624, 2688, 2848], [2752, 2880, 2976, 2784], [2752, 2784, 2784, 2880], [2944, 2752, 2752, 2720], [2560, 2560, 2688, 2592, 2592], [2560, 2432, 2528, 2464, 2464], [2464, 2528, 2560, 2496, 2656], [2816, 2752, 2528, 2688, 2624], [2624, 2496, 2336, 2432, 2336], [2272, 2240, 2240, 2368, 2368], [2336, 2528, 2592, 2496, 2272], [2240, 2304, 2240, 2144, 2432], [2336, 2272, 2240, 2368, 2272], [2432, 2496, 2464, 2400, 2304], [2368, 2240, 2112, 2144, 2112, 2176], [2240, 2304, 2272, 2272, 2304], [2240, 2272, 2272, 2176, 768]],
      [[2112, 2176, 2144, 1984, 2048, 2080], [2080, 2144, 1920, 1824, 1888, 2112], [2080, 2112, 2080, 2112, 2080, 2048], [2016, 2048, 1888, 1888, 1952, 2048], [2112, 2048, 2080, 2112, 2112, 1920], [1792, 1856, 1760, 1728, 1856, 1824, 1920], [1920, 1824, 1824, 1728, 1792, 2016, 1952], [2112, 2240, 2208, 2112, 2240, 2144], [2304, 2432, 2304, 2304, 2400], [2272, 2176, 2144, 2112, 1952, 2048], [2240, 2112, 2240, 2144, 2304, 2112], [1984, 2016, 1888, 1920, 1856, 1888], [1728, 1984, 1952, 2112, 1952, 2112], [2240, 2144, 2144, 2272, 2528], [2624, 2528, 2496, 2560, 2624], [2432, 2432, 2400, 2496, 2560], [2432, 2464, 2528, 2336, 2400], [2432, 2432, 2560, 2528, 2688], [2560, 2496, 2400, 2400, 2432], [2528, 2688, 2880, 2976, 3104], [3264, 3360, 3328, 3200], [160]],
      [[3008, 2880, 2720, 2624, 2656], [2720, 2720, 2976, 3008], [2944, 3040, 2912, 2976], [2976, 2944, 2720, 2592, 2624], [2656, 2752, 2688, 2720, 2688], [2784, 2976, 2848, 2848], [2784, 2848, 2816, 2784, 2752], [2752, 2688, 2624, 2592, 2752], [2848, 2784, 2688, 2688, 2720], [2848, 2784, 2784, 2752, 2656], [2624, 2528, 2624, 2560, 2528], [2272, 2464, 2592, 2816, 2880], [2784, 2688, 2688, 2816, 2784], [3008, 3008, 2912, 2848], [2912, 2912, 2880, 2848], [2880, 2784, 2816, 2688, 2752], [2592, 2432, 2400, 2432, 2432], [2368, 2304, 2496, 2592, 2624], [2784, 2752, 2688, 2592, 2688], [2880, 2816, 2784, 2752, 2752], [2144]]]
      ⟨9799328, 56081803015996719820⟩ = some ⟨11896480, 56302674888647352334⟩ := by decide +kernel
    exact batch_sound h11 hc
  clear h11

  have h13 : Valid ⟨14780064, 56546778500102783387⟩ := by
    have hc : batch oddMasks [[[2656, 2688, 2720, 2816, 2848], [2720, 2656, 2688, 2752, 2752], [2720, 2816, 3200, 2880, 2880], [2848, 2816, 2880, 3008, 3008], [3168, 3232, 3328, 3328], [3264, 3200, 3072, 3168], [3040, 2912, 3168, 3136], [3232, 3104, 3168, 2912], [2880, 2880, 2720, 2912, 2912], [3104, 3136, 2944, 2784], [2848, 2816, 2848, 2720, 2848], [2848, 2688, 2752, 2784, 2784], [2944, 3072, 3136, 3072], [2880, 2912, 3040, 3040], [2880, 2848, 2784, 2880, 2688], [2560, 2496, 2496, 2464, 2592], [2688, 2656, 2816, 2720, 2848], [2848, 2688, 2784, 2560, 2592], [2624, 2656, 2688, 2880, 2912], [2976, 2912, 2880, 640]],
      [[2944, 2848, 2720, 2816, 2624], [2656, 2880, 2720, 2528, 2560], [2624, 2688, 2720, 2592, 2496], [2528, 2496, 2368, 2368, 2528], [2528, 2784, 2816, 2688, 2656], [2720, 2688, 2880, 2976, 2944], [2848, 2816, 2784, 2688, 2624], [2560, 2560, 2592, 2688, 2592], [2624, 2688, 2592, 2752, 2784], [2752, 2624, 2528, 2656, 2688], [2688, 2816, 2752, 2944, 2720], [2912, 3040, 3296, 3296], [3264, 3360, 3328, 3136], [3072, 3008, 2976, 2816, 2592], [2752, 2752, 2816, 2752, 2976], [2976, 3264, 3392, 3616], [3456, 3392, 3552, 3552], [3360, 3360, 3456, 3456], [3360, 3424, 3520, 3744], [3744, 1632]],
      [[3808, 3680, 3776, 3680], [3648, 3520, 3520, 3648], [3616, 3616, 3520, 3712], [3776, 3488, 3424, 3488], [3648, 3616, 3616, 3552], [3584, 3264, 3232, 3008], [2976, 3072, 2976, 3072, 3264], [3392, 3520, 3552, 3488], [3232, 3008, 3040, 3264], [3072, 3104, 3232, 3168], [3072, 2976, 2848, 2944, 3008], [2912, 2912, 2944, 2976, 3008], [3104, 3072, 3008, 2976, 3008], [3104, 3296, 3424, 3136], [3328, 3200, 3232, 3200], [3296, 3488, 3360, 3328], [3232, 3264, 3264, 3072], [3200, 3072, 3072, 2912, 2976], [3040, 2944, 3168, 896]],
      [[3232, 3200, 3168, 3168], [3040, 3200, 3200, 3168], [3008, 3232, 3296, 3584], [3424, 3392, 3520, 3424], [3648, 3712, 3776, 3840], [3680, 3584, 3808, 3808], [3744, 3808, 3936, 4000], [3968, 4000, 3872, 3776], [3840, 3968, 3872, 4000], [3872, 3808, 3776, 3776], [3808, 4032, 4000, 4032], [4000, 4064, 4096, 4128], [4064, 4096, 4256, 4384], [4160, 4096, 3936, 3776], [3872, 4000, 3808, 3712], [3680, 3680, 3648, 3520], [3392, 3520, 3424, 3456], [3456, 3392, 2528]],
      [[3296, 3392, 3264, 3360], [3264, 3360, 3232, 3232], [3392, 3328, 3136, 3008], [2944, 2912, 2912, 2976, 3008], [3168, 3264, 3296, 3360], [3232, 3168, 3360, 3520], [3328, 3264, 3168, 3040], [3200, 3168, 2976, 3008, 3008], [3200, 3072, 2848, 2720, 2720], [2656, 2560, 2656, 2592, 2752], [2688, 2560, 2624, 2560, 2496], [2208, 2272, 2400, 2240, 2368, 2368], [2528, 2368, 2336, 2336, 2208, 2080], [2176, 2240, 2272, 2304, 2368, 2400], [2336, 2432, 2464, 2560, 2560, 2368], [2272, 2368, 2272, 2304, 2368, 2144], [2080, 2112, 2112, 2048, 2112, 2176, 2240], [2240, 2336, 2240, 2304, 2464, 2400], [2400, 2464, 2464, 2496, 2528, 1760]],
      [[2496, 2528, 2496, 2496, 2624, 2432], [2624, 2656, 2528, 2720, 2688], [2560, 2592, 2560, 2400, 2400, 2560], [2432, 2400, 2528, 2304, 2336, 2208], [2304, 2240, 2176, 2304, 2304, 2464], [2368, 2560, 2400, 2432, 2400, 2336], [2144, 2048, 2176, 2336, 2272, 2368], [2304, 2464, 2368, 2464, 2528, 2688], [2656, 2560, 2400, 2304, 2336, 2368], [2528, 2432, 2400, 2432, 2464, 2400], [2464, 2400, 2336, 2496, 2400, 2432], [2784, 2560, 2656, 2464, 2720], [2560, 2624, 2688, 2560, 2560, 2528], [2592, 2688, 2720, 2720, 2592], [2592, 2432, 2528, 2496, 2432, 2400], [2240, 2336, 2496, 2336, 2304, 2368], [2464, 2560, 2496, 2432, 2208, 2272], [2304, 2080, 2144, 2080, 2144, 2176, 2016], [1888, 1952, 128]],
      [[1984, 2016, 2048, 1920, 2016, 2048, 1952], [1952, 1984, 2144, 1984, 1792, 2048, 2048], [1888, 1952, 2048, 1920, 1920, 1920, 1856], [1760, 1760, 1728, 1760, 1824, 1824, 1920, 1792], [1696, 1760, 1792, 1824, 1696, 1824, 1728, 1760], [1824, 1856, 1792, 1632, 1568, 1440, 1568, 1696], [1728, 1696, 1632, 1600, 1632, 1664, 1664, 1664], [1568, 1472, 1440, 1568, 1696, 1632, 1536, 1664, 1664], [1664, 1600, 1632, 1600, 1664, 1856, 1984, 1888], [1824, 1792, 1728, 1632, 1600, 1696, 1728, 1888], [2048, 2016, 2144, 2272, 2144, 2112, 2016], [2048, 1952, 1696, 1920, 2048, 2016, 2048], [2112, 2144, 2080, 2144, 2176, 1984, 1824], [1920, 1984, 1952, 2080, 2080, 2176, 2112], [2080, 2176, 2304, 2368, 2592, 2464], [2560, 2496, 2432, 2400, 2496, 2592], [2400, 2304, 2304, 2304, 2176, 2400], [2432, 2400, 2336, 2272, 2464, 2528], [2496, 2464, 2432, 1664]],
      [[2464, 2336, 2272, 2304, 2208, 2112], [2080, 2208, 2240, 2400, 2464, 2624], [2400, 2304, 2240, 2240, 2336, 2304], [2080, 2112, 2016, 2048, 2144, 2272, 2368], [2528, 2592, 2656, 2688, 2688, 2400], [2240, 2560, 2464, 2592, 2464, 2496], [2432, 2560, 2496, 2464, 2432, 2528], [2432, 2400, 2240, 2272, 2432, 2528], [2688, 2752, 2720, 2752, 2720], [2688, 2752, 2528, 2624, 2656, 2656], [2784, 2784, 2816, 2816, 2976], [2880, 2848, 2976, 3072, 3232], [3104, 3200, 3264, 3232, 3264], [3328, 3360, 3232, 3200, 3200], [3104, 3168, 2976, 3072, 3136], [2848, 2816, 2944, 2816, 2720], [2752, 2752, 2624, 2528, 2432, 2496], [2624, 2592, 2432, 2048]],
      [[2272, 2208, 2336, 2304, 2240, 2144, 2080], [2144, 2368, 2240, 2208, 2176, 2144, 2240], [2240, 2272, 2272, 2368, 2432, 2432], [2368, 2400, 2208, 2272, 2240, 2080, 2144], [2144, 2016, 1856, 1984, 2208, 2016, 2080], [1952, 1984, 2080, 2272, 2112, 2080, 2208], [2208, 2400, 2208, 2272, 2336, 2272, 2272], [2208, 2304, 2240, 2144, 2272, 2528, 2656], [2560, 2400, 2496, 2528, 2368, 2560], [2592, 2528, 2560, 2464, 2656, 2720], [2464, 2528, 2496, 2400, 2464, 2496], [2432, 2496, 2368, 2400, 2336, 2464], [2400, 2368, 2432, 2272, 2208, 2176], [2208, 2048, 1888, 1888, 1920, 1920, 1856, 1824], [1760, 1888, 1920, 1888, 1824, 1920, 1888, 1920], [1984, 1888, 1984, 1952, 1888, 1760, 1792, 1824], [1952, 2016, 2080, 1952, 2080, 2080, 2048], [2016, 2144, 2016, 352]],
      [[2048, 2144, 2048, 2144, 2080, 2272, 2208], [2080, 1952, 2144, 2176, 2304, 2272, 2400], [2336, 2464, 2528, 2432, 2272, 2368], [2368, 2272, 2304, 2208, 2304, 2336, 2336], [2464, 2560, 2336, 2304, 2176, 2240], [2272, 2304, 2304, 2336, 2432, 2496], [2400, 2336, 2336, 2656, 2912, 3008], [2976, 2912, 2976, 2880, 2848], [2880, 2944, 2848, 3008, 3168], [3200, 3296, 3328, 3360, 3200], [3296, 3200, 3200, 3168, 3232], [3136, 3168, 3008, 3072, 2944], [2944, 3008, 3008, 3136, 3040], [3040, 3072, 2976, 3040, 2912], [2848, 2976, 2976, 2912, 3136], [3168, 3072, 3040, 2944, 2976], [2912, 2784, 2880, 2880, 2752], [2880, 2784, 128]],
      [[2656, 2656, 2656, 2688, 2688, 2784], [2688, 2624, 2784, 2784, 2784, 2688], [2688, 2784, 2720, 2752, 2784, 2784], [2720, 2720, 2816, 2912, 2816, 2976], [3040, 3040, 3008, 3104, 3008], [3232, 3072, 3072, 3072, 2912], [2848, 2848, 2848, 2592, 2592, 2528], [2656, 2656, 2624, 2656, 2496, 2496], [2400, 2240, 2272, 2432, 2400, 2368, 2176], [2304, 2400, 2560, 2432, 2400, 2432], [2528, 2592, 2592, 2784, 2752, 2688], [2720, 2784, 2528, 2528, 2432, 2560], [2656, 2560, 2464, 2560, 2592, 2752], [2560, 2592, 2656, 2720, 2624, 2784], [2752, 2720, 2688, 2688, 2720, 2720], [2720, 2784, 2816, 2720, 2688, 2944], [2880, 3232, 896]]]
      ⟨11896480, 56302674888647352334⟩ = some ⟨14780064, 56546778500102783387⟩ := by decide +kernel
    exact batch_sound h12 hc
  clear h12

  have h14 : Valid ⟨17139360, 56711495291489735776⟩ := by
    have hc : batch oddMasks [[[3136, 3072, 3040, 3072, 3200], [3008, 3008, 2944, 3136, 3264], [3040, 3136, 2976, 3008, 3136], [3104, 3008, 3040, 2944, 3072], [3264, 3392, 3296, 3104, 3072], [3168, 3072, 3200, 3200, 3168], [3104, 3072, 3104, 2944, 2720], [2816, 2848, 2880, 2880, 2848, 2784], [2752, 2720, 2624, 2624, 2656, 2496], [2624, 2560, 2336, 2368, 2592, 2528], [2432, 2496, 2592, 2656, 2656, 2816], [2848, 2944, 2880, 2656, 2400, 2336], [2368, 2400, 2304, 2368, 2304, 2304, 2208], [2208, 2176, 2080, 2304, 2336, 2432, 2368], [2272, 2304, 2176, 2304, 2304, 2304, 2176], [2080, 2176, 2208, 2304, 2304, 2432, 2336], [2432, 2304, 2304, 2336, 1056]],
      [[2496, 2432, 2336, 2464, 2400, 2528, 2464], [2528, 2368, 2368, 2304, 2304, 2400, 2176], [2208, 2368, 2208, 2016, 2048, 2240, 2240], [2304, 2304, 2144, 2272, 2368, 2336, 2304], [2336, 2208, 2240, 2208, 2176, 2176, 2176], [2176, 2144, 2240, 2144, 2144, 2080, 2208], [2400, 2176, 2016, 2048, 2112, 2080, 2176], [2144, 2080, 2016, 2016, 2016, 2112, 2336, 2368], [2432, 2560, 2400, 2432, 2336, 2272, 2080], [2112, 2016, 2112, 2112, 1984, 1888, 1824, 1920], [1760, 1824, 1760, 1856, 1856, 1824, 1728, 1824, 1856], [1856, 1856, 1760, 1760, 1760, 1760, 1696, 1920, 2016], [1984, 2016, 1920, 2016, 1984, 2144, 2112, 2112], [2112, 2112, 2208, 2240, 2144, 2112, 2304], [2272, 2176, 2272, 2368, 2368, 2336, 2432], [2528, 2400, 2432, 2464, 2400, 2400, 2400], [2400, 2144]],
      [[2336, 2368, 2432, 2272, 2304, 2400, 2432], [2496, 2368, 2464, 2464, 2400, 2240, 2208], [2304, 2208, 2208, 2240, 2304, 2432, 2336], [2368, 2432, 2496, 2592, 2624, 2432, 2496], [2112, 2272, 2112, 2048, 2144, 1984, 1920, 1856], [1888, 2016, 1920, 1856, 1856, 1760, 1696, 1600, 1536], [1536, 1568, 1472, 1536, 1504, 1504, 1536, 1472, 1472, 1472], [1632, 1664, 1728, 1504, 1536, 1504, 1504, 1440, 1440, 1472], [1376, 1440, 1376, 1408, 1376, 1344, 1312, 1376, 1344, 1376, 1216, 1120], [1120, 1184, 1152, 1312, 1280, 1344, 1248, 1280, 1216, 1280, 1344, 1376], [1440, 1472, 1408, 1248, 1216, 1216, 1344, 1312, 1440, 1376, 1376, 1376], [1408, 1312, 1248, 1216, 1248, 1312, 1344, 1312, 1376, 1280, 1248, 1344], [1408, 1344, 1440, 1440, 1504, 1600, 1568, 1568, 1440, 1664, 1632], [1632, 1856, 1792, 1888, 1888, 1856, 1824, 1920, 1984], [1856, 1952, 1920, 2048, 2080, 1984, 1888, 1888], [1952, 1952, 1984, 2016, 2080, 2208, 2272, 2208], [2368, 1440]],
      [[2272, 2272, 2304, 2272, 2208, 2144, 2176], [2240, 2144, 2080, 2208, 2464, 2592, 2560], [2464, 2336, 2272, 2400, 2336, 2400, 2336], [2464, 2464, 2368, 2400, 2304, 2368, 2400], [2400, 2432, 2400, 2432, 2400, 2304, 2208], [2272, 2240, 2240, 2336, 2368, 2336, 2336], [2432, 2592, 2688, 2560, 2624, 2592], [2432, 2464, 2304, 2400, 2464, 2496, 2496], [2336, 2400, 2336, 2304, 2368, 2400, 2496], [2592, 2752, 2560, 2496, 2400, 2464, 2272], [2368, 2272, 2272, 2368, 2560, 2592, 2368], [2432, 2400, 2400, 2336, 2368, 2272, 2432], [2272, 2528, 2272, 2272, 2240, 2176, 2048], [2304, 2048, 2304, 2240, 2272, 2048, 2048, 2080], [1952, 2016, 1920, 1824, 1920, 1920, 1952, 1984], [1920, 1952, 1824, 1792, 1792, 1728, 1888, 1984, 512]],
      [[2016, 2048, 1920, 1952, 2144, 2048, 2080, 2112], [2144, 2080, 2208, 2336, 2432, 2560, 2624], [2464, 2720, 2720, 2720, 2656, 2688], [2880, 2912, 2848, 2816, 2912, 2912], [2688, 2688, 2624, 2688, 2656, 2624], [2592, 2560, 2464, 2496, 2560, 2592, 2752], [2752, 2720, 2912, 2848, 2848, 2752], [2720, 2432, 2496, 2592, 2592, 2624, 2560], [2592, 2656, 2720, 2688, 2624, 2624], [2624, 2592, 2624, 2656, 2656, 2720], [2656, 2656, 2752, 2560, 2560, 2496], [2528, 2560, 2432, 2464, 2528, 2464, 2432], [2560, 2624, 2688, 2624, 2464, 2400, 2400], [2464, 2464, 2400, 2432, 2176, 2112, 2016], [1920, 1984, 2112, 2240, 2400, 2336, 2464, 2592], [2528, 2368, 2304, 2368, 1056]],
      [[2336, 2272, 2240, 2208, 2272, 2400, 2368], [2272, 2144, 2080, 2272, 2240, 2112, 2208, 2272], [2272, 2208, 2272, 2272, 2272, 2208, 2208, 2144], [2240, 2432, 2432, 2496, 2208, 2272, 2208], [2016, 2048, 1952, 2016, 2080, 1984, 2016, 2080], [1920, 1888, 1728, 1824, 1824, 1824, 1856, 1760, 1696], [1824, 1856, 1952, 1984, 1952, 1856, 1952, 1984, 2208], [2144, 2144, 2208, 2176, 2208, 2432, 2304, 2240], [2272, 2208, 2208, 2080, 2112, 2176, 2464, 2400], [2368, 2368, 2272, 2080, 2176, 2304, 2272, 2304], [2304, 2368, 2400, 2656, 2528, 2496, 2496], [2432, 2240, 2304, 2240, 2336, 2432, 2368], [2464, 2464, 2368, 2496, 2560, 2624, 2624], [2528, 2400, 2336, 2208, 2208, 2240, 2080], [2048, 2080, 1952, 1984, 1952, 1696, 1600, 1792, 1632], [1728, 1728, 1856, 1056]],
      [[1856, 1856, 1696, 1696, 1792, 1568, 1664, 1696, 1728, 1632], [1664, 1664, 1792, 1728, 1664, 1696, 1760, 1664, 1632, 1632], [1760, 1632, 1728, 1760, 1760, 1792, 1664, 1760, 1632, 1792], [1632, 1728, 1760, 1600, 1600, 1696, 1664, 1760, 1760, 1632], [1632, 1792, 2080, 2080, 2048, 2016, 1856, 2048, 2048], [2112, 2176, 2016, 2016, 2176, 2144, 1856, 1824], [1760, 1664, 1664, 1600, 1632, 1760, 1792, 1792, 1792, 1760], [1792, 1760, 1824, 1952, 1920, 1888, 1920, 1920, 1856], [1984, 2176, 2272, 2240, 2112, 2240, 2176, 2112], [2208, 2208, 2240, 2176, 2176, 1984, 1952, 1984], [1952, 2080, 1952, 1952, 1952, 1856, 2016, 1920, 1824], [2016, 1888, 2080, 1856, 1600, 1568, 1536, 1536, 1440, 1536], [1440, 1376, 1536, 1568, 1536, 1536, 1504, 1536, 1568, 1632, 1376], [1376, 1120, 1216, 1216, 1248, 1408, 1440, 1376, 1408, 1344, 1504, 1568], [1568, 1728, 1696, 1856, 1792, 1824, 1824, 1888, 1888, 1824], [1952, 2016, 1920, 576]],
      [[2016, 1952, 2240, 2176, 2080, 1984, 1856, 1792, 1920], [1888, 1888, 1856, 1888, 1888, 1952, 2080, 1984, 1888], [2016, 2080, 2080, 2112, 2144, 2144, 2048, 1984], [1984, 1984, 2048, 2112, 1888, 2112, 2048, 2048, 2144], [2048, 2016, 2144, 2176, 2176, 2112, 2016, 1856], [1760, 1856, 1760, 1856, 1824, 1856, 1888, 1920, 1856], [1856, 1888, 1920, 1920, 1824, 1888, 1984, 1888, 2016], [2048, 2080, 2176, 2208, 2272, 2112, 2112, 2144], [2080, 2176, 2272, 2272, 2208, 2272, 2240, 2112], [2176, 2176, 2240, 2272, 2208, 2272, 2304, 2304], [2208, 2240, 2560, 2656, 2688, 2560, 2496], [2368, 2304, 2464, 2464, 2592, 2752, 2848], [2624, 2688, 2592, 2464, 2496, 2528, 2624], [2528, 2592, 2624, 2464, 2400, 2272, 2272], [2240, 2400, 2496, 2336, 2272, 2272, 2336, 2080]],
      [[2400, 2336, 2240, 2272, 2048, 2176, 2176, 2144], [2208, 2336, 2208, 2304, 2304, 2272, 2368, 2304], [2304, 2208, 2400, 2368, 2368, 2176, 2240, 2336], [2208, 2240, 2336, 2208, 2304, 2272, 2432, 2432], [2432, 2560, 2752, 2912, 3072, 3136], [2880, 2784, 2912, 3040, 3168, 3104], [3136, 3072, 2912, 3008, 3296, 2944], [3072, 3136, 3328, 3392, 3360, 3328], [3296, 3424, 3456, 3520, 3488], [3456, 3328, 3296, 3232, 3040, 2944], [3168, 3200, 3328, 3328, 3456, 3456], [3552, 3456, 3328, 3296, 3584], [3584, 3648, 3424, 3360, 3552], [3264, 3456, 3360, 3360, 3296], [3424, 3328, 1792]]]
      ⟨14780064, 56546778500102783387⟩ = some ⟨17139360, 56711495291489735776⟩ := by decide +kernel
    exact batch_sound h13 hc
  clear h13

  have h15 : Valid ⟨20285088, 56897136991759320185⟩ := by
    have hc : batch oddMasks [[[3328, 3104, 3200, 3264, 2944, 3136], [3072, 3008, 2976, 2816, 2784, 2784], [2784, 2560, 2592, 2496, 2432, 2368, 2336], [2496, 2400, 2304, 2208, 2336, 2336, 2304, 2272], [2144, 2080, 2080, 2144, 2208, 2240, 2176, 2048], [2208, 2336, 2336, 2496, 2432, 2592, 2560], [2528, 2336, 2304, 2176, 2208, 2240, 2368, 2368], [2304, 2208, 2144, 2112, 2304, 2240, 2240, 2208], [2336, 2240, 2336, 2336, 2304, 2464, 2528, 2496], [2656, 2688, 2752, 2688, 2688, 2688, 2816], [3040, 3200, 3232, 3328, 3392, 3392], [3328, 3456, 3296, 3136, 3136, 3264], [3104, 3168, 2976, 2880, 2976, 2976], [3008, 3104, 3008, 3168, 3040, 3040], [2976, 2496]],
      [[3232, 3264, 3360, 3648, 3712], [3648, 3584, 3520, 3392, 3424], [3488, 3520, 3520, 3552, 3552], [3424, 3424, 3392, 3296, 3296, 3424], [3488, 3680, 3936, 3808, 3872], [3808, 4064, 4160, 4384, 4384], [4288, 4064, 4160, 4032, 4000], [4032, 3968, 4128, 4224, 4448], [4352, 4128, 4128, 4256, 4352], [4256, 4384, 4512, 4416], [4544, 4384, 4128, 4192], [4128, 4224, 3968, 4192, 4352], [4416, 4416, 4544, 4416], [4256, 4160, 3968, 1472]],
      [[4096, 3872, 3872, 3680, 3648], [3776, 3872, 3904, 3968, 4000], [4000, 4064, 3904, 3936, 3680], [3872, 3552, 3808, 3904, 3872], [3744, 3808, 3520, 3360, 3360], [3296, 3296, 3264, 3200, 3232, 3264], [3456, 3456, 3520, 3520, 3904], [4128, 3808, 3648, 3904, 4032], [3840, 3712, 3744, 3552, 3584], [3552, 3552, 3392, 3488, 3392, 3328], [3232, 3104, 3360, 3424, 3680, 3520], [3584, 3648, 3584, 3520, 3456], [3456, 3584, 3424, 3584, 3456], [3296, 3328, 3232, 3264, 2272]],
      [[3296, 3392, 3360, 3328, 3488, 3584], [3552, 3712, 3904, 4032, 4160], [4288, 4352, 4320, 4448, 4576], [4512, 4640, 4512, 4544], [4384, 4288, 4256, 4320, 4256], [4128, 3936, 4032, 4096, 3904], [3872, 3840, 3808, 3968, 4096], [3840, 3648, 3584, 3776, 3584], [3392, 3168, 3232, 3328, 3520, 3520], [3584, 3648, 3584, 3520, 3520], [3392, 3328, 3520, 3360, 3456, 3488], [3648, 3584, 3552, 3328, 3328, 3392], [3200, 3136, 3232, 3264, 3328, 3328], [3136, 512]],
      [[2880, 2848, 2976, 2976, 2752, 2784, 2880], [2784, 2688, 2880, 2848, 2848, 3008, 3008], [2784, 3008, 3136, 3360, 3648, 3648], [3520, 3488, 3456, 3552, 3520, 3776], [3904, 3712, 3808, 3872, 3840], [3776, 3872, 4096, 3936, 3776], [4032, 4096, 4032, 4224, 4256], [4384, 4416, 4448, 4096, 4224], [4032, 4064, 3872, 3648, 3648], [3680, 3648, 3648, 3616, 3648], [3680, 3552, 3520, 3488, 3584, 3680], [3712, 3776, 3936, 3936, 3648], [3520, 3520, 3456, 3648, 3872], [3840, 416]],
      [[3744, 3712, 3584, 3680, 3776], [3712, 3488, 3232, 3328, 3328, 3360], [3136, 3264, 3136, 3136, 3008, 2976], [2912, 3104, 2752, 2912, 2976, 2848, 2880], [2912, 2944, 2944, 3008, 2880, 2976, 2912], [2848, 2976, 2976, 2976, 2912, 2752, 2976], [2944, 3040, 3072, 3008, 2976, 2976, 3136], [3296, 3328, 3360, 3296, 3296, 3456], [3296, 3392, 3488, 3264, 3328, 3456], [3456, 3488, 3456, 3584, 3424, 3712], [3872, 3872, 3968, 4000, 3968], [3968, 3904, 3936, 3616, 3488], [3360, 3296, 3392, 3360, 3232, 3232], [2176]],
      [[3392, 3296, 3328, 3136, 3136, 3328], [3360, 3552, 3648, 3872, 3712, 3680], [3776, 3712, 3712, 3872, 3840], [3776, 3936, 3872, 3648, 3648], [3904, 3584, 3520, 3552, 3520, 3552], [3456, 3360, 3296, 3200, 3488, 3552], [3360, 3648, 3616, 3456, 3328, 3520], [3648, 3616, 3648, 3648, 3680, 3904], [3872, 3648, 3776, 3392, 3392, 3360], [3296, 3360, 3200, 2848, 3072, 3072], [3232, 3072, 3072, 3136, 3232, 3488], [3520, 3552, 3552, 3616, 3808, 3776], [3744, 3584, 3680, 3456, 2048]],
      [[3392, 3328, 3328, 3392, 3680, 3776], [3616, 3616, 3552, 3424, 3392, 3456], [3488, 3584, 3328, 3264, 3296, 3424], [3456, 3424, 3552, 3552, 3616, 3488], [3520, 3424, 3328, 3232, 3232, 3392], [3296, 3456, 3392, 3520, 3552, 3456], [3232, 3328, 3072, 3232, 2976, 3008], [2944, 3104, 3296, 3264, 3008, 3136], [3328, 3264, 3136, 3264, 3296, 3264], [3264, 3360, 3328, 3232, 3296, 3232], [3200, 2944, 3008, 3104, 3136, 3104, 3168], [3168, 3392, 3392, 3264, 2912, 3040], [2976, 2912, 2880, 2880, 2848, 2976, 2752]],
      [[2944, 2720, 2752, 2752, 2912, 2944, 2944], [2944, 3136, 3104, 3104, 2944, 2880, 2976], [2848, 3008, 2880, 2816, 2816, 2880, 2912], [2848, 2752, 3008, 3072, 3008, 3200, 3200], [2976, 3136, 3264, 3200, 3328, 3296], [3168, 3168, 3040, 2944, 2944, 3264, 3264], [3232, 3264, 3296, 3200, 3232, 3072], [3168, 3168, 3392, 3552, 3648, 3584], [3424, 3328, 3360, 3584, 3680, 3616], [3776, 3808, 3712, 3584, 3680, 3840], [4000, 4032, 3904, 3776, 4192], [4160, 3840, 3648, 3712, 3776], [3936, 3744, 3648, 3360, 1920]],
      [[3424, 3520, 3520, 3392, 3360, 3520], [3552, 3360, 3392, 3264, 3264, 3328], [3328, 3264, 3168, 3040, 3072, 3040, 2880], [2752, 2848, 2752, 2816, 2784, 2688, 2592], [2400, 2560, 2368, 2176, 2240, 2240, 2400, 2464, 2464], [2496, 2624, 2656, 2752, 2496, 2560, 2656, 2816], [2848, 2816, 2944, 2880, 2944, 2720, 2784], [2784, 2592, 2688, 2560, 2464, 2592, 2496, 2624], [2464, 2464, 2624, 2592, 2592, 2528, 2528, 2560], [2496, 2464, 2432, 2464, 2464, 2624, 2720, 2720], [2816, 2784, 2912, 3040, 2880, 2912, 2752], [2528, 2720, 2496, 2624, 2560, 2528, 2560, 2624], [2656, 2816, 2848, 2880, 2848, 1600]],
      [[2912, 2880, 2976, 2944, 2912, 3104, 2880], [2816, 2848, 2880, 3008, 3136, 3104, 3232], [3296, 3424, 3360, 3392, 3328, 3232], [3264, 3424, 3360, 3232, 3200, 3136], [3072, 3232, 3296, 3328, 3456, 3328], [3360, 3360, 3296, 3104, 3200, 3168], [3264, 3360, 3488, 3456, 3328, 3072], [3008, 2880, 3072, 3104, 3136, 3104, 3264], [3424, 3488, 3456, 3360, 3392, 3520], [3328, 3616, 3488, 3456, 3584, 3776], [3776, 3584, 3456, 3424, 3424, 3392], [3584, 3584, 3552, 3680, 3648, 3552], [3648, 3552, 3552, 3744, 1088]],
      [[3616, 3712, 3872, 3904, 3872, 3968], [3936, 3840, 3904, 3936, 3776, 3872], [3872, 3904, 3968, 3968, 3968], [3904, 3904, 4000, 4032, 3968], [4128, 3968, 3776, 3872, 3744, 3776], [3808, 3744, 3424, 3424, 3584, 3648], [3712, 3488, 3456, 3520, 3648, 3936], [3968, 4128, 4256, 4064, 4096], [3840, 3808, 3840, 3744, 3648, 3488], [3200, 3392, 3264, 3200, 3168, 3328, 3424], [3488, 3616, 3552, 3552, 3456, 3328], [3488, 3424, 3456, 3168, 3296, 3232], [2880]]]
      ⟨17139360, 56711495291489735776⟩ = some ⟨20285088, 56897136991759320185⟩ := by decide +kernel
    exact batch_sound h14 hc
  clear h14

  have h16 : Valid ⟨23430816, 57054455368084199212⟩ := by
    have hc : batch oddMasks [[[3424, 3456, 3168, 3200, 3104, 3168, 3136], [3264, 3360, 3264, 3392, 3488, 3360], [3168, 3104, 3072, 3104, 2880, 3008, 3040], [3040, 3072, 3072, 3136, 3168, 3328, 3360], [3424, 3264, 3296, 3424, 3392, 3520], [3360, 3360, 3328, 3296, 3232, 3040, 3040], [2816, 2848, 2912, 2880, 2816, 3072, 2944], [2848, 2688, 2528, 2528, 2496, 2560, 2528, 2688], [2784, 2656, 2752, 2624, 2656, 2720, 2752, 2880], [2720, 2752, 2528, 2432, 2336, 2432, 2496, 2432], [2624, 2560, 2592, 2752, 2752, 2720, 2624, 2752], [2848, 3008, 2944, 3040, 2848, 2592, 2720, 2496], [2720, 2784, 352]],
      [[2592, 2752, 2592, 2688, 2688, 2560, 2688, 2720], [2720, 2720, 3008, 2912, 2816, 2816, 2720, 2848], [3040, 3104, 3200, 3168, 2944, 2816, 2656], [2848, 2784, 2656, 2592, 2720, 2880, 3040, 3008], [2944, 2912, 2880, 2848, 2560, 2432, 2784, 2848], [2720, 2816, 2688, 2528, 2560, 2688, 2624, 2816], [3008, 3136, 3232, 3424, 3392, 3296, 3360], [3360, 3520, 3648, 3712, 3744, 3744], [3616, 3680, 3776, 3616, 3584, 3680], [3584, 3520, 3584, 3744, 3616, 3808], [3712, 3584, 3424, 3648, 3552, 3360], [3424, 3616, 3520, 3392, 3616, 3360], [608]],
      [[3456, 3328, 3392, 3200, 3136, 3136, 3168], [2848, 2784, 2912, 3072, 3040, 3232, 3200], [3296, 3136, 3104, 3264, 3200, 3296, 3328], [3296, 3456, 3360, 3520, 3488, 3296], [3360, 3392, 3296, 3264, 3104, 3104, 3136], [3072, 3200, 3104, 3200, 3328, 3168, 3168], [3136, 2848, 2848, 2912, 3008, 2976, 2976], [3104, 2944, 2912, 2720, 2720, 2752, 2848, 3040], [3072, 3072, 3104, 3200, 3072, 2944, 3072], [3296, 3264, 3328, 3328, 3392, 3456, 3424], [3424, 3360, 3392, 3456, 3648, 3488], [3392, 3424, 3584, 3648, 3584, 3136]],
      [[3392, 3328, 3424, 3264, 3360, 3232, 3232], [3040, 2976, 3136, 3200, 3232, 3104, 2944], [3008, 3232, 3296, 3232, 3296, 3072, 3136], [3328, 3232, 3328, 3328, 3200, 3008, 2976], [2720, 2688, 2528, 2720, 2848, 2976, 3008, 3008], [2944, 2880, 2656, 2752, 2752, 2912, 2816, 2912], [2784, 2784, 2528, 2624, 2656, 2624, 2624, 2432], [2464, 2432, 2368, 2400, 2368, 2336, 2368, 2208, 2144], [2336, 2272, 2304, 2400, 2368, 2368, 2432, 2560, 2496], [2592, 2688, 2880, 2912, 3040, 3104, 3168, 3200], [3264, 3072, 3232, 3168, 3264, 3072, 3072], [3200, 2976, 2944, 3104, 3008, 2848]],
      [[2944, 2976, 2880, 3040, 3040, 3072, 2784, 2880], [2720, 2912, 2816, 2880, 2912, 2848, 2848, 2880], [2880, 2976, 2976, 3008, 3104, 3040, 2976], [3040, 2976, 2720, 2976, 3072, 3104, 2912, 2848], [2720, 2816, 2880, 2752, 2784, 2784, 2784, 2848], [3008, 2752, 3104, 3200, 3232, 3392, 3424], [3488, 3552, 3488, 3616, 3744, 3840], [3712, 3616, 3648, 3584, 3296, 3168], [3168, 3040, 2944, 3072, 2912, 2880, 2912, 2976], [2816, 2912, 3008, 3008, 2944, 3040, 2944, 2816], [2976, 2912, 2848, 2880, 2880, 2784, 2848, 2944], [3136, 2976, 2976, 2976, 1344]],
      [[3200, 3232, 3072, 3136, 3296, 3360, 3168], [3168, 3296, 3232, 3296, 3232, 3328, 3136], [3168, 3136, 2912, 2848, 2816, 2752, 2976, 2976], [2912, 2976, 2976, 3168, 3072, 3136, 3168], [3264, 3072, 3232, 3168, 3232, 3232, 3232], [3328, 3296, 3456, 3360, 3200, 3360, 3328], [3296, 3328, 3424, 3584, 3552, 3552, 3712], [3360, 3360, 3200, 3616, 3520, 3360, 3264], [3744, 3712, 3680, 3648, 3712, 3744], [3456, 3296, 3424, 3552, 3552, 3392, 3552], [3616, 3584, 3520, 3584, 3616, 3552], [3712, 3648, 2816]],
      [[3680, 3680, 3584, 3584, 3648, 3712], [3648, 3680, 3808, 3872, 3744, 3680], [3552, 3744, 3776, 3712, 3840, 3872], [3968, 3936, 4000, 4128, 4288, 4416], [4640, 4544, 4544, 4480, 4320], [4480, 4352, 4192, 4160, 4448], [4384, 4224, 4320, 4352, 4192, 4320], [4192, 4448, 4320, 4512, 4736], [4704, 4960, 5056, 4896, 4832], [4640, 4576, 4608, 4352, 4320], [4096, 3872, 4032, 4000, 3872, 3744], [3808, 3904, 160]],
      [[3712, 3680, 3776, 3840, 3712, 3808], [3712, 3872, 3776, 3712, 3680, 3488], [3616, 3744, 3744, 3680, 3584, 3776], [3680, 3744, 3456, 3424, 3200, 3168, 3296], [3104, 3264, 3008, 3008, 3008, 3040, 2976, 2816], [2784, 2880, 2816, 2912, 2816, 2784, 2848, 2880], [2720, 2720, 2752, 2816, 2720, 2752, 2784, 2880], [2816, 2848, 2528, 2528, 2592, 2688, 2496, 2688, 2720], [2784, 2752, 2752, 2624, 2720, 2976, 2880, 3232], [3136, 3072, 3008, 2784, 2784, 2752, 2688, 2560], [2528, 2560, 2592, 2464, 2496, 2496, 2400, 2464, 2432], [2432, 2624, 2656, 2464, 160]],
      [[2496, 2464, 2432, 2240, 2304, 2240, 2176, 2336, 2464, 2368], [2304, 2240, 2336, 2496, 2240, 2336, 2368, 2432, 2368, 2304], [2272, 2176, 2176, 2144, 2048, 2144, 1888, 1792, 1888, 1920, 1920], [1856, 1888, 1824, 1952, 1984, 1952, 1952, 1920, 2016, 1984, 2048, 2080], [1888, 1888, 2080, 2112, 1920, 2048, 2176, 2144, 1920, 2016, 1984], [1984, 2112, 2080, 2080, 2016, 2048, 2016, 1888, 1920, 2016, 2080], [1984, 2112, 2144, 2144, 2208, 2144, 2144, 2208, 2304, 2432, 2336], [2272, 2368, 2432, 2368, 2496, 2496, 2528, 2592, 2464], [2464, 2528, 2688, 2688, 2720, 2592, 2528, 2752, 2784], [2816, 2848, 2784, 2880, 2720, 2688, 2656, 2592, 2560], [2528, 2624, 2688, 2784, 2976, 3072, 3072, 3136], [3072, 2816, 1728]],
      [[2688, 2528, 2496, 2624, 2592, 2400, 2432, 2528, 2624], [2624, 2560, 2464, 2304, 2560, 2848, 2656, 2624, 2656], [2720, 2784, 2848, 3040, 3008, 2976, 3040, 3072], [3104, 3104, 3008, 2944, 2912, 2912, 3040, 3136], [3264, 3136, 3200, 3104, 3200, 3136, 3104, 3136], [3200, 3072, 2976, 3072, 2816, 2976, 3040, 2848], [3008, 2912, 2848, 2848, 2656, 2624, 2624, 2624, 2656], [2816, 2688, 2592, 2496, 2528, 2560, 2432, 2400, 2400], [2336, 2400, 2400, 2560, 2656, 2816, 2912, 2880, 2912], [2976, 2912, 2944, 2944, 2912, 2816, 2912, 2784], [2976, 3040, 3040, 2976, 2944, 3104, 3136, 3008]],
      [[3136, 3072, 3008, 3168, 3360, 3296, 3168, 3264], [3104, 3168, 3168, 3136, 3104, 3008, 3040, 3136], [3008, 3072, 2976, 2912, 3072, 3072, 2976, 2976], [2912, 3136, 2976, 2784, 2752, 3072, 2976, 2944], [3136, 3328, 3424, 3392, 3424, 3456, 3584], [3616, 3648, 3616, 3520, 3584, 3520, 3584], [3712, 3712, 3616, 3392, 3456, 3360, 3648], [3744, 3648, 3456, 3456, 3264, 3104, 3264], [3232, 3232, 3264, 3392, 3296, 3200, 3200], [2912, 2976, 2944, 2880, 3040, 3136, 3040, 3008], [2944, 3072, 3008, 3104, 3264, 3392, 992]],
      [[3744, 3776, 3776, 3520, 3552, 3360, 3136], [3072, 2976, 3008, 3072, 3008, 2880, 2784, 2976], [2880, 2944, 2912, 3072, 2880, 2720, 2944, 2848], [2816, 2976, 2688, 2816, 2752, 2816, 2784, 2848, 2880], [3072, 3040, 3136, 3104, 3168, 3360, 3424, 3328], [3264, 3232, 3232, 3264, 3296, 3424, 3680], [3680, 3552, 3648, 3744, 3648, 3456, 3456], [3424, 3584, 3392, 3424, 3744, 3744, 3840], [3616, 3808, 4064, 3936, 3872, 3808], [3488, 3328, 3296, 3200, 3104, 3040, 3104, 3136], [3104, 3008, 3040, 2880, 3008, 1728]]]
      ⟨20285088, 56897136991759320185⟩ = some ⟨23430816, 57054455368084199212⟩ := by decide +kernel
    exact batch_sound h15 hc
  clear h15

  have h17 : Valid ⟨26576544, 57190906112302202056⟩ := by
    have hc : batch oddMasks [[[2848, 2944, 2880, 3040, 3072, 3232, 3168, 3040], [3136, 3424, 3168, 3296, 3424, 3552, 3680], [3584, 3648, 3616, 3424, 3264, 3296, 3424], [3360, 3232, 3232, 3200, 3136, 3072, 3104, 3040], [3168, 3232, 3168, 3296, 3392, 3360, 3296, 3520], [3488, 3456, 3360, 3296, 3200, 3296, 3200], [3328, 3296, 3104, 2912, 2944, 3040, 3072, 3296], [3264, 3264, 3136, 3200, 3264, 3200, 3200, 3296], [3424, 3424, 3360, 3168, 3168, 3136, 2976, 3136], [3200, 3136, 3392, 3328, 3488, 3456, 3424], [3552, 3360, 3328, 3456, 1152]],
      [[3360, 3328, 3392, 3360, 3392, 3200, 3104, 3008], [3008, 3008, 3008, 2976, 2976, 2880, 2880, 2752], [2848, 2752, 2848, 2784, 2592, 2816, 2848, 2816, 2912], [2880, 2880, 2848, 2816, 2976, 3040, 3040, 2976], [2848, 2976, 2944, 2816, 2784, 2848, 2816, 2720, 2784], [2656, 2880, 2944, 3168, 2976, 2944, 2688, 2464, 2592], [2688, 2560, 2592, 2240, 2240, 2176, 2176, 2240, 2048, 2208, 2400], [2368, 2304, 2432, 2400, 2272, 2400, 2432, 2400, 2496, 2592], [2656, 2656, 2528, 2528, 2560, 2656, 2816, 2944, 3040], [3232, 3104, 2848, 2848, 2848, 2944, 2912, 2784], [2944, 3040, 2944, 3008, 2880, 608]],
      [[2784, 2784, 2656, 2528, 2592, 2656, 2560, 2560, 2592], [2592, 2464, 2624, 2624, 2560, 2592, 2848, 2752, 2816], [2880, 2912, 3008, 3008, 3136, 2944, 2944, 2976], [2976, 2912, 2976, 2720, 2848, 3136, 3104, 2848], [2848, 2944, 3040, 3104, 3200, 3104, 3104, 3104], [3072, 3264, 3104, 3104, 3200, 3168, 2848, 2880], [2688, 2624, 2848, 2624, 2720, 2816, 2848, 2816, 2624], [2432, 2496, 2240, 2400, 2464, 2400, 2528, 2368, 2336, 2656], [2688, 2720, 2720, 2880, 3040, 3104, 3104, 3104, 3072], [2944, 2912, 3040, 3040, 3008, 2944, 3136, 3104], [3072, 3008, 2944, 3008, 2880, 2912, 832]],
      [[3008, 3072, 2912, 3072, 3264, 3296, 3360, 3456], [3328, 3296, 3136, 3264, 3392, 3456, 3488, 3200], [3264, 3296, 3328, 3488, 3648, 3680, 3872], [3712, 3584, 3776, 3776, 3936, 3872, 3808], [3712, 3712, 3712, 3808, 3712, 3808, 3712], [3552, 3680, 3648, 3936, 3872, 3904, 3648], [3712, 3712, 3744, 3840, 3744, 3968, 3936], [3968, 4032, 4096, 4064, 4288, 4192], [4000, 3968, 4128, 3936, 3936, 3776, 3808], [3808, 3712, 3456, 3392, 3488, 3392, 3232], [3360]],
      [[3616, 3520, 3616, 3616, 3584, 3488, 3552], [3616, 3744, 3744, 3648, 3520, 3520, 3712], [3648, 3680, 3616, 3808, 3904, 3904, 4000], [3936, 3712, 3840, 3616, 3712, 3808, 4000], [3744, 3776, 3648, 3648, 3584, 3648, 3488], [3360, 3424, 3456, 3360, 3360, 3552, 3680], [3584, 3360, 3456, 3520, 3456, 3328, 3296, 3488], [3456, 3328, 3360, 3520, 3584, 3744, 3744], [3936, 4256, 4160, 4160, 4224, 4064], [4256, 4352, 4416, 4512, 4544, 4480], [4256, 896]],
      [[4000, 4160, 4160, 4096, 4352, 3968], [3968, 4192, 4544, 4544, 4608, 4480], [4544, 4352, 4128, 3936, 4096, 4384], [4288, 4064, 3904, 3872, 3776, 3744, 3744], [3616, 3552, 3616, 3744, 3872, 3872, 3840], [3872, 4128, 4128, 3872, 3872, 3936, 3808], [3872, 3808, 3808, 3904, 3872, 3584, 3584], [3424, 3520, 3424, 3424, 3296, 3264, 3360, 3296], [3136, 3296, 3296, 3424, 3456, 3520, 3680, 3744], [3904, 3808, 3616, 3584, 3680, 3456, 1472]],
      [[3520, 3776, 3744, 3968, 3968, 3936, 3840], [3616, 3424, 3456, 3264, 3328, 3264, 3296, 3168], [3488, 3520, 3520, 3520, 3360, 3520, 3648], [3680, 3744, 3712, 3616, 3616, 3616, 3776], [3904, 4000, 4192, 4320, 4288, 4064], [4320, 4192, 3968, 3648, 3680, 3424, 3360], [3200, 3232, 3488, 3264, 3488, 3456, 3328, 3200], [3424, 3488, 3552, 3264, 3232, 3200, 3072, 2880], [2976, 3040, 2784, 2848, 2816, 2880, 2752, 2720, 2528], [2432, 2432, 2304, 2400, 2336, 2144, 2176, 2016, 2080, 2080, 2208, 2208], [1952]],
      [[2272, 2176, 2272, 2464, 2464, 2688, 2592, 2336, 2368, 2304, 2272], [2304, 2112, 2016, 2112, 2208, 2272, 2400, 2432, 2432, 2368, 2336], [2432, 2560, 2496, 2368, 2592, 2496, 2432, 2560, 2624, 2528], [2656, 2752, 2400, 2400, 2304, 2208, 2208, 2208, 2176, 2208, 2144], [1984, 1888, 1984, 2016, 1952, 2016, 2144, 2144, 2176, 2240, 2016, 2208, 2272], [2336, 2368, 2464, 2432, 2272, 2240, 2528, 2272, 2080, 2144, 2112], [2240, 2080, 1920, 2048, 1856, 1792, 1984, 1856, 1952, 1856, 1824, 1824, 1856], [1888, 1952, 1920, 1952, 2080, 2112, 2144, 2272, 2176, 2272, 2336, 2528], [2496, 2624, 2592, 2592, 2592, 2496, 2592, 2400, 2432, 2432], [2432, 2336, 2304, 2144, 2048, 2144, 1984, 1952, 1952, 1952, 1888, 1728, 1760], [1856, 1952, 1504]],
      [[2176, 2144, 2144, 2176, 2208, 2336, 2336, 2432, 2368, 2368, 2464], [2304, 2304, 2272, 2336, 2304, 2208, 2272, 2080, 2112, 2080, 2240, 2368], [2432, 2432, 2400, 2528, 2656, 2400, 2432, 2496, 2432, 2400, 2272], [2368, 2240, 2144, 2304, 2368, 2208, 2080, 2048, 2208, 2240, 2144, 2240], [2144, 2368, 2528, 2592, 2560, 2624, 2560, 2560, 2752, 2624], [2432, 2336, 2240, 2080, 2112, 2048, 1920, 1696, 1760, 1728, 1760, 1760, 1888], [2048, 2176, 2240, 2112, 1920, 1888, 1920, 1952, 2016, 1984, 2144, 2080, 2112], [2176, 2272, 2304, 2432, 2464, 2592, 2368, 2304, 2176, 2112, 1856, 2016], [2048, 2240, 2240, 2144, 2144, 2304, 2240, 2208, 2304, 2400, 2560, 2368], [2400, 2368, 2592, 2528, 2464, 2464, 2304, 2336, 2368, 2464, 416]],
      [[2368, 2400, 2528, 2592, 2496, 2496, 2560, 2592, 2624, 2720], [2784, 2944, 2720, 2560, 2912, 2848, 2816, 2880, 2848], [3136, 3168, 3200, 3104, 2976, 3008, 2976, 2880, 2880], [2976, 2976, 2848, 2720, 2688, 2688, 2752, 2944, 3072], [3136, 3008, 3008, 2816, 2848, 2656, 2688, 2688, 2912], [2784, 2688, 2912, 3008, 2944, 3136, 3168, 3200, 3136], [3040, 2880, 2816, 2848, 2816, 2592, 2624, 2560, 2656, 2720], [2848, 2944, 2912, 3072, 3008, 3072, 3264, 3264, 3008], [3104, 3168, 3072, 2912, 3008, 2912, 2848, 2976, 2784], [2848, 2816, 2816, 2848, 2976, 3040, 3008, 2816, 832]],
      [[2880, 2880, 2944, 2976, 3136, 3136, 2944, 2976, 2912], [2720, 2656, 2624, 2752, 2976, 3040, 3008, 3008, 3104], [2880, 2720, 2624, 2752, 2688, 2816, 2912, 3040, 3008, 3264], [3104, 3040, 3168, 3040, 3008, 3008, 3008, 2912, 2912], [3040, 3040, 3040, 3008, 2976, 2880, 3008, 2976, 2784], [2912, 2784, 2784, 2528, 2464, 2560, 2496, 2528, 2528, 2592], [2592, 2688, 2912, 2976, 2912, 2912, 2784, 2816, 2944, 2944], [2912, 2496, 2432, 2048, 2240, 2112, 2144, 2112, 2112, 2016, 2112, 2080], [2176, 2240, 2240, 2304, 2496, 2304, 2336, 2368, 2400, 2336, 2272, 2176], [2336, 2400, 2560, 2400, 2464, 2400, 2336, 800]],
      [[2176, 2400, 2176, 2304, 2272, 2464, 2592, 2592, 2592, 2720, 2560], [2400, 2368, 2304, 2208, 2336, 2304, 2208, 2208, 2208, 2272, 2400, 2400], [2272, 2336, 2336, 2336, 2336, 2496, 2496, 2528, 2368, 2336, 2496], [2496, 2560, 2624, 2816, 3040, 2944, 3104, 3168, 3360], [3456, 3488, 3520, 3168, 3232, 3008, 2816, 2656, 2592], [2688, 2656, 2432, 2464, 2688, 2816, 2720, 2752, 2880, 2912], [3136, 2976, 2688, 2944, 2944, 3008, 2880, 2944, 3200], [3296, 3264, 3520, 3360, 3264, 3232, 3328, 3104], [3200, 3296, 3328, 3360, 3488, 3296, 3584, 3424], [3680, 3840, 3776, 3680, 3648, 1600]]]
      ⟨23430816, 57054455368084199212⟩ = some ⟨26576544, 57190906112302202056⟩ := by decide +kernel
    exact batch_sound h16 hc
  clear h16

  have h18 : Valid ⟨29722272, 57311209781867555064⟩ := by
    have hc : batch oddMasks [[[3520, 3328, 3552, 3648, 3616, 3808, 3712, 3712], [3456, 3424, 3392, 3264, 3392, 3360, 3424, 3488], [3552, 3456, 3456, 3488, 3744, 3488, 3552, 3616], [3488, 3520, 3680, 3776, 3488, 3680, 3712, 3904], [3552, 3456, 3456, 3456, 3424, 3456, 3712, 3840], [3904, 3648, 3584, 3264, 3264, 3296, 3392, 3136], [3232, 3136, 3072, 2944, 2880, 2752, 2784, 2912, 3008], [3008, 2880, 2688, 2720, 2688, 2816, 2944, 3072, 2944, 3040], [3008, 2976, 2944, 2976, 2912, 3008, 3136, 2976, 2848], [2816, 2592, 2720, 2176]],
      [[2880, 2720, 2784, 2752, 2816, 2912, 2848, 2976, 2944, 2944], [2912, 2880, 3040, 2976, 3104, 3072, 3200, 3168, 3136], [3104, 3104, 3232, 3168, 3136, 3168, 3360, 3296, 3392], [3328, 3232, 3168, 3296, 3424, 3424, 3232, 3104, 3296], [3264, 3200, 3232, 3456, 3584, 3584, 3456, 3552], [3424, 3520, 3456, 3360, 3392, 3488, 3584, 3616], [3648, 3648, 3552, 3584, 3552, 3680, 3648, 3648], [3424, 3296, 3200, 3328, 3232, 3264, 3392, 3328], [3456, 3328, 3424, 3360, 3648, 3680, 3712, 3712], [4000, 4160, 544]],
      [[4160, 4128, 3872, 3872, 3840, 3840, 3904], [3904, 3968, 3840, 4096, 3936, 4224, 4160], [4192, 4320, 4192, 4128, 4096, 4256, 4320], [4096, 4032, 3904, 3680, 3808, 3872, 3744], [3680, 3808, 3840, 3776, 3776, 3968, 3712, 3840], [3616, 3584, 3616, 3648, 3616, 3424, 3648, 3520], [3264, 3200, 3136, 3200, 3104, 3296, 3360, 3328, 3264], [3168, 3296, 3296, 3232, 3040, 3104, 3072, 3040, 2944], [3040, 2880, 3040, 3200, 3136, 3040, 2976, 3168, 3040], [3136, 2688]],
      [[3200, 3136, 3072, 2848, 2688, 2720, 2880, 2880, 2944, 2880], [2912, 2944, 3072, 3104, 3104, 3072, 3104, 3136, 3040], [3136, 3264, 3168, 3200, 3488, 3360, 3424, 3616, 3648], [3552, 3424, 3264, 3200, 3232, 3232, 3392, 3296, 3424], [3168, 3072, 3104, 3072, 3200, 3008, 2944, 2720, 2848], [2944, 2944, 2944, 3104, 3136, 3168, 3168, 3168, 3168], [3104, 3040, 3200, 3232, 3264, 3296, 3200, 3168, 3104], [3264, 3264, 3328, 3328, 3200, 3296, 3424, 3648, 3680], [3648, 4032, 4160, 4288, 4192, 3904, 3808], [3136]],
      [[3712, 3872, 3904, 4032, 3968, 3968, 3744], [3744, 3680, 3776, 3872, 3712, 3616, 3392, 3616], [3392, 3616, 3360, 3232, 3328, 3264, 3424, 3488], [3360, 3552, 3296, 3200, 3232, 3296, 3296, 3680, 3872], [4192, 4256, 4256, 4384, 4032, 3776, 3904], [4096, 3872, 3744, 3808, 3904, 3776, 3712, 3520], [3584, 3648, 3616, 3744, 3872, 3456, 3616, 3520], [3360, 3296, 3360, 3424, 3136, 3072, 3008, 3104, 2944], [2816, 2848, 2912, 2944, 3008, 2976, 3104, 3136, 3360, 3168], [384]],
      [[3232, 3072, 2880, 3168, 3392, 3360, 3424, 3552, 3552], [3584, 3776, 3776, 3744, 3776, 3808, 3712, 3616], [3680, 3744, 3680, 3712, 3776, 3744, 4000, 3808], [4000, 3936, 3712, 3680, 3712, 3680, 3584, 3488], [3648, 3616, 3712, 3840, 3872, 4096, 4160, 4032], [4416, 4256, 3968, 4288, 3840, 3552, 3552], [3584, 3616, 3616, 3616, 3552, 3808, 3872, 3808], [3776, 4000, 4032, 3744, 3680, 3648, 3584, 3552], [3424, 3456, 3520, 3424, 3552, 3616, 3456]],
      [[3872, 3840, 3968, 3712, 3744, 3584, 3744, 3648], [3712, 3456, 3392, 3168, 3136, 3104, 3072, 3008, 3360], [3424, 3520, 3488, 3328, 3328, 3520, 3712, 3776], [3776, 3744, 3968, 3872, 3840, 3776, 3712, 3744], [3904, 3936, 3904, 4160, 3808, 3872, 4096], [4288, 4192, 4448, 4224, 4448, 4448, 4480], [4608, 4352, 4576, 4608, 4416, 4256, 4160], [4160, 4064, 3808, 3872, 3936, 4000, 3872], [3712, 3744, 3680, 3936, 3840, 3872, 3808, 608]],
      [[3616, 3648, 3392, 3488, 3712, 3680, 3712, 3584], [3776, 3968, 4032, 3936, 3680, 3904, 3744, 3776], [3712, 3680, 3552, 3456, 3616, 3392, 3712, 3872], [4192, 4192, 4384, 4384, 4320, 4416, 4352], [4192, 4192, 4224, 4096, 4096, 4160, 4128], [4224, 4128, 4064, 4160, 4000, 4032, 4032], [4224, 4352, 4512, 4096, 3968, 4032, 4032], [4064, 4160, 4192, 4320, 4416, 4256, 4224], [4448, 4416, 4416, 4416, 4288, 4320, 384]],
      [[4416, 4384, 4480, 4576, 4480, 4192, 4160], [3872, 4032, 3808, 3904, 3936, 3840, 3872, 4000], [3968, 4160, 4224, 4160, 4128, 4128, 4096], [3744, 3744, 3776, 3712, 3744, 3712, 3648, 3776], [3840, 4032, 3808, 3648, 3584, 3424, 3200, 3136], [3296, 3392, 3520, 3424, 3328, 3360, 3232, 3424, 3296], [3296, 3552, 3584, 3840, 3488, 3584, 3744, 3552], [3552, 3552, 3552, 3520, 3552, 3616, 3584, 3680], [3552, 3424, 3744, 3936, 3968, 3872, 2784]],
      [[3904, 3680, 3488, 3424, 3616, 3616, 3712, 3584], [3392, 3296, 3424, 3232, 3360, 3232, 3392, 3328, 3584], [3456, 3456, 3456, 3520, 3520, 3424, 3520, 3488, 3488], [3584, 3488, 3616, 3552, 3648, 3488, 3552, 3584], [3392, 3168, 3200, 3296, 3296, 3136, 3168, 3136, 3264], [3424, 3264, 3296, 3168, 3232, 3264, 3200, 3264, 3168], [3360, 3424, 3232, 3296, 3232, 3296, 3200, 3200, 3104], [3104, 3072, 3008, 3104, 3104, 2944, 3168, 2976, 2720, 2752], [2784, 2816, 2880, 2720, 2720, 2848, 2784, 2528, 2880, 448]],
      [[2848, 3008, 2848, 2880, 2944, 3072, 3168, 2880, 2784, 2464], [2784, 2880, 2464, 2368, 2336, 2304, 2272, 2240, 2208, 2080, 2080, 2272, 2464], [2400, 2304, 2432, 2432, 2528, 2496, 2496, 2560, 2528, 2368, 2496, 2560], [2752, 2944, 2880, 2976, 3168, 3072, 3168, 3264, 3168, 3168], [3136, 3232, 3200, 3200, 3104, 3360, 3296, 3200, 3200], [3360, 3392, 3488, 3680, 3872, 3840, 3712, 3680], [3936, 4064, 3872, 3616, 3648, 3552, 3616, 3520], [3520, 3552, 3584, 3424, 3200, 3168, 3040, 2848, 2816], [2880, 2944, 2880, 2976, 2720, 2784, 2656, 2688, 2688, 192]],
      [[2624, 2592, 2528, 2624, 2656, 2688, 2688, 2720, 2720, 2656, 2816], [2848, 2848, 2912, 2880, 2752, 2656, 2752, 2560, 2592, 2528, 2656], [2720, 2592, 2720, 2880, 2912, 2880, 2720, 2912, 3008, 2688, 2912], [2880, 2912, 3008, 2816, 2784, 2592, 2560, 2688, 2592, 2560, 2656], [2752, 2624, 2592, 2528, 2656, 2688, 2848, 3008, 3008, 2720, 2784], [2656, 2720, 2688, 2816, 2944, 3104, 2880, 2848, 2720, 2688, 2688], [2816, 2880, 2784, 2720, 2688, 2784, 2880, 2848, 2816, 2816, 2848], [3072, 3008, 2976, 2848, 2784, 2880, 2848, 3136, 3168, 3200], [3296, 3136, 3168, 3264, 3328, 3552, 352]]]
      ⟨26576544, 57190906112302202056⟩ = some ⟨29722272, 57311209781867555064⟩ := by decide +kernel
    exact batch_sound h17 hc
  clear h17

  have h19 : Valid ⟨32868000, 57418764963305750453⟩ := by
    have hc : batch oddMasks [[[3712, 3808, 3776, 3840, 3904, 3744, 3584, 3424], [3296, 3200, 3296, 3104, 2880, 2944, 2720, 2912, 2880, 2816], [2848, 2912, 2592, 2752, 2816, 2560, 2464, 2592, 2720, 2560, 2528], [2528, 2432, 2400, 2336, 2464, 2304, 2336, 2464, 2400, 2368, 2464, 2432, 2336], [2368, 2560, 2432, 2624, 2752, 2848, 2784, 3008, 3008, 3136, 3328], [3264, 3232, 3168, 3296, 3488, 3424, 3520, 3648, 3680], [3456, 3360, 3264, 3296, 3200, 3488, 3424, 3360, 3296], [3456, 3616, 3776, 4032, 4000, 4160, 4064, 3808], [3744, 4000, 4032, 4128, 3168]],
      [[4032, 4256, 4256, 4320, 4256, 4320, 4384], [4480, 4672, 4640, 4640, 4736, 4608, 4704], [4672, 4480, 4448, 4608, 4608, 4576, 4640], [4608, 5024, 5216, 5152, 4832, 4960], [4864, 4736, 4672, 4800, 4800, 4992, 5024], [4960, 5312, 5184, 5216, 4992, 4832], [4896, 4992, 4992, 5056, 4832, 5024], [5248, 5120, 5152, 5248, 5248, 5344], [5408, 5152, 1920]],
      [[5504, 5088, 5056, 5248, 5152, 5184], [5152, 5440, 5248, 5312, 5440, 5472], [5344, 5472, 5312, 5536, 5792, 5856], [5920, 5824, 5856, 5856, 5792, 5920], [5504, 5664, 5728, 5760, 5920, 5984], [6112, 5920, 5728, 5440, 5376, 5056], [5120, 4800, 4640, 4928, 4768, 4928, 4928], [4960, 4832, 4864, 5024, 4832, 3552]],
      [[4704, 4736, 4896, 4992, 4832, 4736, 5152], [5216, 5312, 5120, 4928, 5216, 5184], [5184, 5184, 5344, 5312, 5568, 5664], [5440, 5568, 5696, 5728, 5696, 5536], [5728, 5856, 6112, 6304, 6368], [6592, 6528, 6304, 6432, 6400], [6336, 6272, 6144, 6304, 6368], [6272, 6528, 6304, 6112, 6176], [5760]],
      [[6080, 5984, 6080, 5792, 5952, 5952], [5888, 6048, 5888, 5952, 6240, 6208], [6272, 6016, 6176, 6496, 6272], [6304, 6656, 6624, 6560, 6496], [6688, 6720, 6752, 6400, 6528], [6528, 6592, 6240, 6432, 6336], [6176, 6016, 5888, 5632, 5600, 5696], [5920, 5888, 5984, 5984, 2208]],
      [[5856, 6016, 5856, 5440, 5152, 5280], [5184, 4992, 5344, 5280, 5056, 4800], [4768, 4800, 4544, 4736, 4832, 4800, 4960], [5120, 5088, 5088, 5216, 5280, 5216], [5152, 4896, 4896, 4800, 4576, 4704, 4672], [4576, 4608, 4704, 4640, 4544, 4704, 4544], [4736, 4672, 4768, 4864, 4960, 4640, 4544], [4448, 4480, 4384, 4384, 4608, 4704, 4960], [2272]],
      [[4992, 4736, 4992, 5056, 5216, 5152, 4864], [4928, 5120, 5248, 5152, 4992, 5120, 5152], [4864, 4960, 4960, 4832, 4768, 5024, 4896], [4832, 4960, 4864, 4896, 4960, 4896, 4832], [4832, 4672, 4736, 4736, 4704, 4480, 4512], [4480, 4480, 4352, 4160, 4288, 4032, 4064, 4032], [4128, 3840, 3904, 3936, 4000, 4032, 3840, 3968], [3648, 3680, 3584, 3520, 3520, 3616, 3104]],
      [[3520, 3872, 4032, 4096, 4224, 4288, 4224, 4448], [4352, 4352, 4448, 4192, 4160, 4128, 4064, 4288], [4352, 4256, 4416, 4384, 4192, 4288, 4192, 4224], [4160, 4192, 4064, 4064, 4448, 4640, 4480, 4352], [4480, 4576, 4672, 4576, 4576, 4288, 4192], [4064, 4160, 4128, 4128, 4064, 4224, 4224, 4032], [3968, 3808, 3872, 3968, 4000, 4064, 4032, 4160], [4160, 4032, 3808, 3904, 4000, 4096, 4192, 2304]],
      [[4288, 4352, 4256, 4224, 4288, 4288, 4448, 4448], [4640, 4736, 4736, 4768, 4736, 4864, 4928], [4832, 4576, 4448, 4544, 4448, 4640, 4544], [4544, 4768, 4544, 4352, 4352, 4416, 4320], [4576, 4576, 4448, 4480, 4576, 4576, 4832], [4512, 4480, 4480, 4576, 4704, 4576, 4576], [4640, 4480, 4384, 4256, 4256, 4160, 4160, 4160], [4128, 4288, 4096, 4096, 4320, 4032, 4320, 3072]],
      [[4384, 4384, 4192, 4160, 4032, 4256, 4480, 4864], [4928, 4800, 4640, 4672, 4576, 4576, 4800], [4896, 4928, 5152, 4928, 4800, 4736, 4640], [4704, 4640, 4576, 4448, 4512, 4384, 4320], [4320, 4288, 4096, 3808, 3904, 3904, 4160, 4384], [4448, 4256, 4384, 4352, 4064, 4128, 4256, 4448], [4288, 4256, 4256, 4480, 4576, 4704, 4640, 4416], [4576, 4544, 4384, 4544, 4640, 3232]],
      [[4512, 4544, 4480, 4672, 4608, 4704, 4768], [4672, 4352, 4544, 4640, 4864, 4864, 4800], [4608, 4608, 4768, 4800, 4928, 4672, 4512], [4320, 4480, 4512, 4608, 4736, 4640, 4704], [4832, 5216, 5088, 4896, 5088, 5120, 4896], [4864, 4992, 4896, 4960, 4800, 4960, 5088], [5184, 5088, 4928, 4864, 4992, 4992, 5152], [5120, 5216, 5408, 5376, 5440, 768]],
      [[5152, 5536, 5312, 5376, 5472, 5568], [5408, 5408, 5024, 4960, 5024, 4992, 5376], [5184, 5152, 5152, 5376, 5184, 5344, 5312], [5312, 5344, 5376, 5376, 5376, 5376], [5280, 5376, 5376, 5152, 5184, 5216, 4928], [5056, 5120, 5120, 5312, 5312, 5056, 5184], [5152, 5056, 4736, 4544, 4768, 4832, 4704], [4640, 4704, 4736, 4128]]]
      ⟨29722272, 57311209781867555064⟩ = some ⟨32868000, 57418764963305750453⟩ := by decide +kernel
    exact batch_sound h18 hc
  clear h18

  have h20 : Valid ⟨36013728, 57515822696029796923⟩ := by
    have hc : batch oddMasks [[[4608, 4608, 4480, 4576, 4800, 4864, 4832], [4992, 4864, 4832, 4544, 4608, 4736, 4896], [5024, 5024, 5184, 5184, 5344, 5504, 5472], [5536, 5472, 5472, 5568, 5408, 5536], [5408, 5504, 5312, 5280, 5248, 5248, 4960], [4928, 4992, 5056, 4768, 4800, 4800, 4608], [4864, 4736, 4736, 4832, 4704, 4640, 4704], [4864, 4992, 4896, 4800, 2496]],
      [[4896, 4864, 4832, 4768, 4896, 5056, 4960], [5088, 5216, 5120, 5056, 5056, 5248, 5120], [5088, 4960, 4832, 5152, 4896, 4864, 4928], [4960, 4864, 4928, 5184, 5280, 5408, 5376], [5344, 5152, 5248, 5376, 5600, 5216, 5472], [5408, 5536, 5408, 5600, 5760, 5664], [5760, 5760, 5696, 5696, 5728, 5760], [5856, 5920, 4288]],
      [[6080, 6016, 6208, 6208, 6208, 6112], [6176, 6144, 6176, 6112, 6208, 5952], [6176, 6336, 6272, 6048, 6368, 6176], [6176, 5920, 5920, 5760, 5632, 5568], [5376, 5664, 5568, 5600, 6016, 5888], [6016, 5920, 5696, 5536, 5824, 5664], [5728, 5472, 5600, 5568, 5344, 5344], [5312, 5312, 3744]],
      [[5408, 5504, 5728, 5632, 5568, 5344], [5568, 5600, 5472, 5632, 5632, 5760], [5472, 5536, 5632, 5504, 5312, 5632], [5600, 5888, 6048, 6048, 6176, 5984], [5984, 5760, 5760, 5728, 5728, 6272], [6432, 6144, 6176, 6336, 6048, 6272], [6368, 6432, 6304, 6304, 6560, 6464], [6432, 6112, 2848]],
      [[6336, 6336, 6304, 6016, 6016, 5920], [5664, 5472, 5536, 5472, 5568, 5408, 5280], [5568, 5504, 5632, 5632, 5536, 5408], [5248, 5280, 5184, 5344, 5344, 5248, 5088], [4896, 5152, 4928, 4864, 4896, 4960, 4960], [4608, 4928, 4992, 5024, 4928, 4992, 4832], [4736, 4576, 4704, 4704, 4672, 4672, 4512, 4448], [4384, 4160, 2272]],
      [[4224, 4032, 3968, 3712, 3968, 4000, 3776, 3904, 4064], [4096, 4032, 4096, 3936, 3872, 3840, 3744, 3872, 3808], [3584, 3488, 3552, 3488, 3616, 3744, 3584, 3712, 3744, 3776], [3680, 3680, 3744, 3776, 3808, 3744, 3648, 3584, 3552, 3360], [3360, 3424, 3232, 3264, 3360, 3392, 3328, 3072, 2880, 2848, 2752], [2880, 3008, 2848, 2688, 2656, 2560, 2528, 2432, 2368, 2528, 2464, 2560, 2784], [2720, 2688, 2656, 2464, 2592, 2592, 2816, 2784, 2976, 3008, 2688, 2656, 2560], [2624, 2784, 2816, 2656, 2496, 544]],
      [[2496, 2560, 2560, 2336, 2432, 2528, 2752, 2688, 2496, 2624, 2784, 2848, 2944], [2880, 2944, 2880, 3008, 3008, 2976, 2880, 2976, 2880, 2816, 2976, 2976], [2976, 3008, 3072, 3072, 3296, 3296, 3328, 3456, 3392, 3296, 3328], [3456, 3136, 3072, 3104, 3200, 3296, 3200, 3040, 3040, 3072, 3040], [3200, 3136, 3136, 3136, 3168, 3360, 3232, 3360, 3296, 3392, 3040], [3136, 3328, 3264, 3072, 2944, 3040, 3200, 3232, 3232, 3232, 3040], [2848, 2912, 2752, 2560, 2400, 2240, 2176, 2240, 2304, 2240, 2144, 2048, 2176, 2240, 2176], [2304, 2208, 2272, 2304, 2208, 2304, 2176, 1312]],
      [[2176, 2144, 2144, 2112, 2080, 2240, 2304, 2144, 2304, 2272, 2336, 2336, 2304, 2336, 2400, 2240], [2080, 2112, 2080, 2016, 2112, 1952, 1728, 1664, 1728, 1600, 1696, 1664, 1472, 1408, 1376, 1536, 1696, 1824, 1856, 1952], [1856, 1856, 1920, 1984, 1888, 1856, 1856, 1888, 1984, 2016, 2144, 2080, 2176, 2208, 2336, 2208, 2304], [2240, 2112, 2304, 2240, 2176, 2144, 2048, 2048, 1952, 1856, 1856, 1760, 1792, 1792, 1792, 1856, 1760, 1632], [1536, 1600, 1376, 1504, 1472, 1536, 1664, 1760, 1792, 1856, 1792, 1856, 1952, 2144, 2144, 2368, 2304, 2432, 2336], [2496, 2496, 2336, 2304, 2304, 2528, 2496, 2592, 2624, 2432, 2464, 2336, 2560, 2592], [2592, 2528, 2464, 2592, 2880, 3008, 3072, 2752, 2816, 2688, 2752, 2688, 2656], [2432, 2624, 2784, 2880, 2944, 1664]],
      [[2752, 2784, 2944, 2880, 2784, 2944, 2848, 2784, 2560, 2560, 2656, 2432, 2496], [2560, 2496, 2528, 2304, 2560, 2464, 2272, 2464, 2400, 2400, 2336, 2400, 2432, 2400, 2368], [2464, 2272, 2176, 2080, 2048, 2176, 2336, 2176, 2272, 2080, 2016, 1952, 2080, 1952, 1920, 2048, 2016], [1920, 1920, 2048, 1952, 1728, 1856, 1824, 1856, 1920, 2016, 1888, 1888, 1696, 1760, 1760, 1792, 1920, 1920, 2240], [2112, 2176, 2144, 2048, 1984, 1856, 1952, 1920, 1920, 1920, 1984, 1920, 1792, 1760, 1728, 1760, 1728, 1792], [1856, 1760, 1920, 1984, 1952, 2080, 2080, 2048, 2048, 2240, 2176, 2304, 2304, 2336, 2176, 1984, 1888], [1920, 1920, 1984, 2080, 2080, 1920, 1760, 1760, 1792, 1600, 1760, 1824, 1856, 1856, 1888, 1888, 1920, 2048, 1920], [1984, 1984, 2048, 2208, 2080, 2112, 544]],
      [[2176, 2240, 2240, 2272, 2176, 2208, 2176, 2176, 2304, 2176, 2304, 2336, 2464, 2336, 2368, 2400], [2496, 2432, 2368, 2432, 2336, 2144, 2080, 1952, 2016, 2144, 2080, 2240, 2240, 2048, 1888, 2016], [2048, 2048, 2016, 2016, 2016, 2176, 2240, 2272, 2432, 2240, 2336, 2432, 2304, 2272, 2304, 2432], [2400, 2432, 2336, 2464, 2432, 2464, 2464, 2336, 2208, 2144, 2112, 1984, 1952, 2112, 2016, 1952], [2016, 1984, 2016, 1920, 1984, 2080, 2080, 2144, 2208, 2272, 2400, 2368, 2336, 2464, 2464, 2656], [2752, 2752, 2592, 2816, 2784, 2976, 2688, 2720, 2720, 2720, 2528, 2624, 2528], [2496, 2528, 2528, 2624, 2688, 2848, 2848, 2720, 2688, 2432, 2496, 2528, 2432, 2464], [2304, 2176, 2208, 2176, 2208, 1504]],
      [[2272, 2336, 2208, 2336, 2208, 2304, 2368, 2272, 2208, 2336, 2176, 2240, 2080, 2208, 2144, 2112], [2080, 2240, 2272, 2432, 2496, 2400, 2400, 2688, 2624, 2592, 2656, 2592, 2496, 2720, 2656], [2656, 2624, 2592, 2624, 2496, 2336, 2336, 2432, 2368, 2304, 2336, 2144, 2272, 2272, 2144], [2176, 2272, 2208, 2240, 2400, 2240, 2240, 2176, 2240, 2336, 2208, 2176, 2240, 2176, 2016, 2016], [2400, 2336, 2240, 2272, 2464, 2592, 2464, 2464, 2656, 2400, 2368, 2592, 2560, 2688, 2624], [2656, 2496, 2560, 2528, 2624, 2624, 2624, 2496, 2496, 2592, 2496, 2496, 2464, 2368], [2240, 2272, 2080, 2080, 2048, 1952, 1888, 2112, 1952, 2016, 2112, 2176, 2208, 2144, 2240, 2176, 2336], [2336, 2560, 2592, 1536]],
      [[2656, 2720, 2560, 2400, 2272, 2528, 2528, 2528, 2432, 2560, 2528, 2656, 2624, 2656], [2816, 2784, 2816, 2976, 2816, 2784, 2880, 2848, 2560, 2400, 2336, 2432, 2496, 2464], [2400, 2336, 2464, 2368, 2432, 2560, 2688, 2624, 2624, 2496, 2624, 2528, 2656, 2720], [2784, 2592, 2464, 2368, 2240, 2464, 2368, 2400, 2272, 2368, 2336, 2336, 2048, 2048, 1952], [2048, 2144, 2112, 1984, 1792, 1856, 1760, 1856, 1856, 1760, 1888, 1920, 1888, 1920, 1792, 1792, 1888, 1984, 1920], [1856, 2016, 2112, 2080, 2016, 2016, 2112, 2144, 1888, 1792, 1792, 1920, 1952, 1856, 1760, 1728, 1824, 1888, 1824], [1856, 1760, 1696, 1728, 1760, 1824, 1888, 1920, 1664, 1568, 1632, 1696, 1792, 1856, 1984, 1920, 2080, 2048, 2144, 2016], [2112, 2144, 2208, 2272, 224]]]
      ⟨32868000, 57418764963305750453⟩ = some ⟨36013728, 57515822696029796923⟩ := by decide +kernel
    exact batch_sound h19 hc
  clear h19

  have h21 : Valid ⟨38110880, 57575710208589675885⟩ := by
    have hc : batch oddMasks [[[2368, 2304, 2304, 2432, 2528, 2560, 2656, 2752, 2688, 2624, 2656, 2592, 2624, 2464], [2368, 2304, 2240, 2272, 2208, 2240, 2272, 2304, 2240, 2016, 1984, 1984, 2048, 2048, 2208, 2240, 2272], [2080, 2144, 2208, 2336, 2336, 2368, 2432, 2400, 2336, 2496, 2496, 2656, 2560, 2528, 2368], [2528, 2688, 2496, 2496, 2496, 2400, 2400, 2400, 2528, 2368, 2400, 2656, 2496, 2496, 2336], [2336, 2176, 2208, 1952, 2016, 2016, 2112, 2144, 2048, 2144, 2176, 1984, 1952, 1888, 1792, 1696, 1792, 1824], [1888, 1824, 1792, 1856, 1792, 1664, 1728, 1472, 1504, 1568, 1440, 1600, 1760, 1824, 1824, 1696, 1696, 1632, 1824, 1856, 1952], [1920, 1984, 2048, 1792, 1856, 1920, 2016, 1760, 1888, 1984, 1952, 2016, 2144, 2208, 2240, 2304, 2400, 2304], [2432, 2400, 2368, 32]],
      [[2304, 2208, 2304, 2432, 2528, 2752, 2784, 2784, 2784, 2944, 2688, 2752, 2944, 2720], [2560, 2432, 2496, 2400, 2496, 2528, 2656, 2880, 3136, 3168, 3040, 3040, 3008], [3200, 2976, 2880, 3072, 3008, 3104, 3072, 3104, 3328, 3264, 3168, 3008], [3008, 2912, 2848, 2688, 2720, 2720, 2720, 2656, 2752, 2784, 2720, 2688, 2592], [2304, 2400, 2560, 2496, 2496, 2560, 2592, 2560, 2560, 2496, 2560, 2496, 2464, 2592, 2496], [2624, 2592, 2560, 2784, 2784, 2784, 2976, 2880, 2880, 2848, 2944, 3040, 3008], [3136, 2848, 2880, 2752, 2944, 2880, 2848, 2944, 2944, 2944, 2720, 2688, 2656], [2624, 2240]],
      [[2816, 2848, 2656, 2688, 2848, 2944, 2816, 2752, 2752, 2560, 2592, 2304, 2368, 2368], [2528, 2464, 2560, 2784, 2944, 2976, 3040, 2816, 3072, 2944, 3040, 2592, 2816], [2976, 2976, 2880, 2848, 2976, 2848, 2976, 2880, 2624, 2656, 2560, 2688, 2496], [2464, 2624, 2560, 2688, 2752, 2816, 2720, 2688, 2624, 2592, 2528, 2528, 2336, 2272], [2272, 2144, 2208, 2368, 2272, 2240, 2304, 2272, 2176, 2144, 2080, 2048, 2048, 2048, 1984, 1888, 1888], [2112, 1792, 1792, 1728, 1760, 1824, 1888, 1920, 1856, 1536, 1696, 1696, 1728, 1536, 1536, 1760, 1728, 1696, 1856, 1952, 2080], [2240, 2240, 2432, 2368, 2464, 2432, 2400, 2496, 2368, 2304, 2496, 2464, 2496, 2304, 2336, 2304], [2176, 1504]],
      [[2368, 2240, 2304, 2304, 2272, 2496, 2592, 2624, 2656, 2848, 2816, 2528, 2432, 2112, 1952], [1824, 1824, 1728, 1728, 1760, 1952, 1888, 1952, 2016, 1984, 1920, 2112, 1984, 1952, 1920, 1952, 2048, 2048, 1952], [1984, 1920, 1984, 2112, 2048, 1984, 1984, 1856, 1728, 1664, 1536, 1408, 1248, 1280, 1312, 1408, 1472, 1344, 1280, 1152, 1056, 992, 928, 896], [864, 768, 864, 768, 512, 544, 576, 672, 672, 640, 576, 512, 640, 640, 800, 736, 736, 704, 832, 832, 928, 864, 864, 800, 736, 704, 832, 800, 768, 928, 928, 896, 928, 1024, 960, 864, 992, 928, 992, 992, 960, 992, 960, 960, 1088], [1216, 1248, 1152, 992, 992, 1024, 1088, 1056, 992, 928, 896, 960, 992, 1056, 992, 928, 864, 768, 832, 928, 832, 960, 960, 1024, 1120, 1184, 1152, 1184, 1152, 1248, 1216, 1280, 1248, 1248, 1216], [1248, 1376, 1472, 1408, 1440, 1504, 1504, 1504, 1536, 1504, 1472, 1248, 1376, 1408, 1376, 1568, 1600, 1536, 1408, 1440, 1472, 1504, 1536, 1568, 1600], [1632, 1568, 1568, 1472, 1536, 1408, 1504, 1472, 1568, 1664, 1664, 1664, 1600, 1600, 1632, 1600, 1728, 1600, 1664, 1664, 1632, 1632, 1440], [1376, 1440, 1568, 1472]],
      [[1632, 1728, 1728, 1760, 1664, 1632, 1792, 1696, 1504, 1568, 1664, 1632, 1632, 1696, 1632, 1568, 1600, 1664, 1632, 1664, 1856, 1856], [1856, 1760, 1856, 2048, 2080, 2208, 2208, 2144, 2304, 2304, 2528, 2592, 2624, 2656, 2752, 2592], [2848, 3008, 3040, 3040, 2944, 2944, 2976, 2848, 2720, 2624, 2720, 2720, 2688], [2688, 2656, 2720, 2624, 2720, 2720, 2720, 2496, 2688, 2688, 2528, 2848, 2848, 2752], [2752, 2784, 2816, 2752, 2560, 2528, 2656, 2432, 2368, 2272, 2304, 2208, 2208, 2240, 2368], [2336, 2400, 2272, 2208, 2080, 1888, 1920, 1888, 1824, 1888, 1952, 1888, 1824, 1728, 1664, 1888, 1952, 1952, 2080], [2016, 1920, 1888, 1856, 1856, 1792, 1664, 1664, 1664, 1632, 1696, 1664, 1632, 1792, 1888, 1824, 1920, 1920, 1760, 1760, 1792], [1536]],
      [[1792, 1792, 1696, 1696, 1696, 1856, 1792, 1824, 1856, 1760, 1696, 1792, 1536, 1568, 1696, 1856, 1728, 1824, 1856, 1856, 2176], [2080, 2080, 2240, 2080, 1824, 1920, 1984, 2080, 2080, 1856, 1920, 1920, 1984, 1952, 1984, 2144, 2240, 2240], [2240, 2208, 2432, 2400, 2464, 2336, 2304, 2400, 2432, 2112, 1920, 1856, 1888, 1920, 2016, 2080, 2080], [1984, 1920, 1760, 1664, 1760, 1632, 1664, 1536, 1600, 1504, 1504, 1472, 1664, 1696, 1664, 1600, 1536, 1600, 1600, 1632, 1632, 1600, 1632], [1632, 1600, 1792, 1824, 1792, 1824, 1888, 1984, 2080, 2144, 2144, 2048, 2016, 1888, 1984, 2048, 2176, 2240, 2240], [2240, 2304, 2464, 2688, 2752, 2528, 2400, 2272, 2304, 2528, 2528, 2656, 2688, 2624, 2656], [2560, 2656, 2592, 2592, 2528, 2624, 2272, 2464, 2400, 2432, 2336, 2336, 2176, 2176, 2144, 1984]],
      [[1952, 1888, 1984, 2048, 2080, 2176, 2208, 2112, 2240, 2144, 2048, 1824, 1984, 2112, 2144, 2368, 2400, 2304], [2400, 2272, 2144, 2176, 2304, 2208, 2240, 2336, 2464, 2432, 2464, 2496, 2400, 2304, 2144, 2112], [2048, 2304, 2560, 2624, 2528, 2784, 2624, 2560, 2464, 2304, 2240, 2144, 2272, 2464, 2496, 2432], [2336, 2144, 2368, 2176, 2304, 2336, 2432, 2240, 2368, 2272, 2368, 2400, 2624, 2496, 2560, 2528], [2432, 2304, 2336, 2400, 2624, 2528, 2560, 2528, 2304, 2176, 2144, 2208, 2080, 2208, 2304, 2336], [2368, 2304, 2144, 2144, 2240, 2240, 2240, 2272, 2336, 2240, 2240, 2144, 2144, 2016, 1984, 1952, 1888], [1952, 1888, 1952, 1856, 1728, 1792, 1696, 1824, 1792, 1728, 1984, 2016, 1984, 2016, 2240, 2432, 2464, 2208, 512]],
      [[2048, 2048, 2144, 2272, 1984, 2112, 2176, 2176, 2048, 1792, 1792, 1856, 1856, 1824, 1824, 1664, 1760, 1632, 1632, 1600], [1760, 1696, 1632, 1600, 1632, 1568, 1664, 1632, 1664, 1632, 1664, 1888, 1856, 1824, 1920, 1856, 1792, 1600, 1696, 1696, 1600, 1760], [1696, 1728, 1696, 1792, 1824, 1856, 1952, 1888, 1888, 1568, 1536, 1696, 1632, 1536, 1440, 1440, 1472, 1440, 1312, 1504, 1600, 1504, 1504], [1664, 1664, 1632, 1856, 1824, 1728, 1600, 1536, 1600, 1472, 1632, 1440, 1504, 1472, 1664, 1472, 1504, 1440, 1280, 1312, 1248, 1376, 1344, 1472, 1312], [1408, 1440, 1504, 1504, 1440, 1344, 1312, 1440, 1664, 1600, 1632, 1632, 1600, 1696, 1728, 1728, 1632, 1472, 1504, 1408, 1280, 1248, 1152, 1312, 1312, 1216], [1344, 1376, 1472, 1376, 1376, 1344, 1344, 1472, 1504, 1504, 1664, 1632, 1664, 1728, 1664, 1696, 1792, 1824, 1792, 1824, 1888, 1888, 1856, 1920], [2112, 2304, 2272, 2272, 2400, 2304, 2176, 1984, 1888, 1792, 1728, 1920, 2016, 2112, 1984, 2176, 128]]]
      ⟨36013728, 57515822696029796923⟩ = some ⟨38110880, 57575710208589675885⟩ := by decide +kernel
    exact batch_sound h20 hc
  clear h20

  have h22 : Valid ⟨41256608, 57659446939724681943⟩ := by
    have hc : batch oddMasks [[[1888, 1792, 1920, 1984, 2144, 2208, 2304, 2208, 2112, 2080, 2112, 2016, 2048, 2080, 2176, 2112, 2176, 2176], [2208, 2304, 2208, 2112, 2176, 2176, 2080, 2048, 2048, 2112, 2496, 2336, 2464, 2464, 2464, 2784, 2720], [2880, 2880, 2816, 2656, 2560, 2656, 2624, 2624, 2496, 2624, 2592, 2656, 2560, 2592, 2496], [2592, 2720, 2592, 2656, 2752, 2592, 2560, 2720, 2496, 2528, 2656, 2816, 2944, 2912], [2944, 2944, 3008, 3008, 3072, 3072, 2880, 3040, 3136, 3200, 3392, 3648, 3552], [3616, 3680, 3616, 3264, 3424, 3424, 3488, 3648, 3584, 3552, 3488], [3328, 3488, 3328, 3296, 3136, 3168, 3168, 3040, 2528]],
      [[3264, 3456, 3392, 3648, 3360, 3264, 3328, 3264, 3232, 3008, 2752, 2880], [2912, 2976, 3072, 3296, 3360, 3296, 3328, 3424, 3264, 3264, 3616, 3520], [3552, 3296, 3360, 3264, 3328, 3360, 3392, 3360, 3360, 3424, 3328, 3168], [3264, 3040, 3104, 3136, 3200, 3456, 3584, 3584, 3584, 3808, 3648, 3712], [3840, 3424, 3296, 3072, 3040, 3232, 3200, 3200, 3008, 3232, 3040, 3072], [3040, 3040, 2752, 2752, 2784, 2752, 2848, 2880, 3072, 2944, 3136, 2912, 2944], [2880, 2784, 2656, 2752, 2880, 2784, 2816, 2784, 2720, 1088]],
      [[2624, 2624, 2592, 2528, 2592, 2624, 2624, 2528, 2624, 2656, 2560, 2560, 2592, 2528, 2560], [2464, 2400, 2336, 2304, 2656, 2656, 2624, 2720, 2784, 2624, 2784, 2624, 2784, 2880, 2976], [3136, 3264, 3328, 3328, 3072, 2944, 3008, 3232, 3360, 3520, 3488, 3456], [3488, 3488, 3360, 3424, 3392, 3424, 3456, 3616, 3456, 3232, 3584], [3424, 3648, 3808, 3936, 3872, 4032, 3648, 3744, 3488, 3776, 3776], [3808, 3872, 3776, 3808, 3744, 3968, 4032, 4128, 4160, 4192], [4192, 4160, 4384, 4192, 4320, 4448, 320]],
      [[4224, 4320, 4192, 4064, 4160, 4128, 4320, 4448, 4736], [4864, 4768, 4736, 4736, 4608, 4736, 4480, 4448, 4128], [4288, 4128, 4032, 4192, 4256, 4096, 3872, 3744, 3968, 4064], [3968, 4064, 4032, 3840, 3808, 3840, 4000, 3968, 4000, 3936], [3840, 3840, 3840, 3744, 3744, 3712, 3776, 3936, 3872, 3936], [4256, 4032, 4096, 3808, 3808, 3936, 4064, 4192, 4000, 3872], [4096, 4128, 4128, 4224, 4224, 2848]],
      [[4320, 4320, 4512, 4256, 3936, 4096, 4128, 4224, 4128, 4064], [3936, 4096, 4064, 3776, 3936, 4000, 4096, 4288, 4352, 4320], [4384, 4448, 4416, 4352, 4096, 4064, 3936, 4064, 4000, 4224], [4480, 4736, 4896, 5056, 5056, 5376, 5344, 5312], [5504, 5536, 5632, 5344, 5504, 5632, 5376], [5568, 5280, 5184, 5344, 5184, 5248, 5152, 5216], [5376, 5440, 5536]],
      [[5728, 5568, 5440, 5344, 5472, 5568, 5568], [5440, 5280, 5440, 5312, 5280, 5632, 5568, 5504], [5504, 5664, 5984, 6240, 5984, 5856, 5632], [5952, 5888, 5984, 5760, 5696, 5536, 5664], [5600, 5792, 5792, 5760, 5920, 6240, 6432], [6624, 6784, 6688, 6592, 6688, 6496], [6528, 6752, 3968]],
      [[6848, 6656, 6720, 6976, 6400, 6496], [6272, 6304, 6176, 6080, 6208, 6208, 6336], [6208, 6208, 6560, 6560, 6432, 6432, 6560], [6496, 6272, 6016, 6176, 5952, 6144, 6144], [6144, 6112, 6208, 6368, 6048, 5920, 5792], [5792, 5952, 5888, 6144, 6080, 6048, 6016], [5696, 96]],
      [[5568, 5376, 5344, 5344, 5280, 5280, 5312, 5344], [5216, 5312, 5280, 5440, 5504, 5472, 5312, 5248], [5216, 5248, 5152, 4928, 5056, 4928, 5056, 4864], [4800, 4928, 5088, 4864, 4864, 5248, 5472, 5216], [5344, 5440, 5568, 5568, 5312, 5472, 5600, 5472], [5536, 5440, 5664, 5824, 5568, 5312, 5312, 5312], [5376, 2464]],
      [[5216, 5056, 5024, 5120, 5088, 4928, 5088, 5088], [4992, 4896, 4736, 4832, 5088, 5312, 5440, 5696], [5728, 5696, 5664, 5888, 6016, 5824, 6176], [6272, 6368, 6016, 6016, 6272, 6400, 6176], [6400, 6432, 6400, 6560, 6496, 6208, 6208], [5888, 6240, 6112, 6048, 5888, 5856, 5824], [5856, 3616]],
      [[5984, 6080, 5792, 6144, 6016, 6304, 6016], [5952, 6112, 6112, 5984, 6080, 6208, 6048], [5792, 5792, 5824, 5632, 5472, 5312, 5280, 5408], [5248, 5280, 5216, 5152, 5344, 5056, 5056, 4928], [4960, 5024, 5152, 5024, 5152, 5120, 5088, 5120], [4960, 5088, 4832, 5056, 5120, 5184, 5184, 5408], [5536, 4512]],
      [[5952, 5888, 6016, 5856, 6048, 6016, 6016], [6144, 6176, 6464, 6560, 6496, 6432, 6336], [6432, 6304, 6624, 6688, 6752, 6656, 6592], [6784, 6816, 6848, 6624, 6368, 6112, 6016], [5792, 5920, 5760, 5536, 5632, 5664, 5408, 5440], [5536, 5472, 5440, 5504, 5408, 5664, 5696, 256]],
      [[6016, 5760, 5568, 5664, 5792, 5856, 5952], [5760, 5696, 5696, 5472, 5344, 5536, 5280, 5472], [5600, 5600, 5728, 5792, 5984, 5824, 5824], [6048, 5920, 5888, 5888, 5920, 6112, 6176], [5984, 6016, 5952, 6048, 6016, 6272, 6304], [6272, 5824, 5952, 6240, 6304, 5952, 6016], [5920, 3904]]]
      ⟨38110880, 57575710208589675885⟩ = some ⟨41256608, 57659446939724681943⟩ := by decide +kernel
    exact batch_sound h21 hc
  clear h21

  have h23 : Valid ⟨44402336, 57736491885299293806⟩ := by
    have hc : batch oddMasks [[[5632, 5696, 5632, 5760, 5536, 5408, 5600, 5664], [5472, 5376, 5440, 5472, 5504, 5536, 5760, 5888], [5824, 5696, 5792, 5600, 5536, 5504, 5472, 5504], [5632, 5312, 5344, 5152, 5312, 5184, 4960, 4960], [5152, 5344, 5280, 5440, 5504, 5632, 5728, 5568], [5344, 5312, 5376, 5376, 5472, 5536, 5568, 4352]],
      [[5312, 5376, 5120, 5056, 4992, 5408, 5344, 5568], [5632, 5472, 4960, 4992, 4832, 4832, 4800, 4640, 4800], [4608, 4448, 4256, 4224, 4384, 4352, 4128, 3968, 4032, 3840], [3936, 3904, 4192, 4224, 4128, 4224, 4256, 4256, 4224, 4160], [4256, 4320, 4416, 4512, 4608, 4512, 4416, 4480, 4384, 4352], [4384, 4128, 4384, 4384, 4352, 4384, 4416, 4416, 4544, 4544], [3072]],
      [[4544, 4384, 4288, 4544, 4832, 4672, 4704, 4704, 4736], [4896, 4928, 5056, 5280, 5376, 5280, 5280, 5376], [5280, 5120, 4960, 5088, 4928, 4896, 5088, 5152, 5088], [5152, 4928, 4768, 4544, 4480, 4608, 4320, 4192, 4160], [4416, 4448, 4480, 4480, 4288, 4128, 4064, 3968, 3936, 3776], [3712, 3552, 3744, 3712, 3488, 3584, 3744, 3872, 3840, 3840, 3488, 3520], [3584, 2848]],
      [[3520, 3648, 3680, 3648, 3584, 3680, 3488, 3296, 3520, 3520, 3360, 3392], [3520, 3616, 3744, 3616, 3648, 3808, 3648, 3648, 3616, 3680, 3424, 3456], [3360, 3424, 3648, 3744, 3776, 3840, 3968, 4064, 4064, 4000, 3968], [4096, 4128, 4032, 4320, 4064, 3936, 3872, 3968, 4064, 4128, 4288], [4224, 4192, 4192, 4192, 4128, 3968, 3936, 4352, 4512, 4608], [4192, 4480, 4416, 4608, 4768, 4704, 4672, 4768, 4928], [5088, 704]],
      [[5344, 5408, 5408, 5504, 4928, 5184, 5120, 5216], [4928, 5120, 5088, 5088, 5024, 5216, 5344, 5344, 5184], [5088, 5088, 4928, 4832, 4928, 4832, 4640, 4768, 4640], [4832, 4672, 4800, 4832, 4640, 4896, 4672, 4960, 4960], [5152, 5184, 5248, 5216, 5280, 5152, 5344, 5280], [5312, 5408, 5280, 4960, 4960, 4864, 5120, 5152, 3776]],
      [[5024, 4864, 4928, 4864, 4608, 4480, 4640, 4608, 4480], [4768, 4672, 4704, 4832, 4672, 4480, 4576, 4480, 4512], [4800, 5120, 4992, 4992, 4992, 4896, 5024, 4672, 4832], [4672, 4864, 4928, 5088, 4960, 4768, 4960, 4512, 4640], [4640, 4736, 4672, 4576, 4448, 4672, 4608, 4640, 4480, 4640], [4736, 4736, 4672, 4896, 4960, 5312, 5056, 5120, 4640]],
      [[4736, 4864, 4736, 4672, 4800, 4896, 4992, 4960, 4768], [4256, 4448, 4544, 4416, 4320, 4096, 4128, 3904, 4032, 3808], [3904, 3840, 3808, 3904, 3840, 3744, 4000, 4096, 4224, 4064, 3936], [3808, 3776, 3744, 3648, 3648, 3424, 3456, 3424, 3456, 3552, 3712, 3648], [3712, 3616, 3392, 3264, 3264, 3168, 3232, 3328, 3200, 3168, 3360, 3296, 3328], [3296, 3200, 3072, 3072, 2976, 2976, 3104, 3104, 3072, 3136, 2944, 3136, 3296, 3520], [2880]],
      [[3712, 3776, 3680, 3776, 3680, 3776, 3648, 3776, 3488, 3616, 3680, 3584], [3776, 3648, 3456, 3616, 3616, 3200, 3360, 3712, 3904, 4032, 3936, 3808], [3808, 3904, 4032, 3776, 3712, 3616, 3648, 3840, 3840, 3936, 3776, 3808], [3808, 3808, 3680, 3808, 3680, 3744, 3776, 3616, 3520, 3488, 3520, 3360], [3360, 3264, 3392, 3232, 3264, 3232, 3392, 3296, 3296, 3232, 3392, 3328, 3520], [3424, 3328, 3552, 3328, 3104, 3264, 3264, 3232, 3200, 3424, 3424, 3520, 1120]],
      [[3744, 3776, 3936, 3552, 3456, 3424, 3584, 3648, 3872, 3744, 3648, 3712], [3680, 3616, 3648, 3584, 3360, 3648, 3680, 3680, 3808, 3456, 3360, 3520], [3552, 3872, 4064, 3968, 3904, 3904, 3872, 3808, 3840, 3712, 3488, 3744], [3904, 3936, 4032, 4064, 4224, 4128, 4352, 4160, 4032, 4160, 4128], [4160, 4256, 4256, 4224, 4416, 4448, 4512, 4608, 4672, 4736], [4800, 4672, 4768, 4576, 4416, 4512, 4480, 4256, 3392]],
      [[4128, 4160, 4000, 4256, 4096, 4032, 3872, 4000, 3808, 3904, 3872], [3680, 3392, 3264, 3360, 3360, 3392, 3424, 3488, 3456, 3360, 3360, 3232, 3072], [2976, 3104, 3360, 3232, 3168, 3296, 3232, 3168, 3200, 3200, 3296, 3424, 3296, 3360], [2976, 2944, 3008, 3040, 3264, 3232, 3168, 3232, 3360, 3168, 3136, 3168, 3040, 3456], [3232, 3200, 3200, 2912, 2944, 3040, 2880, 2912, 2976, 2784, 2848, 2944, 2976, 3104, 3136], [3200, 3168, 3200, 2976, 3168, 2880, 2816, 3072, 3200, 3360, 3360, 3200, 1984]],
      [[3072, 3072, 3200, 3104, 3008, 2816, 2720, 2720, 2592, 2656, 2592, 2624, 2528, 2400, 2752, 2656], [2496, 2464, 2336, 2336, 2432, 2464, 2624, 2624, 2752, 2816, 2816, 2944, 3072, 3104, 3296, 3456], [3680, 3616, 3744, 3712, 3744, 3776, 3968, 3712, 3808, 3680, 3584, 3584], [3616, 3616, 3488, 3584, 3424, 3200, 3136, 3360, 3424, 3584, 3616, 3616, 3712], [3552, 3680, 3744, 3552, 3616, 3744, 3744, 3776, 3648, 3552, 3264, 3264], [3232, 3296, 3328, 3200, 3136, 3200, 3168, 3104, 2944, 2912, 2880, 2816, 2848, 416]],
      [[3040, 2912, 2848, 2816, 2784, 2880, 2912, 2944, 3040, 3104, 2816, 2848, 2816, 2912, 3008], [3008, 3040, 3072, 2880, 2912, 3072, 3072, 3200, 3232, 3296, 3488, 3232, 3168, 3008], [3008, 2944, 3040, 3008, 2976, 2976, 2976, 2656, 2688, 2816, 2944, 2912, 2624, 2752, 2976], [3040, 3264, 3200, 3424, 3488, 3712, 3808, 3744, 3648, 3584, 3584, 3616, 3616], [3360, 3328, 3360, 3168, 3296, 3296, 3264, 3424, 3200, 3072, 3072, 3072, 3104, 3264], [3296, 3328, 3264, 3232, 3072, 3072, 3104, 3040, 2912, 2944, 2880, 2784, 2912, 640]]]
      ⟨41256608, 57659446939724681943⟩ = some ⟨44402336, 57736491885299293806⟩ := by decide +kernel
    exact batch_sound h22 hc
  clear h22

  have h24 : Valid ⟨47548064, 57808141924813816784⟩ := by
    have hc : batch oddMasks [[[2912, 2880, 2912, 2880, 2976, 3328, 3392, 3232, 3264, 3232, 3104, 3072, 3104, 3008, 3136], [3232, 3200, 3072, 3232, 3264, 3168, 3296, 3232, 3232, 3328, 3232, 3360, 3072, 3040], [2752, 2784, 2784, 2912, 2848, 2976, 2880, 2816, 2848, 2848, 3072, 3008, 3072, 2912, 3072], [3040, 3200, 3008, 2976, 2944, 2976, 2976, 2848, 2944, 2880, 3136, 3200, 3008, 3328, 3296], [3296, 3264, 3392, 3488, 3552, 3552, 3712, 3776, 3776, 3840, 4064, 3904], [3872, 3648, 3520, 3488, 3648, 3776, 3584, 3712, 3808, 3936, 800]],
      [[3680, 3488, 3328, 3328, 3328, 3456, 3648, 3680, 3552, 3936, 3968, 3936, 3936], [4128, 4032, 3808, 3904, 3840, 3872, 4128, 4032, 4064, 4064, 3872], [4256, 4160, 4480, 4576, 4352, 4448, 4256, 4384, 4384, 4352, 4320], [4128, 4128, 4000, 3968, 4096, 4128, 3904, 4032, 3584, 3616, 3648, 3712], [3648, 3456, 3616, 3872, 3904, 3776, 3904, 4032, 3936, 3872, 3712, 3744], [3680, 3776, 3712, 3808, 3808, 3808, 3808, 3680, 672]],
      [[3616, 3712, 3808, 3776, 3616, 3584, 3680, 3776, 3936, 4032, 4000, 4064], [4000, 3872, 3904, 3680, 3744, 4000, 3968, 3712, 3968, 3904, 3744, 3712], [4000, 3872, 3808, 3712, 3648, 3520, 3648, 3808, 3776, 3776, 4064, 4384], [4576, 4576, 4608, 4800, 4864, 4640, 4448, 4448, 4320, 4320], [4288, 4192, 4416, 4448, 4288, 4672, 4352, 4288, 4256, 4352, 4352], [4096, 3968, 3872, 3712, 3712, 3840, 3872, 3744]],
      [[4000, 3872, 3744, 3616, 3680, 3680, 3648, 3648, 3776, 3904, 3968, 3936], [4320, 4160, 4352, 4416, 4448, 4512, 4544, 4288, 4320, 4448, 4448], [4608, 4704, 4832, 4928, 4608, 4672, 4736, 5152, 5088, 5440], [5536, 5088, 5056, 5376, 5600, 5760, 5664, 5824, 5536], [5760, 5536, 5472, 5408, 5664, 5504, 5216, 5248, 5152], [5344, 5408, 5504, 4992]],
      [[5824, 5952, 6016, 6240, 6304, 6176, 6112, 5824], [5760, 5920, 5888, 5824, 6016, 5856, 6144, 6464], [6304, 6080, 5888, 6016, 5824, 5920, 6144, 6336], [6496, 6336, 6432, 6432, 6560, 6368, 6592], [6432, 6400, 6368, 6400, 6336, 6432, 6400], [6336, 6368, 6464, 6304, 1856]],
      [[6432, 6400, 6272, 6208, 6048, 6272, 6528, 6784], [6720, 6912, 6816, 6784, 6464, 6304, 5760], [6048, 6048, 6080, 5984, 5600, 5632, 5984, 5984], [5920, 6080, 6016, 6208, 6176, 6240, 6176, 6592], [6624, 6688, 6688, 6976, 6880, 6816, 6976], [6848, 6880, 6592, 704]],
      [[6400, 6080, 6016, 6272, 6304, 6624, 6496, 6656], [6496, 6496, 6240, 6336, 6528, 6432, 6656], [6464, 6656, 6624, 6464, 6592, 6272, 6304], [6080, 6240, 5984, 5824, 5824, 5952, 5856, 5792], [5824, 5824, 5952, 6176, 5888, 5632, 6048, 6240], [6336, 6112, 6112, 6176, 864]],
      [[6176, 6080, 5888, 5888, 6016, 5856, 5984, 5600], [5408, 5376, 5152, 5312, 5376, 5568, 5536, 5440, 5600], [5632, 5792, 5600, 5600, 5760, 5440, 5504, 5760, 5632], [5728, 5632, 5632, 5504, 5600, 5472, 5600, 5664, 5664], [5568, 5632, 5600, 5344, 5376, 5312, 5184, 5408, 5536], [5440, 5632, 4640]],
      [[5568, 5536, 6080, 6080, 6016, 5632, 5856, 5760], [5920, 5568, 5408, 5440, 5568, 5536, 5472, 5536, 5504], [5504, 5536, 5792, 5824, 5888, 6112, 6176, 6080], [6208, 6176, 5920, 6016, 6240, 6112, 6304, 6144], [6144, 6304, 6336, 6400, 6336, 6048, 5824, 5856], [5920, 5856, 5888, 2720]],
      [[5920, 5760, 5984, 6272, 6144, 6048, 6144, 6240], [6368, 6208, 6368, 6432, 6176, 6208, 6048, 6144], [6048, 6016, 6048, 6240, 6048, 6080, 6528, 6528], [6656, 6560, 6368, 6304, 6240, 6528, 6368, 6336], [6272, 6240, 5920, 6208, 6176, 6176, 6304, 6560], [6432, 6432, 64]],
      [[6336, 6272, 6368, 6464, 5984, 5984, 5952, 5472], [5504, 5376, 5408, 5248, 5408, 5248, 5408, 5696, 5728], [5344, 5664, 5728, 5952, 5856, 5952, 6016, 5952], [5856, 5888, 5984, 6144, 5984, 6304, 6336, 6464], [6368, 6048, 5888, 5760, 5888, 5792, 5728, 5632], [5536, 5856, 6208, 4160]],
      [[5984, 6048, 5920, 6048, 6080, 6272, 6176, 6336], [6208, 6208, 6176, 5920, 5696, 5792, 5888, 5984], [5952, 6208, 6144, 6144, 5920, 6048, 5792, 5920], [6080, 5824, 5888, 5600, 5600, 5504, 5600, 5344, 5696], [5728, 5824, 6016, 6112, 6080, 6080, 5984, 5888], [5920, 6304, 6208]]]
      ⟨44402336, 57736491885299293806⟩ = some ⟨47548064, 57808141924813816784⟩ := by decide +kernel
    exact batch_sound h23 hc
  clear h23

  have h25 : Valid ⟨50693792, 57874845342241642164⟩ := by
    have hc : batch oddMasks [[[6144, 6112, 6048, 6016, 5824, 5984, 5984, 5824], [5920, 5856, 5952, 5760, 5824, 5600, 5920, 5792], [5760, 5536, 5440, 5152, 5056, 5056, 5024, 4992, 5152], [5248, 5280, 5216, 5184, 4960, 4832, 5120, 5088, 5248, 5056], [5216, 4896, 4928, 4992, 4864, 4960, 5120, 4832, 5152, 4960], [4864, 4896, 4672, 4832]],
      [[5024, 4992, 4928, 5248, 5024, 4896, 5088, 5088, 5184, 5408], [5408, 5312, 5600, 5728, 5856, 5728, 5824, 5536, 5472], [5696, 5504, 5536, 5408, 5248, 5408, 5216, 5120, 5088], [5312, 5248, 5152, 5152, 5024, 4704, 4672, 4800, 4864, 4640], [4704, 4800, 4704, 4992, 4832, 5056, 4832, 4672, 4736, 4576], [4416, 4192, 4032, 2464]],
      [[4096, 4032, 3904, 4032, 4128, 4224, 4416, 4288, 4416, 4544, 4512, 4384], [4480, 4544, 4576, 4512, 4544, 4576, 4416, 4448, 4192, 4320, 4320], [4352, 4448, 4480, 4128, 4160, 4032, 4192, 4352, 4320, 4064, 4256, 4224], [3872, 3744, 3648, 3552, 3584, 3616, 3616, 3680, 3424, 3648, 3648, 3488, 3648], [3840, 3808, 3808, 4032, 3968, 3904, 3840, 3808, 3904, 3904, 3840, 3840, 4160], [4224, 4192, 4000, 992]],
      [[4128, 4160, 4224, 4352, 4384, 4320, 4224, 4096, 3936, 3872, 3936, 4000], [4096, 4224, 4256, 4224, 4320, 4416, 4160, 4128, 4128, 4288, 4064, 4000], [3712, 3744, 3552, 3648, 3584, 3712, 3520, 3424, 3616, 3680, 3744, 3776, 3808], [3616, 3616, 3872, 3904, 4000, 4000, 4096, 4224, 4160, 4160, 4512, 4704], [4416, 4224, 4160, 4256, 4288, 4096, 3744, 3744, 3744, 3680, 3616, 3520], [3776, 3872, 3776, 3840, 3072]],
      [[4032, 3968, 4096, 4192, 4128, 4096, 4032, 4096, 4128, 3808, 3744, 3584], [3552, 3392, 3488, 3456, 3712, 3936, 4000, 3904, 3744, 3616, 3776, 3808, 3776], [3776, 3680, 3840, 3776, 3584, 3616, 3648, 3552, 3488, 3488, 3360, 3360, 3360, 3488], [3328, 3168, 3104, 3136, 2720, 2848, 2880, 2752, 2752, 2688, 2592, 2656, 2720, 2656, 2720, 2688, 2848], [2976, 2848, 2880, 2912, 2848, 2848, 2912, 3072, 3200, 3456, 3584, 3744, 3744, 3712, 3648], [3744, 3584, 3360, 3360, 3360, 2016]],
      [[3296, 3232, 3328, 3360, 3424, 3360, 3520, 3520, 3616, 3712, 3552, 3424, 3392, 3392], [3264, 3264, 3392, 3424, 3200, 3296, 3136, 3264, 3456, 3424, 3488, 3424, 3648, 3520, 3360], [3392, 3584, 3680, 3552, 3488, 3392, 3328, 3360, 3520, 3456, 3456, 3520, 3360, 3200], [3136, 3328, 3200, 3072, 3168, 3296, 3136, 2848, 2784, 2944, 3008, 3104, 2976, 3168, 3168, 3072], [3360, 3328, 3392, 3424, 3200, 3200, 3104, 3072, 2976, 3008, 3328, 3264, 3264, 3200, 3392], [3392, 3424, 3264, 3136, 3136, 896]],
      [[3296, 3232, 3136, 3104, 2944, 3136, 3040, 3008, 3104, 3008, 3040, 3104, 3168, 3168, 3104, 3168], [3040, 2880, 2944, 2912, 2976, 2976, 3008, 3232, 3328, 3360, 3424, 3744, 3648, 4000, 3840], [3744, 3904, 3904, 3936, 3936, 3872, 3488, 3552, 3872, 3808, 3648, 3584, 3808], [3552, 3744, 3680, 3680, 3520, 3552, 3552, 3616, 3680, 3424, 3392, 3296, 3200, 3392], [3392, 3296, 3488, 3584, 3552, 3456, 3584, 3392, 3488, 3584, 3616, 3744, 3680, 3520], [3904, 3808, 3744, 3680, 224]],
      [[3840, 3840, 3968, 3968, 3968, 4064, 3872, 3936, 4160, 4032, 4160, 4192, 4192], [4192, 4096, 4320, 4064, 4256, 3968, 4000, 4000, 3968, 3840, 4000, 4320], [4448, 4512, 4672, 4704, 4704, 4672, 4832, 4800, 4928, 4800, 4736], [4704, 4672, 4704, 4672, 4608, 4672, 4832, 4864, 4960, 5088, 5152], [5248, 5376, 5504, 5248, 5440, 5472, 5664, 5536, 5504], [5344, 1856]],
      [[5376, 5216, 5376, 5440, 5440, 5152, 5152, 5312, 5248, 5120], [5312, 5120, 5088, 4960, 5152, 5216, 4960, 4928, 5024, 4960], [5216, 5472, 5344, 5344, 5280, 5216, 5216, 5120, 5312, 5344], [5280, 5152, 5440, 5376, 4960, 4896, 4992, 4960, 4928, 5216], [5376, 5472, 5312, 5344, 5216, 5344, 5344, 5696, 5856], [5568]],
      [[5664, 5792, 5856, 5536, 5600, 5696, 5696, 5536, 5440], [5376, 5376, 5472, 5696, 5824, 5888, 5664, 5472, 5472], [5184, 5248, 5248, 5376, 5376, 5376, 4992, 4896, 5216, 5280], [5024, 4832, 4960, 5280, 5024, 5216, 4896, 5120, 5056, 5184], [5184, 5376, 5312, 5376, 5632, 5664, 5536, 5216, 5312, 5472], [4224]],
      [[5152, 5152, 5152, 4960, 4800, 4928, 4928, 4960, 5088, 4960], [5088, 5088, 5088, 5216, 5152, 5376, 4896, 4672, 4768, 4768], [4640, 4832, 4992, 4960, 4704, 4928, 4992, 5120, 5184, 5280], [5216, 5344, 5248, 5504, 5536, 5472, 5536, 5440, 5120, 5248], [5280, 5248, 5280, 5024, 5120, 5088, 4768, 4832, 4704, 4672], [4640, 4000]],
      [[4704, 4992, 4992, 5056, 5056, 4960, 4928, 4960, 5120, 5120], [5056, 5088, 5152, 5184, 5152, 5088, 5088, 5120, 5248, 5536], [5408, 5312, 5312, 5280, 5504, 5824, 5728, 5696, 5632], [5728, 5824, 5888, 5760, 5600, 5696, 5600, 5728, 5536], [5504, 5632, 5568, 5536, 5408, 5408, 5376, 5408, 5376, 5408], [4864]]]
      ⟨47548064, 57808141924813816784⟩ = some ⟨50693792, 57874845342241642164⟩ := by decide +kernel
    exact batch_sound h24 hc
  clear h24

  have h26 : Valid ⟨53839520, 57937296460105609175⟩ := by
    have hc : batch oddMasks [[[5536, 5568, 5568, 5376, 5344, 4928, 5120, 5248, 5344, 5440], [5696, 5920, 5984, 6016, 5952, 5760, 5856, 5984, 5920], [5696, 5472, 5824, 5728, 5984, 5920, 6240, 6112, 6208], [6144, 6304, 6368, 6304, 6016, 6080, 6272, 5856, 5824], [5952, 6080, 5888, 5920, 5568, 5792, 5536, 5600, 896]],
      [[5344, 5408, 5440, 5248, 5152, 5152, 5088, 5216, 5536, 5344], [5504, 5472, 5120, 4992, 5024, 5056, 5056, 5056, 4672, 4800], [4736, 4544, 4736, 4736, 4896, 4768, 4608, 4608, 4832, 4704, 4864], [5152, 5184, 5344, 5344, 5248, 5120, 4928, 4800, 4832, 4832], [4864, 4864, 4480, 4640, 4704, 4704, 4736, 4800, 4800, 4864, 4608], [3584]],
      [[4832, 4544, 4288, 4640, 4864, 4800, 4896, 4864, 4832, 4928, 4928], [4960, 4960, 4896, 4800, 4544, 4800, 4672, 4448, 4416, 4576, 4448], [4768, 4864, 4704, 4416, 4480, 4608, 4800, 4736, 4800, 5056, 5056], [5056, 5248, 5472, 5632, 5664, 5760, 5600, 5600, 5600, 5632], [5824, 5664, 5440, 5120, 5280, 5344, 4800, 4832, 4640, 3712]],
      [[4768, 4800, 4736, 4800, 4992, 4992, 5120, 5120, 5312, 5344, 5440], [5376, 5056, 5280, 5088, 5184, 5216, 5440, 5792, 5792, 5824], [5696, 5568, 5920, 5888, 5888, 5824, 5856, 5728, 5248], [5536, 5408, 5376, 5248, 5248, 5280, 4992, 5088, 4960, 4704], [4800, 5088, 4864, 4992, 5024, 4704, 4800, 4736, 4768, 4992, 448]],
      [[5088, 5312, 5344, 5280, 5312, 5120, 5280, 5312, 5408, 5504], [5408, 5792, 5792, 5824, 6016, 6176, 6336, 6240, 6656], [6496, 6272, 6176, 6048, 6176, 6400, 6336, 6048, 6080], [6016, 5920, 5984, 6176, 6080, 6016, 6080, 5952, 6176], [6208, 6144, 6144, 6144, 6048, 5984, 6208, 1632]],
      [[6016, 5888, 5984, 5920, 5856, 5920, 5920, 5952, 6016], [5920, 6304, 6464, 6624, 6400, 6304, 6496, 6496], [6144, 6048, 5984, 6176, 5984, 6016, 6112, 6112, 5952], [5664, 5600, 5632, 5920, 6080, 5952, 5856, 5664, 5888], [5632, 5728, 6080, 5888, 5984, 5568, 5760, 5536, 4704]],
      [[5824, 5792, 5600, 5312, 5280, 5312, 4992, 4928, 4992, 5056], [5152, 5184, 5312, 5024, 4960, 5152, 5408, 5344, 5536, 5600], [5536, 5440, 5632, 5792, 5664, 5632, 5696, 5600, 5856, 5632], [5248, 5248, 5408, 5632, 5376, 5568, 5440, 5440, 5472, 5152], [5280, 5152, 5344, 5504, 5376, 5344, 5344, 5152, 3424]],
      [[5120, 5056, 5152, 4928, 5088, 5344, 5408, 5312, 4960, 5088], [4864, 4992, 5056, 4992, 5056, 4896, 4992, 5344, 5280, 5184, 5536], [5568, 5920, 6016, 5504, 5632, 5664, 5600, 5376, 5408, 5504], [5248, 5376, 5248, 5248, 5376, 5568, 5376, 5376, 5344, 5312], [5312, 5376, 5216, 5088, 5344, 5536, 5344, 5792, 1824]],
      [[5472, 5568, 5440, 5472, 5632, 5536, 5792, 5696, 5632, 5504], [5376, 5568, 5376, 5568, 5760, 5760, 5696, 5728, 5696, 5632], [5696, 5536, 5728, 5600, 5856, 5696, 5856, 5504, 5344, 5408], [5312, 5504, 5408, 5408, 5344, 5600, 5856, 5536, 5696, 5312], [5408, 5408, 5216, 5472, 5344, 5408, 5632, 1152]],
      [[5536, 5504, 5504, 5280, 5472, 5696, 5600, 5664, 5824, 5792], [5600, 5408, 5568, 5376, 5440, 5664, 5440, 5632, 5792, 6016], [5984, 6048, 6176, 6080, 5984, 5504, 5472, 5472, 5408], [5504, 5792, 6144, 5536, 5472, 5536, 5632, 5888, 5856, 5856], [5984, 5920, 5888, 6176, 6144, 6432, 4448]],
      [[6368, 6592, 6496, 6112, 6336, 6528, 6496, 6464, 6432], [6144, 5824, 5600, 5728, 5696, 5856, 5792, 5792, 5824], [5952, 6080, 5856, 5664, 5760, 5888, 5664, 5440, 5472, 5440], [5152, 5120, 5184, 5248, 5248, 5280, 5120, 5248, 5152, 4992, 5024], [4800, 5120, 5088, 4960, 4896, 4768, 4768, 3680]],
      [[4576, 4544, 4544, 4544, 4608, 4608, 4352, 4576, 4416, 4256, 4160, 4096], [4032, 3872, 4064, 4256, 4256, 4480, 4384, 4704, 4672, 4928, 5120, 5056], [4864, 4704, 4672, 4640, 4640, 4576, 4448, 4512, 4640, 4864, 4864, 4768], [4896, 4992, 4864, 4704, 4832, 4832, 4704, 4672, 4416, 4640, 4768, 4640], [4576, 4480, 4480, 4928, 4832, 4576, 4512, 4384, 4192, 928]]]
      ⟨50693792, 57874845342241642164⟩ = some ⟨53839520, 57937296460105609175⟩ := by decide +kernel
    exact batch_sound h25 hc
  clear h25

  have h27 : Valid ⟨56985248, 57996052579476206831⟩ := by
    have hc : batch oddMasks [[[4192, 4032, 4032, 4064, 4224, 4192, 4160, 3936, 4096, 4128, 4160, 4192, 4512], [4384, 4544, 4896, 4800, 4736, 4928, 4992, 4672, 4576, 4640, 4384, 4544], [4576, 4704, 4672, 4928, 4896, 4832, 4960, 5152, 5120, 4960, 4928], [4960, 4864, 4704, 4800, 4960, 4672, 4512, 4608, 4960, 4800, 4704, 4768], [4704, 4576, 4736, 4576, 4576, 4704, 4928, 5024, 3264]],
      [[4992, 4864, 4704, 4960, 4992, 4992, 4960, 4896, 4896, 5056, 4992], [5152, 4960, 4960, 4704, 4480, 4480, 4768, 4448, 4544, 4640, 4384, 4160], [4224, 4064, 4064, 4096, 3936, 3872, 3936, 4000, 3968, 3904, 3808, 3680, 3680, 3968], [4000, 4128, 3936, 3936, 4000, 3936, 4096, 4128, 4128, 4032, 3776, 3616, 3808, 4000], [4032, 4128, 4160, 4320, 4544, 4288, 4160, 4128, 3904, 3776]],
      [[4032, 4032, 4064, 4000, 3872, 3488, 3456, 3456, 3392, 3520, 3680, 3392, 3360, 3392, 3200], [3296, 3232, 3136, 3200, 3232, 3488, 3424, 3552, 3424, 3456, 3328, 3168, 3072, 3168, 3072, 3296, 3168], [3136, 3232, 3264, 3392, 3040, 3200, 3040, 3040, 2880, 2848, 2848, 2912, 2976, 3136, 3104, 3264, 3392, 3168], [3456, 3648, 3648, 3584, 3488, 3328, 3520, 3520, 3520, 3648, 3360, 3264, 3264, 3072, 3072, 3168], [3232, 3424, 3488, 3648, 3904, 3744, 3616, 3520, 3488, 3712, 3872, 2016]],
      [[3744, 3968, 4064, 4256, 4224, 4160, 4192, 4160, 4480, 4160, 4384, 4320, 3968], [4288, 4192, 4128, 4128, 3776, 3840, 3680, 3712, 3776, 3744, 3616, 3520, 3680, 3328], [3552, 3680, 3744, 3552, 3520, 3520, 3392, 3264, 3328, 3168, 3168, 3456, 3584, 3680, 3680, 3648], [3648, 3456, 3456, 3424, 3680, 3552, 3648, 3648, 3648, 3456, 3456, 3360, 3392, 3520, 3360, 3456], [3264, 3200, 2880, 2880, 3200, 3296, 3232, 3264, 3008, 2944, 2784, 2880, 2688, 2400, 640]],
      [[2528, 2400, 2432, 2272, 2336, 2208, 2336, 2272, 2176, 2336, 2432, 2432, 2496, 2368, 2432, 2272, 2112, 1952, 1952, 1888, 1792, 1856, 1952, 2080, 2304], [2432, 2432, 2528, 2784, 2880, 2912, 3008, 2912, 2848, 2912, 2880, 2784, 2592, 2848, 2976, 2976, 2944, 2880, 2784, 3008], [3104, 2880, 2976, 2944, 2976, 3008, 2976, 3136, 3296, 3232, 3104, 3200, 3360, 3296, 3168, 3168, 3264, 3232], [3424, 3392, 3616, 3776, 3712, 3840, 3840, 3968, 3968, 3968, 4160, 3936, 4288, 4064], [4128, 4128, 3840, 3648, 3680, 3680, 3808, 3872, 3904, 3840, 1408]],
      [[3680, 3776, 3808, 3744, 3776, 3584, 3456, 3616, 3552, 3360, 3488, 3616, 3392, 3456, 3520, 3520], [3584, 3552, 3648, 3520, 3584, 3808, 3936, 4000, 3968, 3872, 3936, 3936, 3680, 3712, 3712], [3488, 3488, 3616, 3648, 3456, 3360, 3328, 3392, 3232, 3200, 3104, 2976, 3072, 3296, 3296, 3520, 3392], [3392, 3488, 3616, 3712, 3392, 3232, 3360, 3328, 3200, 3520, 3456, 3392, 3392, 3264, 3424, 3136], [3168, 3424, 3232, 3488, 3616, 3488, 3360, 3456, 3296, 3360, 3296]],
      [[3360, 3328, 3488, 3552, 3360, 3424, 3584, 3744, 3616, 3648, 3648, 3648, 3552, 3648, 3648, 3488], [3488, 3552, 3392, 3360, 3520, 3488, 3616, 3520, 3616, 3392, 3360, 3040, 3168, 3296, 3232, 3168], [3040, 3008, 2784, 2848, 2848, 2912, 3040, 3104, 2944, 2656, 2720, 2784, 2592, 2560, 2496, 2560, 2592, 2816, 3008, 2880], [3072, 2912, 2784, 2720, 2688, 2624, 2720, 2624, 2720, 2592, 2688, 2720, 3008, 2880, 2752, 2912, 2816, 3008, 2976, 3040], [3104, 3104, 3104, 3136, 3200, 3040, 3008, 3008, 3040, 2976, 2976, 3072, 1984]],
      [[3200, 3392, 3328, 3392, 3360, 3456, 3328, 3328, 3456, 3648, 3616, 3552, 3712, 3584, 3552, 3520], [3808, 3808, 3712, 3904, 3872, 3904, 3904, 4064, 4256, 4160, 4192, 4352, 4608, 4672], [4288, 4032, 4096, 3840, 3840, 4000, 3936, 3936, 4000, 4160, 4224, 4096, 4000, 4064], [4320, 4256, 4224, 4224, 4224, 4000, 4000, 3840, 4032, 3968, 3936, 3872, 3808, 3904], [3936, 3808, 3840, 3584, 3680, 3904, 3680, 3680, 3808, 2464]],
      [[3424, 3456, 3424, 3488, 3552, 3328, 3328, 3104, 3200, 3328, 3232, 3488, 3552, 3520, 3488, 3648, 3840], [3840, 3904, 3840, 3712, 3744, 3776, 3680, 3808, 3840, 4032, 3680, 3616, 3488, 3520, 3520], [3584, 3552, 3584, 3680, 3680, 3872, 3776, 4128, 4160, 4064, 4256, 4128, 4096, 4256], [4416, 4448, 4512, 4576, 4544, 4576, 4608, 4832, 4896, 4640, 4576, 4736], [4896, 4736, 4992, 5280, 5184, 5504, 5440, 1536]],
      [[5504, 5376, 5248, 5152, 5184, 5312, 5248, 5216, 5376, 5024, 4736], [4640, 4576, 4864, 5056, 4928, 5024, 5056, 5216, 4928, 5056, 4864, 4960], [4928, 4704, 4544, 4672, 4736, 4640, 4768, 4896, 4896, 4768, 4832, 4736], [4736, 4736, 4480, 4608, 4416, 4384, 4448, 4384, 4288, 4352, 4192, 4192, 4128], [3968, 3840, 3840, 3936, 3776, 3744, 3616, 3520, 896]],
      [[3424, 3168, 3520, 3648, 3488, 3424, 3520, 3776, 3872, 3776, 3616, 3840, 3552, 3552, 3584, 3360], [3584, 3520, 3712, 3616, 3488, 3776, 3552, 3424, 3520, 3616, 3616, 3680, 3776, 3936, 3840, 3744], [3552, 3744, 3776, 3712, 3616, 3552, 3904, 4032, 4224, 4160, 4224, 4000, 3936, 3840, 3616], [3648, 3680, 3840, 4000, 4064, 4032, 4064, 4320, 4160, 4224, 4352, 4352, 4448, 4544], [4928, 5024, 5184, 5312, 5280, 5280]],
      [[5280, 5248, 5248, 5760, 5536, 5312, 5152, 5280, 5312, 5600, 5600], [5536, 5728, 5632, 5664, 5760, 5728, 5824, 6016, 5888, 5888], [5856, 5760, 5536, 5504, 5504, 5216, 5088, 5056, 4928, 5024, 5184], [5344, 5312, 5376, 5376, 5536, 5376, 5408, 5472, 5760, 5824, 5664], [5280, 5472, 5216, 5056, 4896, 128]]]
      ⟨53839520, 57937296460105609175⟩ = some ⟨56985248, 57996052579476206831⟩ := by decide +kernel
    exact batch_sound h26 hc
  clear h26

  have h28 : Valid ⟨60130976, 58051447878065440298⟩ := by
    have hc : batch oddMasks [[[4768, 4832, 5152, 5152, 5280, 5376, 5184, 5120, 5120, 5088, 5024], [4992, 4960, 4896, 4928, 4736, 4896, 5152, 5120, 5280, 5312, 5504], [5184, 5152, 5024, 5312, 5408, 5472, 5440, 5632, 5312, 5376, 5472], [5440, 5280, 5280, 5408, 5440, 5312, 5184, 5376, 5152, 5216, 5216], [5088, 5120, 5088, 5280, 5184, 5120, 2304]],
      [[5152, 5664, 5408, 5408, 5408, 5312, 5312, 5344, 5504, 5792, 6080], [6016, 6016, 6208, 6240, 6176, 6272, 6400, 6688, 6688], [6368, 6496, 6432, 6240, 6592, 6528, 6528, 6464, 6272], [6304, 6272, 6240, 6432, 6080, 5952, 5984, 5728, 5824, 5504], [5600, 5728, 5728, 5856, 3904]],
      [[5888, 6208, 5856, 6016, 5952, 6112, 5920, 5984, 6080, 5984], [6016, 6112, 6048, 6080, 6080, 5952, 5888, 5760, 5696, 5600], [5824, 5664, 5568, 5632, 5600, 5632, 5920, 5792, 5856, 5600], [5536, 5408, 5376, 5408, 5376, 5312, 5440, 5280, 5216, 5248, 5312], [4960, 5248, 5216, 5024, 5088, 1376]],
      [[4960, 4960, 4928, 5344, 5152, 5184, 5248, 5088, 5056, 5120, 5056, 5120], [4928, 4736, 4928, 4736, 4448, 4544, 4640, 4832, 4800, 4704, 4736, 4960], [5216, 5056, 4960, 4960, 4768, 4928, 4768, 4800, 4832, 4768, 4736, 4928], [4960, 4704, 4832, 5088, 4864, 4864, 4736, 4704, 4544, 4256, 4352, 4256, 4096], [4512, 4384, 4160, 4224, 4160, 3520]],
      [[4448, 4416, 4320, 4448, 4608, 4640, 4672, 4800, 4864, 4896, 4864, 4928, 4928], [4800, 4896, 5088, 4768, 4640, 4512, 4512, 4672, 4512, 4768, 4800, 4704, 4832], [5120, 4992, 4704, 4608, 4352, 4512, 4576, 4640, 4384, 4384, 4672, 4640, 4640], [4672, 4576, 4512, 4288, 4544, 4384, 4512, 4544, 4576, 4736, 4800, 4896, 4768], [4832, 5152, 4864, 4896, 32]],
      [[4768, 4576, 4192, 4224, 4288, 4384, 4512, 4480, 4320, 4480, 4448, 4416, 4416], [4480, 4736, 4960, 5024, 4768, 4896, 4896, 4736, 4896, 5024, 4896, 4832], [4704, 4768, 4736, 4576, 4704, 4576, 4608, 4448, 4352, 4288, 4576, 4480, 4416], [4480, 4288, 4096, 4320, 4288, 4256, 4416, 4512, 4480, 4544, 4704, 5120, 4960], [4896, 4576, 4544, 4352, 4608, 4736, 1088]],
      [[4800, 4864, 5024, 5120, 4832, 4928, 4896, 5184, 5056, 5088, 4960, 5056], [5152, 5280, 5216, 5312, 5440, 5696, 5344, 5408, 5152, 4992, 4864], [4864, 4768, 4928, 5152, 5120, 4960, 4768, 4640, 4736, 4896, 4928, 5056], [5120, 4960, 5152, 5184, 5440, 5440, 5184, 5152, 5184, 5504, 5248], [5280, 5568, 5536, 5920, 5760, 32]],
      [[6304, 6272, 6400, 6208, 5984, 6048, 6144, 6048, 6208, 6176], [6112, 6144, 6272, 6304, 6304, 6112, 6016, 6272, 6272, 6336], [6240, 5888, 5728, 5536, 5440, 5376, 5600, 5632, 5280, 5248, 5216], [5248, 5216, 5280, 5216, 5312, 5632, 5664, 5920, 5824, 5664, 5376], [5440, 5152, 5216, 864]],
      [[5280, 5504, 5344, 5376, 5600, 5408, 5088, 5088, 5344, 5312, 5152], [4832, 5024, 4960, 4960, 4704, 4896, 4992, 5312, 5248, 5216, 5344, 5088], [4960, 4768, 4768, 4864, 4928, 4832, 4608, 4512, 4640, 4448, 4544, 4352, 4320], [4160, 4032, 4000, 4256, 4384, 4256, 4576, 4640, 4608, 4704, 4608, 4384, 4352, 4480], [4384, 4320, 4448, 4672, 3264]],
      [[4864, 4640, 4448, 4512, 4576, 4512, 4384, 4256, 4064, 4064, 4064, 4000, 3904, 3584], [3552, 3680, 3680, 3904, 4192, 4256, 4160, 4096, 4256, 4160, 4192, 4128, 4352, 4224, 4064], [3904, 4000, 4000, 3840, 3936, 4192, 4000, 4096, 4128, 4192, 3968, 4128, 4288, 4352, 4192], [4352, 4352, 4512, 4512, 4352, 4512, 4576, 4352, 4448, 4224, 4160, 3968, 4160, 3968], [4064, 4160, 3936, 4192, 3360]],
      [[4224, 4416, 4576, 4608, 4832, 4864, 4768, 4544, 4416, 4448, 4416, 4224, 4416], [4352, 4224, 4320, 4384, 4544, 4352, 4384, 4192, 4096, 4320, 4352, 4352, 4384, 4320], [4352, 4416, 4160, 3904, 3872, 3872, 4032, 4160, 3872, 3904, 4032, 4320, 4224, 4288, 4448], [4544, 4480, 4608, 4576, 4448, 4448, 4608, 4512, 4544, 4512, 4544, 4704, 4896], [5056, 5088, 5248, 4992, 1152]],
      [[4960, 4832, 4800, 4800, 4896, 4672, 4800, 4640, 4640, 4832, 4672, 4576, 4608], [4672, 4320, 4448, 4704, 4416, 4320, 4256, 4352, 4512, 4288, 4064, 4000, 3808, 4096], [3936, 4096, 4352, 4480, 4416, 4384, 4448, 4512, 4352, 4448, 4320, 4224, 4192, 4192], [4320, 4256, 4320, 4352, 4448, 4448, 4352, 4320, 4032, 4192, 4160, 4096, 4128, 4128], [4064, 3904, 3648, 3808, 3904, 928]]]
      ⟨56985248, 57996052579476206831⟩ = some ⟨60130976, 58051447878065440298⟩ := by decide +kernel
    exact batch_sound h27 hc
  clear h27

  have h29 : Valid ⟨63276704, 58103876350740756953⟩ := by
    have hc : batch oddMasks [[[3904, 3808, 3872, 3808, 3680, 3872, 3936, 4000, 4096, 4096, 4224, 4192, 4096, 4128, 3936], [3808, 3872, 3936, 3744, 3552, 3680, 4000, 3936, 4096, 4288, 4352, 4384, 4512, 4672, 4576], [4544, 4576, 4576, 4416, 4224, 4160, 4032, 4064, 4032, 3904, 3936, 3968, 4096, 4128, 4224], [4448, 4480, 4384, 4416, 4800, 4640, 4608, 4576, 4352, 4256, 4512, 4576, 4800, 4832], [4704, 4480, 4448, 896]],
      [[4672, 4576, 4864, 5216, 5056, 4864, 4960, 5248, 5216, 5056, 4832, 4672], [4384, 4448, 4512, 4576, 4544, 4544, 4448, 4800, 4800, 4928, 4864, 4832, 4704], [4576, 4544, 4416, 4320, 4448, 4576, 4256, 4448, 4384, 4512, 4192, 4352, 4256, 4160], [4224, 4256, 4288, 4288, 4512, 4320, 4128, 4032, 4256, 4480, 4384, 4608, 5024, 5088], [5088, 5088, 5184, 3840]],
      [[5024, 5056, 4928, 5088, 4992, 5088, 5152, 4992, 5056, 4896, 4640, 4544], [4928, 4704, 4640, 4896, 4768, 4832, 4896, 5216, 5248, 5408, 5344, 5376], [5344, 5408, 5440, 5376, 5248, 5216, 5344, 5280, 5312, 5728, 5600, 5792], [5952, 6176, 6176, 6464, 6272, 6016, 5824, 5984, 5888, 5792], [5984, 5952, 4864]],
      [[5856, 6144, 6048, 6016, 5920, 5824, 5632, 5888, 5920, 5952, 5888], [5824, 5856, 5888, 6304, 6240, 6144, 6240, 6400, 6528, 6304], [6112, 6176, 6208, 6016, 6368, 6144, 5952, 6016, 6016, 5664], [5408, 5472, 5856, 5728, 5760, 5440, 5600, 5504, 5632, 5504, 5056], [4864, 4896, 3936]],
      [[4928, 4736, 4928, 4864, 4736, 4864, 4736, 4896, 4896, 4992, 4896, 4928, 5152], [5056, 4800, 4960, 5024, 4928, 4864, 5056, 5312, 4896, 4960, 4864, 4544, 4416], [4384, 4448, 4416, 4384, 4160, 4160, 3968, 3872, 4064, 3904, 4000, 4128, 3904, 3776, 3904], [3936, 3968, 4064, 4128, 4192, 4128, 4064, 4064, 4096, 3840, 4064, 3744, 3680, 3744, 3712, 3808], [3904, 3584, 2720]],
      [[3680, 4000, 4064, 4128, 4096, 4096, 4256, 4256, 4128, 4128, 4320, 4384, 4288, 4448, 4416], [4256, 4192, 3904, 3840, 3936, 4192, 4256, 4128, 3968, 4064, 4064, 4000, 3936, 3936, 3712], [3648, 3616, 3808, 3776, 3520, 3680, 3616, 3520, 3776, 3648, 3456, 3424, 3552, 3744, 3680, 3584, 3552], [3648, 3552, 3456, 3584, 3424, 3392, 3200, 3392, 3264, 3296, 3360, 3488, 3552, 3584, 3744, 3616, 3616, 3488], [3456, 3360, 3328, 3360, 1312]],
      [[3360, 3520, 3296, 3200, 3200, 3072, 3040, 3296, 3392, 3584, 3488, 3488, 3488, 3488, 3520, 3712, 3712, 3616], [3552, 3424, 3360, 3296, 3232, 3360, 3264, 3264, 3168, 2944, 3072, 3136, 3040, 3136, 2976, 3104, 3104, 3232, 3264], [3232, 3424, 3328, 3392, 3424, 3168, 3104, 3360, 3552, 3456, 3520, 3584, 3552, 3584, 3456, 3616, 3776, 3616], [3648, 3648, 3552, 3328, 3328, 3264, 3328, 3264, 3008, 3200, 3264, 3264, 3296, 3520, 3488, 3520, 3584, 3648], [3616, 3616, 3360, 3584, 2272]],
      [[3520, 3648, 3584, 3456, 3296, 3392, 3296, 3424, 3552, 3552, 3616, 3744, 3744, 3648, 3488, 3456, 3392, 3744], [3776, 3808, 3680, 3584, 3488, 3200, 3200, 3488, 3328, 3296, 3520, 3680, 3648, 3712, 3648, 3712, 3680, 3904], [3872, 3872, 3968, 3968, 4192, 4128, 4192, 4160, 4256, 4320, 4544, 4640, 4896, 4608, 4480], [4352, 4224, 4288, 4192, 4192, 4064, 4064, 3904, 3840, 4256, 4160, 4000, 4032, 3776, 3744], [3680, 3680, 1696]],
      [[3776, 3872, 3712, 3904, 3840, 3680, 3840, 3680, 3552, 3488, 3264, 3456, 3456, 3456, 3520, 3616, 3424], [3552, 3744, 3488, 3488, 3680, 3840, 4000, 4000, 4096, 4160, 3968, 4192, 4192, 4416, 4480, 4512], [4448, 4672, 4736, 4544, 4320, 4096, 4384, 4192, 4160, 3904, 3904, 3936, 4000, 3936, 4192], [4288, 4192, 4160, 4224, 4160, 4128, 4224, 4288, 4224, 4192, 4320, 4224, 4064, 4128, 4096], [4192, 4096, 2176]],
      [[4000, 3904, 3936, 4096, 4064, 4032, 4192, 4064, 4128, 4192, 4256, 3936, 4128, 3808, 3744, 3744], [3744, 3808, 3520, 3392, 3264, 3104, 3072, 3008, 3072, 3072, 3072, 2880, 3072, 3040, 3232, 3232, 3296, 3264, 3488], [3296, 3328, 3136, 3200, 3040, 2912, 3008, 3008, 2976, 2944, 2944, 2912, 2816, 2816, 2720, 3008, 2784, 2912, 3072, 2912, 2944], [3008, 2944, 2976, 2944, 2976, 2848, 2944, 3136, 3008, 2976, 3072, 3328, 3072, 3360, 3072, 3104, 3232, 3488, 3232, 3200], [3360, 3040, 3264, 2016]],
      [[3296, 3296, 3168, 3360, 3328, 3552, 3648, 3552, 3616, 3680, 3712, 3808, 3840, 4000, 3968, 3552, 3552, 3584], [3776, 3968, 3712, 3808, 3712, 3680, 3616, 3456, 3680, 3616, 3520, 3616, 3520, 3584, 3776, 3328, 3456], [3552, 3456, 3424, 3392, 3232, 3456, 3552, 3488, 3872, 3808, 4000, 3936, 3968, 3840, 3744, 3840, 3680], [3744, 3776, 3936, 4000, 3936, 3872, 3808, 3776, 3808, 3776, 3712, 3840, 3808, 3840, 3680, 3488, 3456], [3520, 3584, 2208]],
      [[3680, 3712, 3520, 3616, 3808, 3648, 3456, 3328, 3264, 3392, 3072, 2880, 2816, 2944, 3072, 3104, 3328, 3552, 3712], [3712, 3616, 3712, 3744, 3808, 3648, 3520, 3520, 3488, 3456, 3264, 3392, 3360, 3232, 3296, 3328, 3360, 3200], [3360, 3104, 2976, 3136, 3104, 2912, 3040, 3104, 3008, 3104, 3104, 3296, 3232, 3296, 3296, 3360, 3200, 3232, 3264, 3328], [3424, 3488, 3424, 3552, 3744, 3456, 3616, 3552, 3648, 3552, 3552, 3520, 3680, 3648, 3680, 3680, 3648, 3584], [3904, 3776]]]
      ⟨60130976, 58051447878065440298⟩ = some ⟨63276704, 58103876350740756953⟩ := by decide +kernel
    exact batch_sound h28 hc
  clear h28

  have h30 : Valid ⟨66422432, 58153668488019204237⟩ := by
    have hc : batch oddMasks [[[3552, 3552, 3616, 3808, 4000, 3808, 3616, 3680, 3968, 3776, 3616, 3584, 3232, 3136, 3232, 3392, 3168, 3104], [3072, 2880, 3008, 3072, 2976, 3040, 2976, 3264, 3104, 3200, 3136, 3232, 3392, 3296, 3456, 3456, 3616, 3648, 3680, 3648], [3520, 3552, 3712, 3616, 3520, 3520, 3520, 3744, 3776, 3648, 3968, 4064, 4064, 4064, 3968, 4032, 3936], [4128, 4192, 4128, 4192, 4128, 4064, 4032, 4096, 4064, 3936, 3744, 3616, 3552, 3360, 3488, 3648], [3968, 2592]],
      [[3904, 4032, 4032, 4064, 4128, 4000, 4032, 3968, 4192, 4288, 4352, 4160, 4064, 3936, 4032, 4096], [4160, 4224, 4128, 4096, 3936, 3840, 3872, 3872, 3904, 3904, 3840, 4000, 3904, 3872, 3904, 3904], [3808, 3840, 3840, 4096, 4160, 4192, 4032, 3904, 3776, 3776, 3712, 3616, 3392, 3520, 3616, 3456, 3584], [3776, 3712, 3648, 3744, 3840, 3968, 3776, 4032, 3936, 4000, 4096, 4064, 4064, 3840, 4192, 4416], [4544, 1536]],
      [[4640, 4768, 4864, 4896, 4832, 4672, 4608, 4736, 4992, 4832, 4864, 4704, 4640, 4704], [4672, 4800, 4896, 5184, 5408, 5248, 5152, 5088, 5248, 5312, 5152, 5504, 5344], [5440, 5440, 5312, 5216, 5376, 5344, 5408, 5440, 5440, 5216, 5152, 5056], [5248, 5216, 4928, 4896, 4960, 4832, 4960, 4960, 4928, 4800, 4928, 4864, 4800], [224]],
      [[4960, 4800, 4992, 5120, 5184, 5184, 5152, 5376, 5376, 5760, 5312, 5184, 5184], [5376, 5280, 5408, 5664, 5568, 5568, 5536, 5184, 4928, 4704, 4992, 4960], [5088, 5312, 5280, 5312, 5376, 5344, 5312, 5248, 4960, 4832, 4832, 4704, 4672], [5024, 4928, 4928, 5024, 5056, 5344, 5696, 5600, 5760, 5536, 5472, 5312], [1440]],
      [[5312, 5248, 5408, 5408, 5504, 5440, 5280, 5216, 5248, 5376, 5376, 5344], [5504, 5440, 5472, 5664, 5824, 5824, 5600, 5664, 5792, 5536, 5600, 5536], [5568, 5504, 5568, 5504, 5280, 5248, 5248, 5280, 5344, 4992, 5312, 5408], [5440, 5440, 5376, 5408, 5248, 5184, 5280, 5312, 5056, 5088, 4800, 4672, 3968]],
      [[4544, 4480, 4512, 4448, 4352, 4448, 4320, 4128, 3840, 3936, 4160, 4032, 3904, 3904, 3904, 4000], [3776, 4032, 4096, 4096, 3968, 4128, 4160, 4064, 4288, 4256, 4128, 4192, 4160, 4192, 4000, 3968], [4096, 4128, 4256, 4096, 3776, 3680, 3552, 3616, 3584, 3680, 3616, 3712, 3520, 3232, 3360, 3296, 3168, 3136], [3264, 3328, 3520, 3424, 3328, 3200, 3296, 3232, 3232, 3264, 3168, 3264, 3200, 3296, 3264, 3296, 3520, 3520, 3616, 992]],
      [[3328, 3104, 2848, 2816, 2912, 2848, 3040, 2944, 2688, 2752, 2720, 2880, 2976, 3008, 3040, 3168, 3232, 3424, 3360, 3296, 3552], [3296, 3392, 3200, 3232, 3136, 3168, 3200, 3296, 3296, 3232, 3328, 3328, 3232, 3072, 3296, 3104, 3008, 3008, 3168, 3360], [3424, 3392, 3264, 3168, 3296, 3200, 3232, 3296, 3328, 3328, 3232, 3296, 3328, 3488, 3520, 3648, 3744, 3808, 4032], [4128, 4096, 3808, 3584, 3680, 3712, 3776, 3808, 3776, 3776, 3808, 3456, 3488, 3712, 3744, 3552, 3616], [3552, 1760]],
      [[3488, 3264, 3328, 3232, 3136, 3328, 3392, 3328, 3072, 3136, 3008, 2848, 2752, 3008, 3008, 3072, 3136, 3008, 3008, 3072, 2976], [2976, 2720, 2816, 2816, 2848, 2752, 2720, 2720, 2848, 2752, 2784, 2688, 2560, 2528, 2528, 2496, 2400, 2336, 2720, 2752, 2752, 2752, 2944, 2912], [2976, 2784, 2784, 2560, 2464, 2400, 2464, 2336, 2304, 2208, 2432, 2528, 2624, 2496, 2496, 2656, 2912, 2816, 2912, 3072, 2912, 2880, 2944, 2944], [3040, 2912, 3072, 3168, 2976, 2912, 2848, 2848, 2816, 3008, 2912, 2944, 3072, 3008, 3136, 3264, 3072, 3104, 2976, 3008, 2848, 2528], [2048]],
      [[2304, 2496, 2432, 2400, 2496, 2624, 2496, 2304, 2176, 2048, 1984, 2048, 2016, 2048, 2048, 2176, 2496, 2432, 2688, 2752, 2816, 2848, 3008, 3136, 3072, 2944], [3040, 3136, 3136, 3168, 3200, 3296, 3072, 3200, 3456, 3584, 3904, 3968, 4032, 4064, 4064, 4064, 4064, 4192], [4256, 4128, 3904, 3872, 3872, 3872, 3808, 3744, 3584, 3616, 3616, 3584, 3520, 3520, 3584, 3424, 3552, 3552], [3296, 3584, 3520, 3392, 3488, 3456, 3584, 3328, 3168, 2976, 3168, 3072, 3360, 3104, 3072, 3072, 3008, 2976, 3008, 2944], [1632]],
      [[3424, 3296, 3040, 2912, 3040, 2976, 3008, 2848, 2784, 2528, 2560, 2400, 2464, 2528, 2624, 2720, 2816, 2816, 2720, 2784, 2592, 2688, 2752], [3008, 2944, 3008, 3136, 3008, 2816, 2848, 2656, 2752, 2752, 2688, 2688, 2752, 2688, 2720, 2784, 2848, 2912, 2848, 2816, 2656, 2432, 2528], [2624, 2560, 2688, 2592, 2464, 2464, 2336, 2432, 2528, 2432, 2400, 2464, 2400, 2336, 2400, 2400, 2528, 2496, 2496, 2528, 2656, 2784, 2784, 2720, 2752, 2656], [2784, 2880, 2656, 2752, 2784, 2688, 2816, 2848, 2880, 3008, 2944, 2944, 2880, 2880, 3136, 3072, 3040, 3040, 2560, 2560, 2592, 2848, 2656], [2368]],
      [[2560, 2656, 2688, 2720, 2880, 2880, 2848, 3040, 2944, 2976, 3072, 3168, 3136, 2944, 2912, 2880, 2880, 2880, 2720, 2816, 3040, 2912, 2976], [2944, 3040, 3072, 3104, 3200, 3264, 3328, 3392, 3616, 3456, 3328, 3520, 3712, 3712, 3968, 3552, 3392, 3520, 3456], [3488, 3520, 3744, 3808, 3616, 3776, 3840, 4000, 4096, 4256, 4256, 3904, 4128, 4064, 3936, 3936, 4096], [4224, 4192, 4096, 4192, 4000, 3904, 4096, 4032, 4000, 3968, 3808, 3904, 3744, 3616, 3360, 3392, 2048]],
      [[3584, 3552, 3776, 3872, 4224, 4064, 4192, 4192, 4384, 4512, 4608, 4384, 4288, 4352, 4576, 4320], [4448, 4480, 4672, 4672, 4864, 4768, 4704, 4640, 4320, 4288, 4224, 4224, 4416, 4352, 4160], [4320, 4256, 4544, 4928, 5216, 5248, 5184, 5312, 5280, 5248, 5312, 5216, 4992], [5216, 5344, 5088, 5152, 5440, 5632, 5888, 5856, 5824, 5632, 5600, 2304]]]
      ⟨63276704, 58103876350740756953⟩ = some ⟨66422432, 58153668488019204237⟩ := by decide +kernel
    exact batch_sound h29 hc
  clear h29

  have h31 : Valid ⟨69568160, 58201014277159701363⟩ := by
    have hc : batch oddMasks [[[5568, 5408, 5600, 5568, 5568, 5344, 5472, 5376, 5216, 5280, 5248, 5280], [5312, 5120, 5312, 5472, 5664, 5600, 5568, 5632, 5664, 5504, 5600, 5600], [5440, 5344, 5312, 5280, 5312, 5184, 5088, 5280, 5216, 5504, 5600, 5792, 5792], [5824, 5536, 5664, 5696, 5632, 5536, 5824, 5664, 5888, 5760, 4000]],
      [[6048, 6272, 6208, 5984, 6176, 6112, 5664, 5760, 5856, 5696, 5824], [5728, 5600, 5632, 5632, 5728, 5696, 5696, 5728, 5856, 5664, 5568, 5472], [5472, 5472, 5216, 5152, 5216, 5152, 5152, 5440, 5312, 5504, 5696, 5760, 5728], [5760, 5920, 5888, 5536, 5248, 5152, 5408, 5344, 5344, 5344, 3328]],
      [[5344, 5376, 5248, 5248, 5152, 5120, 5088, 5088, 5088, 5216, 5440, 5280, 5280], [5376, 5280, 5280, 5088, 4896, 4992, 5184, 5408, 5248, 5056, 5216, 5024, 5024], [5184, 5088, 5024, 4992, 5152, 5184, 5376, 5376, 4928, 4960, 4992, 4896, 4736], [4640, 4480, 4640, 4672, 4640, 4704, 4832, 4864, 5088, 4960, 4960, 4736, 4000]],
      [[5344, 5472, 4992, 4960, 4992, 5088, 5056, 4928, 5024, 5440, 5248, 5184, 5120], [5088, 5376, 5696, 5600, 5440, 5600, 5888, 6112, 6048, 5984, 6176, 6080], [5856, 5600, 5824, 5952, 5824, 5696, 5696, 5824, 5824, 5792, 5920, 6112], [6240, 6080, 5984, 6112, 6208, 6080, 6208, 6528, 6496, 352]],
      [[6688, 6528, 6432, 6496, 6496, 6528, 6656, 6464, 6432, 6528, 6432], [6624, 6496, 6624, 6432, 6336, 6752, 6784, 6880, 7136, 6592], [6624, 6720, 6464, 6240, 6304, 6624, 6464, 6272, 6464, 6528, 6656], [6592, 6432, 6560, 6464, 6464, 6720, 6816, 6400]],
      [[6880, 6880, 7168, 7008, 7008, 7104, 6592, 6368, 6560, 6400], [6464, 6592, 6656, 6560, 6464, 6432, 6432, 6400, 6464, 6624, 6528], [6560, 6560, 6464, 6656, 6528, 6624, 6752, 7008, 6752, 6912], [7072, 7072, 7168, 7040, 7360, 7040, 6880, 6112]],
      [[7008, 6976, 7040, 6912, 6848, 6944, 6752, 6656, 7072, 6816], [7232, 6720, 6912, 6816, 7072, 6432, 6624, 6560, 6688, 6784], [6912, 6752, 6592, 6624, 6624, 6624, 6592, 6464, 6176, 6304, 6528], [6432, 6560, 6560, 6656, 6784, 6784, 6688, 6624]],
      [[6784, 6912, 6944, 6752, 6720, 6752, 6784, 6848, 6816, 6464], [6496, 6496, 6432, 6368, 6464, 6432, 6528, 6208, 6080, 6112, 5856], [6144, 6368, 6304, 6336, 6432, 6368, 6304, 6112, 6048, 5664, 6048], [6240, 6336, 6368, 6368, 6624, 6720, 6656, 6656, 4800]],
      [[6464, 6560, 6400, 6016, 5984, 5984, 5856, 6048, 6304, 6176, 6272], [6432, 6208, 6272, 6240, 6400, 6080, 5856, 5920, 6048, 6080, 5792], [5984, 6048, 6304, 6240, 5984, 6144, 5728, 5920, 5952, 6048, 6432, 6208], [6208, 6144, 6048, 6112, 5664, 5504, 5792, 5920, 5952, 416]],
      [[5920, 5792, 5888, 6144, 5696, 5504, 5248, 5376, 4992, 5152, 5280, 5408, 5408], [5280, 5376, 5536, 5696, 5600, 5632, 5888, 5760, 5952, 5728, 5472, 5600], [5472, 5472, 5536, 5184, 5152, 5216, 5280, 5248, 5216, 5088, 5216, 5312, 5600], [5344, 5760, 5792, 5888, 6304, 6240, 5792, 5600, 5536, 1568]],
      [[5536, 5408, 5600, 5664, 5568, 5696, 5696, 5632, 5536, 5408, 5568, 5472, 5280], [5408, 5344, 5440, 5696, 5888, 5632, 5536, 5312, 5216, 5152, 5344, 5408, 5216], [5184, 5152, 5184, 5216, 5184, 5312, 5152, 5312, 5088, 4800, 4832, 4736, 4416, 4448], [4576, 4448, 4288, 4032, 4096, 4128, 4640, 4416, 4448, 4384, 4416, 1600]],
      [[4576, 4480, 4448, 4544, 4544, 4512, 4736, 4864, 4672, 4576, 4896, 4960, 5184, 5120, 5024], [5120, 4960, 5120, 5440, 5472, 5664, 5728, 5888, 5792, 5600, 5312, 5568, 5824], [5984, 5984, 6016, 6016, 6112, 6048, 5888, 5984, 5824, 5984, 6112, 5920], [6048, 5952, 6176, 6176, 6240, 6016, 6400, 4640]]]
      ⟨66422432, 58153668488019204237⟩ = some ⟨69568160, 58201014277159701363⟩ := by decide +kernel
    exact batch_sound h30 hc
  clear h30

  have h32 : Valid ⟨72713888, 58246148179022770092⟩ := by
    have hc : batch oddMasks [[[6720, 6720, 6816, 6720, 6496, 6240, 6304, 6272, 6304, 6336, 6080], [6304, 6400, 6400, 6400, 6592, 6656, 6496, 6976, 6592, 6720, 6912], [6880, 6880, 6816, 6848, 6624, 6784, 6816, 7168, 7168, 7168], [7200, 7136, 7264, 6976, 7008, 6624, 6752, 576]],
      [[7040, 7200, 7200, 7168, 6848, 6688, 6944, 6880, 6688, 6720], [6528, 6432, 6592, 6560, 6496, 6496, 6368, 6656, 6656, 6240, 6240], [6112, 6080, 5792, 5760, 5728, 5920, 5824, 5664, 5984, 5920, 5952, 5632], [5824, 5888, 5760, 5824, 5792, 5952, 5568, 5344, 5184]],
      [[5568, 5856, 5792, 5760, 5728, 5792, 5696, 5696, 5504, 5664, 5600, 5536, 5376], [5568, 5696, 5920, 5856, 6016, 6208, 6080, 5824, 5440, 5152, 5536, 5504], [5792, 5600, 5888, 6112, 6048, 6144, 6048, 5888, 5856, 5824, 6144, 6336], [6336, 6496, 6336, 6432, 6272, 6208, 6080, 3936]],
      [[6240, 6400, 6272, 6304, 6208, 6016, 6208, 6144, 6304, 6368, 6400], [6624, 6656, 6880, 6944, 6752, 6720, 6272, 6624, 6752, 6816, 7136], [7424, 7328, 7136, 6976, 6880, 6976, 6816, 7232, 7360, 7008], [6912, 7200, 7264, 7232, 7072, 7584, 4704]],
      [[7456, 7264, 7008, 6688, 6240, 6208, 6368, 6400, 6208, 6528, 6528], [6496, 6336, 6208, 6176, 6176, 6208, 6464, 6688, 6464, 6400, 6752], [6688, 6336, 6112, 5760, 5792, 5792, 5760, 5600, 5696, 5760, 5568, 5696], [5504, 5696, 5536, 5344, 5504, 5408, 5664, 5696, 3968]],
      [[5824, 5472, 5632, 5536, 5760, 5536, 5440, 5696, 5376, 5408, 5600, 5664, 5888], [5760, 5600, 5760, 5920, 6048, 5888, 5696, 5920, 5696, 5568, 5632, 5760, 5920], [5952, 5824, 5472, 5280, 5184, 5216, 5344, 5440, 5408, 5344, 5440, 5664, 5760], [5632, 5824, 5824, 5504, 5440, 5696, 5824, 3072]],
      [[6080, 6208, 6304, 5888, 5760, 5824, 5600, 5248, 5408, 5504, 5568, 5536, 5376], [5440, 5600, 5632, 5888, 6016, 5824, 5664, 5728, 5664, 5664, 5792, 5856, 5856], [5792, 5760, 5696, 5696, 5728, 5856, 5728, 5632, 5344, 5344, 5408, 5536, 5696], [5344, 5600, 5664, 5600, 5664, 5568, 5440, 1120]],
      [[5472, 5728, 5760, 6016, 5888, 6208, 6304, 6496, 6560, 6848, 6848, 6848], [6752, 6976, 6752, 6592, 6464, 6592, 7040, 6784, 6912, 6752, 6624], [6912, 6848, 6944, 6848, 6688, 6784, 7008, 7168, 7200, 7424, 7360], [7296, 7072, 7072, 7104, 7200]],
      [[7200, 7040, 7008, 7072, 7040, 7104, 6848, 6496, 6400, 6368, 6464], [6464, 6624, 6912, 6656, 6400, 5856, 5440, 5504, 5536, 5472, 5632, 5440], [5568, 5696, 5760, 5888, 5568, 5632, 5888, 6112, 6080, 5888, 5888, 6176], [5920, 6176, 6048, 6080, 6080, 6176, 6112, 2432]],
      [[6304, 6400, 6080, 5952, 6016, 6080, 5728, 5856, 5952, 5824, 5760, 5472], [5632, 5600, 5440, 5664, 5728, 5408, 5664, 5568, 5696, 5856, 6176, 5856, 5824], [6144, 5952, 6144, 6432, 6464, 6400, 6272, 6240, 6336, 6528, 6496, 6432], [6496, 6624, 6400, 6656, 6720, 6656, 1216]],
      [[7104, 6944, 7328, 7584, 7680, 7840, 7808, 7392, 7520, 7488], [7680, 7680, 7712, 7936, 8032, 8160, 8096, 8160, 8160], [8160, 8160, 8160, 8160, 8128, 7872, 8000, 8064, 8032], [8160, 8160, 7904, 7936, 8000, 2944]],
      [[7840, 7648, 7680, 7616, 7648, 7776, 7456, 7552, 7232, 7328], [7392, 7840, 7936, 7744, 8160, 8160, 7904, 8000, 7808], [7552, 7360, 7424, 7424, 7616, 7424, 7136, 7360, 7072, 7168], [7232, 7168, 7008, 7456, 7264, 5760]]]
      ⟨69568160, 58201014277159701363⟩ = some ⟨72713888, 58246148179022770092⟩ := by decide +kernel
    exact batch_sound h31 hc
  clear h31

  have h33 : Valid ⟨75859616, 58289253246662067038⟩ := by
    have hc : batch oddMasks [[[7712, 7616, 7520, 7360, 7520, 7648, 7424, 6912, 6784, 6816], [6752, 6688, 6784, 7104, 7296, 7488, 7328, 7424, 7424, 7744], [7904, 7648, 7552, 7616, 7744, 7616, 7616, 7744, 7808, 7776], [7808, 7968, 7968, 7744, 7904, 384]],
      [[7680, 7904, 8000, 8160, 8128, 7840, 8160, 7968, 8160], [8160, 8160, 8160, 8160, 8160, 8160, 8064, 8160, 8160], [7936, 7840, 7872, 7904, 7680, 7808, 7456, 7232, 6976, 7264], [7360, 7200, 7200, 7136, 7168, 4768]],
      [[7264, 7200, 7200, 7168, 7232, 7328, 7072, 7008, 7136, 7328], [7360, 7520, 7456, 7424, 7552, 7552, 7616, 7424, 7616, 7520], [7584, 7776, 7552, 7424, 7136, 6976, 6848, 6880, 7040, 7104], [6752, 6592, 6816, 6720, 6720, 6816, 2432]],
      [[6720, 6560, 6848, 6784, 6976, 7072, 7040, 6944, 7232, 7360, 7456], [7648, 7616, 7808, 7840, 7648, 7328, 7200, 7392, 7456, 7456], [7392, 7616, 7680, 7744, 7808, 7648, 7904, 8160, 8032, 8160], [8128, 7840, 7872, 7776]],
      [[7968, 7616, 7584, 7616, 7808, 7616, 7616, 7584, 7616, 7712], [7680, 7392, 7584, 7712, 7744, 7616, 7520, 7840, 8032, 7872], [8000, 8032, 8160, 7776, 7648, 7968, 8128, 7968, 7680, 7808], [7840, 7712, 7776, 5920]],
      [[7648, 7424, 7488, 7456, 7392, 7200, 6880, 6496, 6336, 6240, 6208], [6368, 6752, 6752, 6816, 6368, 6560, 6816, 6496, 6592, 6624, 6144, 6496], [6368, 6432, 6304, 6208, 6464, 6784, 6720, 6784, 6528, 6752, 6464, 6304], [6368, 6144, 6208, 6240, 3520]],
      [[6176, 6048, 6048, 6048, 6016, 5824, 5984, 6112, 6112, 6144, 6112, 6144], [6144, 6048, 6400, 6400, 6336, 6304, 6624, 6656, 6240, 6400, 6240, 6112], [6144, 6432, 6784, 6336, 6592, 6272, 6432, 6528, 6080, 5696, 5856, 5984], [5952, 6176, 6080, 5824, 6112, 6272, 1920]],
      [[5984, 5952, 5664, 5376, 5600, 5664, 5568, 5792, 5952, 6208, 6304, 6464, 6368], [6144, 6016, 5792, 5856, 5952, 6112, 6048, 5856, 5760, 5472, 5664, 5728, 5760], [5760, 5856, 5536, 5824, 5856, 5984, 6048, 5824, 5696, 5888, 5920, 6144, 6080], [6080, 6080, 6304, 6432, 6176, 1600]],
      [[6304, 6272, 6240, 6272, 6560, 6368, 6080, 6112, 5760, 5664, 5664, 5728, 5664], [5888, 6272, 6656, 6496, 6304, 6304, 6528, 6528, 6592, 6304, 6496, 6208], [6368, 6432, 6176, 5952, 6368, 6112, 6432, 6240, 5920, 5664, 5408, 5376, 5408], [5440, 5568, 5600, 5632, 5472, 1312]],
      [[5728, 5696, 5888, 5952, 6208, 6048, 6208, 6080, 6176, 5952, 5792, 5952, 5536], [5760, 6080, 5952, 6144, 6048, 6144, 6080, 6176, 6368, 6400, 6336, 6816], [6848, 6784, 6720, 6720, 6816, 6880, 6880, 6848, 6944, 6624, 6752], [6816, 6784, 7072, 6944, 7040, 1152]],
      [[7136, 7040, 6944, 6880, 7040, 7072, 6816, 6848, 7168, 7296, 7616], [7520, 7232, 7616, 7648, 7808, 7520, 7712, 7712, 7648, 7488], [7520, 7520, 7776, 7744, 7840, 7968, 7648, 7264, 7328, 7456], [7200, 7136, 7392, 7232, 3360]],
      [[7168, 6944, 6880, 7040, 6976, 7264, 7168, 7296, 7456, 7488, 7584], [7392, 7200, 7232, 7392, 7392, 7552, 7424, 7296, 7040, 6912, 7360], [7616, 7456, 7360, 7424, 7360, 7808, 7456, 7872, 7808, 7616], [7808, 8096, 8064, 2944]]]
      ⟨72713888, 58246148179022770092⟩ = some ⟨75859616, 58289253246662067038⟩ := by decide +kernel
    exact batch_sound h32 hc
  clear h32

  have h34 : Valid ⟨79005344, 58330455327063772615⟩ := by
    have hc : batch oddMasks [[[7872, 8096, 8160, 8160, 8160, 8160, 8160, 8160, 8160, 8096], [7872, 7936, 8160, 8160, 8160, 8160, 8160, 8160, 8160, 8160], [8160, 8160, 8160, 8160, 8160, 8160, 8160, 8160, 8160, 8160], [8160, 8160, 1952]],
      [[8160, 8160, 8160, 8160, 8160, 8160, 8160, 8160, 8160, 8160], [8160, 8160, 8160, 8160, 7904, 7776, 8160, 8000, 8128, 7808], [7808, 7552, 7552, 7456, 7680, 7712, 7360, 7200, 7232, 7264], [7360, 7392, 7776, 2784]],
      [[8128, 7808, 7776, 7488, 7648, 7744, 7808, 7904, 7744, 7872], [7552, 7520, 7552, 7168, 7200, 7072, 6656, 6688, 6880, 6944, 6816], [7136, 7296, 7360, 7360, 7648, 7456, 7104, 6688, 6848, 6848, 6784], [6656, 6720, 7040, 6912, 320]],
      [[6688, 6848, 6816, 6560, 6336, 6144, 6272, 6336, 6272, 6304, 6464, 6208], [6048, 6240, 5984, 5664, 5888, 5664, 5664, 5472, 5568, 5536, 5888, 5984, 5728], [5824, 5728, 5664, 5920, 6016, 6336, 6336, 6272, 6016, 5984, 6176, 5888, 5952], [6016, 5920, 6176, 6208, 6208, 928]],
      [[6176, 6016, 6112, 5984, 5888, 5888, 6048, 6176, 6368, 6400, 6112, 6336, 6368], [6336, 6560, 6752, 6976, 7040, 7008, 6944, 6880, 6560, 6688, 6880, 6720], [6592, 6528, 6464, 6592, 6656, 6816, 6720, 6528, 6624, 6560, 6752, 6720], [6592, 6752, 6880, 1152]],
      [[7040, 7136, 6976, 6976, 7008, 6848, 7008, 7104, 7104, 7168, 7136], [7200, 6912, 6752, 6432, 6816, 6912, 6624, 6528, 6496, 6720, 6528, 6336], [6528, 6400, 6400, 6848, 6944, 7008, 6976, 6688, 6752, 6720, 6816, 7008], [6880, 6496, 6560, 3360]],
      [[6528, 6720, 6656, 6688, 6368, 6272, 6240, 6240, 6144, 6400, 6208, 6176], [6304, 6240, 6304, 6400, 6592, 6400, 6432, 6400, 6208, 6368, 6304, 6080], [6208, 6688, 6496, 6368, 6368, 6304, 6016, 5984, 6144, 6144, 5952, 5888, 5536], [5600, 5728, 5632, 5632, 5856, 928]],
      [[5664, 5664, 5568, 5440, 5632, 5792, 6080, 6272, 6208, 5984, 6144, 5824, 5920], [6112, 5888, 5952, 6016, 5824, 5984, 5952, 5952, 5824, 5888, 5696, 5664, 5728], [5600, 5664, 5728, 5920, 6016, 5792, 5920, 5888, 6016, 6176, 6176, 6400, 6560], [6368, 6688, 6432, 6240, 5888]],
      [[6496, 6432, 6208, 6336, 6368, 6272, 6048, 6240, 6144, 6240, 6304, 6112, 6016], [6336, 6144, 6528, 6432, 6496, 6272, 6048, 6176, 6336, 6016, 5952, 6176, 6336], [6432, 6656, 6720, 6528, 6560, 6272, 6240, 6304, 6592, 6784, 6720, 6592], [6592, 6304, 6272, 2112]],
      [[6400, 6656, 6592, 6720, 6304, 6336, 6208, 5920, 6080, 6016, 5696, 5600, 5504], [5536, 5760, 5696, 5600, 5632, 5376, 5120, 5120, 5152, 5184, 5248, 5472, 5440, 5248, 5376], [5376, 5536, 5632, 5664, 5312, 5344, 5216, 5216, 4896, 4768, 4672, 4768, 4768, 4736, 4704], [4704, 4672, 4512, 4576, 4512, 1568]],
      [[4608, 4544, 4448, 4192, 4256, 4320, 4640, 4704, 4608, 4576, 4480, 4672, 4736, 4832, 4896, 4960, 5056], [4960, 4928, 4896, 5152, 5408, 5408, 5184, 5472, 5440, 4960, 5120, 5152, 5280, 5120, 4800], [4928, 4768, 4800, 4864, 5056, 5056, 4864, 5088, 5216, 4832, 4928, 4864, 4768, 4768, 4704, 4704], [4672, 5024, 4832, 4896, 5152, 3552]],
      [[5248, 5568, 5504, 5504, 5536, 5248, 5152, 5280, 5344, 5728, 5696, 5792, 5664, 5504, 5248], [5408, 5344, 5248, 5376, 5472, 4960, 4672, 4512, 4704, 4672, 4704, 4832, 4800, 4928, 4896, 4896], [4832, 4736, 4704, 5056, 4672, 4864, 4512, 4576, 4384, 4352, 4736, 4928, 4960, 4960, 5024, 4832, 4736], [5024, 5024, 4704, 4512, 576]]]
      ⟨75859616, 58289253246662067038⟩ = some ⟨79005344, 58330455327063772615⟩ := by decide +kernel
    exact batch_sound h33 hc
  clear h33

  have h35 : Valid ⟨82151072, 58370070557622875725⟩ := by
    have hc : batch oddMasks [[[4480, 4448, 4384, 4576, 4352, 4672, 4864, 4640, 4736, 4640, 4704, 4928, 4864, 4736, 4928, 4864, 4992], [5344, 5152, 5312, 5184, 5600, 5408, 5216, 5120, 5056, 4928, 4960, 5184, 5280, 5152, 4832], [4736, 5056, 5184, 5024, 4928, 5056, 5184, 5120, 5088, 5184, 5120, 5280, 4864, 5088, 5120, 5088], [5216, 5344, 4992, 4864, 3072]],
      [[4928, 4992, 4736, 4640, 4736, 4608, 4544, 4256, 4384, 4320, 4448, 4640, 4384, 4192, 4160, 4320, 4288, 4224], [4224, 4064, 3968, 4256, 4288, 4256, 4128, 4384, 4416, 4480, 4480, 4448, 4416, 4448, 4768, 4800, 4768, 4768], [5216, 5248, 5024, 4768, 4832, 4864, 4832, 4832, 5024, 5120, 4896, 4864, 4864, 4800, 4736, 4704], [4992, 5184, 5088, 4800, 3296]],
      [[4768, 4704, 4896, 4896, 4832, 4832, 4736, 4576, 4448, 4768, 4768, 4960, 4768, 4768, 4608, 4256, 4416], [4640, 4544, 4576, 4480, 4832, 5056, 5216, 5216, 5120, 5280, 5344, 5248, 4992, 5056, 5056, 4960], [4928, 4672, 4704, 4736, 4800, 4896, 4960, 5120, 5216, 5248, 5184, 5248, 4992, 4736, 4608, 4416], [4512, 4608, 4640, 4640, 4864, 800]],
      [[4576, 4736, 4832, 4576, 4736, 4576, 4640, 4480, 4416, 4448, 4544, 4704, 4608, 4320, 4384, 4640, 4832], [4672, 4832, 4704, 4704, 5120, 4960, 4896, 4672, 4448, 4576, 4576, 4608, 4704, 4416, 4256, 4480, 4416], [4480, 4864, 4960, 4832, 4928, 4672, 4864, 4704, 4576, 4224, 4224, 4096, 3904, 3552, 3584, 3488, 3616, 3488, 3520], [3424, 3424, 3328, 3488, 3584, 3648, 3584]],
      [[3744, 3424, 3328, 3456, 3264, 3392, 3360, 3488, 3648, 3776, 3936, 4032, 4064, 4064, 4064, 4032, 3936, 3936, 4352, 4160, 4160], [4128, 4000, 4160, 4000, 3968, 4000, 4032, 3936, 3808, 3904, 3904, 3712, 3552, 3584, 3648, 3520, 3232, 3360, 3552, 3520, 3392], [3456, 3264, 3328, 3328, 3168, 3232, 3328, 3104, 3360, 3584, 3648, 3872, 4000, 4096, 3968, 3904, 4064, 4064, 4224, 4192, 4384, 4352], [4288, 4544, 4608, 4512, 3744]],
      [[4704, 4224, 4512, 4480, 4480, 4480, 4480, 4352, 4320, 4480, 4288, 4288, 3936, 3904, 3904, 4064, 4288, 4224, 4256], [4288, 4576, 4576, 4640, 4736, 4928, 4704, 4544, 4448, 4224, 4352, 4448, 4640, 4992, 4768, 4800, 4704, 4832], [4800, 4736, 4864, 4832, 5024, 4960, 5056, 5088, 4896, 5184, 4864, 4832, 4736, 4512, 4512, 4384, 4576], [4544, 4352, 4576, 1952]],
      [[4864, 4672, 4512, 4544, 4512, 4320, 4416, 4224, 4128, 4160, 4192, 4160, 4160, 4128, 4288, 4320, 4288, 4224, 4288], [4480, 4320, 4352, 4224, 4064, 3968, 4000, 3968, 4096, 4320, 4320, 4256, 4160, 3968, 3936, 4128, 4032, 3936, 4160, 4160], [4256, 4256, 4480, 4640, 4832, 4832, 4704, 4608, 4704, 4864, 4800, 4576, 5024, 4672, 4608, 4768, 4672], [4864, 5024, 4896, 2816]],
      [[4448, 4448, 4960, 4928, 5184, 5376, 5376, 5600, 5504, 5408, 5408, 5376, 5440, 5152, 5408, 5216], [5536, 5152, 5344, 5248, 5184, 5312, 5408, 5504, 5376, 5248, 5376, 5696, 5632, 5696, 5568], [5696, 6048, 6368, 6304, 6784, 6560, 6304, 6272, 6496, 6496, 6592, 6816, 6976], [6816, 7104]],
      [[7072, 7232, 7168, 7296, 7488, 7456, 7360, 7552, 7488, 7744, 7424], [7488, 7232, 7456, 7520, 7392, 7200, 7136, 7104, 7328, 7616, 7584], [7584, 7648, 7456, 7424, 7200, 7104, 6784, 6784, 6880, 6848, 6976, 7072], [6848, 6720, 480]],
      [[7136, 6848, 7072, 7360, 7008, 6944, 6944, 7264, 7392, 7296, 7456, 7648], [7680, 7744, 7776, 7712, 8000, 7840, 7936, 7584, 7616, 7488, 7200], [7232, 7104, 7168, 7200, 6848, 7008, 7008, 7232, 7360, 7328, 7040, 7168], [5504]],
      [[7392, 7616, 7456, 7136, 7136, 7072, 6976, 7328, 7488, 7584, 7232], [7616, 7264, 7136, 7040, 6944, 7232, 7232, 7040, 6944, 6720, 7040, 6912], [6656, 6624, 6656, 6848, 6784, 6752, 6848, 6688, 7040, 7264, 6848, 6880], [6720, 6656, 1344]],
      [[6880, 7040, 7168, 6976, 6848, 6784, 6912, 7200, 7104, 6944, 7104, 7040], [6976, 6976, 6912, 7072, 7392, 7392, 7392, 7808, 7616, 7680, 7680], [7616, 7616, 7456, 7776, 8160, 8128, 7936, 8000, 7552, 7584, 7904], [8128, 3392]]]
      ⟨79005344, 58330455327063772615⟩ = some ⟨82151072, 58370070557622875725⟩ := by decide +kernel
    exact batch_sound h34 hc
  clear h34

  have h36 : Valid ⟨85296800, 58408004683899275081⟩ := by
    have hc : batch oddMasks [[[8000, 7776, 7584, 7584, 7712, 7712, 7104, 7136, 7040, 6880, 6752], [7104, 7136, 6720, 6848, 6656, 6432, 6592, 6368, 6368, 6272, 6272, 6176, 6272], [6368, 6336, 6464, 6528, 6496, 6656, 6720, 6560, 6400, 6464, 6336, 6400, 6304], [6528, 5088]],
      [[6304, 6432, 6400, 6464, 6528, 6816, 6656, 6304, 6368, 6560, 7008, 6496, 6336], [6112, 6176, 6144, 6432, 6176, 6016, 6400, 6336, 6336, 6464, 6240, 6432, 6624], [6560, 6880, 6720, 6816, 6624, 6336, 6048, 6304, 6400, 6432, 6464, 6400, 6528], [6624, 4448]],
      [[6528, 6656, 7008, 7008, 7136, 7232, 7264, 7264, 6944, 7072, 6752, 6464], [6592, 6560, 6464, 6464, 6688, 7008, 7392, 7392, 7200, 7232, 7584, 7680], [7456, 7744, 7840, 8032, 8000, 8128, 7968, 7840, 7808, 7904, 7808], [7744, 288]],
      [[8000, 7808, 7904, 8000, 7936, 7552, 7808, 7936, 7936, 7744, 7776], [8000, 8160, 8160, 8000, 7840, 7584, 7936, 7552, 7488, 7424, 7392], [7296, 7328, 7040, 7072, 7168, 7136, 7200, 7136, 6944, 6944, 6912, 6816], [5216]],
      [[6528, 6368, 6592, 6464, 6368, 6208, 6464, 6112, 6240, 6272, 6016, 6272, 6368], [6336, 6496, 6464, 6752, 6304, 6208, 6240, 6240, 6560, 6368, 6144, 6080, 6176], [6016, 6016, 6144, 6048, 6112, 6016, 5888, 6208, 6048, 6176, 6240, 6112, 6272, 5952], [6272, 5984]],
      [[6112, 5984, 6112, 6016, 5984, 6368, 6336, 6304, 6144, 6304, 6368, 6048, 5888, 5984], [6016, 6112, 6208, 6048, 6144, 6272, 6048, 6112, 6400, 6240, 6240, 6400, 6496, 6464], [6208, 5824, 5568, 5440, 5568, 5280, 5504, 5408, 5440, 5472, 5312, 5408, 5312, 5280, 5120], [5216, 1632]],
      [[5568, 5728, 5856, 5856, 5920, 6144, 6176, 6144, 6240, 6336, 6048, 6112, 5696, 5504], [5888, 6144, 6080, 6080, 6112, 6528, 6464, 6464, 6560, 6592, 6400, 6432, 6592], [6720, 6784, 6464, 6848, 6752, 7072, 7040, 7104, 7584, 7744, 7904, 8128], [8000, 2336]],
      [[7744, 8096, 8160, 7968, 7712, 8000, 8064, 7872, 7584, 7744, 7360], [7296, 7008, 6784, 6720, 6624, 6560, 6592, 6656, 6784, 6912, 6912, 6720, 6752], [6560, 6432, 6496, 6432, 6336, 6240, 6304, 6208, 5952, 6016, 5856, 5824, 5920, 5760], [1184]],
      [[5856, 6048, 6144, 6080, 5728, 5792, 5696, 6112, 5856, 5824, 5984, 6112, 6048, 6240], [6112, 6304, 6240, 5984, 5984, 6144, 6208, 6176, 6208, 6272, 6016, 5952, 5696, 5792], [5952, 5728, 5760, 5696, 5888, 5856, 6112, 6400, 6400, 6272, 6304, 6752, 6816, 7104], [6496]],
      [[6912, 6656, 6624, 6624, 6528, 6464, 6208, 6112, 6240, 6496, 6528, 6208, 6016], [6080, 6080, 6272, 6176, 5888, 5632, 5504, 5728, 5632, 5664, 5664, 5664, 5536, 5440, 5728], [5600, 5504, 5408, 5440, 5760, 5824, 5536, 5600, 5632, 5632, 5664, 5696, 5792, 5824, 5984], [5888, 1056]],
      [[5760, 5664, 5952, 6080, 6304, 5920, 5856, 5664, 5504, 5728, 5568, 5568, 5536, 5600, 5856], [5696, 5792, 5792, 5568, 5504, 5408, 5088, 5216, 5280, 5120, 4928, 5056, 4960, 4800, 4704, 4896], [5120, 5024, 5216, 4928, 5280, 5344, 5248, 5088, 5088, 5088, 5216, 5280, 5152, 5184, 5120, 4704, 4576], [4416, 704]],
      [[4288, 4672, 4224, 4224, 4160, 4000, 4288, 4352, 4608, 4448, 4384, 4416, 4608, 4608, 4928, 4896, 4640, 4640, 4416], [4160, 4288, 4384, 4416, 4544, 4480, 4672, 4640, 4544, 4640, 4448, 4768, 4576, 4512, 4416, 4160, 4320, 4256, 4512], [4480, 4320, 4192, 4352, 4416, 4128, 3936, 4096, 3968, 4032, 4064, 4128, 4256, 4512, 4640, 4416, 4416, 4256, 4096, 4032], [3968, 3904]]]
      ⟨82151072, 58370070557622875725⟩ = some ⟨85296800, 58408004683899275081⟩ := by decide +kernel
    exact batch_sound h35 hc
  clear h35

  have h37 : Valid ⟨88442528, 58444583286649982571⟩ := by
    have hc : batch oddMasks [[[4096, 4096, 4000, 4064, 4160, 4000, 4384, 4544, 4480, 4672, 4960, 4864, 4928, 4928, 4512, 4320, 4384, 4448, 4352], [4608, 4544, 4736, 4640, 4672, 4864, 4928, 5024, 4832, 5120, 5216, 5152, 5536, 5568, 5504, 5312, 5312], [5376, 5248, 5472, 5472, 5216, 5056, 5088, 5152, 5088, 5408, 5600, 5760, 5856, 5952, 5664, 5792], [5184]],
      [[5568, 5440, 5344, 5152, 5184, 5152, 5216, 5312, 5024, 4832, 4960, 4896, 5152, 5120, 5376, 5120, 5056], [5216, 5216, 5408, 5568, 5312, 5312, 5216, 5312, 5312, 5024, 5056, 5024, 4640, 4480, 4544, 4608, 4800], [4896, 5088, 4928, 5024, 4864, 4960, 5056, 5152, 5152, 5120, 5088, 4896, 5024, 5184, 5408, 5280, 5024], [2048]],
      [[4864, 5184, 4992, 5184, 5280, 5216, 5376, 5120, 4992, 5056, 4896, 5184, 5376, 5216, 5408, 5344, 5376], [5536, 5408, 5376, 5504, 5312, 5376, 5184, 5248, 4992, 5184, 5472, 5440, 5216, 5312, 5280, 5312], [5408, 5088, 5120, 4896, 5056, 4960, 5024, 4896, 4960, 4928, 5312, 5376, 5216, 5248, 5120, 5184, 5504], [1632]],
      [[5792, 6080, 5888, 5536, 5536, 5664, 5824, 5664, 5472, 5408, 5472, 5312, 5184, 4896, 5216, 5280], [4960, 4832, 4832, 5152, 5152, 4928, 4864, 5056, 5152, 4992, 4768, 4832, 4608, 4448, 4480, 4640, 4768, 4672], [4704, 4608, 4512, 4480, 4640, 4800, 4928, 4992, 4736, 4704, 5152, 5088, 5088, 4896, 4832, 4768, 4576, 4352], [928]],
      [[4704, 4736, 4576, 4736, 4768, 4736, 4640, 4544, 4768, 4992, 4928, 4896, 4800, 4736, 4640, 4448, 4512, 4800], [5056, 4704, 5152, 4992, 4992, 5248, 5312, 5248, 5216, 5216, 5152, 5344, 5280, 5152, 5056, 5088, 5536], [5760, 5760, 5952, 5888, 5632, 5728, 5536, 5760, 5728, 5632, 5536, 5504, 5408, 5280, 5312, 5024]],
      [[5120, 4960, 5152, 5408, 5600, 5888, 5920, 5952, 5664, 5312, 5472, 5344, 5376, 5472, 5248, 5280], [5504, 5184, 5184, 5312, 5216, 5280, 5248, 5280, 5312, 5120, 5120, 5120, 5088, 5344, 5376, 5088, 5056], [5504, 5504, 5536, 5376, 5664, 5632, 5376, 5504, 5408, 5216, 5280, 5120, 4832, 5056, 5216, 5216], [704]],
      [[5440, 5472, 5568, 5632, 5440, 5664, 5824, 5792, 5440, 5600, 5344, 5248, 5504, 5280, 5248, 5184], [5120, 4896, 4992, 5056, 5184, 5184, 5216, 5120, 5056, 5088, 5120, 5312, 5344, 5600, 5600, 5472, 5472], [5440, 5344, 5440, 5504, 5536, 5792, 5696, 5760, 5664, 5568, 5632, 5344, 5248, 5088, 4768, 3808]],
      [[4800, 4768, 4800, 4864, 4864, 5024, 5088, 4960, 5280, 5088, 5088, 4896, 4896, 5056, 5184, 5472, 5504], [5376, 5312, 5504, 5504, 5472, 5632, 5504, 5312, 5504, 5568, 5344, 5184, 5440, 5568, 5728, 5408], [5472, 5472, 5312, 5472, 5568, 5568, 5344, 5344, 5184, 5440, 5440, 5312, 5216, 5280, 5120, 5184], [3424]],
      [[4928, 4864, 4576, 4352, 4192, 3968, 4064, 4032, 4096, 4192, 4288, 4224, 4192, 4064, 4096, 4192, 4032, 4160, 4224, 4256, 4352], [4256, 4224, 4064, 3936, 4128, 4448, 4160, 4480, 4640, 4576, 4480, 4576, 4544, 4640, 4576, 4640, 4608, 4576, 4512, 4512], [4512, 4608, 4736, 4480, 4416, 4416, 4416, 4448, 4544, 4608, 4704, 4928, 4672, 4704, 4576, 4544, 4512, 4544, 1856]],
      [[4768, 4576, 4608, 4448, 4448, 4160, 4320, 4512, 4544, 4384, 4480, 4576, 4480, 4480, 4064, 4096, 3968, 4064, 4000, 3808], [4064, 4160, 4000, 4096, 3840, 3936, 3744, 3872, 4032, 4000, 3936, 3904, 4096, 4064, 3936, 3872, 3840, 3872, 4032, 4000, 3872, 3840], [3968, 3936, 3872, 4128, 4000, 3936, 4128, 4096, 3968, 3872, 3744, 4160, 4320, 4128, 4288, 4288, 4512, 4448, 4224, 4288, 4416], [1632]],
      [[4224, 4288, 4320, 4384, 4256, 4352, 4416, 4224, 4416, 4160, 4288, 4256, 4256, 4000, 4256, 4352, 4544, 4896, 4704, 4640], [4800, 4768, 4768, 4480, 4608, 4768, 4864, 4992, 4896, 4864, 4832, 4992, 5184, 5472, 5664, 5344, 5440, 5760], [5664, 5600, 5600, 5632, 5600, 5344, 5184, 5152, 5152, 4800, 4672, 4800, 4832, 5216, 5376, 5312, 480]],
      [[5056, 5152, 4896, 4992, 5152, 5152, 5248, 5088, 5376, 5440, 5792, 6176, 6080, 6272, 6336, 6432], [6368, 6176, 6240, 6336, 6528, 6528, 6528, 6336, 6368, 6400, 6400, 6272, 6240, 6464], [6208, 6432, 6368, 6144, 5920, 5984, 5952, 5824, 5920, 6112, 6336, 6496, 6336, 4288]]]
      ⟨85296800, 58408004683899275081⟩ = some ⟨88442528, 58444583286649982571⟩ := by decide +kernel
    exact batch_sound h36 hc
  clear h36

  have h38 : Valid ⟨91588256, 58479754492564155848⟩ := by
    have hc : batch oddMasks [[[6464, 6336, 6368, 6080, 6272, 5888, 6016, 5824, 5856, 5632, 5792, 5376, 5216, 5280, 5152], [5088, 4896, 4832, 4800, 4512, 4256, 4288, 4160, 4416, 4416, 4096, 4544, 4352, 4192, 4096, 3968, 4192, 4320, 4480, 4512], [4576, 4608, 4640, 5120, 4992, 5120, 5056, 5120, 4992, 4928, 4832, 4832, 4928, 5024, 4736, 4576, 4352, 3744]],
      [[4480, 4256, 4608, 4576, 4832, 4960, 4768, 4736, 4768, 4512, 4544, 4512, 4704, 4736, 4608, 4576, 4608, 4608, 4448], [4544, 4640, 4736, 4640, 4800, 4768, 4928, 5152, 5024, 4992, 5056, 5056, 5152, 5472, 5376, 5184, 5248, 5024], [5440, 5536, 5376, 5632, 5632, 5376, 5600, 5504, 5856, 6080, 5856, 6144, 6048, 6016, 4416]],
      [[5760, 5952, 5856, 5824, 5920, 5888, 5760, 5760, 5568, 5408, 5120, 5216, 5248, 5600, 5632, 5408], [5280, 5120, 5216, 5216, 5344, 5568, 5312, 5376, 5408, 5280, 5600, 5792, 5632, 5536, 5280, 5280, 5376], [5344, 5536, 5824, 5952, 6048, 5824, 5728, 6144, 5824, 6080, 5984, 6144, 6016, 4160]],
      [[6112, 6208, 6208, 6304, 6496, 6432, 6464, 6496, 6336, 6272, 6528, 6784, 6432, 6272], [6112, 6112, 6304, 6400, 6304, 6336, 5984, 6080, 5952, 5632, 5632, 5728, 5504, 5472, 5408], [5632, 5792, 5728, 5568, 5696, 5952, 5888, 5280, 5408, 5568, 5632, 5472, 5216, 5376, 5440, 192]],
      [[5248, 5216, 5312, 5088, 4992, 5120, 5152, 5376, 5312, 5120, 5280, 5024, 4544, 4928, 4864, 4960, 4832, 4672], [4768, 4864, 4704, 4704, 4800, 4768, 4640, 4928, 4992, 4896, 5024, 4800, 4736, 4448, 4448, 4384, 4160, 4064, 3936], [3936, 4320, 4416, 4192, 4128, 3968, 4160, 3904, 3808, 3776, 3680, 3520, 3584, 3648, 3776, 3680, 3680, 3392, 3328, 3360, 3392, 3392]],
      [[3296, 3360, 3168, 3200, 3456, 3264, 3072, 2880, 2880, 2816, 2752, 2752, 2688, 2688, 2720, 2656, 2720, 2816, 2688, 2784, 2688, 2528, 2528, 2272, 2336, 2272, 2560, 2752, 2624, 2720, 2720, 2592], [2784, 2976, 2912, 2848, 3168, 3168, 3264, 3200, 3040, 2976, 3104, 3104, 2912, 2944, 2752, 2656, 2880, 2944, 3104, 3040, 3008, 2976, 3040, 3136, 3072, 3136, 3232, 3136, 2976, 2944], [2720, 2688, 2720, 2528, 2496, 2560, 2624, 2720, 2656, 2432, 2624, 2720, 2560, 2400, 2336, 2432, 2432, 2592, 2624, 2656, 2592, 2624, 2592, 2816, 2720, 2688, 2720, 2688, 2720, 2624, 2688, 1472]],
      [[2688, 2976, 3040, 3040, 3136, 3264, 3040, 3104, 3200, 2976, 2944, 2688, 2848, 2720, 2816, 2784, 3168, 3136, 3200, 3328, 3616, 3328, 3136, 3168, 3520, 3456, 3392, 3520, 3296], [3264, 3072, 3104, 3392, 3552, 3360, 3584, 3616, 3520, 3392, 3488, 3488, 3488, 3680, 3712, 3776, 3648, 3744, 3808, 3904, 4032, 4128, 4288, 4288, 4160], [4288, 4352, 4000, 3968, 3968, 3808, 3680, 3648, 3680, 3552, 3680, 3872, 4032, 4160, 4064, 3904, 4032, 3776, 3680, 3840, 2144]],
      [[3968, 3872, 3808, 3936, 4160, 4288, 4320, 4352, 4192, 4288, 4576, 4480, 4480, 4512, 4864, 4768, 4768, 4832, 4896, 4928], [4992, 5056, 4800, 4544, 4416, 4608, 4544, 4448, 4896, 4800, 4608, 4896, 4512, 4416, 4576, 4384, 4256, 4192, 4480, 4704], [4864, 4928, 4832, 4896, 5088, 4928, 5120, 5184, 5152, 4800, 5152, 5312, 5312, 5184, 5152, 5088, 736]],
      [[4768, 4640, 4512, 4480, 4736, 4800, 4960, 4672, 4608, 4544, 4512, 4544, 4352, 4448, 4416, 4320, 4032, 4288, 4768, 4800], [4576, 4608, 4544, 4352, 4352, 4224, 4480, 4032, 3712, 3808, 3936, 3840, 3872, 3968, 4128, 4224, 4288, 4256, 4288, 4384, 4224, 4384], [4512, 4480, 4160, 4128, 4000, 3904, 3968, 4288, 4288, 4320, 4352, 4512, 4576, 4480, 4512, 4384, 4608, 4544, 448]],
      [[4544, 4512, 4512, 4288, 4352, 4544, 4672, 4544, 4800, 4800, 4704, 4256, 4128, 4128, 4256, 4256, 4288, 4224, 4192, 4096, 4288], [4352, 4352, 4320, 4288, 4064, 4256, 4576, 4640, 4800, 5024, 4992, 5376, 5376, 5408, 5600, 5088, 5088, 5152, 4928], [4896, 4672, 4640, 4512, 4480, 4800, 4416, 4512, 4544, 4608, 4640, 4800, 4960, 4832, 4704, 4608, 3456]],
      [[4544, 4480, 4480, 4416, 4352, 4608, 4544, 4288, 4352, 4384, 4096, 4288, 4224, 4096, 4256, 4192, 4416, 4416, 4416, 4416, 4256], [4448, 4224, 4192, 4128, 4160, 4320, 4416, 4576, 4608, 4640, 4672, 4864, 4896, 4864, 4960, 4928, 4992, 4864, 5184, 5152], [5248, 5152, 5248, 5120, 5280, 5472, 5632, 5632, 5600, 5792, 5888, 6080, 5952, 5440]],
      [[5504, 5472, 5472, 5440, 5440, 5280, 5600, 5728, 5824, 5536, 5472, 5504, 5376, 5472, 5472, 5440, 5216], [5376, 5152, 4896, 4960, 4896, 5024, 4992, 5120, 4992, 4992, 4896, 4928, 4864, 4928, 5120, 5344, 5344, 5184], [5056, 4864, 4864, 4864, 4928, 5216, 5184, 5376, 5024, 5088, 5280, 4864, 4800, 4672, 4608, 3200]]]
      ⟨88442528, 58444583286649982571⟩ = some ⟨91588256, 58479754492564155848⟩ := by decide +kernel
    exact batch_sound h37 hc
  clear h37

  have h39 : Valid ⟨94733984, 58513686786528984557⟩ := by
    have hc : batch oddMasks [[[4544, 4576, 4672, 4800, 5120, 5056, 5216, 5024, 5312, 5184, 4832, 4800, 4960, 5120, 5216, 4960, 4864, 5056, 5344], [5536, 5504, 5728, 5696, 5696, 5632, 6048, 6048, 6208, 6144, 5952, 5920, 5824, 5856, 5888, 5824], [5632, 5664, 5568, 5728, 5536, 5440, 5504, 5280, 5024, 5024, 4672, 4704, 4576, 4640, 992]],
      [[4640, 4736, 4768, 4416, 4640, 4576, 4640, 4576, 4544, 4576, 4256, 4320, 4576, 4640, 4480, 4320, 4000, 4032, 3904, 3904, 3840], [4224, 4448, 4768, 4800, 4736, 4928, 5152, 5088, 5184, 4768, 4736, 4960, 4864, 4768, 4864, 4736, 4640, 4448, 4320], [4640, 4768, 4704, 4896, 4800, 4672, 4544, 4640, 4736, 4960, 5056, 4832, 5152, 5088, 4960, 4768, 2112]],
      [[4864, 5088, 4960, 5088, 5216, 5216, 5280, 4992, 4960, 5088, 4800, 4704, 4576, 4768, 4736, 4768, 4768, 4896, 5152], [4928, 5152, 5056, 4960, 4960, 5088, 4896, 4480, 4672, 4768, 4864, 4640, 4672, 4736, 4768, 4448, 4512, 4672, 4704], [4672, 4576, 4768, 4448, 4384, 4448, 4576, 4288, 4352, 4224, 4352, 4064, 4000, 4000, 3968, 3712, 3936, 3936, 544]],
      [[3872, 3904, 4000, 4160, 4288, 4352, 4384, 4288, 4288, 4224, 3872, 3904, 3968, 4000, 4064, 4160, 4064, 4288, 4320, 4224, 4384, 4352], [4448, 4384, 4416, 4320, 4480, 4320, 4384, 4512, 4448, 4352, 4704, 4288, 4288, 4192, 4192, 4000, 3968, 4064, 4096, 4192, 4384], [4448, 4416, 4544, 4576, 4448, 4224, 4288, 4000, 3872, 3616, 3712, 3872, 3904, 3968, 3904, 4128, 4288, 4416, 4032, 1696]],
      [[4352, 4480, 4576, 4480, 4352, 4256, 4352, 4128, 4160, 4128, 4224, 4352, 4352, 4672, 4672, 4896, 4640, 4736, 4640, 4736, 4832], [4704, 4928, 4800, 4832, 5056, 5024, 4960, 4736, 4832, 4640, 4928, 4928, 4736, 4864, 4768, 4736, 4736, 4864, 5088], [5344, 5248, 5248, 5152, 5248, 5440, 5376, 5120, 4768, 4736, 4640, 4768, 4928, 5024, 4928]],
      [[5248, 5248, 5184, 5280, 5600, 5248, 5312, 5184, 5024, 5024, 5024, 4960, 4928, 5056, 4768, 4608, 4640, 4416], [4320, 4160, 4096, 4032, 4032, 4064, 3776, 3808, 3712, 3712, 3680, 3584, 3456, 3456, 3328, 3232, 3328, 3520, 3392, 3424, 3424, 3392, 3200, 3328, 3296, 3296], [3200, 3232, 3328, 3232, 3392, 3456, 3456, 3552, 3392, 3456, 3520, 3776, 3552, 3328, 3264, 3200, 2944, 3040, 3232, 3328, 3296, 3456, 3232, 480]],
      [[3456, 3424, 3488, 3328, 3264, 3520, 3712, 3904, 3840, 3904, 3936, 3840, 3808, 3808, 3808, 3648, 3520, 3456, 3456, 3616, 3744, 3584, 3456, 3520, 3488, 3392], [3584, 3488, 3520, 3488, 3552, 3616, 3424, 3264, 3424, 3008, 3072, 3104, 3072, 3296, 3424, 3392, 3328, 3168, 3168, 3360, 3360, 3232, 3424, 3584, 3488, 3552, 3328, 3424], [3552, 3744, 3904, 4032, 4064, 4000, 4160, 4384, 4256, 4160, 3872, 4032, 4064, 3968, 3808, 3680, 3776, 3840, 2784]],
      [[4032, 3904, 3680, 3584, 3552, 3328, 3552, 3488, 3680, 3552, 3968, 3936, 4064, 4064, 4192, 4160, 4160, 4128, 3776, 3808, 3776, 3808, 4032, 4096], [4256, 4160, 4288, 4320, 4000, 3968, 3936, 3680, 3840, 3968, 3840, 3744, 3808, 3648, 3808, 3840, 3904, 3648, 3648, 3744, 3488, 3424, 3392, 3328], [3392, 3392, 3456, 3392, 3744, 3648, 3456, 3712, 3392, 3456, 3520, 3360, 3552, 3552, 3360, 3584, 3456, 3296, 3392, 3424, 3488, 3328, 1792]],
      [[3328, 3296, 3328, 3232, 3040, 2880, 2816, 2880, 2752, 2624, 2528, 2688, 2848, 2688, 2848, 2976, 2976, 2976, 2848, 2912, 3008, 3040, 3008, 3040, 3072, 3168, 3040, 3200, 3296, 3136, 3008], [2752, 2688, 2720, 2720, 2752, 2592, 2432, 2464, 2368, 2464, 2528, 2400, 2560, 2624, 2944, 2976, 3072, 2976, 2976, 2976, 2976, 3008, 2912, 2912, 2912, 2848, 2880, 2784, 2848, 2752, 2688, 2816, 2688, 2848], [2912, 2912, 2912, 2944, 3008, 2976, 3072, 3264, 3104, 3360, 3296, 3456, 3456, 3520, 3680, 3520, 3616, 3648, 3552, 3680, 3584, 3712, 2624]],
      [[3456, 3232, 3168, 3392, 3424, 3520, 3488, 3456, 3232, 3200, 3232, 3104, 3264, 3200, 3232, 3072, 3136, 3296, 3392, 3296, 3040, 3104, 3168, 3360, 3680, 3904, 3968, 4032], [3968, 3840, 3872, 3840, 3904, 4224, 4192, 4256, 4320, 4352, 4352, 4256, 4512, 4448, 4480, 4736, 4704, 4704, 4448, 4160, 4160, 4096], [3904, 3776, 4160, 3808, 3936, 4160, 4288, 4288, 4224, 4128, 4160, 3904, 3616, 3520, 3552, 3776, 3616, 3648, 3808]],
      [[3936, 3968, 3872, 3968, 4064, 4096, 4000, 4000, 4224, 4064, 3936, 3904, 4096, 4000, 3808, 3680, 3648, 3712, 3904, 3840, 3968, 4096, 4064, 4000], [3744, 3776, 4032, 4160, 3904, 3776, 3968, 3616, 3392, 3424, 3616, 3488, 3456, 3488, 3552, 3648, 3552, 3584, 3424, 3488, 3456, 3616, 3680, 3648, 3488, 3360], [3488, 3552, 3456, 3584, 3488, 3488, 3456, 3456, 3584, 3424, 3456, 3456, 3456, 3520, 3456, 3168, 3200, 3296, 3456, 3456, 3488, 576]],
      [[3680, 3648, 3488, 3680, 3552, 3584, 3680, 3520, 3520, 3776, 3968, 4288, 4160, 3904, 3872, 3808, 3968, 3968, 4096, 3872, 3936, 3904, 3872, 3776, 3584], [3456, 3520, 3424, 3232, 3360, 3264, 3328, 3424, 3424, 3616, 3776, 3840, 3904, 3872, 3648, 3712, 3680, 3776, 3872, 3744, 3744, 3776, 3744, 3808, 3584, 3648], [3840, 3744, 3616, 3552, 3520, 3680, 3584, 3584, 3840, 3744, 3904, 3808, 3744, 3360, 3392, 3264, 3264, 3328, 3392, 3360, 1344]]]
      ⟨91588256, 58479754492564155848⟩ = some ⟨94733984, 58513686786528984557⟩ := by decide +kernel
    exact batch_sound h38 hc
  clear h38

  have h40 : Valid ⟨97879712, 58546506078957384774⟩ := by
    have hc : batch oddMasks [[[3488, 3456, 3552, 3840, 3872, 3648, 3552, 3456, 3648, 3584, 3744, 3776, 3744, 3744, 3552, 3584, 3648, 3616, 3680, 3712, 3808, 3872, 4096, 4096, 4128], [4544, 4544, 4768, 4800, 4800, 4672, 4768, 4704, 4992, 4928, 4864, 5088, 4960, 4896, 5088, 5120, 5216, 5280, 5184], [5216, 5408, 5632, 5920, 5760, 5696, 5760, 5984, 5728, 5824, 5920, 6112, 5984, 1088]],
      [[6112, 5984, 5952, 6144, 6144, 6016, 5632, 5312, 5376, 5568, 5600, 5504, 5472, 5568, 5632, 5504, 5472], [5248, 5184, 5184, 5408, 5440, 5376, 5248, 5024, 5024, 4992, 5152, 5344, 5120, 5056, 5024, 5088, 5024, 5120], [5376, 5440, 5280, 5312, 5344, 5408, 5568, 5536, 5824, 5568, 5632, 5568, 5632, 608]],
      [[5280, 5184, 5216, 5312, 5344, 5344, 5440, 5376, 5440, 5504, 5536, 5760, 5376, 5536, 5280, 5120, 5088, 5184], [5248, 4864, 4608, 4672, 4992, 4992, 5088, 5120, 5216, 5344, 5184, 5120, 5408, 5504, 5600, 5664, 5888, 5952], [5696, 5760, 5856, 5760, 6080, 6400, 6368, 6272, 6112, 6080, 6464, 4512]],
      [[6368, 6400, 6560, 6496, 6304, 6688, 6816, 6496, 6272, 6272, 6464, 6208, 6016, 6144, 6080], [5952, 5856, 5888, 5728, 5792, 5888, 5568, 5728, 5760, 5568, 5632, 5728, 5696, 5728, 5664, 5760, 5472], [5440, 5344, 5216, 5120, 5312, 5152, 4928, 4960, 5184, 5152, 4960, 4832, 4704, 2848]],
      [[5056, 5056, 4992, 5024, 4928, 4864, 4960, 5120, 5248, 5024, 5216, 5408, 5376, 5472, 5344, 5472, 5696, 5760], [5408, 5632, 5664, 6048, 5760, 5984, 5984, 5920, 5952, 5696, 5920, 5824, 5760, 5600, 5888, 5920, 6432], [6560, 6400, 6624, 6496, 6528, 6464, 6048, 6016, 5920, 6080, 5600]],
      [[6016, 5920, 5792, 5728, 5664, 5536, 5440, 5440, 5568, 5536, 5440, 5792, 5824, 5632, 5664, 5664, 5600], [5440, 5248, 5376, 5568, 5952, 6048, 6176, 6144, 5824, 5760, 5408, 5344, 5248, 5088, 4704, 4576, 4672, 4832], [4768, 4576, 4704, 4768, 4832, 4992, 4992, 4896, 5056, 4960, 4928, 4928, 4928, 4928, 224]],
      [[4864, 4800, 4960, 4896, 4896, 4832, 5024, 5024, 4992, 4992, 4832, 4736, 4768, 4832, 4736, 4768, 5024, 5056, 5152, 5120], [5280, 5376, 5472, 5568, 5536, 5344, 5504, 5504, 5216, 4960, 5184, 5216, 5248, 5088, 4864, 4800, 4832, 4960, 5120], [5024, 4768, 4544, 4512, 4224, 4256, 4352, 4384, 4352, 4608, 4448, 4544, 4704, 4544, 1504]],
      [[4992, 4864, 4864, 4768, 4736, 5152, 4928, 4800, 5056, 4992, 5280, 5344, 5472, 5408, 5632, 5536, 5504, 5472, 5632], [5792, 5440, 5728, 5664, 6080, 6048, 5984, 6112, 6144, 5952, 5952, 5952, 5472, 5248, 5376, 5632, 5952], [5728, 5664, 5568, 5664, 5600, 5760, 5760, 5888, 6112, 6016, 6080, 1344]],
      [[6272, 6240, 5920, 5600, 5472, 5632, 5792, 5792, 5728, 5984, 5664, 5312, 5184, 5088, 5184, 5312, 5280], [5088, 5152, 5088, 5280, 5280, 5408, 5696, 5600, 5632, 5920, 5984, 5664, 5632, 6048, 6240, 6304, 6240], [5984, 6080, 6080, 6016, 6144, 6304, 6400, 6240, 6048, 6112, 5952, 3072]],
      [[5984, 6048, 6048, 6304, 6112, 5824, 5888, 5696, 5536, 5632, 5536, 5600, 5568, 5568, 5376, 5504, 5408], [5216, 4832, 4864, 4704, 4448, 4448, 4416, 4224, 4192, 4224, 4352, 4416, 4576, 4672, 4832, 4896, 4928, 4896, 5024, 4832, 4960], [4736, 4864, 4960, 4928, 4864, 4896, 5024, 4992, 4864, 4896, 4736, 4704, 4800, 3296]],
      [[4576, 4416, 4512, 4608, 4736, 4672, 4512, 4640, 4832, 4768, 4864, 4960, 4736, 4896, 5024, 4960, 4832, 4832, 4768, 4640, 4704], [4896, 4832, 5152, 5408, 5344, 5632, 5792, 5472, 5696, 6112, 6144, 6048, 5984, 6112, 6144, 6272, 6528], [6720, 6656, 6848, 6912, 6880, 7104, 6816, 6720, 6816, 3616]],
      [[6976, 6912, 6976, 6624, 6528, 6752, 6784, 7008, 7072, 6336, 6528, 6688, 6496, 6464, 6400], [6464, 6624, 6688, 6816, 6976, 6656, 6656, 6496, 6496, 6560, 6848, 6944, 6784, 6592, 6784], [7136, 7168, 7424, 7296, 7200, 6912, 6688, 6944, 4448]]]
      ⟨94733984, 58513686786528984557⟩ = some ⟨97879712, 58546506078957384774⟩ := by decide +kernel
    exact batch_sound h39 hc
  clear h39

  have h41 : Valid ⟨100000000, 58567952938662386369⟩ := by
    have hc : batch oddMasks [[[6688, 6720, 6432, 6592, 7008, 7168, 7296, 7584, 7904, 7488, 7456, 7680, 7424, 7552], [7488, 7520, 7328, 7136, 6944, 6688, 6496, 6880, 6400, 6144, 6144, 6560, 6560, 6528, 6336], [6688, 6528, 6400, 6016, 6272, 6080, 5984, 5984, 5888, 4160]],
      [[5888, 5984, 5696, 5536, 5408, 5376, 5824, 5600, 5568, 5696, 5760, 5728, 5568, 5824, 5888, 6112, 5920], [6080, 5920, 5856, 6048, 6080, 5888, 6016, 6144, 6368, 6048, 5920, 5984, 5792, 5696, 5760, 5792, 5984], [6016, 5920, 6016, 5984, 6112, 6208, 6368, 6208, 6336, 6304, 1920]],
      [[6016, 5952, 5920, 6048, 6112, 6016, 6208, 6368, 6688, 6528, 6560, 6528, 6464, 6336, 6016, 5888], [6112, 6368, 6432, 6720, 6880, 6848, 7008, 6976, 7104, 6912, 7008, 7040, 7200, 7200, 7072], [6912, 7008, 7040, 7264, 6976, 6976, 7040, 7296, 3104]],
      [[7232, 7168, 6912, 6656, 6816, 6656, 6592, 6432, 6496, 6464, 6528, 6464, 6240, 6624, 6240], [6016, 5632, 5504, 5248, 5312, 5408, 5344, 5280, 5472, 5248, 5408, 5248, 5472, 5600, 5728, 5760, 5664, 5696], [5664, 5600, 5568, 5280, 5600, 5568, 5408, 5280, 5248, 4992, 5024, 4352]],
      [[4896, 4896, 4576, 4800, 4640, 4480, 4288, 4224, 4096, 3968, 4000, 4256, 4224, 3936, 4032, 4128, 4032, 4416, 4256, 4448, 4512, 4736, 4640], [4928, 4864, 5152, 5408, 5440, 5440, 5248, 5440, 5536, 5536, 5408, 5600, 5248, 5152, 5024, 5248, 5120, 4896, 4704], [4704, 4736, 5024, 5184, 5280, 5152, 5120, 5088, 4864, 4768, 5152, 4992, 2208]],
      [[4768, 4704, 4608, 4544, 4416, 4288, 4288, 4160, 4128, 4416, 4384, 4576, 4512, 4384, 4384, 4128, 4192, 4000, 4160, 3936, 3872, 3648, 3552], [3616, 3616, 3744, 3680, 3648, 3520, 3264, 3232, 3296, 3136, 3328, 3296, 3520, 3488, 3680, 3680, 3808, 3808, 4064, 3872, 4000, 4128, 3968, 3712, 3744, 3840, 4000], [4288, 4128, 4128, 4032, 3904, 3680, 3680, 3744, 3712, 3712, 3616, 3616, 3584, 3328, 3232, 3264, 2944, 2816]],
      [[3328, 3328, 3264, 3392, 3264, 3392, 3744, 3904, 3968, 4160, 4064, 4032, 3936, 3968, 4032, 3808, 3936, 3840, 3712, 3744, 3712, 3552, 3584, 3488, 3424, 3520, 3328], [3456, 3680, 3776, 3840, 3648, 3968, 3872, 4000, 4032, 3840, 3744, 3872, 4032, 4288, 4384, 4704, 4800, 5312, 5600, 5472, 5216, 5216, 5312], [5248, 5248, 5024, 4832, 4992, 4864, 4896, 4896, 4928, 4640, 4640, 4576, 3872]],
      [[4608, 4864, 4864, 4928, 4832, 4640, 4576, 4352, 4256, 4352, 4128, 4256, 4096, 4160, 4288, 4480, 4352, 4128, 3936, 3776, 4096, 3968, 4032], [4224, 4064, 4064, 4000, 3840, 3936, 3936, 4064, 4128, 3904, 3776, 3840, 4032, 4128, 4288, 4128, 4128, 4288, 4384, 4480, 4352, 4288, 4096, 4320], [4384, 4480, 4288, 4224, 4256, 4384, 4576, 4256, 4416, 4416, 4448, 4416, 4640, 4736, 1568]],
      [[4960, 4576, 4672, 4800, 4128]]]
      ⟨97879712, 58546506078957384774⟩ = some ⟨100000000, 58567952938662386369⟩ := by decide +kernel
    exact batch_sound h40 hc
  clear h40

  exact h41

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem finalCheck : checkGrid 100000000 58567952938662386369 = true := by decide +kernel

theorem grid (n : ℕ) (hn : 22027 ≤ n) (hN : n ≤ (10:ℕ)^8) :
    Real.log (Real.log (n:ℝ)) + (0.261498:ℝ) - 2964e-9 / Real.log (n:ℝ) ≤
      ∑ x5 ∈ Finset.range n with Nat.Prime x5, (1:ℝ) / (x5:ℝ) := by
  have h : main n ≤ S n := by
    by_cases hlt : n < 100000000
    · exact covered.cover n hn hlt
    · have he : n = 100000000 := by omega
      subst n
      exact (checkGrid_sound (by decide) finalCheck).trans covered.mass
  simpa only [main, S_eq] using h


theorem start_le : 22027 ≤ ⌈Real.exp (10 : ℝ)⌉₊ := by
  have hlog : Real.log (22026 : ℝ) ≤ (9999978981 : ℝ) / 1000000000 := by
    have h := log_le_logUpper 22026 1 (by decide) (by decide)
    have he : logUpper 22026 1 = 9999978981 := by decide +kernel
    simpa [he, scale] using h
  have hlt : (22026 : ℝ) < Real.exp 10 := by
    calc
      (22026 : ℝ) = Real.exp (Real.log 22026) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp 10 := Real.exp_lt_exp.mpr (by linarith)
  by_contra! hn
  have hceil : ⌈Real.exp (10 : ℝ)⌉₊ ≤ 22026 := by omega
  have hc : Real.exp (10 : ℝ) ≤ 22026 := Nat.ceil_le.mp hceil
  exact (not_le_of_gt hlt) hc


end MertensLowerCertificate


theorem Conjectures.Cuts.Task0d103f7613c56f2a65585c63
    : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) := by
  have h₁ := Conjectures.Cuts.Task68e1f26148efbfab14490b00
  dsimp only []
  intro x2 hx hx8
  have hM := h₁.1
  have hmono := h₁.2 x2 hx hx8
  have hlo : ⌈Real.exp (10 : ℝ)⌉₊ ≤ ⌈x2⌉₊ := Nat.ceil_le_ceil hx.le
  have hhi : ⌈x2⌉₊ ≤ (10 : ℕ) ^ (8 : ℕ) := by
    refine Nat.ceil_le.mpr ?_
    exact_mod_cast hx8
  have hgrid := MertensLowerCertificate.grid ⌈x2⌉₊
    (MertensLowerCertificate.start_le.trans hlo) hhi
  linarith
