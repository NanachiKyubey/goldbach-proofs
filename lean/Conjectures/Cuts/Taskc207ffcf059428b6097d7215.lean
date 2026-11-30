import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Chunked binary-exponent certificate for 0.89 * x <= Chebyshev.theta x on [1000, 10000].
-- Interval stepping via Chebyshev.theta_mono and Real.log_two_gt_d9 follows Discussion #6141.

namespace ThetaLower1000To10000

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isPrimeLe10000 (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p ≤ q) || decide (Nat.mod p q ≠ 0))

private theorem smallPrimes_complete : ∀ d ∈ Finset.range 101, Nat.Prime d → d ∈ smallPrimes := by
  intro d hd hdp
  by_cases h2 : d = 2
  · subst h2; decide
  by_cases h3 : d = 3
  · subst h3; decide
  by_cases h5 : d = 5
  · subst h5; decide
  by_cases h7 : d = 7
  · subst h7; decide
  have h2nd : Nat.mod d 2 ≠ 0 :=
    fun h => h2 ((hdp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
  have h3nd : Nat.mod d 3 ≠ 0 :=
    fun h => h3 ((hdp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
  have h5nd : Nat.mod d 5 ≠ 0 :=
    fun h => h5 ((hdp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
  have h7nd : Nat.mod d 7 ≠ 0 :=
    fun h => h7 ((hdp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
  have hcheck : ∀ n ∈ Finset.range 101, 2 ≤ n → Nat.mod n 2 ≠ 0 → Nat.mod n 3 ≠ 0 →
      Nat.mod n 5 ≠ 0 → Nat.mod n 7 ≠ 0 → n ∈ smallPrimes := by
    decide
  exact hcheck d hd hdp.two_le h2nd h3nd h5nd h7nd

private theorem isPrimeLe10000_sound {p : ℕ} (hle : p ≤ 10000) (h : isPrimeLe10000 p = true) : Nat.Prime p := by
  simp only [isPrimeLe10000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨hp2, hdiv⟩
  by_contra hnp
  set d := p.minFac
  have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ p := Nat.minFac_dvd p
  have hd_sq : d * d ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hd_le100 : d ≤ 100 := by nlinarith
  have hd_mem : d ∈ smallPrimes := smallPrimes_complete d (Finset.mem_range.mpr (by omega)) hd_prime
  have hd_two : 2 ≤ d := hd_prime.two_le
  have hd_lt : d < p := by nlinarith
  have hmod : Nat.mod p d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  rcases hdiv d hd_mem with hle_q | hne
  · omega
  · exact hne hmod

private def checkPrimes (prev lim : ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => some (prev, 1)
  | p :: ps =>
    if prev < p && p ≤ lim && isPrimeLe10000 p then
      match checkPrimes p lim ps with
      | some (last, prod) => some (last, p * prod)
      | none => none
    else none

private theorem checkPrimes_sound {prev lim : ℕ} {ps : List ℕ} {last prod : ℕ}
    (hlim : lim ≤ 10000) (h : checkPrimes prev lim ps = some (last, prod)) :
    prev ≤ last ∧ last ≤ max prev lim ∧
    (∀ p ∈ ps, prev < p ∧ p ≤ last ∧ p ≤ lim ∧ Nat.Prime p) ∧
    ps.Nodup ∧ 0 < prod ∧
    Real.log (prod : ℝ) = (ps.map (fun p : ℕ => Real.log (p : ℝ))).sum := by
  induction ps generalizing prev last prod with
  | nil =>
    simp only [checkPrimes, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons p ps ih =>
    simp only [checkPrimes] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hgt, hple⟩, hprb⟩
      have hpr : Nat.Prime p := isPrimeLe10000_sound (le_trans hple hlim) hprb
      cases hrec : checkPrimes p lim ps with
      | none => simp [hrec] at h
      | some res =>
        rcases res with ⟨last1, prod1⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hpl, hlmax, hmem, hnd, hpos, hlog⟩ := ih hrec
        refine ⟨le_trans (le_of_lt hgt) hpl, ?_, ?_, ?_, ?_, ?_⟩
        · omega
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨hgt, hpl, hple, hpr⟩
          · obtain ⟨hq1, hq2, hq3, hq4⟩ := hmem q hq
            exact ⟨lt_trans hgt hq1, hq2, hq3, hq4⟩
        · refine List.nodup_cons.mpr ⟨?_, hnd⟩
          intro hpin
          exact (lt_irrefl p) (hmem p hpin).1
        · exact Nat.mul_pos hpr.pos hpos
        · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
          have hprod_ne : (prod1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
          simp only [List.map_cons, List.sum_cons, Nat.cast_mul]
          rw [Real.log_mul hp_ne hprod_ne, hlog]
    · simp at h

private def chunkPrimes : List (List ℕ × ℕ) → List ℕ
  | [] => []
  | (ps, _) :: rest => ps ++ chunkPrimes rest

private def checkChunks (prev lim : ℕ) : List (List ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => some (prev, 0)
  | (ps, e) :: rest =>
    match checkPrimes prev lim ps with
    | some (last1, prod) =>
      if 2 ^ e ≤ prod then
        match checkChunks last1 lim rest with
        | some (last2, esum) => some (last2, e + esum)
        | none => none
      else none
    | none => none

private theorem checkChunks_sound {prev lim : ℕ} {cs : List (List ℕ × ℕ)} {last esum : ℕ}
    (hlim : lim ≤ 10000) (h : checkChunks prev lim cs = some (last, esum)) :
    prev ≤ last ∧ last ≤ max prev lim ∧
    (∀ p ∈ chunkPrimes cs, prev < p ∧ p ≤ last ∧ p ≤ lim ∧ Nat.Prime p) ∧
    (chunkPrimes cs).Nodup ∧
    (esum : ℝ) * Real.log 2 ≤ ((chunkPrimes cs).map (fun p : ℕ => Real.log (p : ℝ))).sum := by
  induction cs generalizing prev last esum with
  | nil =>
    simp only [checkChunks, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [chunkPrimes]
  | cons hd rest ih =>
    rcases hd with ⟨ps, e⟩
    simp only [checkChunks] at h
    cases hcp : checkPrimes prev lim ps with
    | none => simp [hcp] at h
    | some res1 =>
      rcases res1 with ⟨last1, prod⟩
      simp only [hcp] at h
      split at h
      · rename_i hpow
        cases hcc : checkChunks last1 lim rest with
        | none => simp [hcc] at h
        | some res2 =>
          rcases res2 with ⟨last2, esum2⟩
          simp only [hcc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hpl1, hl1max, hmem1, hnd1, hpos1, hlog1⟩ := checkPrimes_sound hlim hcp
          obtain ⟨hl12, hl2max, hmem2, hnd2, hlog2⟩ := ih hcc
          refine ⟨le_trans hpl1 hl12, ?_, ?_, ?_, ?_⟩
          · omega
          · intro q hq
            simp only [chunkPrimes, List.mem_append] at hq
            rcases hq with hq | hq
            · obtain ⟨a, b, c, d⟩ := hmem1 q hq
              exact ⟨a, le_trans b hl12, c, d⟩
            · obtain ⟨a, b, c, d⟩ := hmem2 q hq
              exact ⟨lt_of_le_of_lt hpl1 a, b, c, d⟩
          · simp only [chunkPrimes]
            refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
            intro a ha b hb hab
            subst hab
            have h1 := (hmem1 a ha).2.1
            have h2 := (hmem2 a hb).1
            omega
          · have hpowR : ((2 : ℝ) ^ e) ≤ (prod : ℝ) := by exact_mod_cast hpow
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
            have he_le : (e : ℝ) * Real.log 2 ≤ (ps.map (fun p : ℕ => Real.log (p : ℝ))).sum := by
              rw [← hlog1, ← Real.log_pow]
              exact Real.log_le_log h2pos hpowR
            simp only [chunkPrimes, List.map_append, List.sum_append, Nat.cast_add]
            linarith
      · simp at h

private def checkSteps (prev curL curE : ℕ) : List (ℕ × List (List ℕ × ℕ)) → Bool
  | [] => decide (10000 < curL)
  | (R, cs) :: rest =>
    if curL ≤ 10000 && curL ≤ R then
      match checkChunks prev curL cs with
      | some (last, esum) =>
        let E2 := curE + esum
        if 890 * R ≤ 693 * E2 then
          checkSteps last R E2 rest
        else false
      | none => false
    else false

private theorem sum_log_list_le_theta {L : ℕ} {acc : List ℕ}
    (hnd : acc.Nodup) (hmem : ∀ p ∈ acc, p ≤ L ∧ Nat.Prime p) :
    (acc.map (fun p : ℕ => Real.log (p : ℝ))).sum ≤ Chebyshev.theta (L : ℝ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  have hlist : (acc.map (fun p : ℕ => Real.log (p : ℝ))).sum = ∑ p ∈ acc.toFinset, Real.log (p : ℝ) := by
    rw [List.sum_toFinset _ hnd]
  rw [hlist]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    rw [List.mem_toFinset] at hp
    obtain ⟨hle, hpr⟩ := hmem p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hle⟩, hpr⟩
  · intro p hp _
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hpr.one_le)

private theorem checkSteps_sound {prev curL curE : ℕ} {steps : List (ℕ × List (List ℕ × ℕ))}
    {acc : List ℕ} (hnd : acc.Nodup) (hmem : ∀ p ∈ acc, p ≤ prev ∧ Nat.Prime p)
    (hprev : prev ≤ curL)
    (hE : (curE : ℝ) * Real.log 2 ≤ (acc.map (fun p : ℕ => Real.log (p : ℝ))).sum)
    (hchk : checkSteps prev curL curE steps = true) :
    ∀ x : ℝ, (curL : ℝ) ≤ x → x ≤ (10000 : ℝ) → 0.89 * x ≤ Chebyshev.theta x := by
  induction steps generalizing prev curL curE acc with
  | nil =>
    simp only [checkSteps, decide_eq_true_eq] at hchk
    intro x hx1 hx2
    have h10000 : (10000 : ℝ) < (curL : ℝ) := by exact_mod_cast hchk
    linarith
  | cons hd rest ih =>
    rcases hd with ⟨R, cs⟩
    simp only [checkSteps] at hchk
    split at hchk
    · rename_i hLR
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hLR
      rcases hLR with ⟨hcur10000, hcurR⟩
      cases hcc : checkChunks prev curL cs with
      | none => simp [hcc] at hchk
      | some res =>
        rcases res with ⟨last, esum⟩
        simp only [hcc] at hchk
        split at hchk
        · rename_i hineq
          obtain ⟨hplast, hlmax, hcmem, hcnd, hclog⟩ := checkChunks_sound hcur10000 hcc
          have hlast_le_curL : last ≤ curL := by omega
          let acc2 := acc ++ chunkPrimes cs
          have hnd2 : acc2.Nodup := by
            refine List.nodup_append.mpr ⟨hnd, hcnd, ?_⟩
            intro a ha b hb hab
            subst hab
            have h1 := (hmem a ha).1
            have h2 := (hcmem a hb).1
            omega
          have hmem2 : ∀ p ∈ acc2, p ≤ last ∧ Nat.Prime p := by
            intro p hp
            simp only [acc2, List.mem_append] at hp
            rcases hp with hp | hp
            · exact ⟨le_trans (hmem p hp).1 hplast, (hmem p hp).2⟩
            · exact ⟨(hcmem p hp).2.1, (hcmem p hp).2.2.2⟩
          have hE2 : ((curE + esum : ℕ) : ℝ) * Real.log 2 ≤
              (acc2.map (fun p : ℕ => Real.log (p : ℝ))).sum := by
            simp only [acc2, List.map_append, List.sum_append, Nat.cast_add]
            linarith
          intro x hx1 hx2
          by_cases hxR : x ≤ (R : ℝ)
          · have htheta_L : ((curE + esum : ℕ) : ℝ) * Real.log 2 ≤ Chebyshev.theta (curL : ℝ) := by
              refine le_trans hE2 (sum_log_list_le_theta hnd2 ?_)
              intro p hp
              exact ⟨le_trans (hmem2 p hp).1 hlast_le_curL, (hmem2 p hp).2⟩
            have htheta_x : Chebyshev.theta (curL : ℝ) ≤ Chebyshev.theta x :=
              Chebyshev.theta_mono hx1
            have hlog2 : (0.693 : ℝ) ≤ Real.log 2 := by
              have h := Real.log_two_gt_d9
              linarith
            have hE2_nn : (0 : ℝ) ≤ ((curE + esum : ℕ) : ℝ) := Nat.cast_nonneg _
            have hstep1 : (0.693 : ℝ) * ((curE + esum : ℕ) : ℝ) ≤ ((curE + esum : ℕ) : ℝ) * Real.log 2 := by
              nlinarith
            have hineqR : (890 : ℝ) * (R : ℝ) ≤ (693 : ℝ) * ((curE + esum : ℕ) : ℝ) := by
              exact_mod_cast hineq
            linarith
          · exact ih hnd2 hmem2 (le_trans hlast_le_curL hcurR) hE2 hchk x (le_of_not_ge hxR) hx2
        · simp at hchk
    · simp at hchk

private def certData : List (ℕ × List (List ℕ × ℕ)) := [
  (1068, [
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29], 32),
    ([31, 37, 41, 43, 47, 53, 59, 61, 67, 71], 56),
    ([73, 79, 83, 89, 97, 101, 103, 107, 109, 113], 65),
    ([127, 131, 137, 139, 149, 151, 157, 163, 167, 173], 72),
    ([179, 181, 191, 193, 197, 199, 211, 223, 227, 229], 76),
    ([233, 239, 241, 251, 257, 263, 269, 271, 277, 281], 80),
    ([283, 293, 307, 311, 313, 317, 331, 337, 347, 349], 83),
    ([353, 359, 367, 373, 379, 383, 389, 397, 401, 409], 85),
    ([419, 421, 431, 433, 439, 443, 449, 457, 461, 463], 87),
    ([467, 479, 487, 491, 499, 503, 509, 521, 523, 541], 89),
    ([547, 557, 563, 569, 571, 577, 587, 593, 599, 601], 91),
    ([607, 613, 617, 619, 631, 641, 643, 647, 653, 659], 93),
    ([661, 673, 677, 683, 691, 701, 709, 719, 727, 733], 94),
    ([739, 743, 751, 757, 761, 769, 773, 787, 797, 809], 95),
    ([811, 821, 823, 827, 829, 839, 853, 857, 859, 863], 97),
    ([877, 881, 883, 887, 907, 911, 919, 929, 937, 941], 98),
    ([947, 953, 967, 971, 977, 983, 991, 997], 79)
  ]),
  (1153, [
    ([1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061], 100),
    ([1063], 10)
  ]),
  (1248, [
    ([1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129], 101),
    ([1151, 1153], 20)
  ]),
  (1343, [
    ([1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229], 102),
    ([1231, 1237], 20)
  ]),
  (1455, [
    ([1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303], 103),
    ([1307, 1319, 1321, 1327], 41)
  ]),
  (1568, [
    ([1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433], 104),
    ([1439, 1447, 1451, 1453], 41)
  ]),
  (1699, [
    ([1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523], 105),
    ([1531, 1543, 1549, 1553, 1559, 1567], 63)
  ]),
  (1856, [
    ([1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621], 106),
    ([1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699], 96)
  ]),
  (1998, [
    ([1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783], 107),
    ([1787, 1789, 1801, 1811, 1823, 1831, 1847], 75)
  ]),
  (2158, [
    ([1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913], 108),
    ([1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997], 98)
  ]),
  (2354, [
    ([1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069], 109),
    ([2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137], 110),
    ([2141, 2143, 2153], 33)
  ]),
  (2561, [
    ([2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251], 111),
    ([2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333], 111),
    ([2339, 2341, 2347, 2351], 44)
  ]),
  (2788, [
    ([2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417], 112),
    ([2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521], 112),
    ([2531, 2539, 2543, 2549, 2551, 2557], 67)
  ]),
  (3043, [
    ([2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659], 113),
    ([2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711], 113),
    ([2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777], 102)
  ]),
  (3329, [
    ([2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851], 114),
    ([2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939], 115),
    ([2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023], 115),
    ([3037, 3041], 23)
  ]),
  (3626, [
    ([3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137], 115),
    ([3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221], 116),
    ([3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313], 116),
    ([3319, 3323, 3329], 35)
  ]),
  (3973, [
    ([3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407], 117),
    ([3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499], 117),
    ([3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559], 117),
    ([3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623], 94)
  ]),
  (4360, [
    ([3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701], 118),
    ([3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793], 118),
    ([3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877], 119),
    ([3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943], 119),
    ([3947, 3967], 23)
  ]),
  (4789, [
    ([3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051], 119),
    ([4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133], 120),
    ([4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229], 120),
    ([4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289], 120),
    ([4297, 4327, 4337, 4339, 4349, 4357], 72)
  ]),
  (5251, [
    ([4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451], 121),
    ([4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523], 121),
    ([4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637], 121),
    ([4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703], 121),
    ([4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789], 109)
  ]),
  (5756, [
    ([4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889], 122),
    ([4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967], 122),
    ([4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023], 122),
    ([5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113], 123),
    ([5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227], 123),
    ([5231, 5233, 5237], 37)
  ]),
  (6334, [
    ([5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347], 123),
    ([5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431], 123),
    ([5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503], 124),
    ([5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581], 124),
    ([5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669], 124),
    ([5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749], 124)
  ]),
  (6987, [
    ([5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843], 125),
    ([5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903], 125),
    ([5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037], 125),
    ([6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113], 125),
    ([6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203], 125),
    ([6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277], 126),
    ([6287, 6299, 6301, 6311, 6317, 6323, 6329], 88)
  ]),
  (7717, [
    ([6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397], 126),
    ([6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529], 126),
    ([6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607], 126),
    ([6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701], 127),
    ([6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791], 127),
    ([6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869], 127),
    ([6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961], 127),
    ([6967, 6971, 6977, 6983], 51)
  ]),
  (8523, [
    ([6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069], 127),
    ([7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187], 128),
    ([7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253], 128),
    ([7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369], 128),
    ([7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487], 128),
    ([7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549], 128),
    ([7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621], 128),
    ([7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703], 129),
    ([7717], 12)
  ]),
  (9360, [
    ([7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823], 129),
    ([7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907], 129),
    ([7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011], 129),
    ([8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101], 129),
    ([8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209], 129),
    ([8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287], 130),
    ([8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377], 130),
    ([8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467], 130),
    ([8501, 8513, 8521], 39)
  ]),
  (10001, [
    ([8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609], 130),
    ([8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689], 130),
    ([8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753], 130),
    ([8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839], 131),
    ([8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941], 131),
    ([8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029], 131),
    ([9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133], 131),
    ([9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209], 131),
    ([9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311], 131),
    ([9319, 9323, 9337, 9341, 9343, 9349], 79)
  ])
]

private theorem cert_ok : checkSteps 0 1000 0 certData = true := by
  decide

end ThetaLower1000To10000

theorem Conjectures.Cuts.Taskc207ffcf059428b6097d7215 : (∀ (x1 : ℝ), (1000 : ℝ) ≤ x1 → x1 ≤ (10000 : ℝ) → 0.89 * x1 ≤ Chebyshev.theta x1) := by
  exact ThetaLower1000To10000.checkSteps_sound
    List.nodup_nil
    (fun _ h => nomatch h)
    (Nat.zero_le 1000)
    (by simp)
    ThetaLower1000To10000.cert_ok
