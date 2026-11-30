import Mathlib

-- Finite-range premise of the log-square window reduction
-- Conjectures.Cuts.Cutc5c59edb1f08818bf567c8aa: for every real 2 ≤ x ≤ 16384 the window
-- (⌊x⌋, ⌊x + 123 (log x)^2⌋] contains a sum of two odd primes.
--
-- Method.  Since log x ≥ log 2 > 0.6931471803, the window has length at least 59, so it
-- contains every integer from ⌊x⌋ + 1 to ⌊x⌋ + 59.  It therefore suffices to find, for each
-- integer 2 ≤ n ≤ 16384, an odd prime p with n < p + 3 ≤ n + 59; then 3 + p is the required
-- sum.  Such a p is read off from a chain of 319 odd primes 3 = q_0 < q_1 < ... with
-- consecutive differences at most 59 and last term 16433: take the first chain prime
-- that is at least n - 2.  The chain is checked by a balanced case split on n; each leaf
-- verifies one primality by norm_num and two linear inequalities by omega.

private theorem oddPrimeWithinWindow :
    ∀ n : ℕ, 2 ≤ n → n ≤ 16384 →
      ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ n < p + 3 ∧ p + 3 ≤ n + 59 := by
  intro n h2 hN
  rcases Nat.lt_or_ge n 8296 with h | h
  · rcases Nat.lt_or_ge n 4136 with h | h
    · rcases Nat.lt_or_ge n 2042 with h | h
      · rcases Nat.lt_or_ge n 1000 with h | h
        · rcases Nat.lt_or_ge n 446 with h | h
          · rcases Nat.lt_or_ge n 170 with h | h
            · rcases Nat.lt_or_ge n 64 with h | h
              · rcases Nat.lt_or_ge n 6 with h | h
                · exact ⟨3, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨61, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 116 with h | h
                · exact ⟨113, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨167, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 284 with h | h
              · rcases Nat.lt_or_ge n 226 with h | h
                · exact ⟨223, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨281, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 340 with h | h
                · exact ⟨337, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 392 with h | h
                  · exact ⟨389, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨443, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 722 with h | h
            · rcases Nat.lt_or_ge n 560 with h | h
              · rcases Nat.lt_or_ge n 502 with h | h
                · exact ⟨499, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨557, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 616 with h | h
                · exact ⟨613, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 664 with h | h
                  · exact ⟨661, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨719, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 832 with h | h
              · rcases Nat.lt_or_ge n 776 with h | h
                · exact ⟨773, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨829, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 890 with h | h
                · exact ⟨887, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 944 with h | h
                  · exact ⟨941, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨997, by norm_num, by decide, by omega, by omega⟩
        · rcases Nat.lt_or_ge n 1514 with h | h
          · rcases Nat.lt_or_ge n 1262 with h | h
            · rcases Nat.lt_or_ge n 1112 with h | h
              · rcases Nat.lt_or_ge n 1054 with h | h
                · exact ⟨1051, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨1109, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 1166 with h | h
                · exact ⟨1163, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 1220 with h | h
                  · exact ⟨1217, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨1259, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 1364 with h | h
              · rcases Nat.lt_or_ge n 1310 with h | h
                · exact ⟨1307, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨1361, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 1412 with h | h
                · exact ⟨1409, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 1462 with h | h
                  · exact ⟨1459, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨1511, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 1780 with h | h
            · rcases Nat.lt_or_ge n 1624 with h | h
              · rcases Nat.lt_or_ge n 1570 with h | h
                · exact ⟨1567, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨1621, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 1672 with h | h
                · exact ⟨1669, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 1726 with h | h
                  · exact ⟨1723, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨1777, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 1892 with h | h
              · rcases Nat.lt_or_ge n 1834 with h | h
                · exact ⟨1831, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨1889, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 1936 with h | h
                · exact ⟨1933, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 1990 with h | h
                  · exact ⟨1987, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨2039, by norm_num, by decide, by omega, by omega⟩
      · rcases Nat.lt_or_ge n 3082 with h | h
        · rcases Nat.lt_or_ge n 2560 with h | h
          · rcases Nat.lt_or_ge n 2296 with h | h
            · rcases Nat.lt_or_ge n 2146 with h | h
              · rcases Nat.lt_or_ge n 2092 with h | h
                · exact ⟨2089, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨2143, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 2182 with h | h
                · exact ⟨2179, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 2240 with h | h
                  · exact ⟨2237, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨2293, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 2402 with h | h
              · rcases Nat.lt_or_ge n 2354 with h | h
                · exact ⟨2351, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨2399, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 2450 with h | h
                · exact ⟨2447, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 2506 with h | h
                  · exact ⟨2503, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨2557, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 2836 with h | h
            · rcases Nat.lt_or_ge n 2666 with h | h
              · rcases Nat.lt_or_ge n 2612 with h | h
                · exact ⟨2609, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨2663, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 2722 with h | h
                · exact ⟨2719, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 2780 with h | h
                  · exact ⟨2777, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨2833, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 2942 with h | h
              · rcases Nat.lt_or_ge n 2890 with h | h
                · exact ⟨2887, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨2939, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 2974 with h | h
                · exact ⟨2971, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 3026 with h | h
                  · exact ⟨3023, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨3079, by norm_num, by decide, by omega, by omega⟩
        · rcases Nat.lt_or_ge n 3586 with h | h
          · rcases Nat.lt_or_ge n 3332 with h | h
            · rcases Nat.lt_or_ge n 3194 with h | h
              · rcases Nat.lt_or_ge n 3140 with h | h
                · exact ⟨3137, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨3191, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 3232 with h | h
                · exact ⟨3229, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 3274 with h | h
                  · exact ⟨3271, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨3329, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 3416 with h | h
              · rcases Nat.lt_or_ge n 3376 with h | h
                · exact ⟨3373, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨3413, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 3472 with h | h
                · exact ⟨3469, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 3530 with h | h
                  · exact ⟨3527, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨3583, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 3856 with h | h
            · rcases Nat.lt_or_ge n 3694 with h | h
              · rcases Nat.lt_or_ge n 3640 with h | h
                · exact ⟨3637, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨3691, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 3742 with h | h
                · exact ⟨3739, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 3800 with h | h
                  · exact ⟨3797, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨3853, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 3970 with h | h
              · rcases Nat.lt_or_ge n 3914 with h | h
                · exact ⟨3911, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨3967, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 4024 with h | h
                · exact ⟨4021, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 4082 with h | h
                  · exact ⟨4079, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨4133, by norm_num, by decide, by omega, by omega⟩
    · rcases Nat.lt_or_ge n 6232 with h | h
      · rcases Nat.lt_or_ge n 5174 with h | h
        · rcases Nat.lt_or_ge n 4660 with h | h
          · rcases Nat.lt_or_ge n 4400 with h | h
            · rcases Nat.lt_or_ge n 4234 with h | h
              · rcases Nat.lt_or_ge n 4180 with h | h
                · exact ⟨4177, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨4231, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 4292 with h | h
                · exact ⟨4289, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 4342 with h | h
                  · exact ⟨4339, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨4397, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 4510 with h | h
              · rcases Nat.lt_or_ge n 4454 with h | h
                · exact ⟨4451, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨4507, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 4564 with h | h
                · exact ⟨4561, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 4606 with h | h
                  · exact ⟨4603, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨4657, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 4922 with h | h
            · rcases Nat.lt_or_ge n 4762 with h | h
              · rcases Nat.lt_or_ge n 4706 with h | h
                · exact ⟨4703, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨4759, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 4820 with h | h
                · exact ⟨4817, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 4874 with h | h
                  · exact ⟨4871, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨4919, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 5026 with h | h
              · rcases Nat.lt_or_ge n 4976 with h | h
                · exact ⟨4973, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨5023, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 5084 with h | h
                · exact ⟨5081, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 5122 with h | h
                  · exact ⟨5119, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨5171, by norm_num, by decide, by omega, by omega⟩
        · rcases Nat.lt_or_ge n 5704 with h | h
          · rcases Nat.lt_or_ge n 5446 with h | h
            · rcases Nat.lt_or_ge n 5284 with h | h
              · rcases Nat.lt_or_ge n 5230 with h | h
                · exact ⟨5227, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨5281, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 5336 with h | h
                · exact ⟨5333, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 5390 with h | h
                  · exact ⟨5387, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨5443, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 5560 with h | h
              · rcases Nat.lt_or_ge n 5504 with h | h
                · exact ⟨5501, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨5557, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 5594 with h | h
                · exact ⟨5591, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 5650 with h | h
                  · exact ⟨5647, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨5701, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 5956 with h | h
            · rcases Nat.lt_or_ge n 5810 with h | h
              · rcases Nat.lt_or_ge n 5752 with h | h
                · exact ⟨5749, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨5807, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 5864 with h | h
                · exact ⟨5861, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 5906 with h | h
                  · exact ⟨5903, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨5953, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 6070 with h | h
              · rcases Nat.lt_or_ge n 6014 with h | h
                · exact ⟨6011, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨6067, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 6124 with h | h
                · exact ⟨6121, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 6176 with h | h
                  · exact ⟨6173, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨6229, by norm_num, by decide, by omega, by omega⟩
      · rcases Nat.lt_or_ge n 7286 with h | h
        · rcases Nat.lt_or_ge n 6766 with h | h
          · rcases Nat.lt_or_ge n 6494 with h | h
            · rcases Nat.lt_or_ge n 6346 with h | h
              · rcases Nat.lt_or_ge n 6290 with h | h
                · exact ⟨6287, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨6343, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 6400 with h | h
                · exact ⟨6397, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 6454 with h | h
                  · exact ⟨6451, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨6491, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 6602 with h | h
              · rcases Nat.lt_or_ge n 6550 with h | h
                · exact ⟨6547, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨6599, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 6656 with h | h
                · exact ⟨6653, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 6712 with h | h
                  · exact ⟨6709, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨6763, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 7022 with h | h
            · rcases Nat.lt_or_ge n 6860 with h | h
              · rcases Nat.lt_or_ge n 6806 with h | h
                · exact ⟨6803, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨6857, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 6914 with h | h
                · exact ⟨6911, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 6970 with h | h
                  · exact ⟨6967, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨7019, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 7130 with h | h
              · rcases Nat.lt_or_ge n 7072 with h | h
                · exact ⟨7069, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨7127, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 7180 with h | h
                · exact ⟨7177, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 7232 with h | h
                  · exact ⟨7229, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨7283, by norm_num, by decide, by omega, by omega⟩
        · rcases Nat.lt_or_ge n 7762 with h | h
          · rcases Nat.lt_or_ge n 7520 with h | h
            · rcases Nat.lt_or_ge n 7372 with h | h
              · rcases Nat.lt_or_ge n 7336 with h | h
                · exact ⟨7333, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨7369, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 7420 with h | h
                · exact ⟨7417, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 7462 with h | h
                  · exact ⟨7459, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨7517, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 7624 with h | h
              · rcases Nat.lt_or_ge n 7576 with h | h
                · exact ⟨7573, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨7621, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 7676 with h | h
                · exact ⟨7673, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 7730 with h | h
                  · exact ⟨7727, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨7759, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 8020 with h | h
            · rcases Nat.lt_or_ge n 7876 with h | h
              · rcases Nat.lt_or_ge n 7820 with h | h
                · exact ⟨7817, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨7873, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 7930 with h | h
                · exact ⟨7927, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 7966 with h | h
                  · exact ⟨7963, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨8017, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 8126 with h | h
              · rcases Nat.lt_or_ge n 8072 with h | h
                · exact ⟨8069, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨8123, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 8182 with h | h
                · exact ⟨8179, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 8240 with h | h
                  · exact ⟨8237, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨8293, by norm_num, by decide, by omega, by omega⟩
  · rcases Nat.lt_or_ge n 12440 with h | h
    · rcases Nat.lt_or_ge n 10334 with h | h
      · rcases Nat.lt_or_ge n 9314 with h | h
        · rcases Nat.lt_or_ge n 8810 with h | h
          · rcases Nat.lt_or_ge n 8546 with h | h
            · rcases Nat.lt_or_ge n 8390 with h | h
              · rcases Nat.lt_or_ge n 8332 with h | h
                · exact ⟨8329, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨8387, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 8446 with h | h
                · exact ⟨8443, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 8504 with h | h
                  · exact ⟨8501, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨8543, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 8650 with h | h
              · rcases Nat.lt_or_ge n 8602 with h | h
                · exact ⟨8599, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨8647, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 8702 with h | h
                · exact ⟨8699, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 8756 with h | h
                  · exact ⟨8753, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨8807, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 9062 with h | h
            · rcases Nat.lt_or_ge n 8896 with h | h
              · rcases Nat.lt_or_ge n 8866 with h | h
                · exact ⟨8863, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨8893, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 8954 with h | h
                · exact ⟨8951, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 9010 with h | h
                  · exact ⟨9007, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨9059, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 9164 with h | h
              · rcases Nat.lt_or_ge n 9112 with h | h
                · exact ⟨9109, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨9161, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 9212 with h | h
                · exact ⟨9209, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 9260 with h | h
                  · exact ⟨9257, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨9311, by norm_num, by decide, by omega, by omega⟩
        · rcases Nat.lt_or_ge n 9806 with h | h
          · rcases Nat.lt_or_ge n 9554 with h | h
            · rcases Nat.lt_or_ge n 9406 with h | h
              · rcases Nat.lt_or_ge n 9352 with h | h
                · exact ⟨9349, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨9403, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 9464 with h | h
                · exact ⟨9461, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 9514 with h | h
                  · exact ⟨9511, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨9551, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 9652 with h | h
              · rcases Nat.lt_or_ge n 9604 with h | h
                · exact ⟨9601, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨9649, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 9700 with h | h
                · exact ⟨9697, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 9752 with h | h
                  · exact ⟨9749, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨9803, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 10064 with h | h
            · rcases Nat.lt_or_ge n 9910 with h | h
              · rcases Nat.lt_or_ge n 9862 with h | h
                · exact ⟨9859, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨9907, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 9952 with h | h
                · exact ⟨9949, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 10010 with h | h
                  · exact ⟨10007, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨10061, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 10172 with h | h
              · rcases Nat.lt_or_ge n 10114 with h | h
                · exact ⟨10111, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨10169, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 10226 with h | h
                · exact ⟨10223, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 10276 with h | h
                  · exact ⟨10273, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨10331, by norm_num, by decide, by omega, by omega⟩
      · rcases Nat.lt_or_ge n 11372 with h | h
        · rcases Nat.lt_or_ge n 10850 with h | h
          · rcases Nat.lt_or_ge n 10592 with h | h
            · rcases Nat.lt_or_ge n 10430 with h | h
              · rcases Nat.lt_or_ge n 10372 with h | h
                · exact ⟨10369, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨10427, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 10480 with h | h
                · exact ⟨10477, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 10534 with h | h
                  · exact ⟨10531, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨10589, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 10694 with h | h
              · rcases Nat.lt_or_ge n 10642 with h | h
                · exact ⟨10639, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨10691, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 10742 with h | h
                · exact ⟨10739, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 10792 with h | h
                  · exact ⟨10789, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨10847, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 11120 with h | h
            · rcases Nat.lt_or_ge n 10960 with h | h
              · rcases Nat.lt_or_ge n 10906 with h | h
                · exact ⟨10903, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨10957, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 11006 with h | h
                · exact ⟨11003, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 11062 with h | h
                  · exact ⟨11059, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨11117, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 11216 with h | h
              · rcases Nat.lt_or_ge n 11176 with h | h
                · exact ⟨11173, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨11213, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 11264 with h | h
                · exact ⟨11261, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 11320 with h | h
                  · exact ⟨11317, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨11369, by norm_num, by decide, by omega, by omega⟩
        · rcases Nat.lt_or_ge n 11900 with h | h
          · rcases Nat.lt_or_ge n 11636 with h | h
            · rcases Nat.lt_or_ge n 11474 with h | h
              · rcases Nat.lt_or_ge n 11426 with h | h
                · exact ⟨11423, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨11471, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 11530 with h | h
                · exact ⟨11527, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 11582 with h | h
                  · exact ⟨11579, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨11633, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 11746 with h | h
              · rcases Nat.lt_or_ge n 11692 with h | h
                · exact ⟨11689, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨11743, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 11804 with h | h
                · exact ⟨11801, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 11842 with h | h
                  · exact ⟨11839, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨11897, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 12166 with h | h
            · rcases Nat.lt_or_ge n 12014 with h | h
              · rcases Nat.lt_or_ge n 11956 with h | h
                · exact ⟨11953, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨12011, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 12052 with h | h
                · exact ⟨12049, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 12110 with h | h
                  · exact ⟨12107, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨12163, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 12272 with h | h
              · rcases Nat.lt_or_ge n 12214 with h | h
                · exact ⟨12211, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨12269, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 12326 with h | h
                · exact ⟨12323, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 12382 with h | h
                  · exact ⟨12379, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨12437, by norm_num, by decide, by omega, by omega⟩
    · rcases Nat.lt_or_ge n 14452 with h | h
      · rcases Nat.lt_or_ge n 13480 with h | h
        · rcases Nat.lt_or_ge n 12970 with h | h
          · rcases Nat.lt_or_ge n 12716 with h | h
            · rcases Nat.lt_or_ge n 12550 with h | h
              · rcases Nat.lt_or_ge n 12494 with h | h
                · exact ⟨12491, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨12547, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 12604 with h | h
                · exact ⟨12601, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 12662 with h | h
                  · exact ⟨12659, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨12713, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 12824 with h | h
              · rcases Nat.lt_or_ge n 12766 with h | h
                · exact ⟨12763, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨12821, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 12856 with h | h
                · exact ⟨12853, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 12914 with h | h
                  · exact ⟨12911, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨12967, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 13232 with h | h
            · rcases Nat.lt_or_ge n 13066 with h | h
              · rcases Nat.lt_or_ge n 13012 with h | h
                · exact ⟨13009, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨13063, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 13124 with h | h
                · exact ⟨13121, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 13180 with h | h
                  · exact ⟨13177, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨13229, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 13316 with h | h
              · rcases Nat.lt_or_ge n 13270 with h | h
                · exact ⟨13267, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨13313, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 13370 with h | h
                · exact ⟨13367, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 13424 with h | h
                  · exact ⟨13421, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨13477, by norm_num, by decide, by omega, by omega⟩
        · rcases Nat.lt_or_ge n 13970 with h | h
          · rcases Nat.lt_or_ge n 13732 with h | h
            · rcases Nat.lt_or_ge n 13580 with h | h
              · rcases Nat.lt_or_ge n 13526 with h | h
                · exact ⟨13523, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨13577, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 13636 with h | h
                · exact ⟨13633, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 13694 with h | h
                  · exact ⟨13691, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨13729, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 13834 with h | h
              · rcases Nat.lt_or_ge n 13784 with h | h
                · exact ⟨13781, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨13831, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 13886 with h | h
                · exact ⟨13883, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 13936 with h | h
                  · exact ⟨13933, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨13967, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 14210 with h | h
            · rcases Nat.lt_or_ge n 14060 with h | h
              · rcases Nat.lt_or_ge n 14014 with h | h
                · exact ⟨14011, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨14057, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 14110 with h | h
                · exact ⟨14107, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 14162 with h | h
                  · exact ⟨14159, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨14207, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 14306 with h | h
              · rcases Nat.lt_or_ge n 14254 with h | h
                · exact ⟨14251, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨14303, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 14350 with h | h
                · exact ⟨14347, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 14404 with h | h
                  · exact ⟨14401, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨14449, by norm_num, by decide, by omega, by omega⟩
      · rcases Nat.lt_or_ge n 15454 with h | h
        · rcases Nat.lt_or_ge n 14954 with h | h
          · rcases Nat.lt_or_ge n 14686 with h | h
            · rcases Nat.lt_or_ge n 14564 with h | h
              · rcases Nat.lt_or_ge n 14506 with h | h
                · exact ⟨14503, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨14561, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 14596 with h | h
                · exact ⟨14593, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 14642 with h | h
                  · exact ⟨14639, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨14683, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 14800 with h | h
              · rcases Nat.lt_or_ge n 14744 with h | h
                · exact ⟨14741, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨14797, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 14854 with h | h
                · exact ⟨14851, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 14900 with h | h
                  · exact ⟨14897, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨14951, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 15196 with h | h
            · rcases Nat.lt_or_ge n 15034 with h | h
              · rcases Nat.lt_or_ge n 14986 with h | h
                · exact ⟨14983, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨15031, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 15086 with h | h
                · exact ⟨15083, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 15142 with h | h
                  · exact ⟨15139, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨15193, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 15302 with h | h
              · rcases Nat.lt_or_ge n 15244 with h | h
                · exact ⟨15241, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨15299, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 15352 with h | h
                · exact ⟨15349, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 15404 with h | h
                  · exact ⟨15401, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨15451, by norm_num, by decide, by omega, by omega⟩
        · rcases Nat.lt_or_ge n 15940 with h | h
          · rcases Nat.lt_or_ge n 15686 with h | h
            · rcases Nat.lt_or_ge n 15554 with h | h
              · rcases Nat.lt_or_ge n 15500 with h | h
                · exact ⟨15497, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨15551, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 15610 with h | h
                · exact ⟨15607, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 15664 with h | h
                  · exact ⟨15661, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨15683, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 15800 with h | h
              · rcases Nat.lt_or_ge n 15742 with h | h
                · exact ⟨15739, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨15797, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 15826 with h | h
                · exact ⟨15823, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 15884 with h | h
                  · exact ⟨15881, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨15937, by norm_num, by decide, by omega, by omega⟩
          · rcases Nat.lt_or_ge n 16196 with h | h
            · rcases Nat.lt_or_ge n 16036 with h | h
              · rcases Nat.lt_or_ge n 15994 with h | h
                · exact ⟨15991, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨16033, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 16094 with h | h
                · exact ⟨16091, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 16144 with h | h
                  · exact ⟨16141, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨16193, by norm_num, by decide, by omega, by omega⟩
            · rcases Nat.lt_or_ge n 16304 with h | h
              · rcases Nat.lt_or_ge n 16252 with h | h
                · exact ⟨16249, by norm_num, by decide, by omega, by omega⟩
                · exact ⟨16301, by norm_num, by decide, by omega, by omega⟩
              · rcases Nat.lt_or_ge n 16352 with h | h
                · exact ⟨16349, by norm_num, by decide, by omega, by omega⟩
                · rcases Nat.lt_or_ge n 16384 with h | h
                  · exact ⟨16381, by norm_num, by decide, by omega, by omega⟩
                  · exact ⟨16433, by norm_num, by decide, by omega, by omega⟩

theorem Conjectures.Cuts.Task30e2e3bbabf391c5f8425120 :
    (∀ (x1 : ℝ), (2 : ℝ) ≤ x1 → x1 ≤ (16384 : ℝ) → ∃ x4 ∈ Finset.Ioc ⌊x1⌋₊ ⌊x1 + (123 : ℝ) * Real.log x1 ^ (2 : ℕ)⌋₊, ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime x6 ∧ Odd x6 ∧ x5 + x6 = x4) := by
  intro x hx hxle
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hnN : ⌊x⌋₊ ≤ 16384 := by
    have hcast : (⌊x⌋₊ : ℝ) ≤ 16384 := (Nat.floor_le hx0).trans hxle
    exact_mod_cast hcast
  obtain ⟨p, hpP, hpO, hlt, hle⟩ := oddPrimeWithinWindow ⌊x⌋₊ hn2 hnN
  -- The window has length at least 59.
  have hlen : (59 : ℝ) ≤ 123 * Real.log x ^ (2 : ℕ) := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hmono : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hsq : (0.6931471803 : ℝ) ^ (2 : ℕ) ≤ Real.log x ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hnum : (59 : ℝ) ≤ 123 * (0.6931471803 : ℝ) ^ (2 : ℕ) := by norm_num
    linarith
  have hupper : ⌊x⌋₊ + 59 ≤ ⌊x + 123 * Real.log x ^ (2 : ℕ)⌋₊ := by
    have hmono : ⌊x + (59 : ℝ)⌋₊ ≤ ⌊x + 123 * Real.log x ^ (2 : ℕ)⌋₊ :=
      Nat.floor_mono (by linarith)
    have hshift : ⌊x + (59 : ℝ)⌋₊ = ⌊x⌋₊ + 59 := Nat.floor_add_ofNat hx0 59
    omega
  refine ⟨p + 3, Finset.mem_Ioc.mpr ⟨hlt, by omega⟩, 3, p, by norm_num, by decide, hpP, hpO,
    by omega⟩
