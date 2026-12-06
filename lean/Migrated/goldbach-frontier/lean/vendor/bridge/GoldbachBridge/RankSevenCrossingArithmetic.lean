import GoldbachBridge.RankSevenCrossing

namespace GoldbachBridge.RoughReflection

/-- Each listed prime is a prime factor of the displayed sevenfold product. -/
theorem rank_seven_mem_primeFactors {a b c w x y z : ℕ}
    (hp : ∀ n ∈ [a,b,c,w,x,y,z], Nat.Prime n) :
    ∀ t ∈ [a,b,c,w,x,y,z], t ∈ (a*b*c*(w*x*y*z)).primeFactors := by
  let ps := [a,b,c,w,x,y,z]
  have hprod : ps.prod = a*b*c*(w*x*y*z) := by simp [ps, mul_assoc]
  have hn : ps.prod ≠ 0 := List.prod_ne_zero fun h => (hp 0 h).ne_zero rfl
  intro t ht
  rw [← hprod]
  exact (hp t ht).mem_primeFactors (List.dvd_prod (show t ∈ ps from ht)) hn

/-- Each listed prime is at most the full product. -/
theorem rank_seven_factor_le_product {a b c w x y z : ℕ}
    (hp : ∀ n ∈ [a,b,c,w,x,y,z], Nat.Prime n) :
    ∀ t ∈ [a,b,c,w,x,y,z], t ≤ a*b*c*(w*x*y*z) :=
  fun t ht => Nat.le_of_mem_primeFactors (rank_seven_mem_primeFactors hp t ht)

/-- On the indicated seven-prime products, the positive quadratic fold is bounded by
the logarithmic excess of the product of the fifth and sixth primes over the seventh. -/
theorem rank_seven_arithmetic_crossing_bound {a b c w x y z : ℕ}
    (hp : ∀ n ∈ [a,b,c,w,x,y,z], Nat.Prime n) (hd : [a,b,c,w,x,y,z].Nodup)
    (hab : a ≤ b) (hbc : b ≤ c) (hcw : c ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hsep : (a*b*c*w)*y ≤ x*z) :
    let m := a*b*c*(w*x*y*z)
    divisorFunctional m (fun t => rootWeight 2 (t / Real.log m)) ≤
      32 * max (Real.log (x : ℝ) + Real.log (y : ℝ) - Real.log (z : ℝ)) 0 / Real.log m := by
  intro m
  let l := fun n : ℕ => Real.log (n : ℝ)
  have pa := (hp a (by simp)).pos
  have pb := (hp b (by simp)).pos
  have pc := (hp c (by simp)).pos
  have pw := (hp w (by simp)).pos
  have px := (hp x (by simp)).pos
  have py := (hp y (by simp)).pos
  have pz := (hp z (by simp)).pos
  have logle {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : l i ≤ l j :=
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  have hsep' : l a + l b + l c + l w + l y ≤ l x + l z := by
    simpa (disch := positivity) only [l, Nat.cast_mul, Real.log_mul] using
      logle (i := (a*b*c*w)*y) (by positivity) hsep
  have htotal : l m = l a + l b + l c + l w + l x + l y + l z := by
    simp (disch := positivity) only [m, l, Nat.cast_mul, Real.log_mul]
    ring
  have hU : l a + l b + l c + l w ≤ l m := by
    rw [htotal]
    linarith [show 0 ≤ l x from Real.log_natCast_nonneg x,
      show 0 ≤ l y from Real.log_natCast_nonneg y, show 0 ≤ l z from Real.log_natCast_nonneg z]
  have hL : 0 < l m := by
    have ha : 0 < l a := Real.log_pos (by exact_mod_cast (hp a (by simp)).one_lt)
    linarith [show 0 ≤ l b from Real.log_natCast_nonneg b,
      show 0 ≤ l c from Real.log_natCast_nonneg c, show 0 ≤ l w from Real.log_natCast_nonneg w]
  let d := max (l x + l y - l z) 0
  have hcross := rank_seven_crossing_bound (Real.log_natCast_nonneg a) (logle pa hab)
    (logle pb hbc) (logle pc hcw) (logle pw hwx) (logle px hxy) (logle py hyz)
    (by linarith only [hsep'])
  have hscale : 4*(l a+l b+l c+l w)*d ≤ 4*(l m)*d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by norm_num)) (le_max_right ..)
  calc
    divisorFunctional m (fun t => rootWeight 2 (t / l m)) =
        8/(l m)^2 * rankSevenPairSum (l a) (l b) (l c) (l w) (l x) (l y) (l z) :=
      rank_seven_paired_quadratic_fold hp hd
    _ ≤ 8/(l m)^2 * (4*(l m)*d) :=
      mul_le_mul_of_nonneg_left (hcross.trans hscale) (by positivity)
    _ = 32*d/l m := by field_simp; ring

/-- In the same region the fold is nonpositive whenever the product of the fifth
and sixth primes is at most the seventh prime. -/
theorem rank_seven_arithmetic_crossing_nonpos {a b c w x y z : ℕ}
    (hp : ∀ n ∈ [a,b,c,w,x,y,z], Nat.Prime n) (hd : [a,b,c,w,x,y,z].Nodup)
    (hab : a ≤ b) (hbc : b ≤ c) (hcw : c ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hsep : (a*b*c*w)*y ≤ x*z) (hprod : x*y ≤ z) :
    let m := a*b*c*(w*x*y*z)
    divisorFunctional m (fun t => rootWeight 2 (t / Real.log m)) ≤ 0 := by
  have px := (hp x (by simp)).pos
  have py := (hp y (by simp)).pos
  have hlogs : Real.log (x : ℝ) + Real.log (y : ℝ) ≤ Real.log (z : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast Nat.mul_pos px py : 0 < (↑(x*y) : ℝ))
      (by exact_mod_cast hprod : (↑(x*y) : ℝ) ≤ z)
    simpa (disch := positivity) only [Nat.cast_mul, Real.log_mul] using h
  simpa only [max_eq_right (sub_nonpos.mpr hlogs), mul_zero, zero_div] using
    rank_seven_arithmetic_crossing_bound hp hd hab hbc hcw hwx hxy hyz hsep

end GoldbachBridge.RoughReflection
