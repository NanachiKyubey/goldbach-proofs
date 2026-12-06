import GoldbachBridge.ShortCofactorFold

namespace GoldbachBridge.RoughReflection

/-- The eight complementary divisor pairs of four outer factors. The three balanced
pairs and the empty/full pair have positive sign, and singleton/triple pairs have negative sign. -/
noncomputable def rankSevenPairSum (a b c w x y z : ℝ) : ℝ :=
  let K := fun d => threeSection a b c ((a+b+c-d)/2)
  let B := w+x+y+z
  K |B| + K |(z+w)-(x+y)| + K |(z+x)-(w+y)| + K |(z+y)-(w+x)| -
    K |B-2*w| - K |B-2*x| - K |B-2*y| - K |B-2*z|

private theorem four_complementary_pairs (w x y z : ℝ) (f : ℝ → ℝ)
    (h : ∀ t, f (w+x+y+z-t) = f t) :
    iterDiff [w,x,y,z] f 0 =
      2*(f 0 + f (z+w) + f (z+x) + f (z+y) - f w - f x - f y - f z) := by
  have h₀ := h 0
  have hw := h w
  have hx := h x
  have hy := h y
  have hz := h z
  have hwz := h (z+w)
  have hxz := h (z+x)
  have hyz := h (z+y)
  simp only [iterDiff, stepDiff, zero_add]
  ring_nf at h₀ hw hx hy hz hwz hxz hyz ⊢
  linarith only [h₀, hw, hx, hy, hz, hwz, hxz, hyz]

private theorem outer_distance_fold (a b c w x y z : ℝ) :
    iterDiff [w,x,y,z] (fun t => threeSection a b c ((a+b+c-|w+x+y+z-2*t|)/2)) 0 =
      2 * rankSevenPairSum a b c w x y z := by
  let B := w+x+y+z
  let K := fun d => threeSection a b c ((a+b+c-d)/2)
  change iterDiff [w,x,y,z] (fun t => K |B-2*t|) 0 = _
  rw [four_complementary_pairs _ _ _ _ _ (fun t => by
    rw [show B-2*(w+x+y+z-t) = -(B-2*t) by dsimp [B]; ring, abs_neg])]
  have pair {u v : ℝ} (hs : u+v = B) : |B-2*u| = |u-v| := by
    rw [show B-2*u=v-u by linarith, abs_sub_comm]
  dsimp only [rankSevenPairSum]
  simp only [mul_zero, sub_zero]
  rw [pair (u := z+w) (v := x+y) (by dsimp [B]; ring),
    pair (u := z+x) (v := w+y) (by dsimp [B]; ring),
    pair (u := z+y) (v := w+x) (by dsimp [B]; ring)]

/-- The normalized Möbius divisor fold of seven actual distinct primes is the signed sum
over the eight unordered complementary pairs of the last four primes. -/
theorem rank_seven_paired_quadratic_fold {p q r w x y z : ℕ}
    (hp : ∀ n ∈ [p,q,r,w,x,y,z], Nat.Prime n) (hd : [p,q,r,w,x,y,z].Nodup) :
    let m := p*q*r*(w*x*y*z)
    let l := fun n : ℕ => Real.log (n : ℝ)
    divisorFunctional m (fun t => rootWeight 2 (t / l m)) =
      8/(l m)^2 * rankSevenPairSum (l p) (l q) (l r) (l w) (l x) (l y) (l z) := by
  intro m l
  let small := [p,q,r]
  let outer := [w,x,y,z]
  have hps (n : ℕ) (hn : n ∈ small) := hp n (List.mem_append_left outer hn)
  have hpo (n : ℕ) (hn : n ∈ outer) := hp n (List.mem_append_right small hn)
  obtain ⟨hds,hdo,hdis⟩ := List.nodup_append.mp (show (small ++ outer).Nodup from hd)
  have hcop (n : ℕ) (hn : n ∈ small) : n.Coprime outer.prod :=
    Nat.coprime_list_prod_right_iff.mpr fun t ht =>
      (Nat.coprime_primes (hps n hn) (hpo t ht)).mpr (hdis n hn t ht)
  have hs0 : small.prod ≠ 0 := List.prod_ne_zero fun h => (hps 0 h).ne_zero rfl
  have ho0 : outer.prod ≠ 0 := List.prod_ne_zero fun h => (hpo 0 h).ne_zero rfl
  have hm : small.prod * outer.prod = m := by simp [small, outer, m, mul_assoc]
  have hslog : l small.prod = l p+l q+l r := by
    simpa [small, l, add_assoc] using log_prime_list_prod small hps
  have holog : l outer.prod = l w+l x+l y+l z := by
    simpa [outer, l, add_assoc] using log_prime_list_prod outer hpo
  have htotal : l m = l p+l q+l r+l outer.prod := by
    calc l m = l small.prod + l outer.prod := by
           rw [← hm]; exact (congrArg Real.log (Nat.cast_mul ..)).trans
             (Real.log_mul (Nat.cast_ne_zero.mpr hs0) (Nat.cast_ne_zero.mpr ho0))
         _ = _ := by rw [hslog]
  have hL : 0 < l m := by
    have h₁ : 0 < l p := Real.log_pos (by exact_mod_cast (hp p (by simp)).one_lt)
    linarith [show 0 ≤ l q from Real.log_natCast_nonneg q,
      show 0 ≤ l r from Real.log_natCast_nonneg r,
      show 0 ≤ l outer.prod from Real.log_natCast_nonneg _]
  have hpoint (t : ℝ) : rootWeight 2 (t/l m) = (2/l m)^2 * (max (l m/2-t) 0)^2 := by
    rw [rootWeight, show 1-2*(t/l m) = 2/l m * (l m/2-t) by field_simp,
      ← mul_pow, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2/l m), mul_zero]
  have hscale : divisorFunctional m (fun t => rootWeight 2 (t/l m)) =
      (2/l m)^2 * divisorFunctional m (fun t => (max (l m/2-t) 0)^2) := by
    unfold divisorFunctional
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by simp only [hpoint]; ring
  have hk := complementary_divisor_kernel p q r outer.prod ho0 hps hds hcop
  change divisorFunctional (small.prod*outer.prod)
      (fun t => (max ((l p+l q+l r+l outer.prod)/2-t) 0)^2) =
    divisorFunctional outer.prod (fun t => threeSection (l p) (l q) (l r)
      ((l p+l q+l r-|l outer.prod-2*t|)/2)) at hk
  rw [hm, ← htotal] at hk
  have outer_primes (f : ℝ → ℝ) :
      divisorFunctional outer.prod f = iterDiff [l w,l x,l y,l z] f 0 := by
    have h := divisorFunctional_prime_list outer (n := 1) one_ne_zero hpo hdo
      (fun n _ => Nat.coprime_one_right n) f
    have hone (g : ℝ → ℝ) : divisorFunctional 1 g = g 0 := by simp [divisorFunctional, muReal]
    rw [Nat.mul_one, hone] at h
    exact h
  rw [hscale, hk, outer_primes, holog, outer_distance_fold, div_pow]
  ring

/-- A positive pair sum forces the closest two-pair partition into the support of the
three-prime section. -/
theorem rank_seven_positive_closest_distance {a b c w x y z : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcw : c ≤ w) (hwx : w ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hpos : 0 < rankSevenPairSum a b c w x y z) :
    |(z+w)-(x+y)| < a+b+c := by
  let A := a+b+c
  let B := w+x+y+z
  let K := fun d => threeSection a b c ((A-d)/2)
  have hnonneg (d : ℝ) : 0 ≤ K d := three_section_nonnegative ha hab (by linarith) _
  have hout (d : ℝ) (hd : A ≤ d) : K d = 0 := by
    have ht : (A-d)/2 ≤ 0 := by linarith
    change threeSection a b c ((A-d)/2) = 0
    rw [three_section_first_interval ha hab hbc (ht.trans ha), max_eq_right ht]
    norm_num
  have hboth := closest_pair_partition hwx hxy hyz
  change 0 < K |B| + K |(z+w)-(x+y)| + K |(z+x)-(w+y)| + K |(z+y)-(w+x)| -
    K |B-2*w| - K |B-2*x| - K |B-2*y| - K |B-2*z| at hpos
  by_contra! hfar
  have hfull : A ≤ |B| := (show A ≤ B by dsimp [A,B]; linarith).trans (le_abs_self B)
  rw [hout _ hfull, hout _ hfar, hout _ (hfar.trans hboth.1),
    hout _ ((hfar.trans hboth.1).trans hboth.2)] at hpos
  linarith [hnonneg |B-2*w|, hnonneg |B-2*x|, hnonneg |B-2*y|, hnonneg |B-2*z|]

/-- On an actual ordered seven-prime product, a positive normalized fold requires
the two closest complementary products among the larger four to lie within a factor `p*q*r`
of one another, with strict inequalities in both directions. -/
theorem rank_seven_closest_pair_gate {p q r w x y z : ℕ}
    (hp : ∀ n ∈ [p,q,r,w,x,y,z], Nat.Prime n) (hd : [p,q,r,w,x,y,z].Nodup)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrw : r ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hpos : let m := p*q*r*(w*x*y*z)
            0 < divisorFunctional m (fun t => rootWeight 2 (t / Real.log m))) :
    w*z < (p*q*r)*(x*y) ∧ x*y < (p*q*r)*(w*z) := by
  let l := fun n : ℕ => Real.log (n : ℝ)
  let m := p*q*r*(w*x*y*z)
  change 0 < divisorFunctional m (fun t => rootWeight 2 (t / l m)) at hpos
  have hformula := rank_seven_paired_quadratic_fold hp hd
  change divisorFunctional m (fun t => rootWeight 2 (t / l m)) =
    8/(l m)^2 * rankSevenPairSum (l p) (l q) (l r) (l w) (l x) (l y) (l z) at hformula
  rw [hformula] at hpos
  have hpair : 0 < rankSevenPairSum (l p) (l q) (l r) (l w) (l x) (l y) (l z) :=
    pos_of_mul_pos_right hpos (by positivity)
  have pp := (hp p (by simp)).pos
  have pq := (hp q (by simp)).pos
  have pr := (hp r (by simp)).pos
  have pw := (hp w (by simp)).pos
  have px := (hp x (by simp)).pos
  have py := (hp y (by simp)).pos
  have pz := (hp z (by simp)).pos
  have logle {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : l i ≤ l j :=
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  have hnear := abs_lt.mp (rank_seven_positive_closest_distance (Real.log_natCast_nonneg p)
    (logle pp hpq) (logle pq hqr) (logle pr hrw) (logle pw hwx) (logle px hxy) (logle py hyz) hpair)
  have compare {i j k o : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ho : 0 < o)
      (h : l i+l j < (l p+l q+l r)+(l k+l o)) : i*j < (p*q*r)*(k*o) := by
    have hlogs : Real.log (↑(i*j) : ℝ) < Real.log (↑((p*q*r)*(k*o)) : ℝ) := by
      simpa (disch := positivity) only [Nat.cast_mul, Real.log_mul] using h
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlogs
  exact ⟨compare pw pz px py (by linarith [hnear.2]),
    compare px py pw pz (by linarith [hnear.1])⟩

end GoldbachBridge.RoughReflection
