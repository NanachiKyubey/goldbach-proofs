import GoldbachBridge.RankSevenPairing
import GoldbachBridge.ShortPrimeGate

namespace GoldbachBridge.RoughReflection

/-- The two complementary sections that survive when the second two-pair
partition reaches the edge of the three-prime support. -/
noncomputable def rankSevenCrossing (a b c w t : ℝ) : ℝ :=
  threeSection a b c ((a+b+c-|t-w|)/2) - threeSection a b c ((a+b+c-|t+w|)/2)

/-- If `a+b+c+w ≤ x+z-y`, the rank-seven sum depends on the three largest
steps only through their signed difference `x+y-z`. -/
theorem rank_seven_crossing_identity {a b c w x y z : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcw : c ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hcut : a+b+c+w ≤ x+z-y) :
    rankSevenPairSum a b c w x y z = rankSevenCrossing a b c w (x+y-z) := by
  let A := a+b+c
  let B := w+x+y+z
  let K := fun d => threeSection a b c ((A-d)/2)
  have zero_far (s : ℝ) (hs : A ≤ s) : K |s| = 0 := by
    have ht : (A-|s|)/2 ≤ 0 := by linarith [le_abs_self s]
    change threeSection a b c ((A-|s|)/2) = 0
    rw [three_section_first_interval ha hab hbc (ht.trans ha), max_eq_right ht]
    norm_num
  change K |B| + K |(z+w)-(x+y)| + K |(z+x)-(w+y)| + K |(z+y)-(w+x)| -
    K |B-2*w| - K |B-2*x| - K |B-2*y| - K |B-2*z| = K |x+y-z-w| - K |x+y-z+w|
  rw [zero_far B (by dsimp [A,B]; linarith),
    zero_far ((z+x)-(w+y)) (by dsimp [A]; linarith),
    zero_far ((z+y)-(w+x)) (by dsimp [A]; linarith),
    zero_far (B-2*w) (by dsimp [A,B]; linarith),
    zero_far (B-2*x) (by dsimp [A,B]; linarith),
    zero_far (B-2*y) (by dsimp [A,B]; linarith),
    show (z+w)-(x+y) = -(x+y-z-w) by ring, abs_neg,
    show B-2*z = x+y-z+w by dsimp [B]; ring]
  ring

private noncomputable def squareHinge (t : ℝ) : ℝ := (max t 0)^2

private theorem square_hinge_increment {A u v s : ℝ} (hA : 0 ≤ A) (hu : u ≤ A/2)
    (hv : v ≤ u) (hs : 0 ≤ s) :
    0 ≤ squareHinge (u-s) - squareHinge (v-s) ∧
      squareHinge (u-s) - squareHinge (v-s) ≤ A*(u-v) := by
  let pu := max (u-s) 0
  let pv := max (v-s) 0
  have hpv : 0 ≤ pv := le_max_right ..
  have hp : pv ≤ pu := max_le_max_right _ (by linarith : v-s ≤ u-s)
  have hpu : pu ≤ A/2 := max_le (by linarith) (by linarith)
  have hdiff : pu-pv ≤ u-v := by
    have h := max_sub_max_le_max (u-s) 0 (v-s) 0
    simpa only [sub_self, show u-s-(v-s) = u-v by ring,
      max_eq_left (sub_nonneg.mpr hv)] using h
  change 0 ≤ pu^2-pv^2 ∧ pu^2-pv^2 ≤ A*(u-v)
  rw [show pu^2-pv^2 = (pu-pv)*(pu+pv) by ring]
  have hsum : 0 ≤ pu+pv := by linarith
  exact ⟨mul_nonneg (sub_nonneg.mpr hp) hsum,
    (mul_le_mul hdiff (by linarith : pu+pv ≤ A) hsum (sub_nonneg.mpr hv)).trans_eq (mul_comm ..)⟩

private theorem three_section_hinges (a b c t : ℝ) :
    threeSection a b c t =
      squareHinge t - squareHinge (t-a) - squareHinge (t-b) - squareHinge (t-c) +
      squareHinge (t-(a+b)) + squareHinge (t-(a+c)) + squareHinge (t-(b+c)) -
        squareHinge (t-(a+b+c)) := by
  simp only [sub_add_eq_sub_sub]
  rfl

/-- On the increasing half, each of the four positively signed quadratic
hinges has increment at most the span times the displacement. -/
private theorem three_section_increment {a b c u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hu : u ≤ (a+b+c)/2) (hv : v ≤ u) :
    threeSection a b c u - threeSection a b c v ≤ 4*(a+b+c)*(u-v) := by
  have h (s : ℝ) (hs : 0 ≤ s) := square_hinge_increment (by linarith : 0 ≤ a+b+c) hu hv hs
  have zero_step := (h 0 le_rfl).2
  simp only [sub_zero] at zero_step
  rw [three_section_hinges, three_section_hinges]
  linarith only [zero_step, (h a ha).1, (h b hb).1, (h c hc).1,
    (h (a+b) (by linarith)).2, (h (a+c) (by linarith)).2, (h (b+c) (by linarith)).2,
    (h (a+b+c) (by linarith)).1]

private theorem crossing_nonneg_bounds {a b c w t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    0 ≤ rankSevenCrossing a b c w t ∧ rankSevenCrossing a b c w t ≤ 4*(a+b+c+w)*t := by
  let A := a+b+c
  let u := (A-|t-w|)/2
  let v := (A-|t+w|)/2
  have hd : |t-w| ≤ |t+w| := by
    rw [abs_of_nonneg (add_nonneg ht hw)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hvu : v ≤ u := by dsimp [u,v]; linarith
  have hu : u ≤ A/2 := by dsimp [u]; linarith [abs_nonneg (t-w)]
  have hgap : u-v ≤ t := by
    dsimp only [u,v]
    rw [abs_of_nonneg (add_nonneg ht hw)]
    linarith [neg_le_abs (t-w)]
  change 0 ≤ threeSection a b c u - threeSection a b c v ∧
    threeSection a b c u - threeSection a b c v ≤ 4*(A+w)*t
  refine ⟨sub_nonneg.mpr (three_section_monotone_left ha hb hc (hvu.trans hu) hu hvu), ?_⟩
  calc _ ≤ 4*A*(u-v) := three_section_increment ha hb hc hu hvu
       _ ≤ 4*A*t := mul_le_mul_of_nonneg_left hgap (by dsimp [A]; positivity)
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ht

private theorem crossing_odd (a b c w t : ℝ) :
    rankSevenCrossing a b c w (-t) = -rankSevenCrossing a b c w t := by
  unfold rankSevenCrossing
  rw [show -t-w = -(t+w) by ring, show -t+w = -(t-w) by ring, abs_neg, abs_neg]
  ring

private theorem crossing_bounds {a b c w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (t : ℝ) :
    rankSevenCrossing a b c w t ≤ 4*(a+b+c+w)*max t 0 ∧
    |rankSevenCrossing a b c w t| ≤ 4*(a+b+c+w)*|t| := by
  rcases le_total 0 t with ht | ht
  · have h := crossing_nonneg_bounds ha hb hc hw ht
    rw [max_eq_left ht, abs_of_nonneg ht, abs_of_nonneg h.1]
    exact ⟨h.2,h.2⟩
  · have h := crossing_nonneg_bounds ha hb hc hw (neg_nonneg.mpr ht)
    rw [crossing_odd] at h
    have hf := neg_nonneg.mp h.1
    rw [max_eq_right ht, mul_zero, abs_of_nonpos ht, abs_of_nonpos hf]
    exact ⟨hf,h.2⟩

/-- In the crossing region, a positive contribution costs at most four times the
four-step span times the positive part of `x+y-z`. -/
theorem rank_seven_crossing_bound {a b c w x y z : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcw : c ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hcut : a+b+c+w ≤ x+z-y) :
    rankSevenPairSum a b c w x y z ≤ 4*(a+b+c+w)*max (x+y-z) 0 := by
  rw [rank_seven_crossing_identity ha hab hbc hcw hwx hxy hyz hcut]
  exact (crossing_bounds ha (by linarith) (by linarith) (by linarith) _).1

theorem rank_seven_crossing_nonpositive {a b c w x y z : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcw : c ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hcut : a+b+c+w ≤ x+z-y) (hside : x+y ≤ z) :
    rankSevenPairSum a b c w x y z ≤ 0 := by
  simpa only [max_eq_right (sub_nonpos.mpr hside), mul_zero] using
    rank_seven_crossing_bound ha hab hbc hcw hwx hxy hyz hcut

theorem rank_seven_crossing_abs_bound {a b c w x y z : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcw : c ≤ w) (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hcut : a+b+c+w ≤ x+z-y) :
    |rankSevenPairSum a b c w x y z| ≤ 4*(a+b+c+w)*|x+y-z| := by
  rw [rank_seven_crossing_identity ha hab hbc hcw hwx hxy hyz hcut]
  exact (crossing_bounds ha (by linarith) (by linarith) (by linarith) _).2

end GoldbachBridge.RoughReflection
