import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Cuts.RoundSquare

private noncomputable def roundDown (q t : ℝ) := (⌊t*q⌋ : ℝ)/q

private lemma round_error {q : ℝ} (hq : 0 < q) (t : ℝ) : |roundDown q t-t| ≤ 1/q := by
  have hz : |(⌊t*q⌋:ℝ)-t*q| ≤ 1 := by
    have h₁ := Int.floor_le (t*q)
    have h₂ := Int.lt_floor_add_one (t*q)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h : roundDown q t-t = ((⌊t*q⌋:ℝ)-t*q)/q := by
    unfold roundDown
    field_simp
  rw [h,abs_div,abs_of_pos hq]
  exact div_le_div_of_nonneg_right hz hq.le

private lemma abs_near {A a e : ℝ} (h : |A-a| ≤ e) : |A| ≤ |a| + e := by
  calc
    |A| = |A-a+a| := by rw [sub_add_cancel]
    _ ≤ |A-a|+|a| := abs_add_le _ _
    _ ≤ _ := by linarith

private lemma squared_error {A a e : ℝ} (h : |A-a| ≤ e) (hA : |A| ≤ 2)
    (ha : |a| ≤ 1) : |A^2-a^2| ≤ 3*e := by
  rw [sq_sub_sq,abs_mul]
  have hsum : |A+a| ≤ 3 := (abs_add_le _ _).trans (by linarith)
  nlinarith only [mul_le_mul h hsum (abs_nonneg _) (le_trans (abs_nonneg _) h),
    mul_le_mul hsum h (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)]

private lemma term_error {A a X x u e : ℝ} (hA : |A| ≤ 2) (ha : |A-a| ≤ e)
    (hx : |X-x| ≤ e) (hu : |u-x| ≤ 5) :
    |A*(u-X)-a*(u-x)| ≤ 7*e := by
  calc
    _ = |(A-a)*(u-x)+A*(x-X)| := by congr 1; ring
    _ ≤ |(A-a)*(u-x)|+|A*(x-X)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_sub_comm x X]
      linarith only [mul_le_mul ha hu (abs_nonneg _) (le_trans (abs_nonneg _) ha),
        mul_le_mul hA hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

private lemma interior {A B a b e : ℝ} (he : 0 ≤ e) (ha : |A-a| ≤ 7*e)
    (hb : |B-b| ≤ 7*e) (h : |A+B| < 1/2-16*e) : |a+b| < 1/2 := by
  have hd : |(a+b)-(A+B)| ≤ 14*e := by
    rw [show (a+b)-(A+B) = (a-A)+(b-B) by ring]
    calc
      _ ≤ |a-A|+|b-B| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm a A,abs_sub_comm b B]; linarith
  linarith only [abs_near hd, h, he]

end Conjectures.Cuts.RoundSquare

open Conjectures.Cuts.RoundSquare

theorem Conjectures.Cuts.Task3432b46d5084e18c2dbc4939 : (have x1 : ℕ → (Fin (4 : ℕ) → ℤ) → Fin (4 : ℕ) → ℝ := fun (x1 : ℕ) (x2 : Fin (4 : ℕ) → ℤ) (x3 : Fin (4 : ℕ)) => ↑(x2 x3) / ↑x1; have x2 : ℝ → ℕ → (Fin (4 : ℕ) → ℤ) → Prop := fun (x2 : ℝ) (x3 : ℕ) (x4 : Fin (4 : ℕ) → ℤ) =>   have x5 : ℝ := x1 x3 x4 (0 : Fin (4 : ℕ));   have x6 : ℝ := x1 x3 x4 (1 : Fin (4 : ℕ));   have x7 : ℝ := x1 x3 x4 (2 : Fin (4 : ℕ));   have x8 : ℝ := x1 x3 x4 (3 : Fin (4 : ℕ));   |x7 ^ (2 : ℕ) + x8 ^ (2 : ℕ) - (1 : ℝ)| ≤ (6 : ℝ) / ↑x3 ∧ |x7| + |x8| ≤ (2 : ℝ) * x5 + (4 : ℝ) / ↑x3 ∧ |x7| + |x8| ≤ (2 : ℝ) * (x2 - x5) + (4 : ℝ) / ↑x3 ∧ |x7| + |x8| ≤ (2 : ℝ) * x6 + (4 : ℝ) / ↑x3 ∧ |x7| + |x8| ≤ (2 : ℝ) * (x2 - x6) + (4 : ℝ) / ↑x3; have x3 : ℕ → (Fin (4 : ℕ) → ℤ) → ℝ → ℝ → Prop := fun (x3 : ℕ) (x4 : Fin (4 : ℕ) → ℤ) (x5 x6 : ℝ) =>   have x7 : ℝ := x1 x3 x4 (0 : Fin (4 : ℕ));   have x8 : ℝ := x1 x3 x4 (1 : Fin (4 : ℕ));   have x9 : ℝ := x1 x3 x4 (2 : Fin (4 : ℕ));   have x10 : ℝ := x1 x3 x4 (3 : Fin (4 : ℕ));   |x9 * (x5 - x7) + x10 * (x6 - x8)| < (1 / 2 : ℝ) - (16 : ℝ) / ↑x3 ∧ |-x10 * (x5 - x7) + x9 * (x6 - x8)| < (1 / 2 : ℝ) - (16 : ℝ) / ↑x3; ∀ (x4 : ℝ), (0 : ℝ) ≤ x4 → x4 ≤ (5 : ℝ) → ∀ (x7 : ℕ), (64 : ℕ) ≤ x7 → ∀ (x9 x10 x11 x12 : ℝ), x11 ^ (2 : ℕ) + x12 ^ (2 : ℕ) = (1 : ℝ) → |x11| + |x12| ≤ (2 : ℝ) * x9 → |x11| + |x12| ≤ (2 : ℝ) * (x4 - x9) → |x11| + |x12| ≤ (2 : ℝ) * x10 → |x11| + |x12| ≤ (2 : ℝ) * (x4 - x10) → ∃ (x18 : Fin (4 : ℕ) → ℤ), x2 x4 x7 x18 ∧ |x1 x7 x18 (0 : Fin (4 : ℕ)) - x9| ≤ (1 : ℝ) / ↑x7 ∧ |x1 x7 x18 (1 : Fin (4 : ℕ)) - x10| ≤ (1 : ℝ) / ↑x7 ∧ |x1 x7 x18 (2 : Fin (4 : ℕ)) - x11| ≤ (1 : ℝ) / ↑x7 ∧ |x1 x7 x18 (3 : Fin (4 : ℕ)) - x12| ≤ (1 : ℝ) / ↑x7 ∧ ∀ (x19 x20 : ℝ), (0 : ℝ) ≤ x19 → x19 ≤ (5 : ℝ) → (0 : ℝ) ≤ x20 → x20 ≤ (5 : ℝ) → x3 x7 x18 x19 x20 → |x11 * (x19 - x9) + x12 * (x20 - x10)| < (1 / 2 : ℝ) ∧ |-x12 * (x19 - x9) + x11 * (x20 - x10)| < (1 / 2 : ℝ)) := by
  dsimp only
  intro L _ hL N hN x y a b hn hx hx' hy hy'
  let q : ℝ := N
  let e := 1/q
  let R := roundDown q
  have hq1 : 1 ≤ q := by dsimp [q]; exact_mod_cast (show 1 ≤ N by omega)
  have hq : 0 < q := by linarith
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := (div_le_one hq).mpr hq1
  have hround (t : ℝ) : |R t-t| ≤ e := round_error hq t
  have ha : |a| ≤ 1 := (sq_le_one_iff_abs_le_one a).mp (by linarith [sq_nonneg b])
  have hb : |b| ≤ 1 := (sq_le_one_iff_abs_le_one b).mp (by linarith [sq_nonneg a])
  have hAr : |R a| ≤ 2 := by linarith [abs_near (hround a)]
  have hBr : |R b| ≤ 2 := by linarith [abs_near (hround b)]
  have hnorm : |(R a)^2+(R b)^2-1| ≤ 6*e := by
    rw [show (R a)^2+(R b)^2-1 = ((R a)^2-a^2)+((R b)^2-b^2) by linarith]
    calc
      _ ≤ |(R a)^2-a^2|+|(R b)^2-b^2| := abs_add_le _ _
      _ ≤ 6*e := by linarith only [squared_error (hround a) hAr ha,squared_error (hround b) hBr hb]
  let z : Fin 4 → ℤ := fun i => if i = 0 then ⌊x*q⌋ else if i = 1 then ⌊y*q⌋
    else if i = 2 then ⌊a*q⌋ else ⌊b*q⌋
  refine ⟨z,?_,hround x,hround y,hround a,hround b,?_⟩
  · change |(R a)^2+(R b)^2-1| ≤ 6/q ∧
      |R a|+|R b| ≤ 2*R x+4/q ∧ |R a|+|R b| ≤ 2*(L-R x)+4/q ∧
      |R a|+|R b| ≤ 2*R y+4/q ∧ |R a|+|R b| ≤ 2*(L-R y)+4/q
    have herr := add_le_add (abs_near (hround a)) (abs_near (hround b))
    obtain ⟨hxl,hxr⟩ := abs_le.mp (hround x)
    obtain ⟨hyl,hyr⟩ := abs_le.mp (hround y)
    rw [show 6/q = 6*e by dsimp [e]; ring, show 4/q = 4*e by dsimp [e]; ring]
    exact ⟨hnorm,by linarith,by linarith,by linarith,by linarith⟩
  · intro u v hu hu' hv hv' hh
    change |R a*(u-R x)+R b*(v-R y)| < 1/2-16/q ∧
      |(-R b)*(u-R x)+R a*(v-R y)| < 1/2-16/q at hh
    rw [show 16/q = 16*e by dsimp [e]; ring] at hh
    have hux : |u-x| ≤ 5 := abs_le.mpr ⟨by linarith [abs_nonneg a,abs_nonneg b],
      by linarith [abs_nonneg a,abs_nonneg b]⟩
    have hvy : |v-y| ≤ 5 := abs_le.mpr ⟨by linarith [abs_nonneg a,abs_nonneg b],
      by linarith [abs_nonneg a,abs_nonneg b]⟩
    have hneg : |(-R b)-(-b)| ≤ e := by
      rw [show (-R b)-(-b) = -(R b-b) by ring,abs_neg]
      exact hround b
    exact ⟨interior he (term_error hAr (hround a) (hround x) hux)
        (term_error hBr (hround b) (hround y) hvy) hh.1,
      interior he (term_error (by simpa using hBr : |-(R b)| ≤ 2) hneg (hround x) hux)
        (term_error hAr (hround a) (hround y) hvy) hh.2⟩
