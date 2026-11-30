import Mathlib
import Conjectures.Cuts.Task4258c8db4b0e59f69cc4fa33

open scoped BigOperators

noncomputable section

namespace QuarticWindowResearch

def moment (a : Fin 4 → ℤ) (j : ℕ) : ℤ := ∑ i, a i ^ j

theorem characteristic_identity (a : Fin 4 → ℤ) (t : ℤ) :
    24 * (∏ i : Fin 4, (t - a i)) =
      24*t^4 - 24*moment a 1*t^3 +
      12*((moment a 1)^2 - moment a 2)*t^2 -
      4*((moment a 1)^3 - 3*moment a 1*moment a 2 + 2*moment a 3)*t +
      (moment a 1)^4 - 6*(moment a 1)^2*moment a 2 + 3*(moment a 2)^2 +
      8*moment a 1*moment a 3 - 6*moment a 4 := by
  simp only [moment, Fin.sum_univ_four, Fin.prod_univ_four, pow_one]
  ring

theorem range_of_moments (a b : Fin 4 → ℤ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → moment a j = moment b j) :
    ∀ i : Fin 4, ∃ j : Fin 4, b i = a j := by
  intro i
  have ha := characteristic_identity a (b i)
  have hb := characteristic_identity b (b i)
  have hz : (∏ j : Fin 4, (b i - b j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [h 1 (by omega) (by omega), h 2 (by omega) (by omega),
    h 3 (by omega) (by omega), h 4 (by omega) (by omega)] at ha
  have hp : (∏ j : Fin 4, (b i - a j)) = 0 := by omega
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨j, sub_eq_zero.mp hj⟩

theorem small_digit {X d v : ℤ} (bound : |d| < X) (heq : X*v + d = 0) : d = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show X ∣ d from ⟨-v, by linarith⟩)
  have hx : 0 ≤ X := le_trans (abs_nonneg d) bound.le
  have hh : (d.natAbs : ℤ) < (X.natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs, abs_of_nonneg hx] using bound
  exact_mod_cast hh

theorem moment_le (u : Fin 4 → ℤ) (H : ℕ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ H) (j : ℕ) (hj : j ≤ 4) :
    0 ≤ moment u j ∧ moment u j ≤ 4*((H:ℤ)+1)^4 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => pow_nonneg (hu i).1 j
  calc
    moment u j ≤ ∑ _i : Fin 4, ((H:ℤ)+1)^4 := by
      apply Finset.sum_le_sum
      intro i _
      exact (pow_le_pow_left₀ (hu i).1
        (by linarith [(hu i).2] : u i ≤ (H:ℤ)+1) j).trans
        (pow_le_pow_right₀ (by omega : 1 ≤ (H:ℤ)+1) hj)
    _ = _ := by simp

def threshold (P : Polynomial ℤ) : ℕ :=
  32 * ((P.coeff 1).natAbs + (P.coeff 2).natAbs +
    (P.coeff 3).natAbs + (P.coeff 4).natAbs + 1)

theorem short_window_range (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (X H : ℕ) (hX : threshold P * (H+1)^4 ≤ X)
    (a b : Fin 4 → ℕ)
    (hab : ∀ i, a i ∈ Finset.Icc X (X+H) ∧ b i ∈ Finset.Icc X (X+H))
    (heval : (∑ i, P.eval (a i : ℤ)) = ∑ i, P.eval (b i : ℤ)) :
    ∀ i : Fin 4, ∃ j : Fin 4, b i = a j := by
  let c := P.coeff
  have hfour : c 4 ≠ 0 := by
    change P.coeff 4 ≠ 0
    rw [← hP, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hP)
  let u (i : Fin 4) : ℤ := (a i : ℤ) - X
  let v (i : Fin 4) : ℤ := (b i : ℤ) - X
  have uv (i : Fin 4) : (0 ≤ u i ∧ u i ≤ H) ∧ (0 ≤ v i ∧ v i ≤ H) := by
    have hi := hab i
    simp only [Finset.mem_Icc] at hi
    dsimp [u,v]
    omega
  let d (j : ℕ) := moment u j - moment v j
  let B : ℤ := ((H:ℤ)+1)^4
  have hB : 0 < B := by dsimp [B]; positivity
  have hd (j : ℕ) (hj : j ≤ 4) : |d j| ≤ 4*B := by
    have hu := moment_le u H (fun i => (uv i).1) j hj
    have hv := moment_le v H (fun i => (uv i).2) j hj
    apply abs_le.mpr
    dsimp [d,B]
    constructor <;> omega
  have hscale : 32*(|c 1|+|c 2|+|c 3|+|c 4|+1)*B ≤ (X:ℤ) := by
    have hn : ((threshold P : ℕ):ℤ)*((H:ℤ)+1)^4 ≤ (X:ℤ) := by exact_mod_cast hX
    simpa [threshold,c,B,Int.natCast_natAbs] using hn
  have term (k j : ℕ) (hj : j ≤ 4) : |c k*d j| ≤ |c k| * (4*B) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd j hj) (abs_nonneg _)
  have pos (i : ℕ) : 0 ≤ |c i| * B := mul_nonneg (abs_nonneg _) hB.le
  have hXp : (X:ℤ) ≠ 0 := by
    linarith only [hscale,hB,pos 1,pos 2,pos 3,pos 4]
  have eval (y : ℤ) : P.eval y = c 0+c 1*y+c 2*y^2+c 3*y^3+c 4*y^4 := by
    rw [Polynomial.eval_eq_sum_range,hP]
    simp [Finset.sum_range_succ,c]
  have equation : (X:ℤ)*((X:ℤ)*((X:ℤ)*(4*c 4*d 1) +
        (6*c 4*d 2+3*c 3*d 1)) + (4*c 4*d 3+3*c 3*d 2+2*c 2*d 1)) +
        (c 4*d 4+c 3*d 3+c 2*d 2+c 1*d 1) = 0 := by
    simp only [Fin.sum_univ_four,eval] at heval
    dsimp [d,moment,u,v]
    simp only [Fin.sum_univ_four]
    linear_combination heval
  have low : c 4*d 4+c 3*d 3+c 2*d 2+c 1*d 1 = 0 := by
    apply small_digit (v := (X:ℤ)*((X:ℤ)*(4*c 4*d 1) +
      (6*c 4*d 2+3*c 3*d 1)) + (4*c 4*d 3+3*c 3*d 2+2*c 2*d 1)) _ equation
    have t1 := abs_add_le (c 4*d 4) (c 3*d 3)
    have t2 := abs_add_le (c 4*d 4+c 3*d 3) (c 2*d 2)
    have t3 := abs_add_le (c 4*d 4+c 3*d 3+c 2*d 2) (c 1*d 1)
    linarith only [t1,t2,t3,term 4 4 (by omega),term 3 3 (by omega),
      term 2 2 (by omega),term 1 1 (by omega),hscale,hB,pos 1,pos 2,pos 3,pos 4]
  rw [low,add_zero] at equation
  have rest := (mul_eq_zero.mp equation).resolve_left hXp
  have mid : 4*c 4*d 3+3*c 3*d 2+2*c 2*d 1 = 0 := by
    apply small_digit (v := (X:ℤ)*(4*c 4*d 1) + (6*c 4*d 2+3*c 3*d 1)) _ rest
    have t1 := abs_add_le (4*(c 4*d 3)) (3*(c 3*d 2))
    have t2 := abs_add_le (4*(c 4*d 3)+3*(c 3*d 2)) (2*(c 2*d 1))
    rw [abs_mul (4:ℤ), abs_mul (3:ℤ)] at t1
    rw [abs_mul (2:ℤ)] at t2
    norm_num only at t1 t2
    simp only [← mul_assoc] at t1 t2
    linarith only [t1,t2,term 4 3 (by omega),term 3 2 (by omega),
      term 2 1 (by omega),hscale,hB,pos 1,pos 2,pos 3,pos 4]
  rw [mid,add_zero] at rest
  have upper := (mul_eq_zero.mp rest).resolve_left hXp
  have high : 6*c 4*d 2+3*c 3*d 1 = 0 := by
    apply small_digit (v := 4*c 4*d 1) _ upper
    have t := abs_add_le (6*(c 4*d 2)) (3*(c 3*d 1))
    rw [abs_mul (6:ℤ), abs_mul (3:ℤ)] at t
    norm_num only at t
    simp only [← mul_assoc] at t
    linarith only [t,term 4 2 (by omega),term 3 1 (by omega),
      hscale,hB,pos 1,pos 2,pos 3,pos 4]
  rw [high,add_zero] at upper
  have top := (mul_eq_zero.mp upper).resolve_left hXp
  have d1 : d 1 = 0 := by simpa [hfour] using top
  have d2 : d 2 = 0 := by simpa [d1,hfour] using high
  have d3 : d 3 = 0 := by simpa [d1,d2,hfour] using mid
  have d4 : d 4 = 0 := by simpa [d1,d2,d3,hfour] using low
  have hm : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → moment u j = moment v j := by
    intro j h1 h4
    interval_cases j <;> exact sub_eq_zero.mp (by assumption)
  intro i
  obtain ⟨j,hj⟩ := range_of_moments u v hm i
  refine ⟨j, ?_⟩
  dsimp [u,v] at hj
  omega

def tuples (A : Finset ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset (fun _ => A)

def value (P : Polynomial ℤ) (a : Fin 4 → ℕ) : ℤ :=
  ∑ i, P.eval (a i : ℤ)

def collisionCount (P : Polynomial ℤ) (A : Finset ℕ) : ℕ := by
  classical
  exact (((tuples A).product (tuples A)).filter
    (fun z => value P z.1 = value P z.2)).card

def eighthMoment (P : Polynomial ℤ) (A : Finset ℕ) : ℝ :=
  intervalIntegral (fun t : ℝ =>
    ‖∑ n ∈ A, Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ ^ 8)
    0 1 MeasureTheory.volume

theorem short_window_collision_bound (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (X H : ℕ) (hX : threshold P * (H+1)^4 ≤ X)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc X (X+H)) :
    collisionCount P A ≤ 256*A.card^4 := by
  classical
  let Q := tuples A
  let S := (Q.product Q).filter (fun z => value P z.1 = value P z.2)
  let B := Q.product (Finset.univ : Finset (Fin 4 → Fin 4))
  let f : ((Fin 4 → ℕ) × (Fin 4 → Fin 4)) → ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
    fun z => (z.1, fun i => z.1 (z.2 i))
  have hsub : S ⊆ B.image f := by
    intro z hz
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
    have hc : ∀ i : Fin 4, ∃ j : Fin 4, z.2 i = z.1 j := by
      apply short_window_range P hP X H hX z.1 z.2
      · intro i
        exact ⟨hA (Fintype.mem_piFinset.mp ha i), hA (Fintype.mem_piFinset.mp hb i)⟩
      · exact he
    choose g hg using hc
    apply Finset.mem_image.mpr
    refine ⟨(z.1,g), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, ?_⟩
    change (z.1, fun i => z.1 (g i)) = z
    apply Prod.ext
    · rfl
    · funext i
      exact (hg i).symm
  change S.card ≤ _
  calc
    S.card ≤ (B.image f).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ = 256*A.card^4 := by
      simp [B,Q,tuples,Fintype.card_piFinset,mul_comm]

theorem eighthMoment_eq_collisionCount (P : Polynomial ℤ) (A : Finset ℕ) :
    eighthMoment P A = (collisionCount P A : ℝ) := by
  classical
  unfold eighthMoment collisionCount tuples value
  convert Conjectures.Cuts.Task4258c8db4b0e59f69cc4fa33 (fun n => P.eval (n : ℤ)) A using 1

theorem short_window_eighthMoment (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (X H : ℕ) (hX : threshold P * (H+1)^4 ≤ X)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc X (X+H)) :
    eighthMoment P A ≤ 256*(A.card:ℝ)^4 := by
  rw [eighthMoment_eq_collisionCount]
  exact_mod_cast short_window_collision_bound P hP X H hX A hA

end QuarticWindowResearch


theorem Conjectures.Cuts.Task26b9405310c4ec0b408157f6 :
(∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     ∀ (x3 x4 : ℕ),       (32 : ℕ) * ((x1.coeff (1 : ℕ)).natAbs + (x1.coeff (2 : ℕ)).natAbs + (x1.coeff (3 : ℕ)).natAbs + (x1.coeff (4 : ℕ)).natAbs + (1 : ℕ)) * (x4 + (1 : ℕ)) ^ (4 : ℕ) ≤ x3 →         ∀ x6 ⊆ Finset.Icc x3 (x3 + x4),           have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ x6, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x9) x1) * ↑x8);           ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x8 x9‖ ^ (8 : ℕ) ≤ (256 : ℝ) * ↑x6.card ^ (4 : ℕ)) := by
  intro P hP X H hX A hA
  change QuarticWindowResearch.eighthMoment P A ≤ 256*(A.card:ℝ)^4
  exact QuarticWindowResearch.short_window_eighthMoment P hP X H hX A hA
