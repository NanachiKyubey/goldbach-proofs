import Mathlib

/-!
The product of consecutive moduli recovers the shifted polynomial equation.
The translate is the minimum of the six entries, so selecting one admissible
translate per shape gives an injection. All small scales cost a fixed cubic
multiple depending only on the polynomial.
-/

namespace Conjectures.Goldbach.ShapeTransportDivisors

open Polynomial Finset

def block (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => block b n * (b+n)

theorem block_shift (b : ℤ) (r : ℕ) : block b (r+1) = b*block (b+1) r := by
  induction r with
  | zero => simp [block]
  | succ r ih =>
    rw [block,ih]
    change (b*block (b+1) r)*(b+(r+1:ℕ)) = b*(block (b+1) r*((b+1)+(r:ℤ)))
    push_cast
    ring

/-- Clearing the denominators of consecutive fractions loses at most the factorial. -/
theorem block_dvd (r : ℕ) (b z : ℤ) (h : ∀ i : ℕ, i ≤ r → b+i ∣ z) :
    block b (r+1) ∣ (r.factorial:ℤ)*z := by
  induction r generalizing b with
  | zero => simpa [block] using h 0 (by omega)
  | succ r ih =>
    obtain ⟨u,hu⟩ := ih b (fun i hi => h i (by omega))
    have hshift (i : ℕ) (hi : i ≤ r) : (b+1)+i ∣ z := by
      simpa only [Nat.cast_add,Nat.cast_one,show b+((i:ℤ)+1)=b+1+i by ring] using h (i+1) (by omega)
    obtain ⟨v,hv⟩ := ih (b+1) hshift
    refine ⟨u-v,?_⟩
    have he1 : block b (r+1+1)*u = (b+(r+1:ℕ))*((r.factorial:ℤ)*z) := by rw [hu,block]; ring
    have he2 : block b (r+1+1)*v = b*((r.factorial:ℤ)*z) := by rw [hv,block_shift b (r+1)]; ring
    rw [mul_sub,he1,he2,Nat.factorial_succ]
    push_cast
    ring

theorem eval_test (Q : Polynomial ℤ) (h b : ℤ) :
    h+b ∣ Q.eval (-b) - Q.eval h := by
  have d : -b-h ∣ Q.eval (-b) - Q.eval h := Polynomial.sub_dvd_eval_sub _ _ _
  simpa only [show -b-h = -(h+b) by ring,neg_dvd] using d

theorem tests_exact (Q : Polynomial ℤ) (r : ℕ) (h B : ℤ)
    (bound : |(r.factorial:ℤ)*Q.eval h| < block (h+B) (r+1)) :
    Q.eval h = 0 ↔ ∀ i : ℕ, i ≤ r → h+B+i ∣ Q.eval (-B-i) := by
  constructor
  · intro he i hi
    simpa only [neg_add_rev,show -(i:ℤ) + -B = -B-i by ring,he,sub_zero,←add_assoc] using eval_test Q h (B+i)
  · intro htests
    have hd (i : ℕ) (hi : i ≤ r) : h+B+i ∣ Q.eval h := by
      have het := eval_test Q h (B+i)
      rw [←add_assoc,show -(B+(i:ℤ))= -B-i by ring] at het
      have hf := htests i hi
      exact (dvd_sub_right hf).mp het
    have hdiv := block_dvd r (h+B) (Q.eval h) hd
    by_contra hne
    have nzero : (r.factorial:ℤ)*Q.eval h ≠ 0 := mul_ne_zero (by positivity) hne
    have hp : 0 < block (h+B) (r+1) := lt_of_le_of_lt (abs_nonneg _) bound
    have hv : block (h+B) (r+1) ∣ |(r.factorial:ℤ)*Q.eval h| := by
      rcases le_total 0 ((r.factorial:ℤ)*Q.eval h) with hh | hh
      · rwa [abs_of_nonneg hh]
      · simpa only [abs_of_nonpos hh,dvd_neg] using hdiv
    exact (Int.le_of_dvd (abs_pos.mpr nzero) hv).not_gt bound

theorem block_lower (B : ℤ) (r : ℕ) (hB : 0 ≤ B) : B^r ≤ block B r := by
  induction r with
  | zero => simp [block]
  | succ r ih =>
    rw [pow_succ,block]
    exact mul_le_mul ih (by omega) hB (le_trans (pow_nonneg hB _) ih)

def coeffMass (P : Polynomial ℤ) : ℤ := ∑ i ∈ range (P.natDegree+1), |P.coeff i|

theorem eval_box (P : Polynomial ℤ) (x M : ℤ) (hM : 1 ≤ M) (hx : |x| ≤ M) :
    |P.eval x| ≤ coeffMass P * M^P.natDegree := by
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range (P.natDegree+1), |P.coeff i*x^i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (P.natDegree+1), |P.coeff i| * M^P.natDegree := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hx _).trans
        (pow_le_pow_right₀ hM (by have := mem_range.mp hi; omega))) (abs_nonneg _)
    _ = _ := (sum_mul ..).symm

theorem exact_linear_scale (P : Polynomial ℤ) (u v : Fin 3 → ℤ) (h M : ℤ)
    (hh : 0 ≤ h) (hM : 1 ≤ M)
    (threshold : (P.natDegree.factorial:ℤ)*(6*coeffMass P) < M)
    (hu : ∀ i, |h+u i| ≤ M) (hv : ∀ i, |h+v i| ≤ M) :
    (∑ i,P.eval (h+u i)) = (∑ i,P.eval (h+v i)) ↔ ∀ j : ℕ, j ≤ P.natDegree →
      h+M+j ∣ (∑ i,P.eval (-M-j+u i))-(∑ i,P.eval (-M-j+v i)) := by
  let Q : Polynomial ℤ := (∑ i,taylor (u i) P)-(∑ i,taylor (v i) P)
  have ev (x : ℤ) : Q.eval x = (∑ i,P.eval (x+u i))-(∑ i,P.eval (x+v i)) := by
    simp [Q,eval_finsetSum,taylor_eval]
  have single (z : Fin 3 → ℤ) (hz : ∀ i, |h+z i| ≤ M) :
      |∑ i,P.eval (h+z i)| ≤ 3*(coeffMass P*M^P.natDegree) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Fin.sum_univ_three]
    linarith only [eval_box P _ M hM (hz 0),eval_box P _ M hM (hz 1),eval_box P _ M hM (hz 2)]
  have hQ : |Q.eval h| ≤ 6*coeffMass P*M^P.natDegree := by
    rw [ev]
    exact (abs_sub _ _).trans (by linarith only [single u hu,single v hv])
  have fact : 0 ≤ (P.natDegree.factorial:ℤ) := by positivity
  have lg : |(P.natDegree.factorial:ℤ)*Q.eval h| < block (h+M) (P.natDegree+1) := by
    rw [abs_mul,abs_of_nonneg fact]
    calc
      _ ≤ (P.natDegree.factorial:ℤ)*(6*coeffMass P*M^P.natDegree) := mul_le_mul_of_nonneg_left hQ fact
      _ = ((P.natDegree.factorial:ℤ)*(6*coeffMass P))*M^P.natDegree := by ring
      _ < M*M^P.natDegree := mul_lt_mul_of_pos_right threshold (pow_pos (by omega) _)
      _ = M^(P.natDegree+1) := by ring
      _ ≤ (h+M)^(P.natDegree+1) := pow_le_pow_left₀ (by omega) (by omega) _
      _ ≤ _ := block_lower _ _ (by omega)
  simpa only [ev,sub_eq_zero] using tests_exact Q P.natDegree h M lg

end Conjectures.Goldbach.ShapeTransportDivisors

open Finset Polynomial

theorem Conjectures.Cuts.Task8a6d9e50d31039993b3ee174 :
have x1 : (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ) → ℤ := fun (x1 : (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ)) => ∑ x2 : Fin (3 : ℕ), x1.1 x2 - ∑ x2 : Fin (3 : ℕ), x1.2 x2; have x2 : Polynomial ℤ → (Fin (3 : ℕ) → ℤ) → ℤ → ℤ := fun (x2 : Polynomial ℤ) (x3 : Fin (3 : ℕ) → ℤ) (x4 : ℤ) => ∑ x5 : Fin (3 : ℕ), Polynomial.eval (x4 + x3 x5) x2; have x3 : Polynomial ℤ → ℕ → Finset ℕ → (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ) → Prop := fun (x3 : Polynomial ℤ) (x4 : ℕ) (x5 : Finset ℕ) (x6 : (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ)) => (∀ (x7 : Fin (3 : ℕ)), (0 : ℤ) ≤ x6.1 x7 ∧ (0 : ℤ) ≤ x6.2 x7) ∧ (∃ (x7 : Fin (3 : ℕ)), x6.1 x7 = (0 : ℤ) ∨ x6.2 x7 = (0 : ℤ)) ∧ ∃ (x7 : ℕ), (∀ (x8 : Fin (3 : ℕ)), (∃ x9 ∈ x5, (↑x9 : ℤ) = (↑x7 : ℤ) + x6.1 x8) ∧ ∃ x9 ∈ x5, (↑x9 : ℤ) = (↑x7 : ℤ) + x6.2 x8) ∧ ∀ x8 ≤ x3.natDegree, (↑x7 : ℤ) + ((↑x4 : ℤ) + (↑x8 : ℤ)) ∣ x2 x3 x6.1 (-((↑x4 : ℤ) + (↑x8 : ℤ))) - x2 x3 x6.2 (-((↑x4 : ℤ) + (↑x8 : ℤ))); ∀ (x4 : Polynomial ℤ),   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       ∀ (x6 : ℕ),         (2 : ℕ) ≤ x6 →           ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,             ∀ (x10 : ℝ) (x11 : Finset ((Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ))),               (∀ x12 ∈ x11, x3 x4 x6 x8 x12 ∧ x10 < |(↑(x1 x12) : ℝ)|) →                 have x13 : (Fin (3 : ℕ) → ↥x8) → Fin (3 : ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ↥x8) (x14 : Fin (3 : ℕ)) => (↑(↑(x13 x14) : ℕ) : ℤ);                 ∃ (x14 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8))), (∀ x15 ∈ x14, x2 x4 (x13 x15.1) (0 : ℤ) = x2 x4 (x13 x15.2) (0 : ℤ) ∧ x10 < |(↑(x1 (x13 x15.1, x13 x15.2)) : ℝ)|) ∧ (↑x11.card : ℝ) ≤ x5 * (↑x8.card : ℝ) ^ (3 : ℕ) + (↑x14.card : ℝ) := by
  classical
  dsimp only
  intro P
  let t := (P.natDegree.factorial:ℤ)*(6*Conjectures.Goldbach.ShapeTransportDivisors.coeffMass P)
  let T := t.toNat+1
  let B : ℝ := (T:ℝ)^3+1
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro M hM A hA R S hS
  let H (z : ↥S) : ℕ := ((hS z z.property).1.2.2).choose
  have dataH (z : ↥S) := ((hS z z.property).1.2.2).choose_spec
  let X (z : ↥S) (i : Fin 3) : ↥A :=
    ⟨((dataH z).1 i).1.choose,((dataH z).1 i).1.choose_spec.1⟩
  let Y (z : ↥S) (i : Fin 3) : ↥A :=
    ⟨((dataH z).1 i).2.choose,((dataH z).1 i).2.choose_spec.1⟩
  have ex (z : ↥S) (i : Fin 3) : ((X z i:ℕ):ℤ)=(H z:ℤ)+z.val.1 i := ((dataH z).1 i).1.choose_spec.2
  have ey (z : ↥S) (i : Fin 3) : ((Y z i:ℕ):ℤ)=(H z:ℤ)+z.val.2 i := ((dataH z).1 i).2.choose_spec.2
  let f (z : ↥S) : (Fin 3 → ↥A) × (Fin 3 → ↥A) := (X z,Y z)
  have orderH (z v : ↥S) (e : f z=f v) : (H v:ℤ) ≤ H z := by
    obtain ⟨i,hz|hz⟩ := (hS z z.property).1.2.1
    · have ee : ((X z i:ℕ):ℤ)=((X v i:ℕ):ℤ) := congrArg (fun k : (Fin 3 → ↥A) × (Fin 3 → ↥A) => ((k.1 i:ℕ):ℤ)) e
      rw [ex,ex,hz,add_zero] at ee
      have := ((hS v v.property).1.1 i).1
      omega
    · have ee : ((Y z i:ℕ):ℤ)=((Y v i:ℕ):ℤ) := congrArg (fun k : (Fin 3 → ↥A) × (Fin 3 → ↥A) => ((k.2 i:ℕ):ℤ)) e
      rw [ey,ey,hz,add_zero] at ee
      have := ((hS v v.property).1.1 i).2
      omega
  have hinj : Function.Injective f := by
    intro z v e
    have eqH : (H z:ℤ)=H v := le_antisymm (orderH v z e.symm) (orderH z v e)
    apply Subtype.ext
    apply Prod.ext
    · funext i
      have ee : ((X z i:ℕ):ℤ)=((X v i:ℕ):ℤ) := congrArg (fun k : (Fin 3 → ↥A) × (Fin 3 → ↥A) => ((k.1 i:ℕ):ℤ)) e
      rw [ex,ex,eqH] at ee
      exact add_left_cancel ee
    · funext i
      have ee : ((Y z i:ℕ):ℤ)=((Y v i:ℕ):ℤ) := congrArg (fun k : (Fin 3 → ↥A) × (Fin 3 → ↥A) => ((k.2 i:ℕ):ℤ)) e
      rw [ey,ey,eqH] at ee
      exact add_left_cancel ee
  by_cases large : T≤M
  · let E := (Finset.univ : Finset ↥S).image f
    refine ⟨E,?_,?_⟩
    · intro w hw
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hw
      have hu (i : Fin 3) : |(H z:ℤ)+z.val.1 i| ≤ M := by
        rw [←ex,abs_of_nonneg (by positivity)]
        exact_mod_cast (Finset.mem_Icc.mp (hA (X z i).property)).2
      have hv (i : Fin 3) : |(H z:ℤ)+z.val.2 i| ≤ M := by
        rw [←ey,abs_of_nonneg (by positivity)]
        exact_mod_cast (Finset.mem_Icc.mp (hA (Y z i).property)).2
      have threshold : t < (M:ℤ) := by dsimp [T] at large; omega
      have he := (Conjectures.Goldbach.ShapeTransportDivisors.exact_linear_scale P z.val.1 z.val.2 (H z:ℤ) M
        (by positivity) (by exact_mod_cast (show 1≤M by omega)) threshold hu hv).mpr (fun j hj => by
          have test := (dataH z).2 j hj
          change (H z:ℤ)+((M:ℤ)+j) ∣
            (∑ i,P.eval (-((M:ℤ)+j)+z.val.1 i))-(∑ i,P.eval (-((M:ℤ)+j)+z.val.2 i)) at test
          rwa [←add_assoc,show -((M:ℤ)+j) = -(M:ℤ)-j by ring] at test)
      constructor
      · change (∑ i,P.eval (0+((X z i:ℕ):ℤ)))=(∑ i,P.eval (0+((Y z i:ℕ):ℤ)))
        simpa only [zero_add,ex,ey] using he
      · have eqgap : (∑ i,((X z i:ℕ):ℤ))-(∑ i,((Y z i:ℕ):ℤ))=(∑ i,z.val.1 i)-(∑ i,z.val.2 i) := by
          simp only [Fin.sum_univ_three,ex,ey]
          ring
        change R < |(((∑ i,((X z i:ℕ):ℤ))-(∑ i,((Y z i:ℕ):ℤ)) : ℤ):ℝ)|
        rw [eqgap]
        exact (hS z z.property).2
    · have he : E.card = S.card := by simp [E,Finset.card_image_of_injective _ hinj]
      rw [he]
      linarith only [show 0≤B*(A.card:ℝ)^3 by dsimp [B]; positivity]
  · have hcA : A.card ≤ M := (Finset.card_le_card hA).trans (by simp [Nat.card_Icc])
    have haT : (A.card:ℝ) ≤ (T:ℝ) := by exact_mod_cast (show A.card ≤ T by omega)
    have hc : S.card ≤ A.card^3*A.card^3 := by
      simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f hinj
    have hp : (A.card:ℝ)^3 ≤ B := (pow_le_pow_left₀ (by positivity) haT 3).trans (by dsimp [B]; linarith)
    refine ⟨∅,by simp,?_⟩
    simp only [Finset.card_empty,Nat.cast_zero,add_zero]
    calc
      (S.card:ℝ) ≤ (A.card:ℝ)^3*(A.card:ℝ)^3 := by exact_mod_cast hc
      _ ≤ B*(A.card:ℝ)^3 := mul_le_mul_of_nonneg_right hp (by positivity)
