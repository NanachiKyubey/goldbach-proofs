import Mathlib
import Conjectures.Cuts.Task6714f23562a7153bc9829e85

/-!
# Counting selected coordinate-sum gaps

Pick a translation placing each normalized pattern in the given set.
The common minimum recovers the translation, so this choice is injective.
Above an explicit finite threshold, the consecutive divisor tests recover
the polynomial equation. Within each prescribed gap, autocorrelation is
bounded by the zero shift. The polynomial zero-shift estimate is due to
SaladDay in project contribution 5350. All constants are uniform in the set.
-/

namespace Conjectures.Goldbach.PatternAutocorrelation

open Finset

noncomputable section
open Classical

private theorem fiber_products {α β : Type*} [Fintype α] (F G : α → β) (S : Finset β)
    (hf : ∀ x, F x ∈ S) :
    (univ.filter (fun z : α × α => F z.1 = G z.2)).card =
      ∑ k ∈ S,(univ.filter (fun x => F x=k)).card*(univ.filter (fun x => G x=k)).card := by
  let E := univ.filter (fun z : α × α => F z.1=G z.2)
  let key := fun z : α × α => F z.1
  have he : E.filter (fun z => key z ∈ S) = E := filter_true_of_mem (fun z _ => hf z.1)
  rw [←show (E.filter (fun z => key z ∈ S)).card = E.card from congrArg card he,
    ←sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro k _
  rw [←card_product]
  apply congrArg card
  ext z
  simp only [E,key,mem_filter,mem_univ,true_and,mem_product]
  exact ⟨fun h => ⟨h.2,h.1.symm.trans h.2⟩,fun h => ⟨h.1.trans h.2.symm,h.1⟩⟩

/-- Each shifted autocorrelation is dominated by the zero shift. -/
theorem shifted_le_diagonal {α β : Type*} [Fintype α] (F : α → β) (t : β → β)
    (ht : Function.Injective t) :
    (univ.filter (fun z : α × α => F z.1=t (F z.2))).card ≤
    (univ.filter (fun z : α × α => F z.1=F z.2)).card := by
  let G := fun x => t (F x)
  let S := univ.image F ∪ univ.image G
  have hF (x : α) : F x ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have hG (x : α) : G x ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  let n := fun (f : α → β) (k : β) => (univ.filter (fun x => f x=k)).card
  have ident : (univ.filter (fun z : α × α => G z.1=G z.2)) =
      (univ.filter (fun z : α × α => F z.1=F z.2)) := by
    ext z; simp [G,ht.eq_iff]
  have aa := fiber_products F F S hF
  have ab := fiber_products F G S hF
  have bb := fiber_products G G S hG
  rw [ident] at bb
  change _ = ∑ k ∈ S,n F k*n F k at aa
  change _ = ∑ k ∈ S,n F k*n G k at ab
  change _ = ∑ k ∈ S,n G k*n G k at bb
  have hle : 2*(∑ k ∈ S,n F k*n G k) ≤ (∑ k ∈ S,n F k*n F k)+(∑ k ∈ S,n G k*n G k) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro k _
    simpa only [sq,mul_assoc] using two_mul_le_add_sq (n F k) (n G k)
  rw [←aa,←bb,←ab] at hle
  change (univ.filter (fun z : α × α => F z.1=G z.2)).card ≤ _
  omega

end
end Conjectures.Goldbach.PatternAutocorrelation

namespace Conjectures.Goldbach.PatternDivisors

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

end Conjectures.Goldbach.PatternDivisors

namespace Conjectures.Goldbach.TripleGapCounts
open Finset Classical
open Conjectures.Cuts.Task6714f23562a7153bc9829e85_aux

/-- Counting a chosen finite family of coordinate-sum gaps works on arbitrary sets A. -/
theorem selected_gaps {α : Type*} [Fintype α] (w s : α → ℤ) (D : Finset ℤ) :
    (univ.filter (fun z : α × α => w z.1=w z.2 ∧ s z.1-s z.2 ∈ D)).card ≤ D.card*
      (univ.filter (fun z : α × α => w z.1=w z.2 ∧ s z.1=s z.2)).card := by
  classical
  let E := univ.filter (fun z : α × α => w z.1=w z.2 ∧ s z.1-s z.2 ∈ D)
  let k := fun z : α × α => s z.1-s z.2
  let F := fun a : α => (w a,s a)
  have hf (g : ℤ) (hgD : g ∈ D) : (E.filter (fun z => k z=g)).card ≤
      (univ.filter (fun z : α × α => w z.1=w z.2 ∧ s z.1=s z.2)).card := by
    let shift := fun y : ℤ × ℤ => (y.1,y.2+g)
    have hinj : Function.Injective shift := by
      intro a b e
      have hp := congrArg Prod.fst e
      have hq := congrArg Prod.snd e
      exact Prod.ext hp (add_right_cancel (show a.2+g=b.2+g from hq))
    have hsource : E.filter (fun z => k z=g) = univ.filter (fun z : α × α => F z.1=shift (F z.2)) := by
      ext z
      simp only [E,k,F,shift,mem_filter,mem_univ,true_and,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hw,_⟩,hs⟩
        exact ⟨hw,by omega⟩
      · rintro ⟨hw,hs⟩
        have hgap : s z.1-s z.2=g := by omega
        exact ⟨⟨hw,hgap.symm ▸ hgD⟩,hgap⟩
    simpa only [hsource,F,Prod.mk.injEq] using PatternAutocorrelation.shifted_le_diagonal F shift hinj
  have he : E.filter (fun z => k z ∈ D)=E :=
    filter_true_of_mem fun z hz => (mem_filter.mp hz).2.2
  calc
    E.card = ∑ g ∈ D,(E.filter (fun z => k z=g)).card := by rw [sum_card_fiberwise_eq_card_filter,he]
    _ ≤ ∑ _g ∈ D,(univ.filter (fun z : α × α => w z.1=w z.2 ∧ s z.1=s z.2)).card :=
      sum_le_sum fun g hg => hf g hg
    _ = _ := by simp


private theorem equal_sum_energy (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) => Good P A z)).card:ℝ) ≤
        C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
  classical
  obtain ⟨D,hD,hτ⟩ := tau_bound P hd ε hε
  refine ⟨2*(P.natDegree:ℝ)*D+((P.natDegree:ℝ)+1)^2,by positivity,?_⟩
  intro M hM A hA
  have sum_bound : (∑ k : ↥A × ↥A × ↥A, ((kN P A k).natAbs.divisors.card:ℝ)) ≤
      (A.card:ℝ)^3*(D*(M:ℝ)^ε) := by
    calc
      _ ≤ ∑ _k : ↥A × ↥A × ↥A,D*(M:ℝ)^ε := sum_le_sum fun k _ => hτ M hM A hA k
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,nsmul_eq_mul]
        push_cast; ring
  have hG := Nat.cast_le (α:=ℝ) |>.mpr (card_good P A hd)
  push_cast at hG
  have hMε : 1 ≤ (M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hε.le
  have main := mul_le_mul_of_nonneg_left sum_bound (show 0 ≤ 2*(P.natDegree:ℝ) by positivity)
  have extra := mul_le_mul_of_nonneg_left hMε (show 0 ≤ ((P.natDegree:ℝ)+1)^2*(A.card:ℝ)^3 by positivity)
  linarith only [hG,main,extra]


theorem global_gap_energy (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ D : Finset ℤ,
      ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) =>
        psum P A z.1=psum P A z.2 ∧ (nsum A z.1:ℤ)-(nsum A z.2:ℤ) ∈ D)).card:ℝ) ≤
        D.card*C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
  classical
  obtain ⟨C,hC,hzero⟩ := equal_sum_energy P hd ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA D
  have bound := selected_gaps (psum P A) (fun z => (nsum A z:ℤ)) D
  have he : univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) =>
      psum P A z.1=psum P A z.2 ∧ (nsum A z.1:ℤ)=(nsum A z.2:ℤ)) =
      univ.filter (fun z => Good P A z) := by
    apply filter_congr
    intro z _
    simp only [Good,Int.natCast_inj]
  rw [he] at bound
  have hr := Nat.cast_le (α:=ℝ) |>.mpr bound
  push_cast at hr
  calc
    _ ≤ _ := hr
    _ ≤ (D.card:ℝ)*(C*(M:ℝ)^ε*(A.card:ℝ)^3) := mul_le_mul_of_nonneg_left (hzero M hM A hA) (by positivity)
    _ = _ := by ring

/-- All families of coordinate-sum gaps of size at most M to the epsilon over two
already satisfy the target exponent, throughout the full interval. -/
theorem subpower_gaps (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M, ∀ D : Finset ℤ,
      (D.card:ℝ) ≤ (M:ℝ)^(ε/2) →
      ((univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) =>
        psum P A z.1=psum P A z.2 ∧ (nsum A z.1:ℤ)-(nsum A z.2:ℤ) ∈ D)).card:ℝ) ≤
        C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
  obtain ⟨C,hC,hm⟩ := global_gap_energy P hd (ε/2) (by positivity)
  refine ⟨C,hC,?_⟩
  intro M hM A hA D hD
  have hn : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hp : (M:ℝ)^(ε/2)*(M:ℝ)^(ε/2)=(M:ℝ)^ε := by rw [←Real.rpow_add hn]; congr 1; ring
  calc
    _ ≤ _ := hm M hM A hA D
    _ ≤ (M:ℝ)^(ε/2)*C*(M:ℝ)^(ε/2)*(A.card:ℝ)^3 := by gcongr
    _ = _ := by rw [←hp]; ring

end Conjectures.Goldbach.TripleGapCounts

open Conjectures.Cuts.Task6714f23562a7153bc9829e85_aux

theorem Conjectures.Cuts.Task7952ebc7a3d159eb220e9954 :
have x1 : (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ) → ℤ := fun (x1 : (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ)) => ∑ x2 : Fin (3 : ℕ), x1.1 x2 - ∑ x2 : Fin (3 : ℕ), x1.2 x2; have x2 : Polynomial ℤ → (Fin (3 : ℕ) → ℤ) → ℤ → ℤ := fun (x2 : Polynomial ℤ) (x3 : Fin (3 : ℕ) → ℤ) (x4 : ℤ) => ∑ x5 : Fin (3 : ℕ), Polynomial.eval (x4 + x3 x5) x2; have x3 : Polynomial ℤ → ℕ → Finset ℕ → (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ) → Prop := fun (x3 : Polynomial ℤ) (x4 : ℕ) (x5 : Finset ℕ) (x6 : (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ)) => (∀ (x7 : Fin (3 : ℕ)), (0 : ℤ) ≤ x6.1 x7 ∧ (0 : ℤ) ≤ x6.2 x7) ∧ (∃ (x7 : Fin (3 : ℕ)), x6.1 x7 = (0 : ℤ) ∨ x6.2 x7 = (0 : ℤ)) ∧ ∃ (x7 : ℕ), (∀ (x8 : Fin (3 : ℕ)), (∃ x9 ∈ x5, (↑x9 : ℤ) = (↑x7 : ℤ) + x6.1 x8) ∧ ∃ x9 ∈ x5, (↑x9 : ℤ) = (↑x7 : ℤ) + x6.2 x8) ∧ ∀ x8 ≤ x3.natDegree, (↑x7 : ℤ) + ((↑x4 : ℤ) + (↑x8 : ℤ)) ∣ x2 x3 x6.1 (-((↑x4 : ℤ) + (↑x8 : ℤ))) - x2 x3 x6.2 (-((↑x4 : ℤ) + (↑x8 : ℤ))); ∀ (x4 : Polynomial ℤ), (3 : ℕ) ≤ x4.natDegree → ∀ (x6 : ℝ), (0 : ℝ) < x6 → ∃ (x8 : ℝ), (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), (2 : ℕ) ≤ x9 → ∀ x11 ⊆ Finset.Icc (1 : ℕ) x9, ∀ (x13 : Finset ℤ) (x14 : Finset ((Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ))), (∀ x15 ∈ x14, x3 x4 x9 x11 x15 ∧ x1 x15 ∈ x13) → (↑x14.card : ℝ) ≤ ((↑x13.card : ℝ) + (1 : ℝ)) * x8 * (↑x9 : ℝ) ^ x6 * (↑x11.card : ℝ) ^ (3 : ℕ) := by
  classical
  dsimp only
  intro P hd ε hε
  obtain ⟨C,hC,henergy⟩ := Conjectures.Goldbach.TripleGapCounts.global_gap_energy P (by omega) ε hε
  let t := (P.natDegree.factorial:ℤ)*(6*Conjectures.Goldbach.PatternDivisors.coeffMass P)
  let T := t.toNat+1
  let B : ℝ := C+(T:ℝ)^3+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro M hM A hA D S hS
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
  · let E := Finset.univ.filter (fun z : (Fin 3 → ↥A) × (Fin 3 → ↥A) =>
        psum P A z.1=psum P A z.2 ∧ (nsum A z.1:ℤ)-(nsum A z.2:ℤ) ∈ D)
    have memE (z : ↥S) : f z ∈ E := by
      have hu (i : Fin 3) : |(H z:ℤ)+z.val.1 i| ≤ M := by
        rw [←ex,abs_of_nonneg (by positivity)]
        exact_mod_cast (Finset.mem_Icc.mp (hA (X z i).property)).2
      have hv (i : Fin 3) : |(H z:ℤ)+z.val.2 i| ≤ M := by
        rw [←ey,abs_of_nonneg (by positivity)]
        exact_mod_cast (Finset.mem_Icc.mp (hA (Y z i).property)).2
      have threshold : t < (M:ℤ) := by dsimp [T] at large; omega
      have he := (Conjectures.Goldbach.PatternDivisors.exact_linear_scale P z.val.1 z.val.2 (H z:ℤ) M
        (by positivity) (by exact_mod_cast (show 1≤M by omega)) threshold hu hv).mpr (fun j hj => by
          have test := (dataH z).2 j hj
          change (H z:ℤ)+((M:ℤ)+j) ∣
            (∑ i,P.eval (-((M:ℤ)+j)+z.val.1 i))-(∑ i,P.eval (-((M:ℤ)+j)+z.val.2 i)) at test
          rwa [←add_assoc,show -((M:ℤ)+j) = -(M:ℤ)-j by ring] at test)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · change (∑ i,P.eval ((X z i:ℕ):ℤ))=(∑ i,P.eval ((Y z i:ℕ):ℤ))
        simpa only [ex,ey] using he
      · have eqgap : (nsum A (X z):ℤ)-nsum A (Y z)=(∑ i,z.val.1 i)-(∑ i,z.val.2 i) := by
          simp only [nsum,Fin.sum_univ_three,Nat.cast_add,ex,ey]
          ring
        change (nsum A (X z):ℤ)-nsum A (Y z) ∈ D
        rw [eqgap]
        exact (hS z z.property).2
    have hcard : S.card ≤ E.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
        (fun z : ↥S => (⟨f z, memE z⟩ : ↥E)) (fun z v e => hinj (congrArg Subtype.val e))
    have hcoef : (D.card:ℝ)*C ≤ ((D.card:ℝ)+1)*B := by
      have h1 : C≤B := by dsimp [B]; linarith only [show 0≤(T:ℝ)^3 by positivity]
      exact mul_le_mul (by linarith) h1 hC.le (by positivity)
    calc
      (S.card:ℝ) ≤ E.card := by exact_mod_cast hcard
      _ ≤ (D.card:ℝ)*C*(M:ℝ)^ε*(A.card:ℝ)^3 := henergy M hM A hA D
      _ ≤ _ := by gcongr
  · have hcA : A.card ≤ M := (Finset.card_le_card hA).trans (by simp [Nat.card_Icc])
    have haT : (A.card:ℝ) ≤ (T:ℝ) := by exact_mod_cast (show A.card ≤ T by omega)
    have hc : S.card ≤ A.card^3*A.card^3 := by
      simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f hinj
    have hp : (A.card:ℝ)^3 ≤ B := (pow_le_pow_left₀ (by positivity) haT 3).trans (by dsimp [B]; linarith)
    have oneD : 1 ≤ (D.card:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) D.card]
    have oneM : 1 ≤ (M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1≤M by omega)) hε.le
    have cp : B ≤ ((D.card:ℝ)+1)*B*(M:ℝ)^ε := by
      calc
        B = 1*B*1 := by ring
        _ ≤ _ := by gcongr
    calc
      (S.card:ℝ) ≤ (A.card:ℝ)^3*(A.card:ℝ)^3 := by exact_mod_cast hc
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp.trans cp) (by positivity)
