import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- child 1 zh: 对充分大的 x，两个素因子都与 x 同量级、位于中点截断以下并满足分离下界的参数数目是粗数计数的任意小比例。
-- child 1 en: At all large scales the balanced factors below the midpoint cutoff, subject to the separation bound, occupy a vanishing fraction of the rough count.
-- child 2 zh: 在无界尺度按较小素因子 p 计数，其中 2z<p<k，余因子为素数且两因子之和超过中点截断。证明它占粗数计数的比例一致小于一。
-- child 2 en: At unbounded scales bound the fraction for the large midpoint range strictly below one by counting prime divisors between twice the cube cutoff and k with prime complementary quotient.

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut901a3ab4041cdc52cb54ad62
    (hbalanced :
      ∀ ε : ℝ, 0<ε → ∃ X : ℕ, ∀ x ≥ X,
      let F (k : ℕ) := 4*k^2+1
      let K := Finset.Ioc (x/2) x
      let R := (K.filter fun k => Nat.nthRoot 5 (x^2) < (F k).minFac).card
      let H := x / (Nat.log 2 (2+x))^2
      ∀ T : Finset ℕ, T ⊆ K → (∀ k ∈ T, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ F k=p*q ∧
          x<6*p ∧ q≤6*x ∧ p+q≤4*k+2*x ∧ H^2<10*x*(p+q-4*k)) → (T.card : ℝ) ≤ ε*R)
    (hfar :
      ∃ b : ℝ, 0≤b ∧ b<1 ∧ ∀ N : ℕ, ∃ x z : ℕ,
        N<x ∧ 4*x^2+1≤z^3 ∧ (z-1)^3<4*x^2+1 ∧
      let F (k : ℕ) := 4*k^2+1
      let K := Finset.Ioc (x/2) x
      let R := (K.filter fun k => Nat.nthRoot 5 (x^2) < (F k).minFac).card
      ∀ T : Finset ℕ, T ⊆ K → (∀ k ∈ T, ∃ p : ℕ, p.Prime ∧ 2*z<p ∧ p<k ∧ p ∣ F k ∧
          (F k/p).Prime ∧ 4*k+2*x<p+F k/p) → (T.card : ℝ) ≤ b*R) : (letI := Classical.propDecidable; ∃ b : ℝ, 0≤b ∧ b<1 ∧ ∀ N : ℕ, ∃ x z : ℕ, N<x ∧ 4*x^2+1≤z^3 ∧ (z-1)^3<4*x^2+1 ∧ (let F := fun k : ℕ => 4*k^2+1; let z₀ := Nat.nthRoot 5 (x^2); let H := x / (Nat.log 2 (2+x))^2; let K := Finset.Ioc (x/2) x; let R := (K.filter fun k => z₀ < (F k).minFac).card; ((K.filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*z<p ∧ p<q ∧ H<q-p ∧ F k=p*q).card : ℝ) ≤ b*R)) := by
  classical
  obtain ⟨b, hb, hb1, hrec⟩ := hfar
  let ε := (1-b)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  obtain ⟨X, hX⟩ := hbalanced ε hε
  refine ⟨ε+b, by linarith, by dsimp [ε]; linarith, ?_⟩
  intro N
  obtain ⟨x,z,hx,hceil,hprev,hbudget⟩ := hrec (max 4 (max N X))
  have hxN : N < x := by omega
  have hxX : X ≤ x := by omega
  refine ⟨x,z,hxN,hceil,hprev,?_⟩
  let F (k : ℕ) := 4*k^2+1
  let K := Finset.Ioc (x/2) x
  let R : ℕ := (K.filter fun k => Nat.nthRoot 5 (x^2) < (F k).minFac).card
  let H := x / (Nat.log 2 (2+x))^2
  let A : Finset ℕ := letI := Classical.propDecidable; K.filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ F k=p*q ∧
          x<6*p ∧ q≤6*x ∧ p+q≤4*k+2*x ∧ H^2<10*x*(p+q-4*k)
  let B : Finset ℕ := letI := Classical.propDecidable; K.filter fun k => ∃ p : ℕ, p.Prime ∧ 2*z<p ∧ p<k ∧ p ∣ F k ∧
          (F k/p).Prime ∧ 4*k+2*x<p+F k/p
  let S : Finset ℕ := letI := Classical.propDecidable; K.filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*z<p ∧ p<q ∧ H<q-p ∧ F k=p*q
  let RC : ℕ := letI := Classical.propDecidable;
    (K.filter fun k => Nat.nthRoot 5 (x^2) < (F k).minFac).card
  have hR : RC = R := congrArg Finset.card (Finset.filter_congr_decidable K _ _)
  change (S.card : ℝ) ≤ (ε+b)*RC
  rw [hR]
  have hmed : (A.card : ℝ) ≤ ε*R := hX x hxX A (Finset.filter_subset ..)
    (fun _ hk => (Finset.mem_filter.mp hk).2)
  have hlarge : (B.card : ℝ) ≤ b*R := hbudget B (Finset.filter_subset ..)
    (fun _ hk => (Finset.mem_filter.mp hk).2)
  have cover : S ⊆ A ∪ B := by
    intro k hk
    obtain ⟨hk, p,q,hp,hq,hzp,hpq,hgap,hprod⟩ := Finset.mem_filter.mp hk
    have hwin := Finset.mem_Ioc.mp hk
    have hk2 : 2 ≤ k := by dsimp [K] at hk; omega
    have hkx : k ≤ x := hwin.2
    change 4*k^2+1=p*q at hprod
    let gap := q-p
    have heq : q=p+gap := by dsimp [gap]; omega
    have hidentity : gap^2+16*k^2+4=(p+q)^2 := by
      rw [heq] at hprod ⊢
      nlinarith only [hprod]
    have htrace : 4*k ≤ p+q := by
      by_contra! h
      have t := Nat.pow_le_pow_left h.le 2
      nlinarith only [hidentity,t,Nat.zero_le (gap^2)]
    by_cases hlow : p+q≤4*k+2*x
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      have hq6 : q≤6*x := by omega
      have hpx : x<6*p := by
        by_contra! h
        have h1 := Nat.mul_le_mul_left p hq6
        have h2 := Nat.mul_le_mul_right x h
        have h3 := Nat.pow_le_pow_left (show x≤2*k by omega) 2
        nlinarith only [hprod,h1,h2,h3]
      refine ⟨hk,p,q,hp,hq,hpq,hprod,hpx,hq6,hlow,?_⟩
      let D := p+q-4*k
      have hD : 4*k+D=p+q := by dsimp [D]; omega
      have hconic : gap^2+4=D*(8*k+D) := by
        rw [← hD] at hidentity
        nlinarith only [hidentity]
      have hfactor : 8*k+D≤10*x := by omega
      have hsq := Nat.pow_le_pow_left (show H≤gap by exact hgap.le) 2
      have hpdt := Nat.mul_le_mul_left D hfactor
      change H^2 < 10*x*D
      nlinarith only [hconic,hsq,hpdt]
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      have hp2 : p≤2*k := by
        by_contra! h
        have h1 := Nat.pow_le_pow_left (show 2*k+1 ≤ p by omega) 2
        have h2 := Nat.mul_le_mul_left p hpq.le
        nlinarith only [h1,h2,hprod,hk2]
      have hpk : p<k := by
        by_contra! h
        have hq4 : q≤4*k := by
          by_contra! h'
          have h1 := Nat.mul_le_mul h (show 4*k+1≤q by omega)
          nlinarith only [h1,hprod,hk2]
        omega
      have hquot : F k / p = q := by
        change (4*k^2+1)/p=q
        rw [hprod, Nat.mul_div_cancel_left _ hp.pos]
      exact ⟨hk,p,hp,hzp,hpk,⟨q,hprod⟩,hquot.symm ▸ hq,by rw [hquot]; omega⟩
  have hc := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have hc' : (S.card : ℝ) ≤ A.card + (B.card:ℝ) := by exact_mod_cast hc
  calc
    _ ≤ _ := hc'
    _ ≤ ε*R+b*R := add_le_add hmed hlarge
    _ = _ := by ring
