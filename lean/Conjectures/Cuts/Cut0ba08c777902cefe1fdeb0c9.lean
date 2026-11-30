import Mathlib

-- child 1 zh: 逐个计入重复质因子时，至少三个质因子的整数承受至少一个单位的对数筛损失。
-- child 1 en: The logarithmic sieve loss, counted with prime-factor multiplicities, is at least one on integers with three or more prime factors.
-- child 2 zh: 在局部可容许的偶数上，用两个截断对数筛权构造移位素数卷积，控制其相对主尺度不足部分的平方和。
-- child 2 en: Bound the squared normalized lower deficit of the convolution of two truncated logarithmic sieve weights on locally admissible even targets, uniformly in both shifts.

open Finset

theorem Conjectures.Cuts.Cut0ba08c777902cefe1fdeb0c9
    (hLoss : ∀ m : ℕ, 2 ≤ m → 3 ≤ m.primeFactorsList.length → (1 : ℝ) ≤ (fun m : ℕ => (m.primeFactorsList.map (fun p : ℕ => max (0 : ℝ) (1 - 2 * Real.log (p : ℝ) / Real.log (m : ℝ)))).sum) m)
    (hMoment : let ok := fun (n : ℕ) (h k : ℤ) => ∀ l : ℕ, Nat.Prime l → ∃ a : ℤ, ¬ (l : ℤ) ∣ a*(a+h)*((n : ℤ)-a)*((n : ℤ)-a+k)
      let loss := fun m : ℕ => (m.primeFactorsList.map (fun p : ℕ => max (0 : ℝ) (1 - 2 * Real.log (p : ℝ) / Real.log (m : ℝ)))).sum
      let w := fun (p : ℕ) (s : ℤ) => if Nat.Prime p ∧ 1 < (p : ℤ) + s then max 0 (1 - loss ((p : ℤ) + s).toNat) else 0
      let mass := fun (n : ℕ) (h k : ℤ) => ∑ p ∈ Finset.range (n+1), w p h * w (n-p) k
      ∀ H : ℕ, ∃ B : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ h k : ℤ,
        h ≠ 0 → k ≠ 0 → Even h → Even k → (h.natAbs : ℝ) ≤ (Real.log (X : ℝ))^H → (k.natAbs : ℝ) ≤ (Real.log (X : ℝ))^H →
        ∀ T : Finset ℕ, T ⊆ Finset.Icc 4 X → (∀ n ∈ T, Even n ∧ ok n h k) → ∑ n ∈ T,
          (max 0 (1 - mass n h k * (Real.log ((n : ℝ)+1))^B / ((n : ℝ)+1)))^2 ≤ (X : ℝ)^(1-δ)) : (let ok := fun (n : ℕ) (h k : ℤ) => ∀ l : ℕ, Nat.Prime l → ∃ a : ℤ, ¬ (l : ℤ) ∣ a*(a+h)*((n : ℤ)-a)*((n : ℤ)-a+k); let good := fun (n : ℕ) (h k : ℤ) => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ 1 < (p : ℤ)+h ∧ 1 < (q : ℤ)+k ∧ ((p : ℤ)+h).toNat.primeFactorsList.length ≤ 2 ∧ ((q : ℤ)+k).toNat.primeFactorsList.length ≤ 2; ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k → (h.natAbs : ℝ) ≤ (Real.log (X : ℝ))^H → (k.natAbs : ℝ) ≤ (Real.log (X : ℝ))^H → let bad := fun n : ℕ => Even n ∧ ok n h k ∧ ¬good n h k; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ (X : ℝ)^(1-δ)) := by
  classical
  intro ok good H
  let loss := fun m : ℕ => (m.primeFactorsList.map (fun p : ℕ => max (0 : ℝ) (1 - 2 * Real.log (p : ℝ) / Real.log (m : ℝ)))).sum
  let w := fun (p : ℕ) (s : ℤ) => if Nat.Prime p ∧ 1 < (p : ℤ) + s then max 0 (1 - loss ((p : ℤ) + s).toNat) else 0
  let mass := fun (n : ℕ) (h k : ℤ) => ∑ p ∈ Finset.range (n+1), w p h * w (n-p) k
  obtain ⟨B,δ,hδ,hδ',X₀,hMom⟩ := hMoment H
  refine ⟨δ,hδ,hδ',X₀,?_⟩
  intro X hX h k hh hk heh hek hb kb
  let E := @Finset.filter ℕ (fun n => Even n ∧ ok n h k ∧ ¬good n h k) (Classical.decPred _) (Finset.Icc 4 X)
  let D := fun n : ℕ => (max 0 (1 - mass n h k * (Real.log ((n : ℝ)+1))^B / ((n : ℝ)+1)))^2
  have support (p : ℕ) (s : ℤ) (hw : w p s ≠ 0) :
      p.Prime ∧ 1 < (p : ℤ) + s ∧ ((p : ℤ) + s).toNat.primeFactorsList.length ≤ 2 := by
    by_cases hp : p.Prime ∧ 1 < (p : ℤ) + s
    · refine ⟨hp.1,hp.2,?_⟩
      by_contra! ht
      have hm : 2 ≤ ((p : ℤ) + s).toNat := by omega
      have hl : 1 ≤ loss ((p : ℤ) + s).toNat := hLoss _ hm ht
      exact hw (by simp [w,hp,max_eq_left (sub_nonpos.mpr hl)])
    · exact False.elim (hw (by simp [w,hp]))
  have zeroMass (n : ℕ) (hmiss : ¬ good n h k) : mass n h k = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    by_cases hw : w p h = 0
    · rw [hw,zero_mul]
    · by_cases hv : w (n-p) k = 0
      · rw [hv,mul_zero]
      · obtain ⟨pp,ph,pf⟩ := support p h hw
        obtain ⟨qp,qk,qf⟩ := support (n-p) k hv
        have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        exact (hmiss ⟨p,n-p,pp,qp,by omega,ph,qk,pf,qf⟩).elim
  have hI : E ⊆ Finset.Icc 4 X := by
    intro n hn
    simp only [E,Finset.mem_filter] at hn
    exact hn.1
  have hA : ∀ n ∈ E, Even n ∧ ok n h k := by
    intro n hn
    simp only [E,Finset.mem_filter] at hn
    exact ⟨hn.2.1,hn.2.2.1⟩
  change (E.card : ℝ) ≤ _
  calc
    (E.card : ℝ) = ∑ n ∈ E, D n := by
      calc
        _ = ∑ _n ∈ E, (1 : ℝ) := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro n hn
          simp only [E,Finset.mem_filter] at hn
          have hz := zeroMass n hn.2.2.2
          simp [D,hz]
    _ ≤ _ := hMom X hX h k hh hk heh hek hb kb E hI hA
