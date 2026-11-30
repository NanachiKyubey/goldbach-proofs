import Mathlib

/-- Separate the bounded small centers and sieve the balanced half-gap on its exact six-wheel. -/
-- child 1 zh: 反向重建对称素数对，精确化简三次间距条件为两倍半间距立方不超过中心平方。
-- child 1 en: Recover balanced prime pairs from the exact integral half-gap constraint.
-- child 2 zh: 证明平衡区间一旦接触素数 2 或 3，其中心至多为 5。
-- child 2 en: Bound the center whenever its balanced interval reaches prime 2 or 3.
-- child 3 zh: 同时筛除两个对称素数的模 2 和模 3 障碍，列出逐中心可取的全部模 6 偏移类。
-- child 3 en: Determine the allowed half-gap residues by sieving both centered primes modulo six.
-- child 4 zh: 在整数三次多项式中心上，对已筛的偏移级数无命中的指标证明八分之五指数的例外集估计。
-- child 4 en: Control misses of the wheel-restricted offset progressions on integral cubic values with the required five-eighths exponent.

theorem Conjectures.Cuts.Cut4236211a896580c922b725a6
    (h₁ : ∀ M : ℤ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=2*M ∧ |(p:ℤ)-(q:ℤ)|^3 ≤ (2*M)^2) ↔ (∃ h : ℤ, 0 ≤ h ∧ 2 ≤ M-h ∧ Nat.Prime (M-h).toNat ∧ Nat.Prime (M+h).toNat ∧ 2*h^3 ≤ M^2))
    (h₂ : ∀ M h : ℤ, 0 ≤ h → 2 ≤ M-h → M-h ≤ 3 → 2*h^3 ≤ M^2 → M ≤ 5)
    (h₃ : by
  exact let allowed := fun M r : ℤ =>
      (M % 6=0 ∧ (r=1 ∨ r=5)) ∨ (M % 6=3 ∧ (r=2 ∨ r=4)) ∨
      ((M % 6=1 ∨ M % 6=5) ∧ r=0) ∨ ((M % 6=2 ∨ M % 6=4) ∧ r=3)
    ∀ M h : ℤ, 0 ≤ h → 3 < M-h → Nat.Prime (M-h).toNat → Nat.Prime (M+h).toNat →
      allowed M (h % 6))
    (h₄ : by
  classical
  exact let allowed := fun M r : ℤ =>
      (M % 6=0 ∧ (r=1 ∨ r=5)) ∨ (M % 6=3 ∧ (r=2 ∨ r=4)) ∨
      ((M % 6=1 ∨ M % 6=5) ∧ r=0) ∨ ((M % 6=2 ∨ M % 6=4) ∧ r=3)
    ∀ P : Polynomial ℤ, P.natDegree=3 → 0<P.leadingCoeff → ∀ ε : ℝ, 0<ε →
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 N →
    (∀ n ∈ E, let M := P.eval (n:ℤ)
      ¬ ((2 ≤ M ∧ M ≤ 5) ∨ (∃ j r : ℤ, 0 ≤ j ∧ allowed M r ∧ 3 < M-(6*j+r) ∧
      Nat.Prime (M-(6*j+r)).toNat ∧ Nat.Prime (M+(6*j+r)).toNat ∧ 2*(6*j+r)^3 ≤ M^2))) →
    (E.card:ℝ) ≤ C*(N:ℝ)^((5:ℝ)/8+ε))
    : (by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree=3 → 0<P.leadingCoeff → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ |(p:ℤ)-(q:ℤ)|^3 ≤ m^2; (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((5:ℝ)/8+ε)) := by
  classical
  intro P hP hlead ε hε
  obtain ⟨C,hC,H⟩ := h₄ P hP hlead ε hε
  refine ⟨C,hC,?_⟩
  intro N hN
  let allowed := fun M r : ℤ =>
    (M % 6=0 ∧ (r=1 ∨ r=5)) ∨ (M % 6=3 ∧ (r=2 ∨ r=4)) ∨
    ((M % 6=1 ∨ M % 6=5) ∧ r=0) ∨ ((M % 6=2 ∨ M % 6=4) ∧ r=3)
  let good := fun M : ℤ => (2 ≤ M ∧ M ≤ 5) ∨ (∃ j r : ℤ, 0 ≤ j ∧ allowed M r ∧ 3 < M-(6*j+r) ∧
      Nat.Prime (M-(6*j+r)).toNat ∧ Nat.Prime (M+(6*j+r)).toNat ∧ 2*(6*j+r)^3 ≤ M^2)
  have equiv (M : ℤ) : (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=2*M ∧ |(p:ℤ)-(q:ℤ)|^3 ≤ (2*M)^2) ↔ good M := by
    rw [h₁]
    constructor
    · rintro ⟨h,hh,hl,hp,hq,hrad⟩
      by_cases small : M-h ≤ 3
      · exact Or.inl ⟨by omega,h₂ M h hh hl small hrad⟩
      · have w := h₃ M h hh (by omega) hp hq
        have rep : 6*(h/6)+h % 6=h := by omega
        exact Or.inr ⟨h/6,h % 6,by omega,w,by rw [rep]; omega,by simpa only [rep] using hp,
          by simpa only [rep] using hq,by simpa only [rep] using hrad⟩
    · rintro (⟨lo,hi⟩|⟨j,r,hj,hr,hl,hp,hq,hrad⟩)
      · interval_cases M <;> first | (use 0; decide) | (use 1; decide)
      · have nonneg : 0 ≤ r := by dsimp [allowed] at hr; omega
        exact ⟨6*j+r,by omega,by omega,hp,hq,hrad⟩
  intro missed
  apply H N hN ((Finset.Icc 1 N).filter missed) (Finset.filter_subset _ _)
  intro n hn M hgood
  exact (Finset.mem_filter.mp hn).2 ((equiv _).mpr hgood)
