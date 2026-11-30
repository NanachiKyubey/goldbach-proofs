import Mathlib

/-- On 6n³+4 separate the exceptional prime 3 and fold the interior sieve convolution. -/
-- child 1 zh: 除去素数 3 的端点，目标 6m+4 的两素数同为 5 模 6，并满足准确的指标和。
-- child 1 en: Classify both prime residues on 6m+4 and derive the exact interior index sum.
-- child 2 zh: 把伴随端点 3 的陈氏素数条件化为两项一次式同时为素数。
-- child 2 en: Reduce the exceptional Chen endpoint to primality of two explicit linear forms.
-- child 3 zh: 在对称指标对中选较小指标，用精确半区间上的计数检测表示。
-- child 3 en: Detect a symmetric index representation by its reflected count on the exact half interval.
-- child 4 zh: 对三次指标上的单侧筛卷积无命中且端点也失败的情形给出幂节省。
-- child 4 en: Obtain power savings when the folded sieve correlation and the exceptional endpoint both miss.

theorem Conjectures.Cuts.Cut2f211769dffe21f63b385463
    (h₁ : ∀ m p q : ℕ, 1 ≤ m → Nat.Prime p → Nat.Prime q → p+q=6*m+4 →
    p=3 ∨ q=3 ∨ ∃ a b : ℕ, p=6*a+5 ∧ q=6*b+5 ∧ a+b+1=m)
    (h₂ : ∀ m : ℕ, 1 ≤ m →
    ((Nat.Prime (6*m+1) ∧ ((6*m+1)+2).primeFactorsList.length ≤ 2) ↔
     (Nat.Prime (6*m+1) ∧ Nat.Prime (2*m+1))))
    (h₃ : by
  classical
  exact ∀ (A : ℕ → Bool) (m : ℕ), 1 ≤ m →
    ((∃ a b : ℕ, A a ∧ A b ∧ a+b+1=m) ↔
     0 < ((Finset.range ((m-1)/2+1)).filter (fun a => A a ∧ A (m-1-a))).card))
    (h₄ : by
  classical
  exact let inner := fun a : ℕ => decide (Nat.Prime (6*a+5) ∧ (6*a+7).primeFactorsList.length ≤ 2)
    let bad := fun n : ℕ => 1 ≤ n ∧ ¬ (Nat.Prime (6*n^3+1) ∧ Nat.Prime (2*n^3+1)) ∧
      ((Finset.range ((n^3-1)/2+1)).filter (fun a => inner a ∧ inner (n^3-1-a))).card = 0
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      (((Finset.Icc X (2*X)).filter bad).card:ℝ) ≤ C*(X:ℝ)^(1-δ))
    : (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => 1≤n ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=6*n^3+4))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
  classical
  intro ch
  obtain ⟨δ,C,hδ,hδ1,hC,T,H⟩ := h₄
  refine ⟨δ,C,hδ,hδ1,hC,T,?_⟩
  intro X hX
  let inner := fun a : ℕ => decide (Nat.Prime (6*a+5) ∧ (6*a+7).primeFactorsList.length ≤ 2)
  let bad := fun n : ℕ => 1 ≤ n ∧ ¬ (Nat.Prime (6*n^3+1) ∧ Nat.Prime (2*n^3+1)) ∧
    ((Finset.range ((n^3-1)/2+1)).filter (fun a => inner a ∧ inner (n^3-1-a))).card = 0
  have interior (a : ℕ) : ch (6*a+5) ↔ inner a := by
    change (_ ∧ ((6*a+5)+2).primeFactorsList.length ≤ 2) ↔ _
    simp only [inner, decide_eq_true_eq]
  have three : ch 3 := by
    change Nat.Prime 3 ∧ (3+2).primeFactorsList.length ≤ 2
    refine ⟨by decide,?_⟩
    change (5:ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 5)]
    decide
  have repr (n : ℕ) (hn : 1 ≤ n) :
      (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=6*n^3+4) ↔
      (Nat.Prime (6*n^3+1) ∧ Nat.Prime (2*n^3+1)) ∨
      0 < ((Finset.range ((n^3-1)/2+1)).filter (fun a => inner a ∧ inner (n^3-1-a))).card := by
    have hm : 1 ≤ n^3 := Nat.one_le_pow _ _ hn
    have ep : ch (6*n^3+1) ↔ _ := h₂ (n^3) hm
    constructor
    · rintro ⟨p,q,hp,hq,hs⟩
      rcases h₁ (n^3) p q hm hp.1 hq.1 hs with rfl | rfl | ⟨a,b,rfl,rfl,hab⟩
      · exact Or.inl (ep.mp (by simpa [show q=6*n^3+1 by omega] using hq))
      · exact Or.inl (ep.mp (by simpa [show p=6*n^3+1 by omega] using hp))
      · exact Or.inr ((h₃ inner _ hm).mp ⟨a,b,(interior a).mp hp,(interior b).mp hq,hab⟩)
    · rintro (h|h)
      · exact ⟨3,6*n^3+1,three,ep.mpr h,by omega⟩
      · obtain ⟨a,b,ha,hb,hab⟩ := (h₃ inner _ hm).mpr h
        exact ⟨6*a+5,6*b+5,(interior a).mpr ha,(interior b).mpr hb,by omega⟩
  have eqsets : (Finset.Icc X (2*X)).filter (fun n : ℕ => 1 ≤ n ∧
      ¬ ∃ p q : ℕ, ch p ∧ ch q ∧ p+q=6*n^3+4) = (Finset.Icc X (2*X)).filter bad := by
    ext n
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    simp only [bad]
    apply and_congr_right
    intro hn
    rw [repr n hn,not_or]
    apply and_congr_right
    intro _
    omega
  calc
    _ = (((Finset.Icc X (2*X)).filter bad).card:ℝ) := by rw [eqsets]
    _ ≤ _ := H X hX
