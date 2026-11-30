import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

-- child 1 en: For odd moduli lift each pair of reduced summand classes to a fixed pair modulo twice the modulus, preserving every missed even target.
-- child 1 zh: 对奇模数，把两个既约剩余类提升到二倍模数下的一对固定既约类，原来遗漏的每个偶数在提升后仍然遗漏。
-- child 2 en: Prove the simultaneous exceptional-set bound at the square-root scale for even moduli alone, uniformly for every reduced pair.
-- child 2 zh: 在平方根尺度只处理偶模数，对所有既约剩余类对建立统一的例外集界。

theorem Conjectures.Cuts.Cut1d8e79b3cee18dd9257f0afb
    (hLift : let miss := fun q a b n : ℕ => Even n ∧ n % q = (a+b) % q ∧
        ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n ∧ p % q=a ∧ r % q=b
      ∀ q a b : ℕ, 3 ≤ q → Odd q → a < q → b < q → a.Coprime q → b.Coprime q →
        ∃ a' b' : ℕ, a' < 2*q ∧ b' < 2*q ∧ a'.Coprime (2*q) ∧ b'.Coprime (2*q) ∧
        ∀ n : ℕ, miss q a b n → miss (2*q) a' b' n)
    (hEven : let miss := fun q a b n : ℕ => Even n ∧ n % q = (a+b) % q ∧
        ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n ∧ p % q=a ∧ r % q=b
      ∀ B : ℕ, ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ N R : ℕ,
        T₀ ≤ N → 3 ≤ R → (R:ℝ)*(Real.log (N:ℝ))^A ≤ Real.sqrt (N:ℝ) →
        ∃ V : Finset ℕ, (V.card:ℝ)*(Real.log (N:ℝ))^B ≤ (R:ℝ) ∧
          ∀ q ∈ Icc 3 R, Even q → q ∉ V → ∀ a b : ℕ, a < q → b < q →
            a.Coprime q → b.Coprime q → ∀ U : Finset ℕ, U ⊆ Icc 2 N →
            (∀ n ∈ U, miss q a b n) → (U.card:ℝ)*(q:ℝ) ≤ ε*(N:ℝ)) :
    (let missed := fun q a b n : ℕ => Even n ∧ n % q = (a+b) % q ∧ ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p+r=n ∧ p % q=a ∧ r % q=b; ∀ B : ℕ, ∃ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N R : ℕ, N₀ ≤ N → 3 ≤ R → (R : ℝ)*(Real.log (N : ℝ))^A ≤ Real.sqrt (N : ℝ) → ∃ T : Finset ℕ, T ⊆ Finset.Icc 3 R ∧ (T.card : ℝ)*(Real.log (N : ℝ))^B ≤ (R : ℝ) ∧ ∀ q ∈ Finset.Icc 3 R, q ∉ T → ∀ a b : ℕ, a < q → b < q → Nat.Coprime a q → Nat.Coprime b q → (((@Finset.filter ℕ (missed q a b) (Classical.decPred (missed q a b)) (Finset.Icc 2 N)).card : ℝ)*(q : ℝ)) ≤ ε*(N : ℝ)) := by
  classical
  intro missed B
  obtain ⟨A,hA⟩ := hEven (B+1)
  refine ⟨A+1,?_⟩
  intro ε hε
  obtain ⟨T₀,hT⟩ := hA ε hε
  obtain ⟨T₁,hlog⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4)
  refine ⟨max T₀ T₁,?_⟩
  intro N R hN hR hscale
  let L := Real.log (N:ℝ)
  have hL : 4 ≤ L := hlog N (by omega)
  have hLp : 0 ≤ L := by linarith
  have hscale' : ((2*R:ℕ):ℝ)*L^A ≤ Real.sqrt (N:ℝ) := by
    change (R:ℝ)*L^(A+1) ≤ _ at hscale
    rw [pow_succ] at hscale
    push_cast
    calc
      _ = ((R:ℝ)*L^A)*2 := by ring
      _ ≤ ((R:ℝ)*L^A)*L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by simpa only [mul_assoc] using hscale
  obtain ⟨V,hV,hall⟩ := hT N (2*R) (by omega) (by omega) hscale'
  let Q := Icc 3 R
  let T := Q.filter (fun q => q ∈ V ∨ 2*q ∈ V)
  refine ⟨T, filter_subset _ _, ?_, ?_⟩
  · let doubled := Q.filter (fun q => 2*q ∈ V)
    have hd : doubled.card ≤ V.card := by
      apply card_le_card_of_injOn (fun q : ℕ => 2*q) (fun q hq => (mem_filter.mp hq).2)
      intro x _ y _ heq
      dsimp at heq
      omega
    have sub : T ⊆ V ∪ doubled := by
      intro q hq
      obtain ⟨hqQ,h⟩ := mem_filter.mp hq
      exact h.elim (mem_union_left _) (fun h' => mem_union_right _ (mem_filter.mpr ⟨hqQ,h'⟩))
    have hn := (card_le_card sub).trans (card_union_le V doubled)
    have hc : (T.card:ℝ) ≤ 2*(V.card:ℝ) := by exact_mod_cast (by omega : T.card ≤ 2*V.card)
    change (V.card:ℝ)*L^(B+1) ≤ ((2*R:ℕ):ℝ) at hV
    rw [pow_succ] at hV
    push_cast at hV
    change (T.card:ℝ)*L^B ≤ (R:ℝ)
    have h4 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (V.card:ℝ)*L^B)
    have h2 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L^B)
    linarith only [hV,h4,h2]
  · intro q hq hnot a b ha hb hca hcb
    let instMissed : DecidablePred (missed q a b) := Classical.decPred _
    let U := @Finset.filter ℕ (missed q a b) (Classical.decPred _) (Icc 2 N)
    have hU : U ⊆ Icc 2 N := @Finset.filter_subset _ _ _ _
    have hu (n : ℕ) (hn : n ∈ U) : missed q a b n := by
      exact (mem_filter.mp hn).2
    have hlo := (mem_Icc.mp hq).1
    have hhi := (mem_Icc.mp hq).2
    have hn₁ : q ∉ V := fun h => hnot (mem_filter.mpr ⟨hq,Or.inl h⟩)
    have hn₂ : 2*q ∉ V := fun h => hnot (mem_filter.mpr ⟨hq,Or.inr h⟩)
    by_cases he : Even q
    · exact hall q (mem_Icc.mpr ⟨hlo,by omega⟩) he hn₁ a b ha hb hca hcb U hU hu
    · obtain ⟨a',b',ha',hb',hca',hcb',hlift⟩ :=
        hLift q a b hlo (Nat.not_even_iff_odd.mp he) ha hb hca hcb
      have h := hall (2*q) (mem_Icc.mpr ⟨by omega,by omega⟩) (even_two_mul _) hn₂ a' b'
        ha' hb' hca' hcb' U hU (fun n hn => hlift n (hu n hn))
      change (U.card:ℝ)*(q:ℝ) ≤ _
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : q ≤ 2*q)) (Nat.cast_nonneg U.card)).trans h
