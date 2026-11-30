import Mathlib

open Finset Classical

-- child 1 en: Inject normalized divisor patterns above any gap threshold into actual collisions, with a fixed cubic-in-cardinality error covering small ambient scales.
-- child 1 zh: 对任意差值阈值，把通过连续整除检验的归一化形状嵌入实际碰撞，并用仅依赖多项式的常数乘集合大小三次方控制小尺度。
-- child 2 en: Bound all sextuples with matching residue multisets in nonsingular classes by the conjectured energy, uniformly when the squared modulus exceeds three times the ambient endpoint.
-- child 2 zh: 当模数平方超过区间上端的三倍时，对两边剩余类多重集相同且导数在这些类上可逆的所有碰撞，证明一致的目标上界。
-- child 3 en: At some prime modulus on the square-root scale, bound only the large-gap solutions with differing residue multisets or a singular class.
-- child 3 zh: 在平方根尺度选一素数模数，只控制两边剩余类多重集不同或含导数奇异类的大差值碰撞。

theorem Conjectures.Cuts.Cut3e7353e6e252b2618f44eba7
    (transport : let gap := fun (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) => (∑ i,z.1 i)-(∑ i,z.2 i)
      let w := fun (P : Polynomial ℤ) (u : Fin 3 → ℤ) (h : ℤ) => ∑ i,P.eval (h+u i)
      let ok := fun (P : Polynomial ℤ) (M : ℕ) (A : Finset ℕ) (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) =>
       (∀ i,0 ≤ z.1 i ∧ 0 ≤ z.2 i) ∧ (∃ i,z.1 i=0 ∨ z.2 i=0) ∧
       ∃ h : ℕ, (∀ i,(∃ a ∈ A,(a:ℤ)=h+z.1 i) ∧ (∃ b ∈ A,(b:ℤ)=h+z.2 i)) ∧
         ∀ j : ℕ,j≤P.natDegree → (h:ℤ)+((M:ℤ)+j) ∣ w P z.1 (-((M:ℤ)+j))-w P z.2 (-((M:ℤ)+j))
      ∀ P : Polynomial ℤ, ∃ B : ℝ, 0<B ∧ ∀ M : ℕ,2≤M → ∀ A ⊆ Icc 1 M, ∀ R : ℝ,
      ∀ S : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)), (∀ z ∈ S,ok P M A z ∧ R < |(gap z:ℝ)|) →
      let val := fun (u : Fin 3 → ↥A) (i : Fin 3) => ((u i:ℕ):ℤ)
      ∃ U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)), (∀ z ∈ U,
          w P (val z.1) 0=w P (val z.2) 0 ∧ R < |(gap (val z.1,val z.2):ℝ)|) ∧
        (S.card:ℝ) ≤ B*(A.card:ℝ)^3+U.card)
    (regular : ∀ P : Polynomial ℤ, 2≤P.natDegree → ∀ ε : ℝ, 0<ε →
      ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A ⊆ Icc 1 M, ∀ q : ℕ,3*M<q^2 →
      let weight := fun (u : Fin 3 → ↥A) => ∑ i,P.eval ((u i:ℕ):ℤ)
      let aligned := fun (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) =>
        (∀ i,IsCoprime (q:ℤ) (P.derivative.eval ((z.1 i:ℕ):ℤ))) ∧
        ∃ σ : Equiv.Perm (Fin 3),∀ i,Nat.mod (z.1 i:ℕ) q=Nat.mod (z.2 (σ i):ℕ) q
      ∀ U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)), (∀ z ∈ U,weight z.1=weight z.2 ∧ aligned z) →
      (U.card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^3)
    (remaining : ∀ P : Polynomial ℤ, 3≤P.natDegree → ∀ ε : ℝ, 0<ε →
      ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A ⊆ Icc 1 M, ∃ q : ℕ,
      q.Prime ∧ 3*M<q^2 ∧ q^2≤48*M ∧
      let weight := fun (u : Fin 3 → ↥A) => ∑ i,P.eval ((u i:ℕ):ℤ)
      let s := fun (u : Fin 3 → ↥A) => ∑ i,((u i:ℕ):ℤ)
      let aligned := fun (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) =>
        (∀ i,IsCoprime (q:ℤ) (P.derivative.eval ((z.1 i:ℕ):ℤ))) ∧
        ∃ σ : Equiv.Perm (Fin 3),∀ i,Nat.mod (z.1 i:ℕ) q=Nat.mod (z.2 (σ i):ℕ) q
      ∀ U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)), (∀ z ∈ U,weight z.1=weight z.2 ∧
        (M:ℝ)^(ε/2) < |((s z.1-s z.2:ℤ):ℝ)| ∧ ¬ aligned z) → (U.card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^3) :
have x1 : (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ) → ℤ := fun (x1 : (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ)) => ∑ x2 : Fin (3 : ℕ), x1.1 x2 - ∑ x2 : Fin (3 : ℕ), x1.2 x2; have x2 : Polynomial ℤ → (Fin (3 : ℕ) → ℤ) → ℤ → ℤ := fun (x2 : Polynomial ℤ) (x3 : Fin (3 : ℕ) → ℤ) (x4 : ℤ) => ∑ x5 : Fin (3 : ℕ), Polynomial.eval (x4 + x3 x5) x2; have x3 : Polynomial ℤ → ℕ → Finset ℕ → (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ) → Prop := fun (x3 : Polynomial ℤ) (x4 : ℕ) (x5 : Finset ℕ) (x6 : (Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ)) => (∀ (x7 : Fin (3 : ℕ)), (0 : ℤ) ≤ x6.1 x7 ∧ (0 : ℤ) ≤ x6.2 x7) ∧ (∃ (x7 : Fin (3 : ℕ)), x6.1 x7 = (0 : ℤ) ∨ x6.2 x7 = (0 : ℤ)) ∧ ∃ (x7 : ℕ), (∀ (x8 : Fin (3 : ℕ)), (∃ x9 ∈ x5, (↑x9 : ℤ) = (↑x7 : ℤ) + x6.1 x8) ∧ ∃ x9 ∈ x5, (↑x9 : ℤ) = (↑x7 : ℤ) + x6.2 x8) ∧ ∀ x8 ≤ x3.natDegree, (↑x7 : ℤ) + ((↑x4 : ℤ) + (↑x8 : ℤ)) ∣ x2 x3 x6.1 (-((↑x4 : ℤ) + (↑x8 : ℤ))) - x2 x3 x6.2 (-((↑x4 : ℤ) + (↑x8 : ℤ))); ∀ (x4 : Polynomial ℤ), (3 : ℕ) ≤ x4.natDegree → ∀ (x6 : ℝ), (0 : ℝ) < x6 → ∃ (x8 : ℝ), (0 : ℝ) < x8 ∧ ∀ (x9 : ℕ), (2 : ℕ) ≤ x9 → ∀ x11 ⊆ Finset.Icc (1 : ℕ) x9, ∀ (x13 : Finset ((Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ))), (∀ x14 ∈ x13, x3 x4 x9 x11 x14 ∧ (↑x9 : ℝ) ^ (x6 / (2 : ℝ)) < |(↑(x1 x14) : ℝ)|) → (↑x13.card : ℝ) ≤ x8 * (↑x9 : ℝ) ^ x6 * (↑x11.card : ℝ) ^ (3 : ℕ) := by
  classical
  dsimp only
  intro P hd ε hε
  obtain ⟨B,hB,transp⟩ := transport P
  obtain ⟨C,hC,reg⟩ := regular P (by omega) ε hε
  obtain ⟨D,hD,rem⟩ := remaining P hd ε hε
  refine ⟨B+C+D,by positivity,?_⟩
  intro M hM A hA S hS
  obtain ⟨q,_,hq,_,hr⟩ := rem M hM A hA
  let T := (M:ℝ)^(ε/2)
  let weight := fun (u : Fin 3 → ↥A) => ∑ i,P.eval ((u i:ℕ):ℤ)
  let s := fun (u : Fin 3 → ↥A) => ∑ i,((u i:ℕ):ℤ)
  let aligned := fun (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) =>
        (∀ i,IsCoprime (q:ℤ) (P.derivative.eval ((z.1 i:ℕ):ℤ))) ∧
        ∃ σ : Equiv.Perm (Fin 3),∀ i,Nat.mod (z.1 i:ℕ) q=Nat.mod (z.2 (σ i):ℕ) q
  obtain ⟨U,hu,hs⟩ := transp M hM A hA T S hS
  have he (z) (hz : z ∈ U) : weight z.1=weight z.2 ∧ T < |((s z.1-s z.2:ℤ):ℝ)| := by
    simpa only [zero_add] using hu z hz
  let G := U.filter aligned
  let F := U.filter (fun z => ¬aligned z)
  have hg := reg M hM A hA q hq G (fun z hz => ⟨(he z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
  have hf := hr F (fun z hz => ⟨(he z (mem_filter.mp hz).1).1,(he z (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩)
  have count : (G.card:ℝ)+(F.card:ℝ)=U.card := by
    exact_mod_cast (show G.card+F.card=U.card from card_filter_add_card_filter_not ..)
  have one : 1 ≤ (M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1≤M by omega)) hε.le
  have hb := mul_le_mul_of_nonneg_left one (show 0 ≤ B*(A.card:ℝ)^3 by positivity)
  linarith only [hs,count,hg,hf,hb]
