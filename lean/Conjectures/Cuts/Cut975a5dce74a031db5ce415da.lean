import Mathlib

-- child 1 zh: 在整个区间内，归一化形状若通过连续整除检验，指定有限坐标和差值集 D 的形状数至多为 (|D|+1) C M^ε |A|³。
-- child 1 en: Bound the number of normalized patterns passing the consecutive divisor tests in any finite set D of coordinate-sum gaps by (|D|+1) C M^ε |A|³.
-- child 2 zh: 在连续整除检验下，只估计坐标和之差超过 M 的 ε/2 次幂的形状，证明 C M^ε |A|³ 上界。
-- child 2 en: Prove the target bound for normalized divisor patterns whose absolute coordinate-sum gap exceeds M to the epsilon over two.

theorem Conjectures.Cuts.Cut975a5dce74a031db5ce415da
    (small :
      let gap := fun (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) => (∑ i,z.1 i)-(∑ i,z.2 i)
      let w := fun (P : Polynomial ℤ) (u : Fin 3 → ℤ) (h : ℤ) => ∑ i,P.eval (h+u i)
      let eligible := fun (P : Polynomial ℤ) (M : ℕ) (A : Finset ℕ) (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) =>
        (∀ i, 0 ≤ z.1 i ∧ 0 ≤ z.2 i) ∧ (∃ i,z.1 i=0 ∨ z.2 i=0) ∧
        ∃ h : ℕ, (∀ i,(∃ a ∈ A,(a:ℤ)=h+z.1 i) ∧ (∃ b ∈ A,(b:ℤ)=h+z.2 i)) ∧
        (∀ j : ℕ,j ≤ P.natDegree → (h:ℤ)+((M:ℤ)+j) ∣ w P z.1 (-((M:ℤ)+j))-w P z.2 (-((M:ℤ)+j)))
      ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ D : Finset ℤ,
        ∀ S : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)), (∀ z ∈ S,eligible P M A z ∧ gap z ∈ D) →
        (S.card:ℝ) ≤ ((D.card:ℝ)+1)*C*(M:ℝ)^ε*(A.card:ℝ)^3)
    (large :
      let gap := fun (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) => (∑ i,z.1 i)-(∑ i,z.2 i)
      let w := fun (P : Polynomial ℤ) (u : Fin 3 → ℤ) (h : ℤ) => ∑ i,P.eval (h+u i)
      let eligible := fun (P : Polynomial ℤ) (M : ℕ) (A : Finset ℕ) (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) =>
        (∀ i, 0 ≤ z.1 i ∧ 0 ≤ z.2 i) ∧ (∃ i,z.1 i=0 ∨ z.2 i=0) ∧
        ∃ h : ℕ, (∀ i,(∃ a ∈ A,(a:ℤ)=h+z.1 i) ∧ (∃ b ∈ A,(b:ℤ)=h+z.2 i)) ∧
        (∀ j : ℕ,j ≤ P.natDegree → (h:ℤ)+((M:ℤ)+j) ∣ w P z.1 (-((M:ℤ)+j))-w P z.2 (-((M:ℤ)+j)))
      ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ S : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)),
        (∀ z ∈ S,eligible P M A z ∧ (M:ℝ)^(ε/2) < (|gap z|:ℝ)) →
        (S.card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^3) : (have x1 : (Fin (3 : ℕ) → ℤ) → ℤ := fun (x1 : Fin (3 : ℕ) → ℤ) => ∑ x2 : Fin (3 : ℕ), x1 x2; have x2 : Polynomial ℤ → (Fin (3 : ℕ) → ℤ) → ℤ → ℤ := fun (x2 : Polynomial ℤ) (x3 : Fin (3 : ℕ) → ℤ) (x4 : ℤ) => ∑ x5 : Fin (3 : ℕ), Polynomial.eval (x4 + x3 x5) x2; ∀ (x3 : Polynomial ℤ), (3 : ℕ) ≤ x3.natDegree → ∀ (x5 : ℕ), (0 : ℕ) < x5 → ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℝ), (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), (2 : ℕ) ≤ x10 → ∀ x12 ⊆ Finset.Icc (1 : ℕ) x10, ∀ (x14 : Finset ((Fin (3 : ℕ) → ℤ) × (Fin (3 : ℕ) → ℤ))), (∀ x15 ∈ x14, (∀ (x17 : Fin (3 : ℕ)), (0 : ℤ) ≤ x15.1 x17 ∧ (0 : ℤ) ≤ x15.2 x17) ∧ (∃ (x17 : Fin (3 : ℕ)), x15.1 x17 = (0 : ℤ) ∨ x15.2 x17 = (0 : ℤ)) ∧ x1 x15.1 ≠ x1 x15.2 ∧ ∃ (x17 : ℕ), (∀ (x18 : Fin (3 : ℕ)), (∃ x19 ∈ x12, (↑x19 : ℤ) = (↑x17 : ℤ) + x15.1 x18) ∧ ∃ x19 ∈ x12, (↑x19 : ℤ) = (↑x17 : ℤ) + x15.2 x18) ∧ (∀ (x18 : ℕ), (∀ (x19 : Fin (3 : ℕ)), x15.1 x19 ≤ (↑x18 : ℤ) ∧ x15.2 x19 ≤ (↑x18 : ℤ)) → (↑x17 : ℤ) * |x1 x15.1 - x1 x15.2| ≤ (↑x5 : ℤ) * ((↑x18 : ℤ) + (1 : ℤ)) ^ (2 : ℕ)) ∧ ∀ x18 ≤ x3.natDegree, (↑x17 : ℤ) + ((↑x10 : ℤ) + (↑x18 : ℤ)) ∣ x2 x3 x15.1 (-((↑x10 : ℤ) + (↑x18 : ℤ))) - x2 x3 x15.2 (-((↑x10 : ℤ) + (↑x18 : ℤ)))) → (↑x14.card : ℝ) ≤ x9 * (↑x10 : ℝ) ^ x7 * (↑x12.card : ℝ) ^ (3 : ℕ)) := by
  classical
  dsimp only
  intro P hd K hK ε hε
  obtain ⟨C,hC,hlo⟩ := small P hd (ε/2) (by positivity)
  obtain ⟨B,hB,hhi⟩ := large P hd ε hε
  refine ⟨4*C+B,by positivity,?_⟩
  intro M hM A hA S hS
  let gap := fun (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) => (∑ i,z.1 i)-(∑ i,z.2 i)
  let w := fun (u : Fin 3 → ℤ) (h : ℤ) => ∑ i,P.eval (h+u i)
  let good := fun (z : (Fin 3 → ℤ) × (Fin 3 → ℤ)) =>
    (∀ i,0 ≤ z.1 i ∧ 0 ≤ z.2 i) ∧ (∃ i,z.1 i=0 ∨ z.2 i=0) ∧
    ∃ h : ℕ, (∀ i,(∃ a ∈ A,(a:ℤ)=h+z.1 i) ∧ (∃ b ∈ A,(b:ℤ)=h+z.2 i)) ∧
      ∀ j : ℕ,j ≤ P.natDegree → (h:ℤ)+((M:ℤ)+j) ∣ w z.1 (-((M:ℤ)+j))-w z.2 (-((M:ℤ)+j))
  have ok (z) (hz : z ∈ S) : good z := by
    obtain ⟨hn,hz0,_,h,hemb,_,ht⟩ := hS z hz
    exact ⟨hn,hz0,h,hemb,ht⟩
  let X := (M:ℝ)^(ε/2)
  have hX : 1 ≤ X := Real.one_le_rpow (by exact_mod_cast (show 1≤M by omega)) (by positivity)
  let R := ⌊X⌋₊
  let D := Finset.Icc (-(R:ℤ)) (R:ℤ)
  let S₁ := S.filter (fun z => gap z ∈ D)
  let S₂ := S.filter (fun z => gap z ∉ D)
  have low := hlo M hM A hA D S₁ (fun z hz =>
    ⟨ok z (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩)
  have high := hhi M hM A hA S₂ (by
    intro z hz
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hz
    refine ⟨ok z hs,?_⟩
    have hR : (R:ℤ) < |gap z| := by
      by_contra! he
      exact hn (Finset.mem_Icc.mpr (abs_le.mp he))
    have hR' : (R:ℝ)+1 ≤ (|gap z|:ℝ) := by exact_mod_cast (show (R:ℤ)+1≤|gap z| by omega)
    exact (Nat.lt_floor_add_one X).trans_le hR')
  have hs : S₁.card+S₂.card=S.card := Finset.card_filter_add_card_filter_not ..
  have hr : (R:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hc : D.card=2*R+1 := by simp [D,Int.card_Icc]; omega
  have hD : (D.card:ℝ)+1 ≤ 4*X := by rw [hc]; push_cast; linarith
  have hn : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have xx : X*X=(M:ℝ)^ε := by dsimp [X]; rw [←Real.rpow_add hn]; congr 1; ring
  have low' : (S₁.card:ℝ) ≤ 4*C*(M:ℝ)^ε*(A.card:ℝ)^3 := by
    calc
      _ ≤ _ := low
      _ ≤ (4*X)*C*X*(A.card:ℝ)^3 := by gcongr
      _ = _ := by rw [←xx]; ring
  have total' : (S.card:ℝ)=(S₁.card:ℝ)+(S₂.card:ℝ) := by exact_mod_cast hs.symm
  rw [total']
  linarith only [low',high]

