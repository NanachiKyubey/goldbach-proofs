import Mathlib

-- child 1 zh: 固定次数至少为四的整系数多项式。左右四元组跨侧无共同下标，若多项式值之和及前三个幂和分别相等，右侧每个下标有仅依赖多项式的统一上界。
-- child 1 en: For each integer polynomial of degree at least four, disjoint quadruples with equal polynomial sums and equal first three power sums have uniformly bounded right coordinates.
-- child 2 zh: 在原来的全部残余碰撞条件下，仅计左右的一次、平方、立方和至少一项不同的四元组对，证明原有的四次支撑计数界。
-- child 2 en: Prove the residual fourth-power support bound for collisions in which at least one of the first three power sums differs, keeping the original exclusions.

theorem Conjectures.Cuts.Cutb2a0e0061b373636195d4b0f
    (hheight : ∀ P : Polynomial ℤ, 4 ≤ P.natDegree → ∃ B : ℕ, ∀ x y : Fin 4 → ℕ,
      (∑ i, x i) = (∑ i, y i) → (∑ i, (x i)^2) = (∑ i, (y i)^2) →
      (∑ i, (x i)^3) = (∑ i, (y i)^3) →
      (∑ i, P.eval (x i : ℤ)) = (∑ i, P.eval (y i : ℤ)) →
      (∀ i j, x i ≠ y j) → ∀ j, y j < B)
    (hrest : ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   let x10 : ℕ → ℤ := fun (x10 : ℕ) => Polynomial.eval (↑x10 : ℤ) x1;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x10 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x10 (x15.1 x16.1) = x10 (x15.2 x16.2);                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)), x17.1 ≠ x17.2 ∧ x18.1 ≠ x18.2 ∧ x10 (x16.1 x17.1) + x10 (x16.1 x17.2) = x10 (x16.2 x18.1) + x10 (x16.2 x18.2);                   (↑(({x17 ∈ x14 | ¬x15 x17 ∧ ¬x16 x17}).filter (fun z => ¬ (((∑ i : Fin 4, z.1 i) = ∑ i : Fin 4, z.2 i) ∧ ((∑ i : Fin 4, (z.1 i)^2) = ∑ i : Fin 4, (z.2 i)^2) ∧ ((∑ i : Fin 4, (z.1 i)^3) = ∑ i : Fin 4, (z.2 i)^3)))).card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   let x10 : ℕ → ℤ := fun (x10 : ℕ) => Polynomial.eval (↑x10 : ℤ) x1;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x10 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x10 (x15.1 x16.1) = x10 (x15.2 x16.2);                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)), x17.1 ≠ x17.2 ∧ x18.1 ≠ x18.2 ∧ x10 (x16.1 x17.1) + x10 (x16.1 x17.2) = x10 (x16.2 x18.1) + x10 (x16.2 x18.2);                   (↑{x17 ∈ x14 | ¬x15 x17 ∧ ¬x16 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨B,hB⟩ := hheight P hP
  obtain ⟨C,hC,hR⟩ := hrest P hP ε hε
  refine ⟨(B:ℝ)^4+C, by positivity, ?_⟩
  intro M hM A hA
  let T := Fintype.piFinset (fun _ : Fin 4 => A)
  let v (a : ℕ) := P.eval (a : ℤ)
  let w (u : Fin 4 → ℕ) := ∑ i, v (u i)
  let base := (T.product T).filter (fun z => w z.1=w z.2 ∧
    ∀ p : Fin 4 × Fin 4, z.1 p.1 ≠ z.2 p.2)
  let pairFilter := base.filter (fun z => ∀ p q : Fin 4 × Fin 4,
    p.1≠p.2 → q.1≠q.2 → z.1 p.1 + z.1 p.2 ≠ z.2 q.1 + z.2 q.2 ∧
      z.1 p.1 ^ 2 + z.1 p.2 ^ 2 ≠ z.2 q.1 ^ 2 + z.2 q.2 ^ 2)
  let one (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := ∃ p : Fin 4 × Fin 4, v (z.1 p.1)=v (z.2 p.2)
  let two (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) := ∃ p q : Fin 4 × Fin 4,
    p.1≠p.2 ∧ q.1≠q.2 ∧ v (z.1 p.1)+v (z.1 p.2)=v (z.2 q.1)+v (z.2 q.2)
  let F := pairFilter.filter (fun z => ¬one z ∧ ¬two z)
  let equalMom (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
    ((∑ i, z.1 i) = ∑ i, z.2 i) ∧ ((∑ i, (z.1 i)^2) = ∑ i, (z.2 i)^2) ∧
      ((∑ i, (z.1 i)^3) = ∑ i, (z.2 i)^3)
  let small := Fintype.piFinset (fun _ : Fin 4 => Finset.range B)
  have sub : F.filter equalMom ⊆ T.product small := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hF,heq⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hpair,_⟩ := Finset.mem_filter.mp hF
    obtain ⟨hbase,_⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hT,hpow,hdis⟩ := Finset.mem_filter.mp hbase
    obtain ⟨h₁,h₂,h₃⟩ := heq
    apply Finset.mem_product.mpr
    refine ⟨(Finset.mem_product.mp hT).1, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    exact Finset.mem_range.mpr (hB x y h₁ h₂ h₃ hpow (fun i k => hdis (i,k)) j)
  have hcount : (F.filter equalMom).card ≤ A.card^4 * B^4 := by
    calc
      _ ≤ (T.product small).card := Finset.card_le_card sub
      _ = T.card * small.card := Finset.card_product _ _
      _ = _ := by
        have ht : T.card = A.card^4 := Fintype.card_piFinset_const A 4
        have hs : small.card = (Finset.range B).card^4 := Fintype.card_piFinset_const (Finset.range B) 4
        rw [ht,hs,Finset.card_range]
  have hpow : 1 ≤ (M:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hε.le
  have hs : ((F.filter equalMom).card:ℝ) ≤ (B:ℝ)^4*(M:ℝ)^ε*(A.card:ℝ)^4 := by
    calc
      _ ≤ (A.card:ℝ)^4*(B:ℝ)^4 := by exact_mod_cast hcount
      _ = (B:ℝ)^4*1*(A.card:ℝ)^4 := by ring
      _ ≤ _ := by gcongr
  have hu : ((F.filter (fun z => ¬equalMom z)).card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4 := hR M hM A hA
  have hsplit : (F.filter equalMom).card + (F.filter (fun z => ¬equalMom z)).card = F.card :=
    Finset.card_filter_add_card_filter_not equalMom
  change (F.card:ℝ) ≤ _
  calc
    _ = ((F.filter equalMom).card:ℝ) + ((F.filter (fun z => ¬equalMom z)).card:ℝ) := by exact_mod_cast hsplit.symm
    _ ≤ (B:ℝ)^4*(M:ℝ)^ε*(A.card:ℝ)^4 + C*(M:ℝ)^ε*(A.card:ℝ)^4 := add_le_add hs hu
    _ = _ := by ring
