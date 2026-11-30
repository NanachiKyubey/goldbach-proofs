import Mathlib

-- child 1 en: Uniformly bound the number of ordered pairs of unequal indices in the support realizing any fixed polynomial difference by C times M to an arbitrary positive power, including difference zero.
-- child 1 zh: 对任意正指数 s，以 C 乘 M 的 s 次幂一致控制实现给定多项式差值的异下标有序对数，差值为零也包含在内。
-- child 2 en: For the set of distinct differences realized by unequal indices, bound the number of ordered triples of difference values summing to zero by C times M to an arbitrary positive power times the cube of the support size.
-- child 2 zh: 只保留异下标产生的不同差值，证明和为零的有序差值三元组数至多为 C 乘 M 的任意正次幂再乘支集大小的三次方。

theorem Conjectures.Cuts.Cut58d1f03527d7b3c804f01615
    (fibers : ∀ (P : Polynomial ℤ), 4 ≤ P.natDegree → ∀ s : ℝ, 0 < s →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let E := (A ×ˢ A).filter (fun z => z.1 ≠ z.2)
      let d := fun z : ℕ × ℕ => P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ)
      ∀ h : ℤ, (((E.filter (fun z => d z = h)).card : ℕ) : ℝ) ≤ C * (M:ℝ)^s)
    (energy : ∀ (P : Polynomial ℤ), 4 ≤ P.natDegree → ∀ s : ℝ, 0 < s →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let E := (A ×ˢ A).filter (fun z => z.1 ≠ z.2)
      let d := fun z : ℕ × ℕ => P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ)
      let V := E.image d
      let T := (Fintype.piFinset (fun _ : Fin 3 => V)).filter (fun v => ∑ i, v i = 0)
      (T.card : ℝ) ≤ C * (M:ℝ)^s * (A.card:ℝ)^3) :
    (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ (∀ (x13 : Fin (3 : ℕ) × Fin (3 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  classical
  intro P hP ε hε
  let s := ε/4
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨C,hC,hf⟩ := fibers P hP s hs
  obtain ⟨B,hB,ht⟩ := energy P hP s hs
  refine ⟨B*C^3, by positivity, ?_⟩
  intro M hM A hA
  let E := (A ×ˢ A).filter (fun z => z.1 ≠ z.2)
  let d := fun z : ℕ × ℕ => P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ)
  let V := E.image d
  let T := (Fintype.piFinset (fun _ : Fin 3 => V)).filter (fun v => ∑ i, v i = 0)
  let triples := Fintype.piFinset (fun _ : Fin 3 => A)
  let weight (x : Fin 3 → ℕ) := ∑ i, P.eval (x i : ℤ)
  let G := (triples ×ˢ triples).filter (fun z => weight z.1 = weight z.2 ∧
    (∀ i : Fin 3 × Fin 3, z.1 i.1 ≠ z.2 i.2) ∧ Function.Injective z.1 ∧ Function.Injective z.2)
  let pack (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) (i : Fin 3) := (z.1 i,z.2 i)
  let key (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) (i : Fin 3) := d (pack z i)
  have pairs {z} (hz : z ∈ G) (i : Fin 3) : pack z i ∈ E := by
    obtain ⟨hzp,_,hd,_⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hzp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mp h1 i,Fintype.mem_piFinset.mp h2 i⟩, hd (i,i)⟩
  have maps : Set.MapsTo key (G : Set _) (T : Set _) := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨pack z i,pairs hz i,rfl⟩),?_⟩
    change ∑ i, (P.eval (z.1 i : ℤ) - P.eval (z.2 i : ℤ)) = 0
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Finset.mem_filter.mp hz).2.1
  have hinj : Function.Injective pack := by
    intro z t eq
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (congrFun eq i)
    · funext i
      exact congrArg Prod.snd (congrFun eq i)
  have fiber (v : Fin 3 → ℤ) :
      ((G.filter (fun z => key z = v)).card : ℝ) ≤ (C*(M:ℝ)^s)^3 := by
    let F (i : Fin 3) := E.filter (fun z => d z = v i)
    have incl : Set.MapsTo pack ((G.filter (fun z => key z = v)) : Set _)
        (Fintype.piFinset F : Set _) := by
      intro z hz
      obtain ⟨hzg,he⟩ := Finset.mem_filter.mp hz
      exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_filter.mpr ⟨pairs hzg i,congrFun he i⟩)
    have hsize := Finset.card_le_card_of_injOn pack incl hinj.injOn
    have hi (i : Fin 3) : ((F i).card : ℝ) ≤ C*(M:ℝ)^s := hf M hM A hA (v i)
    calc
      _ ≤ ((Fintype.piFinset F).card : ℝ) := by exact_mod_cast hsize
      _ = ∏ i, ((F i).card : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ ∏ _i : Fin 3, C*(M:ℝ)^s := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hi i)
      _ = _ := by simp
  have total : (G.card : ℝ) ≤ (T.card : ℝ) * (C*(M:ℝ)^s)^3 := by
    calc
      _ = ∑ v ∈ T, ((G.filter (fun z => key z = v)).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _v ∈ T, (C*(M:ℝ)^s)^3 := Finset.sum_le_sum (fun v _ => fiber v)
      _ = _ := by simp
  have pow4 : ((M:ℝ)^s)^4 = (M:ℝ)^ε := by
    calc
      _ = ((M:ℝ)^s)^(4:ℝ) := by norm_num
      _ = (M:ℝ)^(s*4) := (Real.rpow_mul (Nat.cast_nonneg _) _ _).symm
      _ = _ := by congr 1; dsimp [s]; ring
  have hval : (T.card : ℝ) ≤ B*(M:ℝ)^s*(A.card:ℝ)^3 := ht M hM A hA
  change (G.card : ℝ) ≤ _
  calc
    _ ≤ _ := total
    _ ≤ (B*(M:ℝ)^s*(A.card:ℝ)^3) * (C*(M:ℝ)^s)^3 := mul_le_mul_of_nonneg_right hval (by positivity)
    _ = B*C^3*((M:ℝ)^s)^4*(A.card:ℝ)^3 := by ring
    _ = _ := by rw [pow4]
