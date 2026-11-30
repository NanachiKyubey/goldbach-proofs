import Mathlib

-- child 1 zh: 对六个固定偏移，坐标和不同时至多有 d-1 个碰撞平移。非负偏移还满足平方根窗口界和任意基点的整除条件。
-- child 1 en: Bound the integer collision translates of a fixed pattern by d-1, control the coordinate-sum gap by the squared width divided by the origin, and deduce the divisor tests.
-- child 2 zh: 由取到零的非负偏移形状、窗口不等式及 d+1 个显式整除条件，证明可嵌入 A 的形状数至多为 C M^ε |A|³。
-- child 2 en: Bound the number of normalized patterns embeddable in A that pass the width inequality and d+1 consecutive divisor tests by C M^ε |A|³.

theorem Conjectures.Cuts.Cutf8a577e3860dd8a56343ed20
    (h₁ :
      let w := fun (P : Polynomial ℤ) (u : Fin 3 → ℤ) (h : ℤ) => ∑ i, P.eval (h+u i)
      let s := fun (u : Fin 3 → ℤ) => ∑ i,u i
      ∀ P : Polynomial ℤ, 3 ≤ P.natDegree →
        (∀ u v : Fin 3 → ℤ, s u ≠ s v → ∀ H : Finset ℤ,
          (∀ h ∈ H, w P u h = w P v h) → H.card ≤ P.natDegree-1) ∧
        (∃ K : ℕ, 0 < K ∧ ∀ h L : ℕ, ∀ u v : Fin 3 → ℤ,
          (∀ i, 0 ≤ u i ∧ u i ≤ L) → (∀ i, 0 ≤ v i ∧ v i ≤ L) →
          w P u h = w P v h → (h:ℤ)*|s u-s v| ≤ (K:ℤ)*((L:ℤ)+1)^2) ∧
        (∀ u v : Fin 3 → ℤ, ∀ h b : ℤ, w P u h = w P v h →
          h+b ∣ w P u (-b)-w P v (-b)))
    (h₂ :
      let s := fun (u : Fin 3 → ℤ) => ∑ i,u i
      let w := fun (P : Polynomial ℤ) (u : Fin 3 → ℤ) (h : ℤ) => ∑ i, P.eval (h+u i)
      ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ K : ℕ, 0 < K →
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
        ∀ A ⊆ Finset.Icc 1 M, ∀ S : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)),
          (∀ z ∈ S, (∀ i, 0 ≤ z.1 i ∧ 0 ≤ z.2 i) ∧
            (∃ i, z.1 i = 0 ∨ z.2 i = 0) ∧ s z.1 ≠ s z.2 ∧
            ∃ h : ℕ,
              (∀ i, (∃ a ∈ A, (a:ℤ) = h+z.1 i) ∧ (∃ b ∈ A, (b:ℤ) = h+z.2 i)) ∧
              (∀ L : ℕ, (∀ i, z.1 i ≤ L ∧ z.2 i ≤ L) →
                (h:ℤ)*|s z.1-s z.2| ≤ (K:ℤ)*((L:ℤ)+1)^2) ∧
              (∀ j : ℕ, j ≤ P.natDegree → (h:ℤ)+((M:ℤ)+j) ∣
                w P z.1 (-((M:ℤ)+j))-w P z.2 (-((M:ℤ)+j)))) →
          (S.card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^3) : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12);                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  classical
  intro P hd ε hε
  obtain ⟨hroot,⟨K,hK,hwindow⟩,htest⟩ := h₁ P hd
  obtain ⟨C,hC,hsieve⟩ := h₂ P hd K hK ε hε
  have hdpos : 0 < ((P.natDegree-1:ℕ):ℝ) := by exact_mod_cast (show 0 < P.natDegree-1 by omega)
  refine ⟨C*((P.natDegree-1:ℕ):ℝ),mul_pos hC hdpos,?_⟩
  intro M hM A hA
  let wt := fun (u : Fin 3 → ↥A) => ∑ i,P.eval ((u i:ℕ):ℤ)
  let lin := fun (u : Fin 3 → ↥A) => ∑ i,(u i:ℕ)
  let E : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) :=
    Finset.univ.filter (fun z => wt z.1=wt z.2 ∧ lin z.1 ≠ lin z.2)
  change (E.card:ℝ) ≤ _
  let floor3 := fun (u : Fin 3 → ↥A) => min (u 0:ℕ) (min (u 1:ℕ) (u 2:ℕ))
  let base := fun (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) => min (floor3 z.1) (floor3 z.2)
  let U := fun (h : ℕ) (u : Fin 3 → ↥A) (i : Fin 3) => ((u i:ℕ):ℤ)-h
  let shape := fun (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) => (U (base z) z.1,U (base z) z.2)
  let S := E.image shape
  have small (z) (i : Fin 3) : base z ≤ (z.1 i:ℕ) ∧ base z ≤ (z.2 i:ℕ) := by
    fin_cases i <;> dsimp [base,floor3] <;> omega
  have zero_coord (z) : ∃ i, (shape z).1 i=0 ∨ (shape z).2 i=0 := by
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    dsimp [shape,U,base,floor3] at h0 h1 h2
    omega
  have moments (z) (hz : z ∈ E) :
      (∑ i,P.eval ((base z:ℤ)+(shape z).1 i)) = (∑ i,P.eval ((base z:ℤ)+(shape z).2 i)) ∧
      (∑ i,(shape z).1 i) ≠ (∑ i,(shape z).2 i) := by
    obtain ⟨he,hn⟩ := (Finset.mem_filter.mp hz).2
    constructor
    · simpa [wt,shape,U] using he
    · intro h
      apply hn
      dsimp [shape,U] at h
      simp only [Fin.sum_univ_three] at h
      dsimp [lin]
      simp only [Fin.sum_univ_three]
      omega
  have hsp := hsieve M hM A hA S (by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    have hn (i : Fin 3) : 0 ≤ (shape t).1 i ∧ 0 ≤ (shape t).2 i := by
      have hh := small t i
      dsimp [shape,U]
      omega
    obtain ⟨he,hdif⟩ := moments t ht
    refine ⟨hn,zero_coord t,hdif,base t,?_,?_,?_⟩
    · intro i
      exact ⟨⟨t.1 i,(t.1 i).property,by simp [shape,U]⟩,
        ⟨t.2 i,(t.2 i).property,by simp [shape,U]⟩⟩
    · intro L hL
      exact hwindow (base t) L _ _ (fun i => ⟨(hn i).1,(hL i).1⟩)
        (fun i => ⟨(hn i).2,(hL i).2⟩) he
    · intro j _
      exact htest _ _ _ _ he)
  have hfiber (z) (hz : z ∈ S) :
      (E.filter (fun t => shape t=z)).card ≤ P.natDegree-1 := by
    let T := E.filter (fun t => shape t=z)
    let origin := fun t => (base t:ℤ)
    let H := T.image origin
    obtain ⟨sample,hs,hz'⟩ := Finset.mem_image.mp hz
    have hn := (moments sample hs).2
    rw [hz'] at hn
    have hr := hroot z.1 z.2 hn H (by
      intro h hh
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨hte,hshape⟩ := Finset.mem_filter.mp ht
      have he := (moments t hte).1
      rw [hshape] at he
      exact he)
    apply le_trans _ hr
    change T.card ≤ (T.image origin).card
    apply le_of_eq
    symm
    apply Finset.card_image_of_injOn
    intro t ht t' ht' hh
    have eqsh := (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm
    change (base t:ℤ)=(base t':ℤ) at hh
    apply Prod.ext
    · funext i
      apply Subtype.ext
      have hw := congrArg (fun z : (Fin 3 → ℤ) × (Fin 3 → ℤ) => z.1 i) eqsh
      change ((t.1 i:ℕ):ℤ)-(base t:ℤ)=((t'.1 i:ℕ):ℤ)-(base t':ℤ) at hw
      omega
    · funext i
      apply Subtype.ext
      have hw := congrArg (fun z : (Fin 3 → ℤ) × (Fin 3 → ℤ) => z.2 i) eqsh
      change ((t.2 i:ℕ):ℤ)-(base t:ℤ)=((t'.2 i:ℕ):ℤ)-(base t':ℤ) at hw
      omega
  have total : E.card ≤ S.card*(P.natDegree-1) := by
    have he : E.filter (fun t => shape t ∈ S) = E := Finset.filter_true_of_mem (fun t ht => Finset.mem_image_of_mem shape ht)
    calc
      E.card = ∑ z ∈ S,(E.filter (fun t => shape t=z)).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter,he]
      _ ≤ ∑ _z ∈ S,(P.natDegree-1) := Finset.sum_le_sum hfiber
      _ = _ := by simp
  calc
    (E.card:ℝ) ≤ (S.card:ℝ)*((P.natDegree-1:ℕ):ℝ) := by exact_mod_cast total
    _ ≤ (C*(M:ℝ)^ε*(A.card:ℝ)^3)*((P.natDegree-1:ℕ):ℝ) := mul_le_mul_of_nonneg_right hsp hdpos.le
    _ = _ := by ring
