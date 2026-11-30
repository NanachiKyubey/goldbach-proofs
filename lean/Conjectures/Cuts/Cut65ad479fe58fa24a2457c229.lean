import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- child 1 zh: 在任意整数线段上，证明内部格点的横向位移是原始横步长的倍数，并计算它的纵向位移。
-- child 1 en: For a lattice chord, show the horizontal offset is divisible by the primitive horizontal step and recover the vertical offset by integer division.
-- child 2 zh: 对每个素数边长，每列选两个不同纵坐标。在端点割线的原始横步长整除中间列偏移时，避开该列的插值纵坐标。
-- child 2 en: On every prime grid choose two heights per column, avoiding the interpolated height at each interior column divisible in offset by the primitive chord step.

theorem Conjectures.Cuts.Cut65ad479fe58fa24a2457c229
    (hstep : ∀ (L s : ℕ) (D E : ℤ), 0 < L → (L:ℤ)*E = (s:ℤ)*D →
      L / Nat.gcd L D.natAbs ∣ s ∧ E = (s:ℤ)*D/(L:ℤ))
    (hrows : ∀ p : ℕ, p.Prime → ∃ a b : ℕ → ℕ,
      (∀ i < p, a i < b i ∧ b i < p) ∧
      ∀ i j k : ℕ, i < j → j < k → k < p →
        ∀ u w : ℕ, (u = a i ∨ u = b i) → (w = a k ∨ w = b k) →
        let L := k-i
        let s := j-i
        let D := (w:ℤ)-u
        L / Nat.gcd L D.natAbs ∣ s →
          let y := (u:ℤ)+(s:ℤ)*D/(L:ℤ)
          y ≠ (a j:ℤ) ∧ y ≠ (b j:ℤ)) :
    (∀ (x1 : ℕ), Nat.Prime x1 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * (↑x1 : ℝ) + (↑{x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x3.card : ℝ)) := by
  classical
  intro p hp
  obtain ⟨a,b,hbounds,hrows⟩ := hrows p hp
  let graph (f : ℕ → ℕ) := (Finset.range p).image (fun i => (i,f i))
  let S := graph a ∪ graph b
  have hmem (x y : ℕ) : (x,y) ∈ S ↔ x < p ∧ (y = a x ∨ y = b x) := by
    simp [S,graph,eq_comm, and_or_left]
  have hdisj : Disjoint (graph a) (graph b) := by
    rw [Finset.disjoint_left]
    rintro ⟨i,y⟩ h₁ h₂
    have hmem₁ : i < p ∧ a i = y := by simpa [graph] using h₁
    have hmem₂ : i < p ∧ b i = y := by simpa [graph] using h₂
    exact (hbounds i hmem₁.1).1.ne (hmem₁.2.trans hmem₂.2.symm)
  have hcard (f : ℕ → ℕ) : (graph f).card = p := by
    dsimp only [graph]
    rw [Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),Finset.card_range]
  have hsize : S.card = p + p := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdisj, hcard, hcard]
  refine ⟨S, ?_, ?_⟩
  · rintro ⟨i,y⟩ h
    obtain ⟨hi,hy⟩ := (hmem i y).mp h
    obtain ⟨hab,hb⟩ := hbounds i hi
    exact ⟨hi,by rcases hy with rfl | rfl <;> omega⟩
  · have noTriple (i u j v k w : ℕ) (hi : (i,u) ∈ S) (hj : (j,v) ∈ S) (hk : (k,w) ∈ S)
        (hij : i < j ∨ i = j ∧ u < v) (hjk : j < k ∨ j = k ∧ v < w)
        (hdet : ((j:ℤ)-i)*((w:ℤ)-u) = ((v:ℤ)-u)*((k:ℤ)-i)) : False := by
      obtain ⟨_,hu⟩ := (hmem i u).mp hi
      obtain ⟨_,hv⟩ := (hmem j v).mp hj
      obtain ⟨hkp,hw⟩ := (hmem k w).mp hk
      rcases hij with hij | ⟨rfl,huv⟩
      · rcases hjk with hjk | ⟨rfl,hvw⟩
        · have he : (↑(k-i):ℤ)*((v:ℤ)-u) = (↑(j-i):ℤ)*((w:ℤ)-u) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            rw [mul_comm]; exact hdet.symm
          obtain ⟨hdiv,heq⟩ := hstep (k-i) (j-i) ((w:ℤ)-u) ((v:ℤ)-u) (by omega) he
          obtain ⟨hne₁,hne₂⟩ := hrows i j k hij hjk hkp u w hu hw hdiv
          rcases hv with e | e <;> omega
        · have he : ((j:ℤ)-i)*((w:ℤ)-v) = 0 := by linarith only [show ((j:ℤ)-i)*((w:ℤ)-v) = ((j:ℤ)-i)*((w:ℤ)-u) - ((v:ℤ)-u)*((j:ℤ)-i) by ring,hdet]
          rcases mul_eq_zero.mp he with e | e <;> omega
      · rcases hjk with hjk | ⟨rfl,hvw⟩
        · rw [sub_self,zero_mul] at hdet
          rcases mul_eq_zero.mp hdet.symm with e | e <;> omega
        · rcases hu with e | e <;> rcases hv with e' | e' <;> rcases hw with e'' | e'' <;> omega
    have empty : {x4 ∈ (S ×ˢ S) ×ˢ S | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))} = (∅ : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))) := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨⟨⟨i,u⟩,⟨j,v⟩⟩,⟨k,w⟩⟩ h
      simp only [Finset.mem_filter,Finset.mem_product] at h
      exact noTriple i u j v k w h.1.1.1 h.1.1.2 h.1.2 h.2.1 h.2.2.1 h.2.2.2
    rw [empty, Finset.card_empty,hsize]
    push_cast
    linarith
