import Mathlib

-- child 1 en: At every sufficiently large multiple of four N, more than N/10 odd positive sites below N are a prime plus one positive power of two.
-- child 1 zh: 对所有充分大的四的倍数 N，小于 N 的正奇数中有超过 N/10 个可以写成一个素数加一个正指数二幂。
-- child 2 en: At such N, at most N/10 odd positive sites below N miss all prime shifts by twice an integer of size at least four having at most four binary ones.
-- child 2 zh: 对所有充分大的四的倍数 N，小于 N 的正奇数中，不能写成素数加 2m 的至多 N/10 个；这里 m 至少为四且二进制展开至多含四个一。

theorem Conjectures.Cuts.Cuta187afb1566ed4931d09b909
    (leftDensity :
      let left := fun x : ℕ => ((Finset.range (x+1)).filter (fun e => 2^(e+1) ≤ x ∧ Nat.Prime (x-2^(e+1)))).Nonempty
      ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
        4*j < 10 * (((Finset.range (4*j)).filter (fun x => Odd x ∧ left x)).card))
    (rightMisses :
      let right := fun y : ℕ => ((Finset.range (y+1)).filter (fun m => 4 ≤ m ∧ m.bitIndices.length ≤ 4 ∧ 2*m ≤ y ∧ Nat.Prime (y-2*m))).Nonempty
      ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
        10 * (((Finset.range (4*j)).filter (fun y => Odd y ∧ ¬ right y)).card) ≤ 4*j) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (∃ (x5 : ℕ), x2 = (4 : ℕ) * x5) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  classical
  let mass (L : List ℕ) : ℕ := (L.map (fun e => 2 ^ e)).sum

  have splitOne (L : List ℕ) (h : L.length < mass L) :
      ∃ R : List ℕ, R.length = L.length + 1 ∧ mass R = mass L := by
    induction L with
    | nil => simp [mass] at h
    | cons e L ih =>
      cases e with
      | zero =>
        obtain ⟨R,hlen,hmass⟩ := ih (by simp [mass] at h ⊢; omega)
        exact ⟨0 :: R, by simp [hlen], by simpa [mass] using hmass⟩
      | succ e =>
        exact ⟨e :: e :: L, by simp, by simp [mass, pow_succ]; omega⟩

  have refineLength (L : List ℕ) (k : ℕ) (hl : L.length ≤ k) (hu : k ≤ mass L) :
      ∃ R : List ℕ, R.length = k ∧ mass R = mass L := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
    induction d with
    | zero => exact ⟨L, by simp, rfl⟩
    | succ d ih =>
      obtain ⟨R,hlen,hmass⟩ := ih (by omega) (by omega)
      obtain ⟨T,ht,hm⟩ := splitOne R (by omega)
      exact ⟨T, by omega, hm.trans hmass⟩

  have toFinSum (L : List ℕ) :
      ∃ a : Fin L.length → ℕ, mass L = ∑ i, 2 ^ a i := by
    induction L with
    | nil => exact ⟨Fin.elim0, by simp [mass]⟩
    | cons e L ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨Fin.cons e a, ?_⟩
      change mass (e :: L) = ∑ i : Fin (L.length + 1), 2 ^ Fin.cons e a i
      rw [Fin.sum_univ_succ]
      simpa [mass] using ha

  have positivePowerShift (m k : ℕ) (hl : m.bitIndices.length ≤ k) (hu : k ≤ m) :
      ∃ a : Fin k → ℕ, 2 * m = ∑ i, 2 ^ (a i + 1) := by
    have hm : mass m.bitIndices = m := Nat.sum_map_two_pow_bitIndices m
    obtain ⟨L,hlen,hL⟩ := refineLength m.bitIndices k hl (by simpa only [hm] using hu)
    obtain ⟨a,ha⟩ := toFinSum L
    subst k
    refine ⟨a, ?_⟩
    calc
      2 * m = 2 * ∑ i, 2 ^ a i := by rw [← ha, hL, hm]
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp [pow_succ, Nat.mul_comm]
  let left := fun x : ℕ => ((Finset.range (x+1)).filter (fun e => 2^(e+1) ≤ x ∧ Nat.Prime (x-2^(e+1)))).Nonempty
  let right := fun y : ℕ => ((Finset.range (y+1)).filter (fun m => 4 ≤ m ∧ m.bitIndices.length ≤ 4 ∧ 2*m ≤ y ∧ Nat.Prime (y-2*m))).Nonempty
  obtain ⟨J, hJ⟩ := leftDensity
  obtain ⟨T, hT⟩ := rightMisses
  refine ⟨4 * max J T, ?_⟩
  rintro N hN _ ⟨j, rfl⟩
  let L := (Finset.range (4*j)).filter (fun x => Odd x ∧ left x)
  let M := (Finset.range (4*j)).filter (fun y => Odd y ∧ ¬ right y)
  have hj : max J T ≤ j := by omega
  have hc : M.card < L.card := by
    have h₁ : 4*j < 10*L.card := hJ j ((le_max_left ..).trans hj)
    have h₂ : 10*M.card ≤ 4*j := hT j ((le_max_right ..).trans hj)
    omega
  have both : ∃ x ∈ L, right (4*j-x) := by
    by_contra! h
    let f := fun x : ℕ => 4*j-x
    have sub : L.image f ⊆ M := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxlt,⟨a,ha⟩,_⟩ := Finset.mem_filter.mp hx
      have hx' := Finset.mem_range.mp hxlt
      change f x ∈ (Finset.range (4*j)).filter _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by dsimp [f]; omega), ?_, h x hx⟩
      exact ⟨2*j-a-1, by dsimp [f]; omega⟩
    have hi : Set.InjOn f (L : Set ℕ) := by
      intro x hx y hy e
      have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have h₂ := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      dsimp [f] at e
      omega
    have hle := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn hi] at hle
    omega
  obtain ⟨x,hx,hy⟩ := both
  obtain ⟨hxlt,_,e,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,he₁,hp⟩ := Finset.mem_filter.mp he
  obtain ⟨m,hm⟩ := hy
  obtain ⟨_,hm₁,hm₂,hm₃,hq⟩ := Finset.mem_filter.mp hm
  obtain ⟨a,ha⟩ := positivePowerShift m 4 hm₂ hm₁
  refine ⟨x-2^(e+1),4*j-x-2*m,hp,hq,Fin.cons e a,?_⟩
  change 4*j = _ + ∑ i : Fin (4+1), 2 ^ (Fin.cons e a i + 1)
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hx' := Finset.mem_range.mp hxlt
  omega
