import Mathlib

open scoped BigOperators

-- child 1 en: Uniformly for coprime coefficients up to (log N)^c, at most O(N/(log N)^F) admissible targets in [N,2N] have at most 16(1+⌊log₂ n⌋) balanced prime-power representations.
-- child 1 zh: 对不超过 (log N)^c 的每对互素正系数，[N,2N] 中至多 O(N/(log N)^F) 个局部可容许目标的平方根窗素数幂表示数不超过 16(1+⌊log₂ n⌋)，常数对系数一致。
-- child 2 en: For large n and every positive integer d, at most 8(1+⌊log₂ n⌋) proper prime powers r ≤ n satisfy |dr−n/2| ≤ √n.
-- child 2 zh: 对充分大的 n 和任意正整数 d，满足 r ≤ n 和 |dr−n/2| ≤ √n 的非素数素数幂 r 至多有 8(1+⌊log₂ n⌋) 个。

theorem Conjectures.Cuts.Cut0103ff80b15507e7b73325e0
    (hmass : (by
      classical
      let reps := fun (n a b : ℕ) =>
        ((Finset.range (n+1)).product (Finset.range (n+1))).filter fun z =>
          IsPrimePow z.1 ∧ IsPrimePow z.2 ∧ a*z.1 + b*z.2 = n ∧
          |((a*z.1 : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧
          |((b*z.2 : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n
      exact ∀ c F : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        let B := ⌊(Real.log (N : ℝ))^c⌋₊
        ∀ a ∈ Finset.Icc 1 B, ∀ b ∈ Finset.Icc 1 B,
          (((Finset.Icc N (2*N)).filter fun n => Nat.Coprime a b ∧ Nat.Coprime n (a*b) ∧
            n % 2 = (a+b) % 2 ∧ (reps n a b).card ≤ 16*(Nat.log 2 n + 1)).card : ℝ) ≤
              C*(N : ℝ)/(Real.log (N : ℝ))^F))
    (hsparse : (by
      classical
      exact ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ d : ℕ, 0 < d →
        ((Finset.range (n+1)).filter fun r => IsPrimePow r ∧ ¬ Nat.Prime r ∧
          |((d*r : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n).card ≤ 8*(Nat.log 2 n + 1))) : (by
  classical
  let missed := fun (n a b : ℕ) => Nat.Coprime n (a*b) ∧ n % 2 = (a+b) % 2 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧ |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n
  exact ∀ c E : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → let B := ⌊(Real.log (N : ℝ))^c⌋₊; (((Finset.Icc N (2*N)).filter (fun n => ∃ a ∈ Finset.Icc 1 B, ∃ b ∈ Finset.Icc 1 B, Nat.Coprime a b ∧ missed n a b)).card : ℝ) ≤ C*(N : ℝ)/(Real.log (N : ℝ))^E) := by
  classical
  let reps := fun (n a b : ℕ) =>
    ((Finset.range (n+1)).product (Finset.range (n+1))).filter fun z =>
      IsPrimePow z.1 ∧ IsPrimePow z.2 ∧ a*z.1 + b*z.2 = n ∧
      |((a*z.1 : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧
      |((b*z.2 : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n
  let sparse := fun (n d : ℕ) => (Finset.range (n+1)).filter fun r =>
    IsPrimePow r ∧ ¬ Nat.Prime r ∧ |((d*r : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n

  -- On the line a*p + b*q = n either coordinate determines the other.
  have count_missed (n a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hm : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a*p+b*q=n ∧
        |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n) :
      (reps n a b).card ≤ (sparse n a).card + (sparse n b).card := by
    let left := (reps n a b).filter fun z => ¬ Nat.Prime z.1
    let right := (reps n a b).filter fun z => ¬ Nat.Prime z.2
    have info {p q : ℕ} (h : (p,q) ∈ reps n a b) :
        p ∈ Finset.range (n+1) ∧ q ∈ Finset.range (n+1) ∧
        IsPrimePow p ∧ IsPrimePow q ∧ a*p+b*q=n ∧
        |((a*p : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n ∧ |((b*q : ℕ) : ℝ) - (n : ℝ)/2| ≤ Real.sqrt n := by
      obtain ⟨hr, hrep⟩ := Finset.mem_filter.mp h
      exact ⟨(Finset.mem_product.mp hr).1, (Finset.mem_product.mp hr).2, hrep⟩
    have covers : reps n a b ⊆ left ∪ right := by
      rintro ⟨p,q⟩ hz
      obtain ⟨_, _, _, _, heq, hpwin, hqwin⟩ := info hz
      by_cases hp : Nat.Prime p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hz, fun hq => hm ⟨p, q, hp, hq, heq, hpwin, hqwin⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hp⟩)
    have hl : left.card ≤ (sparse n a).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · rintro ⟨p,q⟩ hz
        obtain ⟨h, hbad⟩ := Finset.mem_filter.mp hz
        obtain ⟨hp, _, hpow, _, _, hwin, _⟩ := info h
        exact Finset.mem_filter.mpr ⟨hp, hpow, hbad, hwin⟩
      · rintro ⟨p,q⟩ hx ⟨r,s⟩ hy hpr
        change p = r at hpr
        subst r
        obtain ⟨_, _, _, _, h₁, _, _⟩ := info (Finset.mem_filter.mp hx).1
        obtain ⟨_, _, _, _, h₂, _, _⟩ := info (Finset.mem_filter.mp hy).1
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel (h₁.trans h₂.symm)))
    have hr : right.card ≤ (sparse n b).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · rintro ⟨p,q⟩ hz
        obtain ⟨h, hbad⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, hq, _, hpow, _, _, hwin⟩ := info h
        exact Finset.mem_filter.mpr ⟨hq, hpow, hbad, hwin⟩
      · rintro ⟨p,q⟩ hx ⟨r,s⟩ hy hqs
        change q = s at hqs
        subst s
        obtain ⟨_, _, _, _, h₁, _, _⟩ := info (Finset.mem_filter.mp hx).1
        obtain ⟨_, _, _, _, h₂, _, _⟩ := info (Finset.mem_filter.mp hy).1
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel (h₁.trans h₂.symm))) rfl
    exact ((Finset.card_le_card covers).trans (Finset.card_union_le left right)).trans (Nat.add_le_add hl hr)

  intro missed c E
  obtain ⟨C, hC, N₁, hmassN⟩ := hmass c (E+2*c)
  obtain ⟨N₂, hsparseN⟩ := hsparse
  refine ⟨C, hC, max N₁ N₂, ?_⟩
  intro N hN htwo
  let B := ⌊(Real.log (N : ℝ))^c⌋₊
  let coeff := Finset.Icc 1 B
  let pairs := coeff.product coeff
  let bad := fun z : ℕ × ℕ => (Finset.Icc N (2*N)).filter fun n =>
    Nat.Coprime z.1 z.2 ∧ Nat.Coprime n (z.1*z.2) ∧ n % 2 = (z.1+z.2) % 2 ∧
      (reps n z.1 z.2).card ≤ 16*(Nat.log 2 n + 1)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hB : (B : ℝ) ≤ (Real.log (N : ℝ))^c := Nat.floor_le (by positivity)
  have hcoeff : coeff.card = B := by simp [coeff, Nat.card_Icc]
  calc
    _ ≤ ((pairs.biUnion bad).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro n hn
      simp only [Finset.mem_filter] at hn
      rcases hn with ⟨hnI, a, ha, b, hb, hab, hcop, hpar, hmiss⟩
      have ha' := (Finset.mem_Icc.mp ha).1
      have hb' := (Finset.mem_Icc.mp hb).1
      have hn' : N₂ ≤ n := (le_max_right N₁ N₂).trans (hN.trans (Finset.mem_Icc.mp hnI).1)
      have hleft : (sparse n a).card ≤ 8*(Nat.log 2 n + 1) := hsparseN n hn' a ha'
      have hright : (sparse n b).card ≤ 8*(Nat.log 2 n + 1) := hsparseN n hn' b hb'
      have hcount := count_missed n a b ha' hb' hmiss
      exact Finset.mem_biUnion.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha, hb⟩,
        Finset.mem_filter.mpr ⟨hnI, hab, hcop, hpar, by
          dsimp only
          omega⟩⟩
    _ ≤ ∑ z ∈ pairs, ((bad z).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := pairs) (t := bad))
    _ ≤ ∑ _z ∈ pairs, C*(N : ℝ)/(Real.log (N : ℝ))^(E+2*c) := by
      apply Finset.sum_le_sum
      rintro ⟨a,b⟩ hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
      exact hmassN N ((le_max_left N₁ N₂).trans hN) htwo a ha b hb
    _ = ((B : ℝ)*B) * (C*N/(Real.log (N : ℝ))^(E+2*c)) := by
      simp [pairs, Finset.card_product, hcoeff, nsmul_eq_mul]
    _ ≤ ((Real.log (N : ℝ))^c * (Real.log (N : ℝ))^c) * (C*N/(Real.log (N : ℝ))^(E+2*c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hB hB (by positivity) (by positivity)) (by positivity)
    _ = C*N/(Real.log (N : ℝ))^E := by
      field_simp [pow_add, two_mul, hlog.ne']
      ring
