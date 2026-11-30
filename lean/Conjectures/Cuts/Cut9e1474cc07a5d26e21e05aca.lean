import Mathlib
import Conjectures.Cuts.Taskb2bfe3ae699c303b61b843e8

-- child 1 en: Bound the number of even admissible words with too few prime summands whose complements have least prime factor above the two-fifths power of the target.
-- child 1 zh: 对相邻数字不同的偶数词，估计筛去补数的小素因子后表示数不足的词数。
-- child 2 en: Bound the number of even admissible words with too many triples consisting of one prime and an ordered pair of large prime factors of its complement.
-- child 2 zh: 对同一数位词族，估计含有过多平衡半素数补数表示的词数，两个素因子按非降序计数。

open Classical in
theorem Conjectures.Cuts.Cut9e1474cc07a5d26e21e05aca
    (sieve :
      let scale := fun n : ℕ => (n : ℝ) / (Real.log (n+2 : ℝ))^2 *
        ∏ l ∈ n.primeFactors.erase 2, (1 + 1 / ((l : ℝ)-2))
      let pool := fun n : ℕ => (Finset.range (n+1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ 1 < n-p ∧ n^2 < (n-p).minFac^5)
      ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 3 ≤ D.card →
        ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j : ℕ,
          let box := Fintype.piFinset (fun _ : Fin (j+1) => D)
          let value := fun f : Fin (j+1) → ℕ => ∑ i, f i * b^(i : ℕ)
          ((box.filter (fun f =>
            (∀ i : Fin j, f i.castSucc ≠ f i.succ) ∧ Even (value f) ∧
            ((pool (value f)).card : ℝ) ≤ scale (value f))).card : ℝ) ≤
            C * (1 + ((D.card * (D.card-1)^j : ℕ) : ℝ))^(1-δ))
    (semiprimes :
      let scale := fun n : ℕ => (n : ℝ) / (Real.log (n+2 : ℝ))^2 *
        ∏ l ∈ n.primeFactors.erase 2, (1 + 1 / ((l : ℝ)-2))
      let pool := fun n : ℕ => ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
        (fun z : ℕ × ℕ => Nat.Prime z.1 ∧ Nat.Prime z.2 ∧ z.1 ≤ z.2 ∧
          z.1*z.2 ≤ n ∧ Nat.Prime (n-z.1*z.2) ∧ n^2 < z.1^5)
      ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 3 ≤ D.card →
        ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ j : ℕ,
          let box := Fintype.piFinset (fun _ : Fin (j+1) => D)
          let value := fun f : Fin (j+1) → ℕ => ∑ i, f i * b^(i : ℕ)
          ((box.filter (fun f =>
            (∀ i : Fin j, f i.castSucc ≠ f i.succ) ∧ Even (value f) ∧
            scale (value f) ≤ ((pool (value f)).card : ℝ))).card : ℝ) ≤
            C * (1 + ((D.card * (D.card-1)^j : ℕ) : ℝ))^(1-δ)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x1 : ℝ) * x2)) : ℂ) * Complex.I); have x2 : ℕ → Finset ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : Finset ℕ) (x4 : ℕ) => Nat.rec (motive := fun (x5 : ℕ) => ℕ → ℝ → ℂ) x1 (fun (x5 : ℕ) (x6 : ℕ → ℝ → ℂ) (x7 : ℕ) (x8 : ℝ) => x1 (x7 * x2 ^ (x5 + (1 : ℕ))) x8 * ∑ x9 ∈ x3 with x9 ≠ x7, x6 x9 x8) x4; let x3 : ℕ → Prop := fun (x3 : ℕ) => Even x3 ∧ ¬∃ x4 < x3 + (1 : ℕ), Nat.Prime x4 ∧ Nat.Prime (x3 - x4); ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 → ∀ x6 ⊆ Finset.range x4, (3 : ℕ) ≤ x6.card → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x13 ∈ x6, x2 x4 x6 x11 x13 x12) * (starRingEnd ℂ : ℂ → ℂ) (∑ x13 ∈ Finset.range (x4 ^ (x11 + (1 : ℕ))) with x3 x13, x1 x13 x12)).re ≤ x10 * ((1 : ℝ) + (↑(x6.card * (x6.card - (1 : ℕ)) ^ x11) : ℝ)) ^ ((1 : ℝ) - x9)) := by
  intro phase transfer exception b hb D hD hsize
  classical
  let scale := fun n : ℕ => (n : ℝ) / (Real.log (n+2 : ℝ))^2 *
        ∏ l ∈ n.primeFactors.erase 2, (1 + 1 / ((l : ℝ)-2))
  let rough := fun n : ℕ => (Finset.range (n+1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ 1 < n-p ∧ n^2 < (n-p).minFac^5)
  let pairs := fun n : ℕ => ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
        (fun z : ℕ × ℕ => Nat.Prime z.1 ∧ Nat.Prime z.2 ∧ z.1 ≤ z.2 ∧
          z.1*z.2 ≤ n ∧ Nat.Prime (n-z.1*z.2) ∧ n^2 < z.1^5)

  have compare (n : ℕ) (hn : exception n) : (rough n).card ≤ (pairs n).card := by
    let factors (p : ℕ) := ((n-p).minFac, (n-p)/(n-p).minFac)
    have product (p : ℕ) : (factors p).1 * (factors p).2 = n-p :=
      Nat.mul_div_cancel' (Nat.minFac_dvd _)
    apply Finset.card_le_card_of_injOn factors
    · intro p hp
      obtain ⟨hpRange, hpPrime, hq, hrough⟩ := Finset.mem_filter.mp hp
      have hpn := Finset.mem_range.mp hpRange
      let q := n-p
      let a := q.minFac
      let c := q/a
      have ha : Nat.Prime a := Nat.minFac_prime (by change n-p ≠ 1; omega)
      have hac : a*c = q := product p
      have hnq : ¬ Nat.Prime q := fun h => hn.2 ⟨p, hpn, hpPrime, h⟩
      have hqpos : 0 < q := by change 0 < n-p; omega
      have hle : a ≤ c := Nat.minFac_le_div hqpos hnq
      have hc2 : 2 ≤ c := ha.two_le.trans hle
      have hc : Nat.Prime c := by
        by_contra hcomp
        have hd : c.minFac ∣ q := (Nat.minFac_dvd c).trans ⟨a, by rw [← hac, Nat.mul_comm]⟩
        have hsmall : a ≤ c.minFac :=
          Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : c ≠ 1)).two_le hd
        have hsquare : a^2 ≤ c :=
          (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hcomp)
        have hcube : a^3 ≤ n := calc
          a^3 = a * a^2 := by ring
          _ ≤ a*c := Nat.mul_le_mul_left _ hsquare
          _ = q := hac
          _ ≤ n := Nat.sub_le _ _
        have ha5 : a^5 ≤ n^2 := calc
          a^5 ≤ a^6 := Nat.pow_le_pow_right ha.pos (by decide)
          _ = (a^3)^2 := by ring
          _ ≤ n^2 := Nat.pow_le_pow_left hcube 2
        exact (not_lt_of_ge ha5) hrough
      have hqn : q ≤ n := Nat.sub_le _ _
      have hcn : c ≤ n := (Nat.div_le_self q a).trans hqn
      have han := hle.trans hcn
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le han),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hcn)⟩, ha, hc, hle, ?_, ?_, hrough⟩
      · exact hac.le.trans hqn
      · change Nat.Prime (n-a*c)
        rw [hac]
        have he : n-q = p := by dsimp [q]; omega
        rwa [he]
    · intro p hp r hr he
      have hp' := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have hr' := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have h := congrArg (fun z : ℕ × ℕ => z.1*z.2) he
      change (factors p).1 * (factors p).2 = (factors r).1 * (factors r).2 at h
      rw [product, product] at h
      omega

  obtain ⟨d, C, hd, hd1, hC, hS⟩ := sieve b hb D hD hsize
  obtain ⟨e, K, he, he1, hK, hP⟩ := semiprimes b hb D hD hsize
  refine ⟨min d e, C+K, lt_min hd he, (min_le_left _ _).trans_lt hd1, by linarith, ?_⟩
  intro j
  let E := (Finset.range (b^(j+1))).filter exception
  let box := Fintype.piFinset (fun _ : Fin (j+1) => D)
  let value := fun f : Fin (j+1) → ℕ => ∑ i, f i * b^(i : ℕ)
  let adj := fun f : Fin (j+1) → ℕ => ∀ i : Fin j, f i.castSucc ≠ f i.succ
  let L := box.filter (fun f => adj f ∧ Even (value f) ∧
    ((rough (value f)).card : ℝ) ≤ scale (value f))
  let H := box.filter (fun f => adj f ∧ Even (value f) ∧
    scale (value f) ≤ ((pairs (value f)).card : ℝ))
  have orth := Conjectures.Cuts.Taskb2bfe3ae699c303b61b843e8 b D j E
  dsimp only at orth
  rw [orth]
  have cover : box.filter (fun f => adj f ∧ value f ∈ E) ⊆ L ∪ H := by
    intro f hf
    obtain ⟨hfbox, hfadj, hfE⟩ := Finset.mem_filter.mp hf
    have hn := (Finset.mem_filter.mp hfE).2
    apply Finset.mem_union.mpr
    by_cases h : ((rough (value f)).card : ℝ) ≤ scale (value f)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hfbox, hfadj, hn.1, h⟩)
    · have hle : ((rough (value f)).card : ℝ) ≤ ((pairs (value f)).card : ℝ) :=
        Nat.cast_le.mpr (compare _ hn)
      exact Or.inr (Finset.mem_filter.mpr ⟨hfbox, hfadj, hn.1, (le_of_not_ge h).trans hle⟩)
  let B : ℝ := 1 + ((D.card * (D.card-1)^j : ℕ) : ℝ)
  have hB : 1 ≤ B := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hL : (L.card : ℝ) ≤ C * B^(1-d) := hS j
  have hH : (H.card : ℝ) ≤ K * B^(1-e) := hP j
  have hsum := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  calc
    _ ≤ (L.card : ℝ) + H.card := by exact_mod_cast hsum
    _ ≤ C * B^(1-min d e) + K * B^(1-min d e) := by
      apply add_le_add
      · exact hL.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
          (sub_le_sub_left (min_le_left _ _) _)) hC.le)
      · exact hH.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
          (sub_le_sub_left (min_le_right _ _) _)) hK.le)
    _ = _ := (add_mul _ _ _).symm
