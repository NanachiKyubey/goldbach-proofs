import Conjectures.Cuts.Taskf3d6edc1fd081a479fa48cd1
import Conjectures.Cuts.Taske288f69a0908d43f9d978ed2

open Finset

-- child 1 zh: 在倍增区间上，两段指数的素数表示数乘积之和具有线性下界。
-- child 1 en: The mixed first moment of the two bands of prime representations has a linear lower bound on dyadic intervals.
-- child 2 zh: 在倍增区间上，整个指数段的素数表示数的四次方之和具有线性上界。
-- child 2 en: The fourth moment of the prime representation count over the full exponent range has a linear upper bound on dyadic intervals.

theorem Conjectures.Cuts.Cut195a2450f81b2839e82b94c0
    (hOverlap : by
      classical
      exact let J := fun (a b m : ℕ) => ((Finset.Icc a b).filter (fun e => Nat.Prime (m-2^e))).card; ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, let L := Nat.log 2 X / 2; c*(X:ℝ) ≤ ∑ m ∈ Finset.Ico X (2*X), (J 1 (L/2) m:ℝ)*(J (L/2+1) L m:ℝ))
    (hFourth : by
      classical
      exact ∃ D : ℝ, 0 < D ∧ ∃ T : ℕ, ∀ X ≥ T,
        let L := Nat.log 2 X / 2
        let r := fun m : ℕ => ((Finset.Icc 1 L).filter (fun e => Nat.Prime (m - 2^e))).card
        ((∑ m ∈ Finset.Ico X (2*X), (r m)^4 : ℕ) : ℝ) ≤ D * (X : ℝ))
    : (∃ (x1 : ℝ) (x2 : ℝ),   (0 : ℝ) < x1 ∧     (0 : ℝ) < x2 ∧       ∃ (x3 : ℕ),         ∀ x4 ≥ x3,           have x6 : ℕ := Nat.log (2 : ℕ) x4 / (2 : ℕ);           have x7 : Finset ℕ := Finset.Icc (1 : ℕ) (x6 / (2 : ℕ));           have x8 : Finset ℕ := Finset.Icc (x6 / (2 : ℕ) + (1 : ℕ)) x6;           have x9 : Finset ℕ := Finset.filter Odd (Finset.Ico x4 ((2 : ℕ) * x4));           have x10 : ℕ → ℕ → ℕ := fun (x10 x11 : ℕ) => ∑ x12 ∈ Finset.powersetCard x10 x7, ∑ x13 ∈ Finset.powersetCard x11 x8, {x14 ∈ x9 | ∀ x15 ∈ x12 ∪ x13, Nat.Prime (x14 - (2 : ℕ) ^ x15)}.card;           x1 * ↑x4 ≤ ↑(x10 (1 : ℕ) (1 : ℕ)) ∧ ↑(x10 (1 : ℕ) (1 : ℕ) + (2 : ℕ) * x10 (2 : ℕ) (1 : ℕ) + (2 : ℕ) * x10 (1 : ℕ) (2 : ℕ) + (4 : ℕ) * x10 (2 : ℕ) (2 : ℕ)) ≤ x2 * ↑x4) := by
  classical
  have doubleCount := Conjectures.Cuts.Taskf3d6edc1fd081a479fa48cd1
  have expandSquare := Conjectures.Cuts.Taske288f69a0908d43f9d978ed2
  have even_zero (L m : ℕ) (hm : Even m) :
      ((Finset.Icc 1 (L / 2)).filter (fun e => Nat.Prime (m - 2 ^ e))).card *
        ((Finset.Icc (L / 2 + 1) L).filter (fun e => Nat.Prime (m - 2 ^ e))).card = 0 := by
    classical
    by_contra h
    have hl : 0 < ((Finset.Icc 1 (L / 2)).filter (fun e => Nat.Prime (m - 2 ^ e))).card := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at h
    have hr : 0 < ((Finset.Icc (L / 2 + 1) L).filter (fun e => Nat.Prime (m - 2 ^ e))).card := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hl
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hr
    obtain ⟨haI, hap⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI, hbp⟩ := Finset.mem_filter.mp hb
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hbI
    have hprime : ∀ e : ℕ, 0 < e → Nat.Prime (m - 2 ^ e) → m - 2 ^ e = 2 := by
      intro e he hp
      obtain ⟨k, hk⟩ := hm
      cases e with
      | zero => omega
      | succ e =>
        rcases hp.eq_two_or_odd with h₂ | hodd
        · exact h₂
        · rw [pow_succ] at hodd
          omega
    have ha' := hprime a ha₁ hap
    have hb' := hprime b (by omega) hbp
    have hab : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    omega
  have odd_sum (s : Finset ℕ) (f : ℕ → ℕ)
      (hf : ∀ m, Even m → f m = 0) :
      (∑ m ∈ s.filter Odd, f m) = ∑ m ∈ s, f m := by
    classical
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro m hm hmo
    apply hf m
    exact Nat.not_odd_iff_even.mp (fun h => hmo (Finset.mem_filter.mpr ⟨hm,h⟩))
  have upper (L X : ℕ) :
      let cnt := fun (s : Finset ℕ) (m : ℕ) => (s.filter (fun e => Nat.Prime (m-2^e))).card
      let a := cnt (Icc 1 (L/2))
      let b := cnt (Icc (L/2+1) L)
      let r := cnt (Icc 1 L)
      (∑ m ∈ (Ico X (2*X)).filter Odd, (a m*b m)^2) ≤
        ∑ m ∈ Ico X (2*X), (r m)^4 := by
    intro cnt a b r
    have ha (m : ℕ) : a m ≤ r m :=
      card_le_card (filter_subset_filter _ (Icc_subset_Icc_right (Nat.div_le_self L 2)))
    have hb (m : ℕ) : b m ≤ r m :=
      card_le_card (filter_subset_filter _ (Icc_subset_Icc_left (by omega)))
    calc
      _ ≤ ∑ m ∈ (Ico X (2*X)).filter Odd, (r m)^4 := by
        apply sum_le_sum
        intro m hm
        calc
          _ ≤ (r m*r m)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul (ha m) (hb m)) 2
          _ = (r m)^4 := by simp only [pow_succ, pow_zero, one_mul, Nat.mul_assoc]
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  obtain ⟨c, hc, T₁, hlo⟩ := hOverlap
  obtain ⟨D, hD, T₂, hhi⟩ := hFourth
  refine ⟨c, D, hc, hD, max T₁ T₂, ?_⟩
  intro X hX
  let L := Nat.log 2 X / 2
  let A := Finset.Icc 1 (L/2)
  let B := Finset.Icc (L/2+1) L
  let U := (Finset.Ico X (2*X)).filter Odd
  let G := fun n : ℕ => A.filter (fun e => Nat.Prime (n-2^e))
  let F := fun n : ℕ => B.filter (fun e => Nat.Prime (n-2^e))
  let a := fun n => (G n).card
  let b := fun n => (F n).card
  let K := fun i j : ℕ => ∑ s ∈ A.powersetCard i, ∑ t ∈ B.powersetCard j,
    (U.filter (fun n => ∀ e ∈ s ∪ t, Nat.Prime (n-2^e))).card
  have hsub (n : ℕ) (_ : n ∈ U) : G n ⊆ A ∧ F n ⊆ B :=
    ⟨Finset.filter_subset _ _,Finset.filter_subset _ _⟩
  have mix (i j : ℕ) : (∑ n ∈ U, (a n).choose i*(b n).choose j) = K i j := by
    change (∑ n ∈ U, (G n).card.choose i*(F n).card.choose j) = _
    rw [doubleCount U A B G F i j hsub]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    apply congrArg Finset.card
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn,hsn,htn⟩
      refine ⟨hn,?_⟩
      intro e he
      rcases Finset.mem_union.mp he with h|h
      · exact (Finset.mem_filter.mp (hsn h)).2
      · exact (Finset.mem_filter.mp (htn h)).2
    · rintro ⟨hn,h⟩
      refine ⟨hn,?_,?_⟩
      · intro e he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hs).1 he,h e (Finset.mem_union_left _ he)⟩
      · intro e he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp ht).1 he,h e (Finset.mem_union_right _ he)⟩
  have first := mix 1 1
  simp only [Nat.choose_one_right] at first
  have second := expandSquare U a b
  dsimp only at second
  simp_rw [mix] at second
  let r := fun m : ℕ => ((Finset.Icc 1 L).filter (fun e => Nat.Prime (m - 2^e))).card
  have restrictOdd : (∑ m ∈ U, a m * b m) = ∑ m ∈ Finset.Ico X (2*X), a m * b m :=
    odd_sum _ _ (fun m hm => even_zero L m hm)
  have hlow := hlo X (le_trans (le_max_left _ _) hX)
  change c * (X : ℝ) ≤ ∑ m ∈ Finset.Ico X (2*X), (a m : ℝ) * (b m : ℝ) at hlow
  have hhigh := hhi X (le_trans (le_max_right _ _) hX)
  change ((∑ m ∈ Finset.Ico X (2*X), (r m)^4 : ℕ) : ℝ) ≤ D * (X : ℝ) at hhigh
  change c * (X : ℝ) ≤ (K 1 1 : ℝ) ∧
    ((K 1 1 + 2*K 2 1 + 2*K 1 2 + 4*K 2 2 : ℕ) : ℝ) ≤ D * (X : ℝ)
  constructor
  · rw [← first, restrictOdd]
    simpa only [Nat.cast_sum, Nat.cast_mul] using hlow
  · rw [← second]
    have hu : (∑ m ∈ U, (a m * b m)^2) ≤ ∑ m ∈ Finset.Ico X (2*X), (r m)^4 := upper L X
    exact (Nat.cast_le.mpr hu).trans hhigh
