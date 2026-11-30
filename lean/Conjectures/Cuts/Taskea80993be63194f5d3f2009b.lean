import Mathlib

open Finset

namespace Conjectures.Cuts.UniquePowerEa80

private def reps (E : Finset ℕ) (n : ℕ) : Finset ℕ :=
  E.filter fun j => Nat.Prime (n - 2^j)

private def translated (Y : ℕ) (A S : Finset ℕ) : ℕ :=
  let M := S.sup fun j => 2^j
  ((range Y).filter fun u => u+M ∈ A ∧ ∀ j ∈ S, Nat.Prime (u+(M-2^j))).card

-- Primality forces n above every selected power, so shifting back loses no values.
private lemma translate_card (Y : ℕ) (A S : Finset ℕ) (hA : ∀ n ∈ A, n < Y) :
    translated Y A S = (A.filter fun n => ∀ j ∈ S, Nat.Prime (n-2^j)).card := by
  let M := S.sup fun j => 2^j
  have hpow {j} (hj : j ∈ S) : 2^j ≤ M := Finset.le_sup hj
  apply Finset.card_bij (fun u _ => u+M)
  · intro u hu
    obtain ⟨_, hsum, hp⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨hsum, fun j hj => ?_⟩
    have h := hp j hj
    change Nat.Prime (u+(M-2^j)) at h
    rwa [show u+M-2^j = u+(M-2^j) by have := hpow hj; omega]
  · intro u _ v _ h
    exact Nat.add_right_cancel h
  · intro n hn
    obtain ⟨hna,hp⟩ := mem_filter.mp hn
    have hM : M ≤ n := Finset.sup_le fun j hj => by
      have h := (hp j hj).pos
      omega
    have hsum : n-M+M = n := Nat.sub_add_cancel hM
    refine ⟨n-M, mem_filter.mpr ⟨mem_range.mpr (by have := hA n hna; omega),
      ?_, ?_⟩, hsum⟩
    · change n-M+M ∈ A
      rwa [hsum]
    · intro j hj
      change Nat.Prime (n-M+(M-2^j))
      rw [show n-M+(M-2^j) = n-2^j by have := hpow hj; omega]
      exact hp j hj

private lemma count_size (Y r : ℕ) (A E : Finset ℕ) (hA : ∀ n ∈ A, n < Y) :
    (∑ S ∈ E.powersetCard r, translated Y A S) =
      ∑ n ∈ A, (reps E n).card.choose r := by
  classical
  have families (n : ℕ) : (E.powersetCard r).filter (fun S => ∀ j ∈ S, Nat.Prime (n-2^j))
      = (reps E n).powersetCard r := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hE,hr⟩,hp⟩
      exact ⟨fun j hj => mem_filter.mpr ⟨hE hj, hp j hj⟩, hr⟩
    · rintro ⟨h,hr⟩
      exact ⟨⟨fun j hj => (mem_filter.mp (h hj)).1, hr⟩,
        fun j hj => (mem_filter.mp (h hj)).2⟩
  calc
    _ = ∑ S ∈ E.powersetCard r, ∑ n ∈ A, if (∀ j ∈ S, Nat.Prime (n-2^j)) then 1 else 0 := by
      apply sum_congr rfl
      intro S _
      rw [translate_card Y A S hA, card_filter]
    _ = ∑ n ∈ A, ∑ S ∈ E.powersetCard r, if (∀ j ∈ S, Nat.Prime (n-2^j)) then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro n _
      rw [← card_filter, families, card_powersetCard]

-- Marking one of the chosen exponents leaves an ordinary alternating binomial sum.
private lemma invert_count (K m : ℕ) (hm : m ≤ K) :
    (∑ k ∈ range K, (-1:ℝ)^k * ((k+1:ℕ):ℝ) * (m.choose (k+1):ℝ)) =
      if m = 1 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ n =>
    have marked (k : ℕ) : ((k+1:ℕ):ℝ) * ((n+1).choose (k+1):ℝ) =
        ((n+1:ℕ):ℝ) * (n.choose k : ℝ) := by
      rw [mul_comm]
      exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
    have trunc : (∑ k ∈ range (n+1), (-1:ℝ)^k * (n.choose k : ℝ)) =
        ∑ k ∈ range K, (-1:ℝ)^k * (n.choose k : ℝ) := by
      apply sum_subset (range_mono hm)
      intro k _ hk
      have hkn : n < k := by have := mt mem_range.mpr hk; omega
      simp [Nat.choose_eq_zero_of_lt hkn]
    have cancel : (∑ k ∈ range (n+1), (-1:ℝ)^k * (n.choose k : ℝ)) =
        if n=0 then 1 else 0 := by
      by_cases h : n=0
      · subst n; simp
      · rw [ite_eq_right h]
        exact_mod_cast (Int.alternating_sum_range_choose_of_ne h)
    calc
      _ = ((n+1:ℕ):ℝ) * ∑ k ∈ range K, (-1:ℝ)^k * (n.choose k : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [mul_assoc, marked]
        ring
      _ = _ := by
        rw [← trunc, cancel]
        by_cases h : n = 0
        · subst n; simp
        · simp [h]

end Conjectures.Cuts.UniquePowerEa80

open Conjectures.Cuts.UniquePowerEa80 in
theorem Conjectures.Cuts.Taskea80993be63194f5d3f2009b : (∀ (x1 x2 : ℕ),   have x3 : Finset ℕ := Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (x1 + x2));   have x4 : Finset ℕ := Finset.filter Odd (Finset.Ico x1 (x1 + x2));   have x5 : ℕ → ℕ := fun (x5 : ℕ) =>     ∑ x6 ∈ Finset.powersetCard x5 x3,       have x7 : ℕ := x6.sup fun (x7 : ℕ) => (2 : ℕ) ^ x7;       {x8 ∈ Finset.range (x1 + x2) | x8 + x7 ∈ x4 ∧ ∀ x9 ∈ x6, Nat.Prime (x8 + (x7 - (2 : ℕ) ^ x9))}.card;   ∑ x6 ∈ Finset.range x3.card, (↑(-1 : ℤ) : ℝ) ^ x6 * (↑(↑(x6 + (1 : ℕ)) : ℤ) : ℝ) * (↑(↑(x5 (x6 + (1 : ℕ))) : ℤ) : ℝ) = (↑{x6 ∈ x4 | {x7 ∈ x3 | Nat.Prime (x6 - (2 : ℕ) ^ x7)}.card = (1 : ℕ)}.card : ℝ)) := by
  intro X H E A counts
  classical
  have hA (n : ℕ) (hn : n ∈ A) : n < X+H :=
    (mem_Ico.mp (mem_filter.mp hn).1).2
  have hc (r : ℕ) : counts r = ∑ n ∈ A, (reps E n).card.choose r :=
    count_size (X+H) r A E hA
  simp only [Int.cast_neg, Int.cast_one, Int.cast_natCast, hc, Nat.cast_sum, Int.cast_sum, mul_sum]
  rw [sum_comm, natCast_card_filter]
  apply sum_congr rfl
  intro n _
  exact invert_count E.card (reps E n).card (card_filter_le _ _)
