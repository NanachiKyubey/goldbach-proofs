import Mathlib
import Conjectures.TwinPrimes.PowerCount

open Finset

-- child 1 zh: 将论文的陈素数加权卷积下界表成双倍区间形式，保留素数幂及至少十一分之一次幂的因子截点。
-- child 1 en: Obtain the paper's weighted two-Chen convolution lower bound on dyadic target intervals, retaining prime powers and the eleventh-root roughness cutoff.
-- child 2 zh: 证明素数幂和公共移位因子的计数预算乘对数五次幂后，最终严格低于加权下界。
-- child 2 en: Show that the prime-power and common-shift divisor budgets, multiplied by the fifth power of the logarithm, are eventually smaller than the weighted lower bound.

theorem Conjectures.Cuts.Cutf47c8951307e941614205691
    (hWeight : let eligible := fun (R n p : ℕ) =>
        IsPrimePow p ∧ IsPrimePow (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧
        (n-p+2).primeFactorsList.length ≤ 2 ∧ R ≤ (p+2).minFac
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ C*(X:ℝ)^(1-δ) ∧
        ∀ n ∈ Finset.Icc X (2*X), Nat.mod n (6 : ℕ) = 4 → n ∉ E →
          ∃ w : ℕ → ℝ, (∀ p ∈ Finset.range (n+1),
            w p ≤ (Real.log (X:ℝ))^5 ∧ (w p ≠ 0 → eligible (Nat.nthRoot 11 X) n p)) ∧
            (X:ℝ)^(19/20:ℝ) ≤ ∑ p ∈ Finset.range (n+1), w p)
    (hBudget : ∀ D : ℝ, 0 < D → ∃ N : ℕ, ∀ X ≥ N, ∀ n ∈ Finset.Icc X (2*X),
      (Real.log (X:ℝ))^5 *
          (((Nat.log (2 : ℕ) (n+4)*((n+2)/Nat.nthRoot 11 X+1) : ℕ):ℝ)
            + (2*D*Real.sqrt n*Real.log (2+(n:ℝ))+1)) < (X:ℝ)^(19/20:ℝ)) : (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x4 ∧ x1 (x2 - x4) ∧ x4 ≠ x2 - x4 ∧ x3 ≤ (x4 + (2 : ℕ)).minFac}; ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, ∃ (x8 : ℕ), (0 : ℕ) < x8 ∧ (↑{x9 ∈ Finset.Icc x6 ((2 : ℕ) * x6) | x9 % (6 : ℕ) = (4 : ℕ) ∧ (x2 x9 x8).card ≤ Nat.log (2 : ℕ) (x9 + (4 : ℕ)) * ((x9 + (2 : ℕ)) / x8 + (1 : ℕ))}.card : ℝ) ≤ x4 * (↑x6 : ℝ) ^ ((1 : ℝ) - x3)) := by
  classical
  intro ch U
  obtain ⟨D,hD,hPower⟩ := Conjectures.TwinPrimes.PowerCount
  obtain ⟨N₁,hN₁⟩ := hBudget D hD
  obtain ⟨δ,C,hδ,hδ',hC,N₂,hN₂⟩ := hWeight
  refine ⟨δ,C,hδ,hδ',hC,max 2 (max N₁ N₂),?_⟩
  intro X hX
  have hx₂ : 2 ≤ X := (le_max_left _ _).trans hX
  have hlarge : max N₁ N₂ ≤ X := (le_max_right _ _).trans hX
  let R := Nat.nthRoot 11 X
  have hR : 0 < R := by
    have h1 : 1 ≤ R := (Nat.le_nthRoot_iff (by decide : (11:ℕ) ≠ 0)).mpr (by simp; omega)
    omega
  refine ⟨R,hR,?_⟩
  obtain ⟨E,hE,hW⟩ := hN₂ X ((le_max_right _ _).trans hlarge)
  apply le_trans _ hE
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hnI,hn₆,hsmall⟩ := mem_filter.mp hn
  have hn₂ : 2 ≤ n := hx₂.trans (mem_Icc.mp hnI).1
  by_contra hnE
  obtain ⟨w,hw,hmass⟩ := hW n hnI hn₆ hnE
  let S := range (n+1)
  let Bad := S.filter (fun p => IsPrimePow p ∧ ¬ p.Prime)
  let diag := S.filter (fun (p : ℕ) => p = n-p)
  let twinBad := S.filter (fun p => n-p ∈ Bad)
  have diag_one : diag.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have hha := mem_filter.mp ha
    have hhb := mem_filter.mp hb
    have h₁ := mem_range.mp hha.1
    have h₂ := mem_range.mp hhb.1
    omega
  have mirror : twinBad.card ≤ Bad.card := by
    apply card_le_card_of_injOn (fun p => n-p)
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro p hp q hq he
      have hpN := mem_range.mp (mem_filter.mp hp).1
      have hqN := mem_range.mp (mem_filter.mp hq).1
      change n-p = n-q at he
      omega
  let G := U n R
  let B := Bad ∪ twinBad ∪ diag
  have card_B : (B.card:ℝ) ≤ 2*D*Real.sqrt n*Real.log (2+(n:ℝ))+1 := by
    have hB : B.card ≤ Bad.card+Bad.card+1 :=
      (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left mirror _)) diag_one)
    have hr : (B.card:ℝ) ≤ (Bad.card:ℝ)+(Bad.card:ℝ)+1 := by exact_mod_cast hB
    have hP : (Bad.card:ℝ) ≤ D*Real.sqrt n*Real.log (2+(n:ℝ)) := hPower n hn₂
    linarith
  let K := (Real.log (X:ℝ))^5
  have hK : 0 ≤ K := pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))) _
  have all_support : ∀ p ∈ S, w p ≠ 0 → p ∈ G ∪ B := by
    intro p hp hwp
    obtain ⟨hpQ,hqQ,hP,hQ,hR'⟩ := (hw p hp).2 hwp
    have hpN := mem_range.mp hp
    by_cases hpp : p.Prime
    · by_cases hpq : (n-p).Prime
      · by_cases hne : p ≠ n-p
        · exact mem_union_left _ (mem_filter.mpr ⟨hp,⟨hpp,hP⟩,⟨hpq,hQ⟩,hne,hR'⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,not_not.mp hne⟩))
      · have hq : n-p ∈ Bad := mem_filter.mpr ⟨mem_range.mpr (by omega),hqQ,hpq⟩
        exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hq⟩)))
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hpQ,hpp⟩)))
  have bnd : ∀ p ∈ S, w p ≤ if p ∈ G ∪ B then K else 0 := by
    intro p hp
    by_cases hm : p ∈ G ∪ B
    · rw [ite_eq_left hm]; exact (hw p hp).1
    · have hz : w p = 0 := by
        by_contra hnw
        exact hm (all_support p hp hnw)
      simp [hm,hz]
  have sum_cap : (∑ p ∈ S, w p) ≤ ((G.card:ℝ)+(B.card:ℝ))*K := by
    calc
      _ ≤ ∑ p ∈ S, if p ∈ G ∪ B then K else 0 := sum_le_sum bnd
      _ = ((S.filter (fun p => p ∈ G ∪ B)).card:ℝ)*K := by rw [← sum_filter]; simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hK
        exact_mod_cast ((card_le_card (fun p hp => (mem_filter.mp hp).2)).trans
          (card_union_le G B))
  have g_small : (G.card:ℝ) ≤ (Nat.log 2 (n+4)*((n+2)/R+1):ℕ) := by exact_mod_cast hsmall
  have final := hN₁ X ((le_max_left _ _).trans hlarge) n hnI
  change K*(((Nat.log 2 (n+4)*((n+2)/R+1) : ℕ):ℝ)
    +(2*D*Real.sqrt n*Real.log (2+(n:ℝ))+1)) < (X:ℝ)^(19/20:ℝ) at final
  have compare := mul_le_mul_of_nonneg_left (add_le_add g_small card_B) hK
  nlinarith only [compare,hmass,sum_cap,final]
