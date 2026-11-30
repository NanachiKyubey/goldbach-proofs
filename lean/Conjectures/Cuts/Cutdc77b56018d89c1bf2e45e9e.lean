import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

theorem Conjectures.Cuts.Cutdc77b56018d89c1bf2e45e9e
    -- child 1 en: Trim the two outer quotient rows. On a rectangular interior, classwise discrepancy becomes one centered sum over quotients with loss at most two per occupied residue.
    -- child 1 zh: 去掉首尾两行商后，若内部支撑是直积，则类内偏差化为商上的一个中心化和，每个实际出现的余数损失至多为二。
    (hTrim : ∀ X P : ℕ, 0 < P → 2*P ≤ X → ∀ A E R U : Finset ℕ,
      let I := Ico 1 (X/P)
      A ⊆ range (X+1) → E ⊆ range (X+1) → R ⊆ range P → U ⊆ I →
      (∀ r ∈ range P, ∀ q ∈ I, r+P*q ∈ A ↔ r ∈ R ∧ q ∈ U) →
      let cnt := fun (S : Finset ℕ) (r : ℕ) => ((S.filter (fun n => n % P = r)).card:ℝ)
      let V := fun q : ℕ => ((R.filter (fun r => r+P*q ∈ E)).card:ℝ)
      ((A ∩ E).card:ℝ) - (∑ r ∈ range P,cnt A r*(cnt E r/cnt (range (X+1)) r)) ≤
        (∑ q ∈ U, V q) - ((U.card:ℝ)/I.card)*(∑ q ∈ I,V q) + 2*((A.image (fun n => n % P)).card:ℝ))
    -- child 2 en: At the middle digit split the number of occupied low residues is at most twice the square root of the restricted population.
    -- child 2 zh: 中间位数截断后，数字集中实际出现的低位余数的个数不超过数字集大小平方根的两倍。
    (hSupport : ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ range b, 2 ≤ D.card → ∀ X : ℕ, b^2 ≤ X →
      let ok := fun n : ℕ => (b.digits n).all (fun d => decide (d ∈ D))
      let A := (Icc 1 X).filter (fun n => ok n = true)
      let P := b^(Nat.log b X/2)
      ((A.image (fun n => n % P)).card:ℝ) ≤ 2*Real.sqrt A.card)
    -- child 3 en: Bound the centered Goldbach-exception count in the complete middle-digit rectangle by testing one common high-digit mask against the aggregated low residues.
    -- child 3 zh: 在中间位数给出的完整矩形上，用同一个高位数字掩码检验低位余数合计的哥德巴赫例外数，并控制中心化偏差。
    (hRect : ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ range b, 2 ≤ D.card →
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, ∀ E : Finset ℕ,
      (∀ n, n ∈ E ↔ n ∈ Icc 1 X ∧ Even n ∧ ¬∃ p q : ℕ,p.Prime ∧ q.Prime ∧ p+q=n) →
      let k := Nat.log b X/2
      let P := b^k
      let I := Ico 1 (X/P)
      let ok := fun n : ℕ => (b.digits n).all (fun d => decide (d ∈ D))
      let A := (Icc 1 X).filter (fun n => ok n = true)
      let R := (range P).filter (fun r => ok r = true ∧ ((b.digits r).length = k ∨ 0 ∈ D))
      let U := I.filter (fun q => ok q = true)
      let V := fun q : ℕ => ((R.filter (fun r => r+P*q ∈ E)).card:ℝ)
      (∑ q ∈ U, V q) - ((U.card:ℝ)/I.card)*(∑ q ∈ I,V q) ≤ C*Real.sqrt A.card) :
    (∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     ∀ x3 ⊆ Finset.range x1,       (2 : ℕ) ≤ x3.card →         ∃ (x6 : ℝ),           (0 : ℝ) < x6 ∧             ∃ (x7 : ℕ),               ∀ x8 ≥ x7,                 ∀ (x10 : Finset ℕ),                   (∀ (x11 : ℕ), x11 ∈ x10 ↔ x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ Even x11 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x11) →                     have x12 : ℕ → Bool := fun (x12 : ℕ) => (x1.digits x12).all fun (x13 : ℕ) => Decidable.decide (x13 ∈ x3);                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc (1 : ℕ) x8 | x12 x13 = Bool.true};                     have x14 : ℕ := x1 ^ (Nat.log x1 x8 / (2 : ℕ));                     have x15 : Finset ℕ → ℕ → ℝ := fun (x15 : Finset ℕ) (x16 : ℕ) => ↑{x17 ∈ x15 | x17 % x14 = x16}.card;                     have x16 : ℝ := ∑ x16 ∈ Finset.range x14, x15 x13 x16 * (x15 x10 x16 / x15 (Finset.range (x8 + (1 : ℕ))) x16);                     ↑(x13 ∩ x10).card - x16 ≤ x6 * √↑x13.card) := by
  classical
  intro b hb D hDb hD
  obtain ⟨C,hC,T,hT⟩ := hRect b hb D hDb hD
  refine ⟨C+4,by linarith,max T (b^2),?_⟩
  intro X hX E hE ok A P cnt pred
  let k := Nat.log b X / 2
  let I := Ico 1 (X/P)
  let R := (range P).filter (fun r => ok r = true ∧ ((b.digits r).length = k ∨ 0 ∈ D))
  let U := I.filter (fun q => ok q = true)
  let V := fun q : ℕ => ((R.filter (fun r => r+P*q ∈ E)).card:ℝ)
  have hx : 0 < X := (pow_pos (by omega : 0 < b) 2).trans_le ((le_max_right _ _).trans hX)
  have hp : 0 < P := by dsimp only [P]; positivity
  have hk : 1 ≤ k := by
    have h := (Nat.le_log_iff_pow_le (by omega : 1 < b) hx.ne').mpr (show b^2 ≤ X by omega)
    dsimp only [k]
    omega
  have hbP : 2 ≤ P := hb.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<b) hk)
  have hPX : 2*P ≤ X := by
    calc
      _ ≤ P*P := Nat.mul_le_mul_right P hbP
      _ = b^(k+k) := Eq.symm (pow_add b k k)
      _ ≤ b^(Nat.log b X) := Nat.pow_le_pow_right (by omega) (by dsimp only [k]; omega)
      _ ≤ _ := Nat.pow_log_le_self b hx.ne'
  have dec (r : ℕ) (hr : r ∈ range P) (q : ℕ) (hq : q ∈ I) :
      r+P*q ∈ A ↔ r ∈ R ∧ q ∈ U := by
    have hrl : r < b^k := mem_range.mp hr
    obtain ⟨hqpos,hql⟩ := mem_Ico.mp hq
    have hsum : r+P*q ≤ X := by
      have hand := (Nat.le_div_iff_mul_le hp).mp (show q+1 ≤ X/P from hql)
      rw [Nat.succ_mul, Nat.mul_comm q P] at hand
      change r < P at hrl
      omega
    have hspos : 0 < r+P*q := Nat.add_pos_right _ (Nat.mul_pos hp hqpos)
    have hlen := (Nat.digits_length_le_iff (by omega : 1 < b) r).mpr hrl
    have he := Nat.digits_append_zeroes_append_digits (k:=k-(b.digits r).length)
      (n:=r) (by omega : 1 < b) hqpos
    rw [show (b.digits r).length+(k-(b.digits r).length)=k by omega] at he
    have dh : ok (r+P*q) = true ↔ ok r = true ∧ ((b.digits r).length=k ∨ 0 ∈ D) ∧ ok q = true := by
      change ((b.digits (r+b^k*q)).all _) = true ↔ _
      rw [← he]
      simp only [ok,List.all_eq_true,List.mem_append,List.mem_replicate]
      constructor
      · intro h
        refine ⟨fun d hd => h d (Or.inl (Or.inl hd)),?_,fun d hd => h d (Or.inr hd)⟩
        by_cases hl : (b.digits r).length=k
        · exact Or.inl hl
        · exact Or.inr (of_decide_eq_true (h 0 (Or.inl (Or.inr ⟨by omega,rfl⟩))))
      · rintro ⟨hu,hpad,hv⟩ d ((hd|hd)|hd)
        · exact hu d hd
        · obtain ⟨hne,rfl⟩ := hd
          rcases hpad with h|h
          · omega
          · exact decide_eq_true h
        · exact hv d hd
    simp only [A,R,U,mem_filter,mem_Icc,hr,hq,show 1 ≤ r+P*q from hspos,hsum,true_and,and_self,dh]
    tauto
  have h := hTrim X P hp hPX A E R U
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hn).1).2))
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp ((hE n).mp hn).1).2))
    (filter_subset _ _) (filter_subset _ _) dec
  have hSup := hSupport b hb D hDb hD X (by omega)
  have hAn := hT X (by omega) E hE
  change ((A ∩ E).card:ℝ) - pred ≤ (∑ q ∈ U, V q) - ((U.card:ℝ)/I.card)*(∑ q ∈ I,V q) + 2*((A.image (fun n => n % P)).card:ℝ) at h
  change ((A.image (fun n => n % P)).card:ℝ) ≤ 2*Real.sqrt A.card at hSup
  change (∑ q ∈ U, V q) - ((U.card:ℝ)/I.card)*(∑ q ∈ I,V q) ≤ C*Real.sqrt A.card at hAn
  linarith only [h,hSup,hAn]
