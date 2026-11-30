import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- child 1 zh: 在小模数范围控制各特征扭曲和扣去主项后的平均绝对误差。
-- child 1 en: For small moduli bound the mean absolute error of the character twists after subtracting the principal term.
-- child 2 zh: 无条件命题。假设对一切实数 x ≥ 100 与自然数 d ≥ 3、a（d < √x，gcd(a,d) = 1）有 |ψ(x;d,a) − x/φ(d)| ≤ √x (log²x/(8π) + log d·log x/(2π) + (3/4)log x + (1/2)log d)，其中 ψ(x;d,a) 是 n ≤ x、n ≡ a (mod d) 上 Λ(n) 之和。则对 X₂ ≥ 4·10¹⁸、x ≥ X₂、d ≥ 3、d ≤ √x、gcd(a,d) = 1 有 |π(x;d,a) − (∫₂ˣ dt/log t)/φ(d)| ≤ c_π(X₂) √x log x，c_π 与父题相同。证明还须处理假设不覆盖的 t ≤ d² 区间（用平凡界）。
-- child 2 en: Unconditional. Assume |ψ(x;d,a) − x/φ(d)| ≤ √x (log²x/(8π) + log d·log x/(2π) + (3/4)log x + (1/2)log d) for all real x ≥ 100 and naturals d ≥ 3, a with d < √x, gcd(a,d) = 1, where ψ(x;d,a) sums Λ(n) over n ≤ x, n ≡ a mod d. Then for X₂ ≥ 4·10¹⁸, x ≥ X₂, d ≥ 3, d ≤ √x, gcd(a,d) = 1: |π(x;d,a) − (∫₂ˣ dt/log t)/φ(d)| ≤ c_π(X₂) √x log x, with c_π as in the parent. The proof must also treat t ≤ d² (trivial bounds), where the assumption is silent.

open ArithmeticFunction
open scoped Classical in
theorem Conjectures.Cuts.Cutba7f4049e0b7419efc36e565
    (hChar : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ (x : ℝ) (d : ℕ) [NeZero d], 100 ≤ x → 3 ≤ d → (d:ℝ) < Real.sqrt x → (∑ χ : DirichletCharacter ℂ d, ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ)*χ n) - ((x:ℂ)/(d.totient:ℂ) * (∑ b : ZMod d, χ b))‖) ≤ (d.totient:ℝ)*(Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ))))
    (hTransfer : (∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → (d : ℝ) < Real.sqrt x → Nat.Coprime a d → |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ)| ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * Real.log x / (2 * Real.pi) + (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ))) → (let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)); ∀ X₂ : ℝ, 4 * (10 : ℝ) ^ 18 ≤ X₂ → let c_pi : ℝ := 3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X₂) + 6 / (Real.log X₂) ^ 2 + li2 / (Real.sqrt X₂ * Real.log X₂); ∀ x : ℝ, X₂ ≤ x → ∀ d a : ℕ, 3 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d → |(((Finset.range (Nat.floor x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a)).card : ℝ) - (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient d : ℝ)| ≤ c_pi * Real.sqrt x * Real.log x)) :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)); ∀ X₂ : ℝ, 4 * (10 : ℝ) ^ 18 ≤ X₂ → let c_pi : ℝ := 3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X₂) + 6 / (Real.log X₂) ^ 2 + li2 / (Real.sqrt X₂ * Real.log X₂); ∀ x : ℝ, X₂ ≤ x → ∀ d a : ℕ, 3 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d → |(((Finset.range (Nat.floor x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a)).card : ℝ) - (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient d : ℝ)| ≤ c_pi * Real.sqrt x * Real.log x) := by
  classical
  have from_character_mean (d a : ℕ) [NeZero d] (ha : a.Coprime d)
      (I : Finset ℕ) (x B : ℝ)
      (H : ∑ χ : DirichletCharacter ℂ d, ‖(∑ n ∈ I, (vonMangoldt n : ℂ)*χ n) -
        (if χ = 1 then (x:ℂ) else 0)‖ ≤ (d.totient:ℝ)*B) :
      |(∑ n ∈ I.filter (fun n => Nat.ModEq d n a), vonMangoldt n) - x/(d.totient:ℝ)| ≤ B := by
    classical
    let A := (a:ZMod d)
    have hu : IsUnit A := (ZMod.isUnit_iff_coprime ..).mpr ha
    let coeff (χ : DirichletCharacter ℂ d) := χ A⁻¹
    let psi (χ : DirichletCharacter ℂ d) := ∑ n ∈ I, (vonMangoldt n : ℂ)*χ n
    let mean (χ : DirichletCharacter ℂ d) : ℂ := if χ = 1 then x else 0
    let ap := ∑ n ∈ I.filter (fun n => Nat.ModEq d n a), vonMangoldt n
    have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
    have orth : ∑ χ : DirichletCharacter ℂ d, coeff χ * psi χ = (d.totient:ℂ) * (ap:ℂ) := by
      simp only [psi, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [ap, Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hr : ∑ χ : DirichletCharacter ℂ d, coeff χ*χ n =
          if A = (n:ZMod d) then (d.totient:ℂ) else 0 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu n
      calc
        (∑ χ : DirichletCharacter ℂ d, coeff χ*((vonMangoldt n : ℂ)*χ n)) =
            (∑ χ : DirichletCharacter ℂ d, coeff χ*χ n)*(vonMangoldt n:ℂ) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
        _ = _ := by
          rw [hr]
          by_cases ha' : Nat.ModEq d n a
          · have e : A = (n:ZMod d) := ((ZMod.natCast_eq_natCast_iff ..).mpr ha').symm
            simp [ha',e]
          · have e : A ≠ (n:ZMod d) := fun h => ha' ((ZMod.natCast_eq_natCast_iff ..).mp h.symm)
            simp [ha',e]
    have principal : ∑ χ : DirichletCharacter ℂ d, coeff χ * mean χ = (x:ℂ) := by
      simp only [mean, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hui : IsUnit A⁻¹ := by rw [← hu.unit_spec, ZMod.inv_coe_unit]; exact (hu.unit⁻¹).isUnit
      rw [show coeff 1 = 1 from MulChar.one_apply hui, one_mul]
    have eqn : ∑ χ : DirichletCharacter ℂ d, coeff χ*(psi χ-mean χ) = (d.totient:ℂ)*(ap:ℂ)-x := by
      simp only [mul_sub, Finset.sum_sub_distrib,orth,principal]
    have bound : ‖(d.totient:ℂ)*(ap:ℂ)-x‖ ≤ (d.totient:ℝ)*B := by
      rw [← eqn]
      refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun χ _ => ?_)).trans H)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    have eqreal : (d.totient:ℂ)*(ap:ℂ)-x = (((d.totient:ℝ)*(ap-x/(d.totient:ℝ)):ℝ):ℂ) := by
      push_cast; field_simp [show (d.totient:ℂ) ≠ 0 by exact_mod_cast hp.ne']
    rw [eqreal, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp] at bound
    exact (mul_le_mul_iff_right₀ hp).mp bound
  intro hGRH
  refine hTransfer ?_
  intro x d a hx hd hlt ha
  have hdpos : 0 < d := by omega
  let : NeZero d := ⟨hdpos.ne'⟩
  have center (χ : DirichletCharacter ℂ d) :
      (if χ = 1 then (x:ℂ) else 0) = (x:ℂ)/(d.totient:ℂ) * (∑ b : ZMod d, χ b) := by
    by_cases hχ : χ = 1
    · subst χ
      rw [if_pos rfl, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient,
        div_mul_cancel₀ _ (show (d.totient:ℂ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr hdpos).ne')]
    · rw [if_neg hχ,MulChar.sum_eq_zero_of_ne_one hχ,mul_zero]
  apply from_character_mean d a ha _ x _
  simp only [center]
  exact hChar hGRH x d hx hd hlt
