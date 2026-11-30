import Mathlib

-- child 1 zh: 对满足小整数二次剩余条件的素数 p，四条等差平移抛物线的任何整数共线三点，其原始横向步长 a 均满足 (K+2)a<p。
-- child 1 en: At a prime with the small-square condition, every line through three points of four arithmetic parabola shifts has primitive horizontal step a with (K+2)a<p.
-- child 2 zh: 在满足小整数二次剩余条件的无界素数上，为四条等差平移抛物线选点排序，只对横向步长满足 (K+2)a<p 的斜率控制例外点数。
-- child 2 en: On unbounded primes with the small-square condition, rank two selected points per column on four arithmetic parabola shifts, controlling the exception budget for slopes with (K+2)a<p.

theorem Conjectures.Cuts.Cut044433d805359fd9784eea29
    (hDenominator : ∀ p K : ℕ, Nat.Prime p → 3 < p → 1 ≤ K →
      (∀ t : ℤ, t ≠ 0 → |t| ≤ 6 * (K : ℤ) → ∃ z : ZMod p, (t : ZMod p) = z ^ 2) →
      ∀ d : ZMod p, (¬ ∃ z : ZMod p, d = z ^ 2) →
      let x : Fin p × Fin 4 → ℤ := fun u => ↑↑u.1
      let y : Fin p × Fin 4 → ℤ := fun u => ↑((u.1.val : ZMod p)^2 + (u.2.val : ZMod p)*d).val
      ∀ P Q R : Fin p × Fin 4, P ≠ Q → P ≠ R → Q ≠ R →
      ∀ (a : ℕ) (s : ℤ), 1 ≤ a → a < p → |s| < (p : ℤ) → a.Coprime s.natAbs →
        (a : ℤ) * (y Q - y P) = s * (x Q - x P) →
        (a : ℤ) * (y R - y P) = s * (x R - x P) → (K+2)*a < p)
    (hResidual : ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ, 1 ≤ K ∧ ∀ B : ℕ,
      ∃ p : ℕ, B < p ∧ Nat.Prime p ∧ 3 < p ∧
        (∀ t : ℤ, t ≠ 0 → |t| ≤ 6 * (K : ℤ) → ∃ z : ZMod p, (t : ZMod p) = z ^ 2) ∧
        ∃ d : ZMod p, (¬ ∃ z : ZMod p, d = z ^ 2) ∧
          let x : Fin p × Fin 4 → ℤ := fun u => ↑↑u.1
          let y : Fin p × Fin 4 → ℤ := fun u => ↑((u.1.val : ZMod p)^2 + (u.2.val : ZMod p)*d).val
          ∃ (T E : Finset (Fin p × Fin 4)) (r : Fin p × Fin 4 → ℕ),
            Function.Injective r ∧ T.card = 2*p ∧
            (∀ c : Fin p, {u ∈ T | u.1 = c}.card ≤ 2) ∧
            (E.card : ℝ) ≤ ((1/2 : ℝ) - δ)*(p : ℝ) ∧
            ∀ P ∈ T \ E, ∀ (a : ℕ) (s : ℤ), 1 ≤ a → a < p → |s| < (p : ℤ) →
            a.Coprime s.natAbs → (K+2)*a < p →
            {Q ∈ T | r P < r Q ∧ (a : ℤ)*(y Q - y P) = s*(x Q - x P)}.card ≤ 1) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℕ),       ∃ (x3 : ℕ),         x2 < x3 ∧           Nat.Prime x3 ∧             ∃ (x4 : ZMod x3) (x5 : ZMod x3),               x4 ≠ (0 : ZMod x3) ∧                 ∃ (x6 : Fin (4 : ℕ) → ZMod x3),                   Function.Injective x6 ∧                     have x7 : Fin x3 × Fin (4 : ℕ) → ℤ := fun (x7 : Fin x3 × Fin (4 : ℕ)) => ↑↑x7.1;                     have x8 : Fin x3 × Fin (4 : ℕ) → ℤ := fun (x8 : Fin x3 × Fin (4 : ℕ)) => ↑(x4 * ↑↑x8.1 ^ (2 : ℕ) + x5 * ↑↑x8.1 + x6 x8.2).val;                     ∃ (x9 : Finset (Fin x3 × Fin (4 : ℕ))) (x10 : Finset (Fin x3 × Fin (4 : ℕ))) (x11 : Fin x3 × Fin (4 : ℕ) → ℕ), Function.Injective x11 ∧ x9.card = (2 : ℕ) * x3 ∧ (∀ (x12 : Fin x3), {x13 ∈ x9 | x13.1 = x12}.card ≤ (2 : ℕ)) ∧ ↑x10.card ≤ ((1 / 2 : ℝ) - x1) * ↑x3 ∧ ∀ x12 ∈ x9 \ x10, ∀ (x14 : ℕ) (x15 : ℤ), (1 : ℕ) ≤ x14 → x14 < x3 → |x15| < ↑x3 → x14.Coprime x15.natAbs → {x20 ∈ x9 | x11 x12 < x11 x20 ∧ ↑x14 * (x8 x20 - x8 x12) = x15 * (x7 x20 - x7 x12)}.card ≤ (1 : ℕ)) := by
  classical
  obtain ⟨δ,hδ,K,hK,hfar⟩ := hResidual
  refine ⟨δ,hδ,?_⟩
  intro B
  obtain ⟨p,hBp,hp,hp3,hsquares,d,hd,T,E,r,hr,hT,hcol,hE,hsmall⟩ := hfar B
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let L : Fin 4 → ZMod p := fun i => (i.val : ZMod p)*d
  have hd0 : d ≠ 0 := by
    intro h
    exact hd ⟨0, by simp [h]⟩
  have hinj : Function.Injective L := by
    intro i j hij
    have hcast : (i.val : ZMod p) = (j.val : ZMod p) := mul_right_cancel₀ hd0 hij
    apply Fin.ext
    have hi : i.val < p := i.isLt.trans_le (by omega)
    have hj : j.val < p := j.isLt.trans_le (by omega)
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
      using congrArg ZMod.val hcast
  refine ⟨p,hBp,hp,1,0,one_ne_zero,L,hinj,T,E,r,hr,hT,hcol,hE,?_⟩
  intro P hP a s ha hap hs hcop
  let x : Fin p × Fin 4 → ℤ := fun u => ↑↑u.1
  let y : Fin p × Fin 4 → ℤ := fun u => ↑((u.1.val : ZMod p)^2 + (u.2.val : ZMod p)*d).val
  have hc : {Q ∈ T | r P < r Q ∧ (a : ℤ)*(y Q - y P) = s*(x Q - x P)}.card ≤ 1 := by
    by_cases hlt : (K+2)*a < p
    · exact hsmall P hP a s ha hap hs hcop hlt
    · rw [Finset.card_le_one]
      intro Q hQ R hR
      obtain ⟨_,hPQ,hlineQ⟩ := Finset.mem_filter.mp hQ
      obtain ⟨_,hPR,hlineR⟩ := Finset.mem_filter.mp hR
      by_contra hQR
      exact hlt (hDenominator p K hp hp3 hK hsquares d hd P Q R
        (fun h => (lt_irrefl _ (h ▸ hPQ))) (fun h => (lt_irrefl _ (h ▸ hPR))) hQR
        a s ha hap hs hcop hlineQ hlineR)
  simpa only [L,x,y,one_mul,zero_mul,add_zero] using hc
