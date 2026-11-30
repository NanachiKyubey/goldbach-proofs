import Mathlib

open MeasureTheory

-- child 1 zh: 主弧上两个因子的二阶矩各至多为 B，模型误差二阶矩各至多为 E 时，单位模相位的混合傅里叶系数替换误差至多为两倍根号 BE 加 E。
-- child 1 en: Replacing two factors of a mixed Fourier coefficient on an arc costs at most twice the square root of B times E, plus E, given individual squared norms bounded by B and squared errors bounded by E.
-- child 2 zh: 在同一主弧、同一素数权下，给出保留目标的模型系数下界，留足两因子的均方替换误差，并控制互补弧与全区间上的矩。
-- child 2 en: On a common arc with common prime weights, bound the moments and give model coefficient floors including the margin needed for both mean-square errors.

theorem Conjectures.Cuts.Cutf56dc7bdd2e0288a0eb7886c
    (replacement : ∀ (M : Set ℝ) (f g F G z : ℝ → ℂ) (B E : ℝ),
      MemLp f 2 (volume.restrict M) → MemLp g 2 (volume.restrict M) →
      MemLp (fun x => F x - f x) 2 (volume.restrict M) →
      MemLp (fun x => G x - g x) 2 (volume.restrict M) →
      AEStronglyMeasurable z (volume.restrict M) →
      (∀ᵐ x ∂volume.restrict M, ‖z x‖ = 1) →
      (∫ x in M, ‖f x‖^2) ≤ B → (∫ x in M, ‖g x‖^2) ≤ B →
      (∫ x in M, ‖F x - f x‖^2) ≤ E → (∫ x in M, ‖G x - g x‖^2) ≤ E →
      ‖(∫ x in M, f x*g x*z x) - (∫ x in M, F x*G x*z x)‖ ≤ 2*Real.sqrt (B*E)+E)
    (analytic : ∀ (P : Polynomial ℤ) (k : ℕ) (δ : ℝ),
∃ (D : ℝ) (N : ℕ), ∀ (M X d a b : ℕ),
P.natDegree = 4 ∧ 0 < P.leadingCoeff ∧ 0 < δ ∧ N ≤ M ∧ 2 ≤ M ∧ M^4 ≤ X ∧ X ≤ 16*(2*P.leadingCoeff.natAbs+1)*M^4 ∧ 2 ≤ d ∧ (d:ℝ) ≤ (1+Real.log M)^k ∧ a<d ∧ b<d ∧ a.Coprime d ∧ b.Coprime d →
let I := Set.Icc (0:ℝ) 1
let Q := (Finset.range (X+1)).filter Nat.Prime
let e (j : ℤ) (t : ℝ) := Complex.exp ((j:ℂ)*(2*Real.pi*Complex.I)*(t:ℂ))
∃ (A : Finset ℕ) (H : Set ℝ) (w : ℕ → ℂ) (F G : ℝ → ℂ) (B E : ℝ),
let W (U : Finset ℕ) (t : ℝ) := ∑ q ∈ U, w q * e q t
let S := W Q
let R := W (Q.filter fun p => Nat.mod p d = a)
let mom (s : Set ℝ) (f : ℝ → ℂ) (j : ℕ) := ∫ t in s, ‖f t‖^j
let L (f : ℝ → ℂ) (b : ℝ) := MemLp f 2 (volume.restrict H) ∧ mom H f 2 ≤ b
(∀ n ∈ Finset.Ico M (2*M) \ A, let m := 2*P.eval (n:ℤ)
 (X:ℤ)<2*m ∧ m≤X ∧ (d:ℤ) ∣ m-a-b →
1+(2*Real.sqrt (B*E)+E) ≤ (∫ t in H, F t * G t * e (-m) t).re) ∧
(A.card:ℝ) ≤ D*(M:ℝ)^(1/2+δ/4:ℝ) ∧ H ⊆ I ∧ MeasurableSet H ∧
L S B ∧ L R B ∧ L (F-S) E ∧ L (G-R) E ∧
mom (I \ H) S 4 * (mom I S 2)^2 * (mom I R 2)^4 ≤ D*(M:ℝ)^(2+δ:ℝ)) : (∀ (x1 : Polynomial ℤ) (x2 : ℕ) (x3 : ℝ),   x1.natDegree = (4 : ℕ) ∧ (0 : ℤ) < x1.leadingCoeff ∧ (0 : ℝ) < x3 →     ∃ (x5 : ℝ) (x6 : ℝ) (x7 : ℕ),       (1 : ℝ) ≤ x5 ∧         (1 : ℝ) ≤ x6 ∧           ∀ (x8 x9 x10 x11 x12 : ℕ),             x7 ≤ x8 ∧ (2 : ℕ) ≤ x8 ∧ x8 ^ (4 : ℕ) ≤ x9 ∧ x9 ≤ (16 : ℕ) * ((2 : ℕ) * x1.leadingCoeff.natAbs + (1 : ℕ)) * x8 ^ (4 : ℕ) ∧ (2 : ℕ) ≤ x10 ∧ ↑x10 ≤ ((1 : ℝ) + Real.log ↑x8) ^ x2 ∧ x11 < x10 ∧ x12 < x10 ∧ x11.Coprime x10 ∧ x12.Coprime x10 →               have x14 : Set ℝ := Set.Icc (0 : ℝ) (1 : ℝ);               have x15 : Finset ℕ := Finset.filter Nat.Prime (Finset.range (x9 + (1 : ℕ)));               have x16 : ℤ → ℝ → ℂ := fun (x16 : ℤ) (x17 : ℝ) => Complex.exp (↑x16 * ((2 : ℂ) * ↑Real.pi * Complex.I) * ↑x17);               ∃ (x17 : Finset ℕ) (x18 : Set ℝ) (x19 : ℕ → ℂ),                 have x20 : Finset ℕ → ℝ → ℂ := fun (x20 : Finset ℕ) (x21 : ℝ) => ∑ x22 ∈ x20, x19 x22 * x16 (↑x22) x21;                 have x21 : ℝ → ℂ := x20 x15;                 have x22 : ℝ → ℂ := x20 ({x22 ∈ x15 | x22 % x10 = x11});                 have x23 : Set ℝ → (ℝ → ℂ) → ℕ → ℝ := fun (x23 : Set ℝ) (x24 : ℝ → ℂ) (x25 : ℕ) => ∫ (x26 : ℝ) in x23, ‖x24 x26‖ ^ x25;                 ↑x17.card ≤ x5 * ↑x8 ^ ((1 / 2 : ℝ) + x3 / (4 : ℝ)) ∧                   MeasurableSet x18 ∧                     x18 ⊆ x14 ∧                       x23 (x14 \ x18) x21 (4 : ℕ) * x23 x14 x21 (2 : ℕ) ^ (2 : ℕ) * x23 x14 x22 (2 : ℕ) ^ (4 : ℕ) ≤ x6 * ↑x8 ^ ((2 : ℝ) + x3) ∧                         ∀ x24 ∈ Finset.Ico x8 ((2 : ℕ) * x8),                           x24 ∉ x17 →                             have x27 : ℤ := (2 : ℤ) * Polynomial.eval (↑x24) x1;                             ↑x9 < (2 : ℤ) * x27 ∧ x27 ≤ ↑x9 ∧ ↑x10 ∣ x27 - ↑x11 - ↑x12 → (1 : ℝ) ≤ (∫ (x29 : ℝ) in x18, x21 x29 * x22 x29 * x16 (-x27) x29).re) := by
  classical
  let e (j : ℤ) (t : ℝ) := Complex.exp ((j:ℂ)*(2*Real.pi*Complex.I)*(t:ℂ))
  have ce (j : ℤ) : Continuous (e j) := by dsimp [e]; fun_prop
  have phaseUnit (j : ℤ) (t : ℝ) : ‖e j t‖ = 1 := by
    dsimp only [e]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have realFloor (H : Set ℝ) (f g F G : ℝ → ℂ) (j : ℤ) (B J : ℝ)
      (hf : MemLp f 2 (volume.restrict H)) (hg : MemLp g 2 (volume.restrict H))
      (hF : MemLp (fun t => F t-f t) 2 (volume.restrict H))
      (hG : MemLp (fun t => G t-g t) 2 (volume.restrict H))
      (bf : (∫ t in H, ‖f t‖^2) ≤ B) (bg : (∫ t in H, ‖g t‖^2) ≤ B)
      (ef : (∫ t in H, ‖F t-f t‖^2) ≤ J) (eg : (∫ t in H, ‖G t-g t‖^2) ≤ J)
      (floor : 1+2*Real.sqrt (B*J)+J ≤ (∫ t in H, F t*G t*e j t).re) :
      1 ≤ (∫ t in H, f t*g t*e j t).re := by
    have err := replacement H f g F G (e j) B J hf hg hF hG (ce j).aestronglyMeasurable
      (Filter.Eventually.of_forall (phaseUnit j)) bf bg ef eg
    have re := Complex.re_le_norm ((∫ t in H, F t*G t*e j t)-(∫ t in H, f t*g t*e j t))
    rw [Complex.sub_re,norm_sub_rev] at re
    linarith
  intro P k η hp
  obtain ⟨D,N,afterN⟩ := analytic P k η
  refine ⟨max 1 D,max 1 D,N,le_max_left ..,le_max_left ..,?_⟩
  intro M X d a b par
  rcases par with ⟨hN,hM,hMX,hUX,hd,hlog,ha,hb,hac,hbc⟩
  obtain ⟨A,H,w,F,G,B,J,floor,card,hHI,hH,bf,bg,ef,eg,budget⟩ :=
    afterN M X d a b ⟨hp.1,hp.2.1,hp.2.2,hN,hM,hMX,hUX,hd,hlog,ha,hb,hac,hbc⟩
  refine ⟨A,H,w,?_,hH,hHI,?_,?_⟩
  · exact card.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · exact budget.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro n hn keep
    dsimp only
    intro cond
    apply realFloor H _ _ F G (-(2*P.eval (n:ℤ))) B J bf.1 bg.1 ef.1 eg.1 bf.2 bg.2 ef.2 eg.2
    linarith only [floor n (Finset.mem_sdiff.mpr ⟨hn,keep⟩) cond]
