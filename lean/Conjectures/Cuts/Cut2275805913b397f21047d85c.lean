import Mathlib
import Conjectures.Cuts.Taskedf57c34465900af937f8755

open Finset

-- child 1 zh: 对固定的有界奇异级数归一化常数，控制长位移实际素数对相对主项的余弦加权误差。
-- child 1 en: Bound the signed long-lag prime-pair error against one bounded normalization of the singular model.
-- child 2 zh: 对奇异级数主项本身证明逐分子余类的长位移余弦抵消。
-- child 2 en: Bound the long-lag cosine sum of the singular model for every bounded normalization.
-- child 3 zh: 把逐分子的平方模控制到原始长位移余弦和，显式计入短位移和高次素数幂。
-- child 3 en: Bound the exact-frequency square by the raw long-lag cosine sum with explicit short-lag and prime-power terms.

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Cut2275805913b397f21047d85c
    (hError :
      let w := fun m : ℕ => if Nat.Prime m then Real.log (m : ℝ) else 0
      let K := fun (t : ℝ) (p h : ℕ) => (2*t*((p : ℝ)-1)/((p : ℝ)-2)) *
        (if Even h then ∏ l ∈ (h.primeFactors.erase 2).erase p, (1+1/((l : ℝ)-2)) else 0)
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N p : ℕ,
        T ≤ N → 2 ≤ N → Nat.Prime p → p ≠ 2 → (p^2)^2 ≤ N → N ≤ 4*(p^2)^2 →
        ∀ X ≤ N, ∀ b : ℕ, 0 < b → b < p →
          (∑ h ∈ Icc p ((X-1)/p),
            ((∑ m ∈ range (X-p*h), w m * w (m+p*h)) -
              ((X-p*h : ℕ) : ℝ)*K t p h) *
                Real.cos (2*Real.pi*((b : ℝ)*(h : ℝ)/p))) ≤ (N : ℝ)^(5/4+δ))
    (hModel :
      let K := fun (t : ℝ) (p h : ℕ) => (2*t*((p : ℝ)-1)/((p : ℝ)-2)) *
        (if Even h then ∏ l ∈ (h.primeFactors.erase 2).erase p, (1+1/((l : ℝ)-2)) else 0)
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N p : ℕ,
        T ≤ N → 2 ≤ N → Nat.Prime p → p ≠ 2 → (p^2)^2 ≤ N → N ≤ 4*(p^2)^2 →
        ∀ X ≤ N, ∀ b : ℕ, 0 < b → b < p →
          (∑ h ∈ Icc p ((X-1)/p), ((X-p*h : ℕ) : ℝ)*K t p h *
            Real.cos (2*Real.pi*((b : ℝ)*(h : ℝ)/p))) ≤ (N : ℝ)^(5/4+δ))
    (hEnergy :
      let S := fun (X : ℕ) (x : ℝ) => ∑ m ∈ range X,
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)
      let w := fun m : ℕ => if Nat.Prime m then Real.log (m : ℝ) else 0
      ∀ N X p : ℕ, 1 ≤ N → X ≤ N → Nat.Prime p → ∀ a : ℤ,
        Nat.Coprime a.natAbs (p^2) → let b := Nat.mod a.natAbs p
        ‖S X ((a : ℝ)/(p^2 : ℕ))‖^2 ≤ (p : ℝ) *
          (4*(∑ h ∈ Icc p ((X-1)/p), (∑ m ∈ range (X-p*h), w m*w (m+p*h)) *
            Real.cos (2*Real.pi*((b : ℝ)*(h : ℝ)/p))) +
            14*(N : ℝ)*(p : ℝ)*Real.log N ^ 2)) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → 2 ≤ N → Nat.Prime p → let q := p^2; q^2 ≤ N → N ≤ 4*q^2 → ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ e : ℝ, |e| ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → ‖S N ((a : ℝ)/(q : ℝ)+e)‖ ≤ (N : ℝ)^((3 : ℝ)/4+η)) := by
  intro S η hη
  obtain ⟨t, ht0, ht1, hErr⟩ := hError
  obtain ⟨T₁, h₁⟩ := hErr η hη
  obtain ⟨T₂, h₂⟩ := hModel t ht0 ht1 η hη
  have hη₂ : 0 < η/2 := by linarith
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, ‖Real.log (n : ℝ)‖ ≤ 1*‖(n : ℝ)^(η/2)‖ :=
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hη₂).bound zero_lt_one)
  obtain ⟨T₃, h₃⟩ := Filter.eventually_atTop.mp hlog
  have hg : Filter.Tendsto (fun n : ℕ => (n : ℝ)^(η/2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη₂).comp tendsto_natCast_atTop_atTop
  obtain ⟨T₄, h₄⟩ := Filter.eventually_atTop.mp (hg.eventually_ge_atTop (5*(1+4*Real.pi)))
  refine ⟨max 65 (max (max T₁ T₂) (max T₃ T₄)), ?_⟩
  intro N p hN hN₂ hp q hlo hhi a ha e he
  have h65 : 65 ≤ N := by omega
  have hn1 : 1 ≤ N := by omega
  have hp2 : p ≠ 2 := by
    intro hh
    subst p
    norm_num [q] at hhi
    omega
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast (show 0 < q from pow_pos hp.pos 2)
  have hp4 : (p : ℝ)^4 ≤ (N : ℝ) := by
    exact_mod_cast (show p^4 ≤ N by simpa only [q, ← pow_mul] using hlo)
  have hpQuarter : (p : ℝ) ≤ (N : ℝ)^((1 : ℝ)/4) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos hpr.le hn.le (by norm_num)]
    simpa using hp4
  have hnLog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn1)
  have hLog : Real.log N ≤ (N : ℝ)^(η/2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnLog,
      abs_of_nonneg (Real.rpow_nonneg hn.le _), one_mul] using h₃ N (by omega)
  have hLogSq : Real.log N ^ 2 ≤ (N : ℝ)^η := by
    refine (pow_le_pow_left₀ hnLog hLog 2).trans_eq ?_
    rw [← Real.rpow_natCast ((N : ℝ)^(η/2)) 2, ← Real.rpow_mul hn.le]
    congr 1
    push_cast
    ring
  let b := Nat.mod a.natAbs p
  have hc : p.Coprime a.natAbs :=
    (Nat.Coprime.of_dvd_right (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) ha).symm
  have hb : 0 < b :=
    Nat.pos_of_ne_zero ((hp.coprime_iff_not_dvd.mp hc) ∘ Nat.dvd_of_mod_eq_zero)
  have hbp : b < p := Nat.mod_lt _ hp.pos
  let w := fun m : ℕ => if Nat.Prime m then Real.log (m : ℝ) else 0
  let A (X : ℕ) := ∑ h ∈ Icc p ((X-1)/p), (∑ m ∈ range (X-p*h), w m*w (m+p*h)) *
    Real.cos (2*Real.pi*((b : ℝ)*(h : ℝ)/p))
  let K (h : ℕ) := (2*t*((p : ℝ)-1)/((p : ℝ)-2)) *
    (if Even h then ∏ l ∈ (h.primeFactors.erase 2).erase p, (1+1/((l : ℝ)-2)) else 0)
  let M (X : ℕ) := ∑ h ∈ Icc p ((X-1)/p), ((X-p*h : ℕ) : ℝ)*K h *
    Real.cos (2*Real.pi*((b : ℝ)*(h : ℝ)/p))
  let Y := (N : ℝ)^(5/4+η)
  let Z := (N : ℝ)^((3 : ℝ)/4+η/2)
  have hY : 0 ≤ Y := Real.rpow_nonneg hn.le _
  have hZ : 0 ≤ Z := Real.rpow_nonneg hn.le _
  have hDash : (N : ℝ)*(p : ℝ)*Real.log N ^ 2 ≤ Y := by
    calc
      _ ≤ (N : ℝ)*(N : ℝ)^((1 : ℝ)/4)*(N : ℝ)^η :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpQuarter hn.le) hLogSq (sq_nonneg _) (by positivity)
      _ = Y := by
        rw [show (N : ℝ)*(N : ℝ)^((1 : ℝ)/4) = (N : ℝ)^((5 : ℝ)/4) by
          rw [show (5 : ℝ)/4 = 1+1/4 by norm_num, Real.rpow_add hn, Real.rpow_one]]
        exact (Real.rpow_add hn _ _).symm
  have hPower : (N : ℝ)^((1 : ℝ)/4) * Y = Z^2 := by
    dsimp only [Y, Z]
    rw [← Real.rpow_add hn, ← Real.rpow_natCast ((N : ℝ)^_) 2, ← Real.rpow_mul hn.le]
    congr 1
    push_cast
    ring
  have hPart (X : ℕ) (hX : X ≤ N) : ‖S X ((a : ℝ)/(q : ℝ))‖ ≤ 5*Z := by
    have hE : A X - M X ≤ Y := by
      have hx := h₁ N p (by omega) hN₂ hp hp2 hlo hhi X hX b hb hbp
      dsimp only at hx
      simpa only [A, M, K, w, sub_mul, sum_sub_distrib] using hx
    have hM : M X ≤ Y := h₂ N p (by omega) hN₂ hp hp2 hlo hhi X hX b hb hbp
    have hA : A X ≤ 2*Y := by linarith only [hE, hM]
    have hSquare : ‖S X ((a : ℝ)/(q : ℝ))‖^2 ≤ (5*Z)^2 := by
      calc
        _ ≤ (p : ℝ)*(4*A X + 14*(N : ℝ)*(p : ℝ)*Real.log N ^ 2) :=
          hEnergy N X p hn1 hX hp a ha
        _ ≤ (p : ℝ)*(22*Y) :=
          mul_le_mul_of_nonneg_left (by linarith only [hA, hDash]) hpr.le
        _ ≤ (N : ℝ)^((1 : ℝ)/4)*(22*Y) :=
          mul_le_mul_of_nonneg_right hpQuarter (by positivity)
        _ = 22*Z^2 := by rw [← hPower]; ring
        _ ≤ _ := by nlinarith only [sq_nonneg Z]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSquare
  have hStep := Conjectures.Cuts.Taskedf57c34465900af937f8755
    (fun m => ArithmeticFunction.vonMangoldt m) N ((a : ℝ)/(q : ℝ)) e (5*Z)
    (by positivity) hPart
  have hSi : ‖S N ((a : ℝ)/(q : ℝ)+e)‖ ≤ (1+2*Real.pi*(N : ℝ)*|e|)*(5*Z) := hStep
  have hhigh : (N : ℝ) ≤ 4*(q : ℝ)^2 := by exact_mod_cast hhi
  have hroot : Real.sqrt N ≤ 2*(q : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hhigh]⟩
  have hpert := (le_div_iff₀ (mul_pos hq (Real.sqrt_pos.2 hn))).mp he
  have hNE : (N : ℝ)*|e| ≤ 2 := by
    calc
      _ = Real.sqrt N * (Real.sqrt N*|e|) := by rw [← mul_assoc, Real.mul_self_sqrt hn.le]
      _ ≤ (2*(q : ℝ))*(Real.sqrt N*|e|) :=
        mul_le_mul_of_nonneg_right hroot (by positivity)
      _ ≤ 2 := by linarith only [hpert]
  have hFactor : 1+2*Real.pi*(N : ℝ)*|e| ≤ 1+4*Real.pi := by
    nlinarith only [mul_le_mul_of_nonneg_left hNE (show 0 ≤ 2*Real.pi by positivity)]
  calc
    _ ≤ (1+2*Real.pi*(N : ℝ)*|e|)*(5*Z) := hSi
    _ ≤ (1+4*Real.pi)*(5*Z) := mul_le_mul_of_nonneg_right hFactor (by positivity)
    _ = (5*(1+4*Real.pi))*Z := by ring
    _ ≤ (N : ℝ)^(η/2)*Z := mul_le_mul_of_nonneg_right (h₄ N (by omega)) hZ
    _ = _ := by
      dsimp only [Z]
      rw [← Real.rpow_add hn]
      congr 1
      ring
