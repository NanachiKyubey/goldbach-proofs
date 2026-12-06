import Goldbach.DoubleSieve7ModulusCoefficients
import Goldbach.DoubleSieve7ModulusWeight
import Goldbach.DoubleSieve7SpectralEstimateDyads
import Goldbach.DoubleSieve7SpectralEstimateDyadKernel
import Goldbach.DoubleSieve7SpectralEstimateLift

namespace Goldbach.DS7

open Finset DS5Plan
open scoped ContDiff

noncomputable section

private theorem sum_signed_interval {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℤ → M) :
    (∑ d ∈ (shortNumerators N).erase 0, F d) =
      (∑ j ∈ Icc 1 N, F j) + ∑ j ∈ Icc 1 N, F (-(j : ℤ)) := by
  let I := Icc 1 N
  let P := I.image (fun j : ℕ => (j : ℤ))
  let Q := I.image (fun j : ℕ => -(j : ℤ))
  have hP (d : ℤ) : d ∈ P ↔ 1 ≤ d ∧ d ≤ (N : ℤ) := by
    simp only [P, I, mem_image, mem_Icc]
    constructor
    · rintro ⟨j, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    · intro hd
      exact ⟨d.toNat, ⟨by omega, by omega⟩, by omega⟩
  have hQ (d : ℤ) : d ∈ Q ↔ -(N : ℤ) ≤ d ∧ d ≤ -1 := by
    simp only [Q, I, mem_image, mem_Icc]
    constructor
    · rintro ⟨j, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    · intro hd
      exact ⟨(-d).toNat, ⟨by omega, by omega⟩, by omega⟩
  have he : (shortNumerators N).erase 0 = P ∪ Q := by
    ext d
    simp only [shortNumerators, mem_erase, mem_Icc, mem_union, hP, hQ]
    omega
  have hd : Disjoint P Q := disjoint_left.mpr fun d hp hq => by
    have hp' := (hP d).mp hp
    have hq' := (hQ d).mp hq
    omega
  rw [he, sum_union hd]
  unfold P Q
  rw [sum_image (fun x _ y _ h => by omega), sum_image (fun x _ y _ h => by omega)]

private theorem determinantScale_le {D k : ℕ} (hD : 0 < D) (hk : k ∈ range (D.log2 + 2)) :
    determinantScale k ≤ (D : ℝ) := by
  cases k with
  | zero => exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Nat.one_le_cast.mpr hD)
  | succ k =>
    have hk₀ := mem_range.mp hk
    have hp : 2 ^ k ≤ D := (Nat.le_log2 hD.ne').mp (by omega)
    change (2 : ℝ) ^ k ≤ D
    exact_mod_cast hp

/-- The sum for a nonzero determinant can be replaced by the signed
dyad sum, as the coefficient vanishes outside its lattice support. -/
theorem sum_nonzeroDeterminants_eq_dyads (c K n₁ n₂ : ℕ) (H : ℝ) (f : ℤ)
    (W : (ℤ × ℤ) → ℝ → ℂ) (weight : ℝ → ℂ) :
    let D := K * (n₁ + n₂)
    let R := c * n₁ * n₂
    let M := ⌈(5 / 2 : ℝ) * H⌉₊
    (∑ d ∈ (shortNumerators D).erase 0,
      determinantModulusSum M R K n₁ n₂ f d
        (fun p h => weight ((h : ℝ) / H) * W p ((h : ℝ) / H))) =
      (∑ k ∈ range (D.log2 + 2),
        varyingModulusAverage R f.natAbs H (determinantScale k) (if 0 ≤ f then -1 else 1)
          (fun j => determinantModulusCoeff K n₁ n₂ W (j : ℤ)) weight) +
      ∑ k ∈ range (D.log2 + 2),
        varyingModulusAverage R f.natAbs H (determinantScale k) (if 0 ≤ f then 1 else -1)
          (fun j => determinantModulusCoeff K n₁ n₂ W (-(j : ℤ))) weight := by
  intro D R M
  let F (d : ℤ) := determinantModulusSum M R K n₁ n₂ f d
    (fun p h => weight ((h : ℝ) / H) * W p ((h : ℝ) / H))
  have hF (d : ℤ) (hd : d ∉ shortNumerators D) : F d = 0 := by
    have hE : determinantFiber K n₁ n₂ d = ∅ := filter_eq_empty_iff.mpr fun p hp he =>
      hd (he ▸ shortDeterminant_mem hp)
    unfold F determinantModulusSum determinantCoeff reducedModulusAverage
    simp only [hE, sum_empty, zero_mul, ite_self, dite_eq_ite, sum_const_zero]
  have hrew (s : ℤ) (hs : s = 1 ∨ s = -1) :
      (∑ j ∈ Icc 1 D, F (s * (j : ℤ))) = ∑ k ∈ range (D.log2 + 2),
        varyingModulusAverage R f.natAbs H (determinantScale k) (if 0 ≤ f then -s else s)
          (fun j => determinantModulusCoeff K n₁ n₂ W (s * (j : ℤ))) weight := by
    rw [sum_determinantScale_dyads]
    refine sum_congr rfl fun k _ => ?_
    rw [← reducedModulusAverage_dyad_eq_varying R H _ f s]
    refine sum_congr rfl fun j _ => ?_
    have hsum : F (s * (j : ℤ)) = reducedModulusAverage M R f (s * (j : ℤ))
        (fun h => determinantModulusCoeff K n₁ n₂ W (s * (j : ℤ)) ((h : ℝ) / H) *
          weight ((h : ℝ) / H)) := by
      unfold F determinantModulusSum
      congr 1
      funext h
      unfold determinantModulusCoeff determinantCoeff
      rw [sum_mul]
      exact sum_congr rfl (fun p _ => mul_comm _ _)
    rw [← hsum]
    split_ifs with hj
    · rfl
    · symm
      apply hF
      rcases hs with rfl | rfl <;> simp only [shortNumerators, mem_Icc, one_mul, neg_one_mul] <;> omega
  change (∑ d ∈ (shortNumerators D).erase 0, F d) = _
  rw [sum_signed_interval]
  have hpos := hrew 1 (Or.inl rfl)
  have hneg := hrew (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul, neg_neg] at hpos hneg
  rw [hpos, hneg]

/-- The two signed determinant sums, followed by the residual gcd average.
The loss measured against `H² F²` is `P_*^(-1/2)`. -/
theorem published_nonzero_residual_bound (hP : PublishedKloostermanBoundWith (1 / 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c K N : ℕ) (I : Finset ℕ) (f : ℤ)
      (H F L U B E D G : ℝ) (W : ℕ → ℕ → (ℤ × ℤ) → ℝ → ℂ),
      0 < c → 0 < K → f ≠ 0 → 1 ≤ H → 1 ≤ F → F ^ 2 ≤ H →
      1 ≤ L → (K : ℝ) ≤ L * F → 4 * L ≤ U → 0 ≤ B → 0 ≤ E → 0 ≤ D → 0 ≤ G →
      (N : ℝ) ≤ 2 * F → I ⊆ Icc 1 N →
      (∀ n ∈ I, F ≤ (n : ℝ) ∧ (n.divisors.card : ℝ) ≤ D) →
      (∀ n₁ ∈ I, ∀ n₂ ∈ I, (((K * (n₁ + n₂)).log2 + 2 : ℕ) : ℝ) ≤ G) →
      (∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ J : ℝ, 0 ≤ J → J ≤ (K * (n₁ + n₂) : ℕ) →
        let R := c * n₁ * n₂
        ((R : ℝ) * f.natAbs * J * (H * Real.sqrt R)) ^ ε ≤ E) →
      (f.natAbs : ℝ) / H ^ 2 ≤ U →
      (∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ p ∈ shortNumerators K ×ˢ shortNumerators K,
        ContDiff ℝ ∞ (W n₁ n₂ p) ∧ ∀ j ≤ (10 : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) 4,
          ‖iteratedFDeriv ℝ j (W n₁ n₂ p) u‖ ≤ B) →
      let M := ⌈(5 / 2 : ℝ) * H⌉₊
      let P := H / F ^ 2
      (∑ n₁ ∈ I, ∑ n₂ ∈ I, ‖∑ d ∈ (shortNumerators (K * (n₁ + n₂))).erase 0,
        determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ f d
          (fun p h => poissonModulusWeight ((h : ℝ) / H) * W n₁ n₂ p ((h : ℝ) / H))‖) ≤
        C * (G * E * U ^ 2 * B * L ^ 2) * (H ^ 2 * F ^ 2 * P ^ (-(1 / 2) : ℝ)) *
          Real.sqrt D * (f.natAbs.divisors.card : ℝ) * (c : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨Cp, hCp, hp⟩ := published_varying_modulus_bound hP poissonModulusWeight
    poissonModulusWeight_smooth poissonModulusWeight_support ε hε
  obtain ⟨Cb, hCb, hb⟩ := determinantModulus_modes
  refine ⟨1152 * Cp * Cb, by positivity, ?_⟩
  intro c K N I f H F L U B E D G W hc hK hf hH hF hFH hL hKL hU hB hE hD hG
    hN hI hn hdyad hExp hm hW M P
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  have hU₁ : 1 ≤ U := by linarith
  have hm₀ : 0 < f.natAbs := Int.natAbs_pos.mpr hf
  have hcs : 1 ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
  let S (n₁ n₂ : ℕ) := ∑ d ∈ (shortNumerators (K * (n₁ + n₂))).erase 0,
    determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ f d
      (fun p h => poissonModulusWeight ((h : ℝ) / H) * W n₁ n₂ p ((h : ℝ) / H))
  let E₀ := (288 * Cp * Cb) * (G * E * U ^ 2 * B * L ^ 2) * Real.sqrt (c : ℝ)
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hs (n₁ : ℕ) (h₁ : n₁ ∈ I) (n₂ : ℕ) (h₂ : n₂ ∈ I) :
      ‖S n₁ n₂‖ ≤ (E₀ * (H * F ^ 2 * P ^ (1 / 2 : ℝ))) *
        (Real.sqrt (n₁.gcd n₂ : ℝ) * ((c * n₁ * n₂).gcd f.natAbs : ℝ) ^ (1 / 4 : ℝ)) := by
    let R := c * n₁ * n₂
    let D₀ := K * (n₁ + n₂)
    have hn₁ := (mem_Icc.mp (hI h₁)).1
    have hn₂ := (mem_Icc.mp (hI h₂)).1
    have hR : 0 < R := by dsimp [R]; positivity
    have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
    have h₁F := (hn n₁ h₁).1
    have h₂F := (hn n₂ h₂).1
    have h₁max : (n₁ : ℝ) ≤ 2 * F := (Nat.cast_le.mpr (mem_Icc.mp (hI h₁)).2).trans hN
    have h₂max : (n₂ : ℝ) ≤ 2 * F := (Nat.cast_le.mpr (mem_Icc.mp (hI h₂)).2).trans hN
    have hFR : F ^ 2 ≤ (R : ℝ) := calc
      _ ≤ (n₁ : ℝ) * n₂ := by rw [pow_two]; gcongr
      _ = 1 * ((n₁ : ℝ) * n₂) := by rw [one_mul]
      _ ≤ _ := by dsimp [R]; push_cast; rw [mul_assoc]; gcongr
    have hC : H * Real.sqrt (R : ℝ) ≤ 2 * H * Real.sqrt (c : ℝ) * F := calc
      _ ≤ H * Real.sqrt ((c : ℝ) * ((2 * F) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hH₀.le
        dsimp [R]; push_cast; rw [pow_two, mul_assoc]; gcongr
      _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]; ring
    have hSmall : (2 * L + 1) * Real.sqrt (1 + 2 * L) ≤ 9 * L ^ 2 := by
      have h₀ : 0 ≤ 1 + 2 * L := by positivity
      have hL₀ : 0 ≤ L := by positivity
      have h₁ : 2 * L + 1 ≤ 3 * L := by linarith
      have h₁' : 1 + 2 * L ≤ 3 * L := by linarith
      have h₂ : Real.sqrt (1 + 2 * L) ≤ 3 * L :=
        Real.sqrt_le_iff.mpr ⟨by positivity, h₁'.trans (le_self_pow₀ (by linarith) (by decide : (2 : ℕ) ≠ 0))⟩
      nlinarith only [mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 3 * L)]
    let A := (144 * Cp * Cb) * (E * U ^ 2 * B * L ^ 2) * Real.sqrt (c : ℝ) *
      (H * F ^ 2 * P ^ (1 / 2 : ℝ)) *
      (Real.sqrt (n₁.gcd n₂ : ℝ) * ((R.gcd f.natAbs : ℕ) : ℝ) ^ (1 / 4 : ℝ))
    have hA : 0 ≤ A := by dsimp [A, P]; positivity
    have hone (k : ℕ) (hk : k ∈ range (D₀.log2 + 2)) (s : ℤ) (hsign : s = 1 ∨ s = -1) :
        ‖varyingModulusAverage R f.natAbs H (determinantScale k) (if 0 ≤ f then -s else s)
          (fun j => determinantModulusCoeff K n₁ n₂ (W n₁ n₂) (s * (j : ℤ))) poissonModulusWeight‖ ≤ A := by
      let J := determinantScale k
      have hJ := determinantScale_ge_half k
      have hJ₀ : 0 ≤ J := by dsimp [J]; linarith
      have hJmax : J ≤ (D₀ : ℝ) := determinantScale_le hD₀ hk
      have hJU : J / (R : ℝ) ≤ U := by
        have hD₁ : (D₀ : ℝ) ≤ 4 * L * F ^ 2 := by
          dsimp [D₀]
          push_cast
          calc
            _ ≤ (L * F) * (2 * F + 2 * F) := mul_le_mul hKL (add_le_add h₁max h₂max) (by positivity) (by positivity)
            _ = _ := by ring
        apply (div_le_iff₀ (Nat.cast_pos.mpr hR)).2
        exact (hJmax.trans hD₁).trans (mul_le_mul hU hFR (by positivity) (by positivity))
      let γ := fun j : ℕ => determinantModulusCoeff K n₁ n₂ (W n₁ n₂) (s * (j : ℤ))
      let Γ := fun l j => modulusFourierCoeff (γ j) l
      let M₀ := Real.sqrt ((1 + 2 * K * n₁.gcd n₂ / (n₁ : ℝ)) * (2 * K + 1) ^ 2)
      have hsg : (if 0 ≤ f then -s else s) = 1 ∨ (if 0 ≤ f then -s else s) = -1 := by
        rcases hsign with rfl | rfl <;> split_ifs <;> decide
      have hsn : s ≠ 0 := by rcases hsign with rfl | rfl <;> decide
      obtain ⟨hΓ, hΓ₂⟩ := hb K n₁ n₂ (W n₁ n₂) B J s hn₁ hB hsn
        (fun p hp₀ => (hW n₁ h₁ n₂ h₂ p hp₀).1)
        (fun p hp₀ => (hW n₁ h₁ n₂ h₂ p hp₀).2)
      have hScale : publishedScaleFactor R f.natAbs H J ε ≤
          8 * E * (2 * H * Real.sqrt (c : ℝ) * F) * U ^ 2 * P ^ (1 / 2 : ℝ) *
            (R.gcd f.natAbs : ℝ) ^ (1 / 4 : ℝ) :=
        (publishedScaleFactor_le hR hH₀ hF₀ hJ₀ hU₁ hFR hFH hJU hm).trans (by
          gcongr
          exact hExp n₁ h₁ n₂ h₂ J hJ₀ hJmax)
      have hM₀ : M₀ ≤ 9 * L ^ 2 * F * Real.sqrt (n₁.gcd n₂ : ℝ) := calc
        _ ≤ (2 * L + 1) * F * Real.sqrt (1 + 2 * L) * Real.sqrt (n₁.gcd n₂ : ℝ) :=
          determinantMode_factor_le hF (by positivity) h₁F hKL
        _ = ((2 * L + 1) * Real.sqrt (1 + 2 * L)) * F * Real.sqrt (n₁.gcd n₂ : ℝ) := by ring
        _ ≤ _ := by gcongr
      calc
        _ ≤ Cp * publishedScaleFactor R f.natAbs H J ε * (Cb * B * M₀) :=
          hp R f.natAbs H J _ γ Γ _ hR hm₀ hH hJ hsg (by positivity) hΓ hΓ₂
        _ ≤ Cp * (8 * E * (2 * H * Real.sqrt (c : ℝ) * F) * U ^ 2 * P ^ (1 / 2 : ℝ) *
            (R.gcd f.natAbs : ℝ) ^ (1 / 4 : ℝ)) *
            (Cb * B * (9 * L ^ 2 * F * Real.sqrt (n₁.gcd n₂ : ℝ))) := by
          have := publishedScaleFactor_nonneg R f.natAbs hH₀.le hJ₀ ε
          gcongr
        _ = A := by dsimp [A]; ring
    have hsum (s : ℤ) (hsign : s = 1 ∨ s = -1) :
        ‖∑ k ∈ range (D₀.log2 + 2),
          varyingModulusAverage R f.natAbs H (determinantScale k) (if 0 ≤ f then -s else s)
            (fun j => determinantModulusCoeff K n₁ n₂ (W n₁ n₂) (s * (j : ℤ))) poissonModulusWeight‖ ≤ G * A :=
      (norm_sum_le_of_le _ (fun k hk => hone k hk s hsign)).trans (by
        rw [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hdyad n₁ h₁ n₂ h₂) hA)
    have h₁sum := hsum 1 (Or.inl rfl)
    have h₂sum := hsum (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul, neg_neg] at h₁sum h₂sum
    unfold S
    rw [sum_nonzeroDeterminants_eq_dyads]
    exact (norm_add_le _ _).trans ((add_le_add h₁sum h₂sum).trans_eq (by dsimp [A, E₀, R]; ring))
  have hsum := sum_residualSpectralEstimate hc hm₀ hH₀ hF₀ hE₀ hD hN hI
    (fun n hn₀ => (hn n hn₀).2) S hs
  refine hsum.trans_eq ?_
  have hsqrt : Real.sqrt (c : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ) = (c : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr hc)]
    norm_num
  dsimp only [E₀]
  rw [show (1152 * Cp * Cb) * (G * E * U ^ 2 * B * L ^ 2) *
      (H ^ 2 * F ^ 2 * P ^ (-(1 / 2) : ℝ)) * Real.sqrt D * (f.natAbs.divisors.card : ℝ) *
        (c : ℝ) ^ (3 / 4 : ℝ) =
      (1152 * Cp * Cb) * (G * E * U ^ 2 * B * L ^ 2) *
      (H ^ 2 * F ^ 2 * P ^ (-(1 / 2) : ℝ)) * Real.sqrt D * (f.natAbs.divisors.card : ℝ) *
        (Real.sqrt (c : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ)) by rw [hsqrt]]
  ring

end

end Goldbach.DS7
