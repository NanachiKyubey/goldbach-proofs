import Goldbach.DoubleSieve7MajorantCharts

namespace Goldbach.DS7

open Finset Function DS5Plan DoubleSieve5Poisson DoubleSieve5TypeI2Shell
open scoped Classical ContDiff

noncomputable section

private def coefficientBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1
  rOut := 5 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The coefficient cutoff equals one throughout the support of the
modulus weight and vanishes near both ends of `[0,4]`. -/
def coefficientCutoff (u : ℝ) : ℝ := coefficientBump u

theorem coefficientCutoff_smooth : ContDiff ℝ ∞ coefficientCutoff := coefficientBump.contDiff

theorem coefficientCutoff_support : Function.support coefficientCutoff ⊆ Set.Icc (1 / 4 : ℝ) (11 / 4) := by
  intro u hu
  have hu' : u ∈ Metric.ball (3 / 2 : ℝ) coefficientBump.rOut := coefficientBump.support_eq ▸ hu
  have h : |u - (3 / 2 : ℝ)| < 5 / 4 := by
    simpa [Metric.mem_ball, Real.dist_eq, coefficientBump] using hu'
  exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩

theorem coefficientCutoff_one {u : ℝ} (hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)) :
    coefficientCutoff u = 1 := by
  apply coefficientBump.one_of_mem_closedBall
  change dist u (3 / 2 : ℝ) ≤ 1
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

def smoothReciprocal (u : ℝ) : ℝ := coefficientCutoff u * u⁻¹

theorem smoothReciprocal_smooth : ContDiff ℝ ∞ smoothReciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst u
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with v hv
    have hz : coefficientCutoff v = 0 := Function.notMem_support.mp
      (fun h => (not_le_of_gt hv) (coefficientCutoff_support h).1)
    simp [smoothReciprocal, hz]
  · exact coefficientCutoff_smooth.contDiffAt.mul (contDiffAt_inv ℝ hu)

theorem smoothReciprocal_eq {u : ℝ} (hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)) :
    smoothReciprocal u = u⁻¹ := by rw [smoothReciprocal, coefficientCutoff_one hu, one_mul]

/-- A fixed rectangle for the entire enlarged support `h ≤ (5/2) H`. -/
def commonRectangle (X : ℕ) (r A B H : ℝ) : Finset (ℤ × ℤ) :=
  dualRectangle (3 * x X ^ (12 * r) / (A / H)) (3 * x X ^ (12 * r) / (B / H))

theorem commonRectangle_tail {X : ℕ} {r A B H h : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hh : 0 < h) (hh' : h ≤ 3 * H)
    {p : ℤ × ℤ} (hp : p ∉ commonRectangle X r A B H) :
    x X ^ (12 * r) ≤ max (|(p.1 : ℝ)| * (A / h)) (|(p.2 : ℝ)| * (B / h)) := by
  let T := x X ^ (12 * r)
  have hs (D : ℝ) (hD : 0 < D) : T / (D / h) ≤ 3 * T / (D / H) := by
    rw [div_div_eq_mul_div, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by
      calc T * h ≤ T * (3 * H) := mul_le_mul_of_nonneg_left hh' (by dsimp [T, x]; positivity)
           _ = (3 * T) * H := by ring) hD.le
  refine dualRectangle_tail (div_pos hA hh) (div_pos hB hh) (fun hp' => hp ?_)
  obtain ⟨h₁, h₂⟩ := mem_dualRectangle.mp hp'
  exact mem_dualRectangle.mpr ⟨h₁.trans (hs A hA), h₂.trans (hs B hB)⟩

theorem commonRectangle_frequencies {X : ℕ} {r A B F H V K : ℝ}
    (hx : 1 ≤ x X) (hK : 0 < K) (hA : 0 < A) (hB : 0 < B) (hF : 0 < F)
    (hH : 0 < H) (hHX : H ≤ Real.sqrt (x X)) (hV : V ≤ x X ^ r)
    (hprod : x X / K ≤ V * A * B * F) {p : ℤ × ℤ} (hp : p ∈ commonRectangle X r A B H) :
    |((p.1 * p.2 : ℤ) : ℝ)| ≤ 9 * K * F * x X ^ (25 * r) := by
  obtain ⟨hp₁, hp₂⟩ := mem_dualRectangle.mp hp
  have hAB := mul_pos hA hB
  have hx₀ := zero_lt_one.trans_le hx
  have hR : x X / (A * B) ≤ K * V * F := by
    apply (div_le_iff₀ hAB).2
    nlinarith only [(div_le_iff₀ hK).mp hprod]
  have hH₂ := (pow_le_pow_left₀ hH.le hHX 2).trans_eq (Real.sq_sqrt hx₀.le)
  calc
    _ = |(p.1 : ℝ)| * |(p.2 : ℝ)| := by rw [Int.cast_mul, abs_mul]
    _ ≤ (3 * x X ^ (12 * r) / (A / H)) * (3 * x X ^ (12 * r) / (B / H)) :=
      mul_le_mul hp₁ hp₂ (abs_nonneg _) (by positivity)
    _ = 9 * (x X ^ (12 * r)) ^ 2 * (H ^ 2 / (A * B)) := by
      field_simp
      ring
    _ ≤ 9 * (x X ^ (12 * r)) ^ 2 * (K * x X ^ r * F) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ((div_le_div_of_nonneg_right hH₂ hAB.le).trans hR).trans (by gcongr)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx₀.le]
      push_cast
      rw [show (12 * r * 2 : ℝ) = 24 * r by ring]
      rw [show 9 * x X ^ (24 * r) * (K * x X ^ r * F) =
        9 * K * F * (x X ^ (24 * r) * x X ^ r) by ring, ← Real.rpow_add hx₀]
      congr 2
      ring

def modulusScaledFT (W : ℝ → ℝ → ℂ) (A B H : ℝ) (p : ℤ × ℤ) (u : ℝ) : ℂ :=
  ft2 W ((p.1 : ℝ) * A / H * smoothReciprocal u) ((p.2 : ℝ) * B / H * smoothReciprocal u)

theorem modulusScaledFT_at_modulus (W : ℝ → ℝ → ℂ) (A B H : ℝ) (p : ℤ × ℤ) {h : ℕ}
    (hH : 0 < H) (hu : (h : ℝ) / H ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)) :
    modulusScaledFT W A B H p ((h : ℝ) / H) =
      ft2 W ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h) := by
  have hh : (0 : ℝ) < h := by
    have hl := (le_div_iff₀ hH).mp hu.1
    linarith
  simp only [modulusScaledFT, smoothReciprocal_eq hu, inv_div]
  congr 1 <;> field_simp

/-- Group the two signed frequencies into their product, for every real
value of the rescaled modulus. -/
def commonPoissonCoeff (S : Finset (ℤ × ℤ)) (A B H : ℝ) (c : ℕ → ℂ)
    (W : ℕ → ℝ → ℝ → ℂ) (n : ℕ) (k : ℤ) (u : ℝ) : ℂ :=
  dualCoefficient S (fun p => c n * modulusScaledFT (W n) A B H p u) k

def dualPhase {h : ℕ} [NeZero h] (c n : ℕ) (a : ZMod h) (k : ℤ) : ℂ :=
  ZMod.stdAddChar (-(c : ZMod h)⁻¹ * a⁻¹ * (k : ZMod h) * invResidue n)

def shortPoissonSum {h : ℕ} [NeZero h] (c : ℕ) (I : Finset ℕ) (J : Finset ℤ) (u : ℝ)
    (b : ℕ → ℤ → ℝ → ℂ) (a : ZMod h) : ℂ :=
  ∑ n ∈ I.filter (fun n => n.Coprime h), ∑ k ∈ J, b n k u * dualPhase c n a k

theorem dividedShort_eq_filter {X g h d : ℕ} {b : TwoSmoothBox}
    (hd : 0 < d) (hdg : d ∣ g) :
    dividedShort X (g * h) h d b = (dividedShort X g 1 d b).filter (fun n => n.Coprime h) := by
  ext n
  rw [mem_dividedShort_stratum hd hdg, mem_filter, mem_dividedShort hd (one_dvd _), and_assoc]

theorem norm_project_le_uniform {q : ℕ} [NeZero q] {f : (ZMod q)ˣ → ℂ} {E : ℝ}
    (hf : ∀ a, ‖f a‖ ≤ E) (a : (ZMod q)ˣ) : ‖project f a‖ ≤ 2 * E := by
  have hq : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hmean : ‖(∑ v : (ZMod q)ˣ, f v) / (q.totient : ℂ)‖ ≤ E := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hq]
    refine (norm_sum_le_of_le _ fun v _ => hf v).trans_eq ?_
    rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_comm]
  unfold project
  exact (norm_sub_le _ _).trans ((add_le_add (hf a) hmean).trans_eq (by ring))

/-- The complete Poisson expansion can use any common rectangle passing
the same tail test. The bound is uniform over the original dyad. -/
theorem common_poisson_truncation {r : ℝ} (Derv : ℕ → ℝ) (hDerv : ∀ j, 0 ≤ Derv j)
    (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q h d₀ d₁ d₂ t₁ t₂ : ℕ) [NeZero q] [NeZero h]
      (b : TwoSmoothBox) (W : ℕ → ℝ → ℝ → ℂ) (H : ℝ)
      (_hd : d₀ ∣ q) (hdiv : h ∣ q)
      (_hh : h = q / q.gcd (d₀ * (d₁ * t₁) * (d₂ * t₂))),
      let V := d₀ * (d₁ * t₁) * (d₂ * t₂)
      let A := b.left / (d₁ * t₁ : ℕ)
      let B := b.right / (d₂ * t₂ : ℕ)
      let T := A * B / h
      let S := commonRectangle X r A B H
      let I := dividedShort X q h d₀ b
      0 < H → (h : ℝ) / H ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) →
      1 ≤ x X → (x X)⁻¹ ≤ A / h → (x X)⁻¹ ≤ B / h → T ≤ x X ^ 2 →
      0 ≤ L X → L X ≤ 2 * x X →
      (∀ n, ContDiff ℝ ∞ (uncurry (W n))) →
      (∀ n u v, u ∉ Set.Icc (1 / 2 : ℝ) 3 ∨ v ∉ Set.Icc (1 / 2 : ℝ) 3 → W n u v = 0) →
      (∀ n j p, ‖iteratedFDeriv ℝ j (uncurry (W n)) p‖ ≤ Derv j * x X ^ (11 * r * j) * L X ^ 2) →
      ∀ (u : (ZMod h)ˣ), (u : ZMod h) = ((V / q.gcd V : ℕ) : ZMod h) →
      let z := (-1 : (ZMod h)ˣ) * u⁻¹
      ∀ a : (ZMod q)ˣ,
        ‖smoothChart X b d₀ d₁ d₂ t₁ t₂ W a -
          (T : ℂ) * ∑ n ∈ I, ∑ p ∈ S, (b.c (d₀ * n) * modulusScaledFT (W (d₀ * n))
            A B H p ((h : ℝ) / H)) *
            ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h) *
              (↑(p.1 * p.2) : ZMod h) * invResidue n)‖ ≤
          C * x X ^ (-50 : ℝ) * ∑ n ∈ I, ‖b.c (d₀ * n)‖ := by
  obtain ⟨N, C, hC, hTr⟩ := ft2_shell_truncation r hr Derv hDerv
  refine ⟨C, hC, ?_⟩
  intro X q h d₀ d₁ d₂ t₁ t₂ _ _ b W H hd hdiv hh V A B T S I hH hDy hx hA hB hT hL hLX hW hS hder u hu z a
  have hh₀ : (0 : ℝ) < h := Nat.cast_pos.mpr (NeZero.pos h)
  have hX₀ := zero_lt_one.trans_le hx
  have hAp : 0 < A := (div_pos_iff_of_pos_right hh₀).1 ((inv_pos.mpr hX₀).trans_le hA)
  have hBp : 0 < B := (div_pos_iff_of_pos_right hh₀).1 ((inv_pos.mpr hX₀).trans_le hB)
  have hhH : (h : ℝ) ≤ 3 * H := by have hp := (div_le_iff₀ hH).mp hDy.2; linarith
  let phase (n : ℕ) (p : ℤ × ℤ) :=
    ZMod.stdAddChar ((↑(z * (ZMod.unitsMap hdiv a)⁻¹) : ZMod h) *
      (↑(p.1 * p.2) : ZMod h) * invResidue n)
  let f (n : ℕ) (p : ℤ × ℤ) :=
    ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h) * phase n p
  have ht (n : ℕ) : ‖(T : ℂ) * ((∑' p, f n p) - ∑ p ∈ S, f n p)‖ ≤ C * x X ^ (-50 : ℝ) := by
    have hcut (p : ℝ × ℝ) (hp : p ∉ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) :
        W (d₀ * n) p.1 p.2 = 0 := by
      apply hS
      simp only [Set.mem_prod, not_and_or] at hp
      exact hp.imp (fun h₁ h₂ => h₁ ⟨by linarith only [h₂.1], h₂.2⟩)
        (fun h₁ h₂ => h₁ ⟨by linarith only [h₂.1], h₂.2⟩)
    simpa only [f, mul_div_assoc] using hTr (x X) (A / h) (B / h) T (L X) (W (d₀ * n))
      hx hA hB (show 0 ≤ T by dsimp [T]; positivity) hT hL hLX (hW _) hcut
      (fun i _ p => hder _ i p) S (fun _ hp => commonRectangle_tail hAp hBp hh₀ hhH hp)
      (phase n) (fun p => (norm_stdAddChar _ _).le)
  have hdual : smoothChart X b d₀ d₁ d₂ t₁ t₂ W a =
      ∑ n ∈ I, b.c (d₀ * n) * ((T : ℂ) * ∑' p, f n p) :=
    smoothChart_dual W a hd hdiv hh hAp hBp hW hS u hu
  have hFT (n : ℕ) (p : ℤ × ℤ) :
      modulusScaledFT (W (d₀ * n)) A B H p ((h : ℝ) / H) =
        ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h) :=
    modulusScaledFT_at_modulus (W (d₀ * n)) A B H p hH hDy
  simp only [hFT]
  have hfinite : (T : ℂ) * (∑ n ∈ I, ∑ p ∈ S,
      (b.c (d₀ * n) * ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h)) * phase n p) =
      ∑ n ∈ I, b.c (d₀ * n) * ((T : ℂ) * ∑ p ∈ S, f n p) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp_rw [Finset.mul_sum, f]
    exact sum_congr rfl fun p _ => by ring
  change ‖smoothChart X b d₀ d₁ d₂ t₁ t₂ W a - (T : ℂ) * (∑ n ∈ I, ∑ p ∈ S,
    (b.c (d₀ * n) * ft2 (W (d₀ * n)) ((p.1 : ℝ) * A / h) ((p.2 : ℝ) * B / h)) * phase n p)‖ ≤ _
  rw [hdual, hfinite, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ I, (C * x X ^ (-50 : ℝ)) * ‖b.c (d₀ * n)‖ := by
      refine norm_sum_le_of_le _ fun n _ => ?_
      rw [← mul_sub, ← mul_sub, norm_mul, mul_comm (C * x X ^ (-50 : ℝ))]
      exact mul_le_mul_of_nonneg_left (ht n) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end

end Goldbach.DS7
