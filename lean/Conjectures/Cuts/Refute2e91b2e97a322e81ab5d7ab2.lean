import Mathlib
import Conjectures.Cuts.Refute0ce3ec01c605bd20e252041d

/-!
Refutation of L-goldbach-cut-bcacbb1146433ebbc6022dad.

The cut claims a power-saving bound C * X ^ (-delta) * D.card for the short-window
mean square deviation of S(n, Z_1(n)) / V(n, Z_1(n)) around the leading Buchstab
constant K = (exp(gamma) * (1 + log 2) / 3) ^ 2.

On the short even windows n = 2 * k with k in (9 * v - 3 * q(j), 9 * v] near
y(j) ^ 3 = 18 * j ^ 2 * q(j) constructed in Conjectures.Cuts.Refute0ce3ec01c605bd20e252041d,
the reflected rough-pair count exceeds K * V by a deterministic second-order
surplus of order 1 / log X per target. By AM-GM (Cauchy-Schwarz), a power-saving
second moment forces the linear excess S - K * V to decay as a negative power of X,
contradicting the positive 1 / j gap established by BuchstabComparison.
-/

section
open Finset Real Filter Topology
open ErdosStraus.PrimeEstimates.Mertens GoldbachBuchstabCorrection
open BuchstabSlab BuchstabScales BuchstabWindowPairs BuchstabWindowVolume
open BuchstabObstruction ChenBalanced

namespace Refute2e91ShortWindow

private lemma primeProduct_anti {z y : ℕ} (hzy : z ≤ y) :
    primeProduct y ≤ primeProduct z := by
  unfold primeProduct
  have hsub : primesUpTo z ⊆ primesUpTo y := by
    intro p hp
    rw [mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, hp.2.trans hzy⟩
  rw [← Finset.prod_sdiff hsub]
  have hle1 : (∏ p ∈ primesUpTo y \ primesUpTo z, (1 - 1 / (p : ℝ))) ≤ 1 := by
    apply ChenG3SwitchedUpper.prod_le_one_real
    · intro p hp
      exact (primeFactor_pos (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1).le
    · intro p _
      exact sub_le_self 1 (by positivity)
  exact mul_le_of_le_one_left
    (Finset.prod_nonneg fun p hp => (primeFactor_pos (mem_primesUpTo.mp hp).1).le) hle1

private lemma volume_le_nat {n z : ℕ} (hn : 1 ≤ n) :
    volume n z ≤ (n : ℝ) := by
  unfold volume
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard : ((J n).card : ℝ) ≤ (n : ℝ) := by
    have hc : (J n).card ≤ n := by
      unfold J
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hc
  have htot : (n.totient : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnR]
    exact_mod_cast Nat.totient_le n
  have hprod0 : 0 ≤ ∏ p ∈ (primesUpTo z).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp2)
  have hprod1 : (∏ p ∈ (primesUpTo z).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ))) ≤ 1 := by
    apply ChenG3SwitchedUpper.prod_le_one_real
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1.two_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp2)
    · intro p _
      exact sub_le_self 1 (by positivity)
  rw [mul_div_assoc]
  have h1 : ((J n).card : ℝ) * ((n.totient : ℝ) / (n : ℝ)) ≤ (n : ℝ) * 1 :=
    mul_le_mul hcard htot (by positivity) (by positivity)
  have h2 : (((J n).card : ℝ) * ((n.totient : ℝ) / (n : ℝ))) *
      (∏ p ∈ (primesUpTo z).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ))) ≤ ((n : ℝ) * 1) * 1 :=
    mul_le_mul h1 hprod1 hprod0 (by positivity)
  linarith

private lemma even_window_image {L U : ℕ} (hLU : L < U) :
    Finset.image (fun k : ℕ => 2 * k) (Finset.Ioc L U) =
      (Finset.Icc (2 * L + 2) (2 * L + 2 + (2 * U - (2 * L + 2)))).filter Even := by
  have htop : 2 * L + 2 + (2 * U - (2 * L + 2)) = 2 * U := by omega
  rw [htop]
  ext n
  simp only [Finset.mem_image, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨k, by ring⟩⟩
  · rintro ⟨⟨hn1, hn2⟩, ⟨k, rfl⟩⟩
    exact ⟨k, ⟨by omega, by omega⟩, by omega⟩

private lemma linear_excess_of_sq_sum {L U X : ℕ} {K C δ : ℝ}
    (_hLU : L < U) (hXpos : 0 < X) (hUle : U ≤ X)
    (h12 : 6 ≤ L)
    (hC : 0 < C)
    (hsq : ∑ k ∈ Finset.Ioc L U,
        (((reflected (2 * k) (cutoff (2 * k))).card : ℝ) /
          volume (2 * k) (cutoff (2 * k)) - K) ^ (2 : ℕ) ≤
      C * (X : ℝ) ^ (-δ) * ((U - L : ℕ) : ℝ)) :
    (∑ k ∈ Finset.Ioc L U, ((reflected (2 * k) (cutoff (2 * k))).card : ℝ)) -
      K * (∑ k ∈ Finset.Ioc L U, volume (2 * k) (cutoff (2 * k))) ≤
      (C + 1) * ((U - L : ℕ) : ℝ) * (X : ℝ) * (X : ℝ) ^ (-(δ / 2)) := by
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
  set η : ℝ := (X : ℝ) ^ (-(δ / 2)) with hηdef
  have hη : 0 < η := Real.rpow_pos_of_pos hXR _
  have hηsq : η ^ (2 : ℕ) = (X : ℝ) ^ (-δ) := by
    rw [hηdef, ← Real.rpow_natCast, ← Real.rpow_mul hXR.le]
    norm_num
  let r : ℕ → ℝ := fun k =>
    ((reflected (2 * k) (cutoff (2 * k))).card : ℝ) / volume (2 * k) (cutoff (2 * k)) - K
  have hpt : ∀ k ∈ Finset.Ioc L U,
      ((reflected (2 * k) (cutoff (2 * k))).card : ℝ) - K * volume (2 * k) (cutoff (2 * k)) ≤
        ((X : ℝ) / η) * (r k) ^ (2 : ℕ) + (X : ℝ) * η := by
    intro k hk
    have hkL : L < k := (Finset.mem_Ioc.mp hk).1
    have hkU : k ≤ U := (Finset.mem_Ioc.mp hk).2
    have hn12 : 12 ≤ 2 * k := by omega
    have hneven : Even (2 * k) := ⟨k, by ring⟩
    have hvpos : 0 < volume (2 * k) (cutoff (2 * k)) := volume_pos (2 * k) (cutoff (2 * k)) hn12 hneven
    have hvle : volume (2 * k) (cutoff (2 * k)) ≤ 2 * (X : ℝ) := by
      have h1 := volume_le_nat (z := cutoff (2 * k)) (show 1 ≤ 2 * k by omega)
      have h2 : ((2 * k : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
        exact_mod_cast (show 2 * k ≤ 2 * X by omega)
      linarith
    have hid : ((reflected (2 * k) (cutoff (2 * k))).card : ℝ) - K * volume (2 * k) (cutoff (2 * k)) =
        r k * volume (2 * k) (cutoff (2 * k)) := by
      dsimp only [r]
      field_simp [hvpos.ne']
    have hamgm : r k ≤ (r k) ^ (2 : ℕ) / (2 * η) + η / 2 := by
      have h' : (r k) ^ (2 : ℕ) / (2 * η) + η / 2 = ((r k) ^ (2 : ℕ) + η ^ (2 : ℕ)) / (2 * η) := by
        field_simp [hη.ne']
      rw [h', le_div_iff₀ (show 0 < 2 * η by positivity)]
      nlinarith [sq_nonneg (r k - η)]
    have hnn : 0 ≤ (r k) ^ (2 : ℕ) / (2 * η) + η / 2 := by positivity
    have hm1 : r k * volume (2 * k) (cutoff (2 * k)) ≤
        ((r k) ^ (2 : ℕ) / (2 * η) + η / 2) * volume (2 * k) (cutoff (2 * k)) :=
      mul_le_mul_of_nonneg_right hamgm hvpos.le
    have hm2 : ((r k) ^ (2 : ℕ) / (2 * η) + η / 2) * volume (2 * k) (cutoff (2 * k)) ≤
        ((r k) ^ (2 : ℕ) / (2 * η) + η / 2) * (2 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hvle hnn
    have hsimp : ((r k) ^ (2 : ℕ) / (2 * η) + η / 2) * (2 * (X : ℝ)) =
        ((X : ℝ) / η) * (r k) ^ (2 : ℕ) + (X : ℝ) * η := by
      field_simp [hη.ne']
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc] at hsum
  have hXη : 0 ≤ (X : ℝ) / η := by positivity
  have hsq' : ((X : ℝ) / η) * (∑ k ∈ Finset.Ioc L U, (r k) ^ (2 : ℕ)) ≤
      ((X : ℝ) / η) * (C * η ^ (2 : ℕ) * ((U - L : ℕ) : ℝ)) := by
    rw [hηsq]
    exact mul_le_mul_of_nonneg_left hsq hXη
  have halg : ((X : ℝ) / η) * (C * η ^ (2 : ℕ) * ((U - L : ℕ) : ℝ)) +
      ((U - L : ℕ) : ℝ) * ((X : ℝ) * η) =
      (C + 1) * ((U - L : ℕ) : ℝ) * (X : ℝ) * η := by
    field_simp [hη.ne']
  linarith

private lemma window_sq_cond {j Q v X H : ℕ}
    (hv : v = j ^ 2 * Q) (hQv : 10000 * Q ≤ v) (hQ4 : 4 ≤ Q)
    (hX : X = 2 * (9 * v - 3 * Q) + 2) (hH : H = 2 * (9 * v) - X)
    (hQbig : 18 * j ^ 2 ≤ Q) : X ≤ H ^ (2 : ℕ) := by
  have hX_le : X ≤ 18 * v := by omega
  have hH_ge : 5 * Q ≤ H := by omega
  have h1 : 18 * v = (18 * j ^ 2) * Q := by rw [hv]; ring
  have h2 : (18 * j ^ 2) * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQbig
  have h3 : Q * Q ≤ (5 * Q) ^ (2 : ℕ) := by
    calc Q * Q ≤ 25 * (Q * Q) := Nat.le_mul_of_pos_left _ (by decide)
      _ = (5 * Q) ^ (2 : ℕ) := by ring
  have h4 : (5 * Q) ^ (2 : ℕ) ≤ H ^ (2 : ℕ) := Nat.pow_le_pow_left hH_ge 2
  exact hX_le.trans ((h1 ▸ h2).trans (h3.trans h4))

set_option maxHeartbeats 400000 in
theorem no_short_window_power_saving :
    ¬ ∃ C δ : ℝ, 0 < δ ∧ 0 < C ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H ^ (2 : ℕ) → H ≤ X →
      let D := (Finset.Icc X (X + H)).filter Even
      ∑ n ∈ D,
        (((reflected n (cutoff n)).card : ℝ) / volume n (cutoff n) -
          (Real.exp Real.eulerMascheroniConstant * omega23 3) ^ (2 : ℕ)) ^ (2 : ℕ) ≤
        C * (X : ℝ) ^ (-δ) * (D.card : ℝ) := by
  rintro ⟨C, δ, hδ, hC, T, hT⟩
  let E := Real.exp Real.eulerMascheroniConstant
  let w := omega23 3
  let K := (E * w) ^ (2 : ℕ)
  have he : 0 < E := Real.exp_pos _
  have he1 : 1 ≤ E := Real.one_le_exp_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  obtain ⟨D₀, hD₀, hprod⟩ := BuchstabSharpMertens.product_error
  have hnTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have hYTop := hnTop.comp scale_top
  set ε₀ : ℝ := 1 / (8 * 200000 * 54 * (C + 1)) with hε₀def
  have hε₀ : 0 < ε₀ := by rw [hε₀def]; positivity
  have hlogpow := hYTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 3 (half_pos hδ)).bound hε₀)
  let J₀ : ℕ := max 10000 (⌈4 * D₀⌉₊ + 4)
  have facts := (scale_top.eventually BuchstabLocalDensity.density).and
    ((hYTop.eventually hprod).and ((scalar_gap w D₀ w_bounds.1).and
    (growth.and ((scale_top.eventually_ge_atTop T).and
    ((eventually_ge_atTop J₀).and hlogpow)))))
  obtain ⟨j, hloc, hM, hgap, hgrow, hyT, hjJ₀, hlp⟩ := facts.exists
  have hj : 10000 ≤ j := (le_max_left _ _).trans hjJ₀
  have hjD : ⌈4 * D₀⌉₊ + 4 ≤ j := (le_max_right _ _).trans hjJ₀
  let m := j ^ 2
  let v := m * q j
  let L := 9 * v - 3 * q j
  let U := 9 * v
  let t := (j : ℝ)⁻¹
  have hj20 : 20 ≤ j := by omega
  obtain ⟨hz2, hzy, hq, hn, hz3, hratio, hqs⟩ := integer_data j hj20
  have hm10000 : 10000 ≤ m := hj.trans (Nat.le_self_pow (by decide) j)
  have hqR : 0 < (q j : ℝ) := by exact_mod_cast hq
  have hjR : (10000 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by linarith
  have ht : 0 < t := inv_pos.mpr hj0
  have hYj := log_bounds j hj20
  have hY : 0 < Y j := by linarith [hYj.1]
  have hy2 : 2 ≤ y j := hz2.trans hzy
  have hyR : 0 < (y j : ℝ) := by exact_mod_cast (show 0 < y j by omega)
  have hv : 10000 * q j ≤ v := Nat.mul_le_mul_right _ hm10000
  have hyq : y j ≤ q j := (Nat.le_self_pow (by decide) _).trans hqs
  have hNm : (y j : ℝ) ^ 3 = 18 * ((j : ℝ) ^ 2 * (q j : ℝ)) := by exact_mod_cast hn
  have hdens : 0 ≤ w / Y j + 1 / (1000 * (Y j) ^ 2) := by
    have hw := w_bounds.1
    dsimp [w]
    positivity
  have hlocal (a b : ℕ) (hab : b = a + 6 * q j) (ha : (y j) ^ 3 ≤ 4 * a) (hb : 4 * b ≤ 3 * (y j) ^ 3) :
      6 * (q j : ℝ) * (w / Y j + 1 / (1000 * (Y j) ^ 2)) ≤ (rough (y j) a b).card := by
    have hab' : a ≤ b := by omega
    have hlen : b - a = 6 * q j := by omega
    have hd : (b : ℝ) - (a : ℝ) = 6 * (q j : ℝ) := by rw [hab]; push_cast; ring
    have hwidth : 1000 * (b - a) ≤ a := by
      change (y j) ^ 3 = 18 * v at hn
      rw [hlen]; omega
    have hc : 3 * (j : ℝ) ^ 2 ≤ (Y j) ^ 3 := by
      have hh := pow_le_pow_left₀ (show 0 ≤ (j : ℝ) / 2 by positivity) hYj.1 3
      nlinarith only [hh, mul_le_mul_of_nonneg_right hjR (sq_nonneg (j : ℝ))]
    have hwin : (y j : ℝ) ^ 3 ≤ ((b : ℝ) - (a : ℝ)) * (log (y j : ℝ)) ^ 3 := by
      rw [hd, hNm]
      change _ ≤ 6 * (q j : ℝ) * (Y j) ^ 3
      nlinarith only [mul_le_mul_of_nonneg_right hc hqR.le]
    have h := hloc a b hab' ha hb hwidth hwin
    rw [hd] at h
    exact h
  have hnum := slab_num m (q j) (y j) hm10000 hq hy2 hn _ hdens hlocal
  let S := ∑ k ∈ Ioc L U, ((reflected (2 * k) (cutoff (2 * k))).card : ℝ)
  let V := ∑ k ∈ Ioc L U, volume (2 * k) (cutoff (2 * k))
  change (6 * (v : ℝ) - 6 * (q j : ℝ)) * (6 * (q j : ℝ)) *
      (w / Y j + 1 / (1000 * (Y j) ^ 2)) ^ 2 - (18 * (v : ℝ)) ^ 2 / (y j : ℝ) ≤ S at hnum
  have hvR : (v : ℝ) = (j : ℝ) ^ 2 * (q j : ℝ) := by dsimp [v, m]; push_cast; rfl
  rw [hvR] at hnum
  have hlow := BuchstabComparison.lower_bound (j : ℝ) _ _ _ _ _ (by linarith) hqR hgrow hY hYj.2
    (show 0 ≤ w by have hw := w_bounds.1; dsimp [w]; linarith) hnum
  have hden := slab_den m (q j) (y j) (z j) hm10000 hz2 hn hz3
  set Bden : ℝ := 2 * (6 * ((j : ℝ) ^ 2 * (q j : ℝ)) + 1) * (primeProduct (z j)) ^ 2 *
    (3 * (q j : ℝ) + 1 / primeProduct (z j)) with hBdendef
  change V ≤ 2 * (6 * (v : ℝ) + 1) * (primeProduct (z j)) ^ 2 *
    (3 * (q j : ℝ) + 1 / primeProduct (z j)) at hden
  rw [hvR, ← hBdendef] at hden

  -- Apply the short-window mean-square hypothesis to X = 2 * L + 2, H = 2 * U - (2 * L + 2).
  let X : ℕ := 2 * L + 2
  let H : ℕ := 2 * U - X
  have hLU : L < U := by dsimp [L, U]; omega
  have hUL : U - L = 3 * q j := by dsimp [L, U]; omega
  have hXH_eq : X + H = 2 * U := by dsimp [X, H, L, U]; omega
  have hq_ge4 : 4 ≤ q j := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ (y j) ^ 2 := Nat.pow_le_pow_left hy2 2
      _ ≤ q j := hqs
  have hyX : y j ≤ X := by
    dsimp only [X, L]
    omega
  have hTX : T ≤ X := hyT.trans hyX
  have hHX : H ≤ X := by
    dsimp only [H, X, L, U]
    omega
  have hXH2 : X ≤ H ^ (2 : ℕ) := by
    have hy_ge : 18 * j ^ 2 ≤ y j := by
      have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have := Nat.mul_le_mul_left (18 * j ^ 2) h2j
      simpa [y] using this
    have hq_big : 18 * j ^ 2 ≤ q j := by
      have h1 : y j ≤ (y j) ^ 2 := Nat.le_self_pow (by decide) (y j)
      exact hy_ge.trans (h1.trans hqs)
    exact window_sq_cond rfl hv hq_ge4 rfl rfl hq_big
  have hwin_hyp := hT X H hTX hXH2 hHX
  dsimp only at hwin_hyp
  have himg : Finset.image (fun k : ℕ => 2 * k) (Finset.Ioc L U) =
      (Finset.Icc X (X + H)).filter Even := even_window_image hLU
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
  have hDcard : ((Finset.Icc X (X + H)).filter Even).card = U - L := by
    rw [← himg, Finset.card_image_of_injective _ hinj, Nat.card_Ioc]
  have hsum_rew : ∑ k ∈ Finset.Ioc L U,
      (((reflected (2 * k) (cutoff (2 * k))).card : ℝ) / volume (2 * k) (cutoff (2 * k)) - K) ^ (2 : ℕ) =
      ∑ n ∈ (Finset.Icc X (X + H)).filter Even,
        (((reflected n (cutoff n)).card : ℝ) / volume n (cutoff n) - K) ^ (2 : ℕ) := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [← hsum_rew, hDcard] at hwin_hyp

  have hUleX : U ≤ X := by dsimp only [U, X, L]; omega
  have hL6 : 6 ≤ L := by dsimp only [L]; omega
  have hexcess := linear_excess_of_sq_sum hLU (show 0 < X by dsimp only [X]; omega) hUleX hL6 hC hwin_hyp
  change S - K * V ≤ (C + 1) * ((U - L : ℕ) : ℝ) * (X : ℝ) * (X : ℝ) ^ (-(δ / 2)) at hexcess
  rw [hUL] at hexcess
  have hUL_cast : ((3 * q j : ℕ) : ℝ) = 3 * (q j : ℝ) := by push_cast; ring
  rw [hUL_cast] at hexcess

  have hXR_le : (X : ℝ) ≤ 18 * (j : ℝ) ^ 2 * (q j : ℝ) := by
    have hnat : X ≤ 18 * v := by dsimp only [X, L]; omega
    have hcast : (X : ℝ) ≤ ((18 * v : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    rw [hvR] at hcast
    linarith
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hexcess2 : S - K * V ≤
      54 * (C + 1) * (j : ℝ) ^ 2 * (q j : ℝ) ^ 2 * (X : ℝ) ^ (-(δ / 2)) := by
    have hpos_r : 0 ≤ (C + 1) * (3 * (q j : ℝ)) * (X : ℝ) ^ (-(δ / 2)) := by positivity
    have h1 : (C + 1) * (3 * (q j : ℝ)) * (X : ℝ) * (X : ℝ) ^ (-(δ / 2)) =
        ((C + 1) * (3 * (q j : ℝ)) * (X : ℝ) ^ (-(δ / 2))) * (X : ℝ) := by ring
    have h2 : ((C + 1) * (3 * (q j : ℝ)) * (X : ℝ) ^ (-(δ / 2))) * (X : ℝ) ≤
        ((C + 1) * (3 * (q j : ℝ)) * (X : ℝ) ^ (-(δ / 2))) * (18 * (j : ℝ) ^ 2 * (q j : ℝ)) :=
      mul_le_mul_of_nonneg_left hXR_le hpos_r
    linarith

  -- Bound (log (y j))^3 <= eps_0 * (y j)^(delta / 2) and deduce error <= (t / 200000) * (q j)^2.
  have hlog_y_nonneg : 0 ≤ Real.log (y j : ℝ) := by change 0 ≤ Y j; linarith
  have hlp' : (Real.log (y j : ℝ)) ^ 3 ≤ ε₀ * (y j : ℝ) ^ (δ / 2) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlog_y_nonneg 3),
      abs_of_nonneg (Real.rpow_nonneg hyR.le _)] using hlp
  have hj_le_2Y : (j : ℝ) ≤ 2 * Real.log (y j : ℝ) := by
    change (j : ℝ) ≤ 2 * Y j
    linarith [hYj.1]
  have hj3_le : (j : ℝ) ^ 3 ≤ 8 * (Real.log (y j : ℝ)) ^ 3 := by
    have hp3 := pow_le_pow_left₀ hj0.le hj_le_2Y 3
    linarith
  have hy_le_XR : (y j : ℝ) ≤ (X : ℝ) := by exact_mod_cast hyX
  have hrpow_mono : (y j : ℝ) ^ (δ / 2) ≤ (X : ℝ) ^ (δ / 2) :=
    Real.rpow_le_rpow hyR.le hy_le_XR (by positivity)
  have hcoef_le : 54 * (C + 1) * (j : ℝ) ^ 3 ≤ (1 / 200000 : ℝ) * (X : ℝ) ^ (δ / 2) := by
    calc 54 * (C + 1) * (j : ℝ) ^ 3
        ≤ 54 * (C + 1) * (8 * (Real.log (y j : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left hj3_le (by positivity)
      _ ≤ 54 * (C + 1) * (8 * (ε₀ * (y j : ℝ) ^ (δ / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlp' (by norm_num)) (by positivity)
      _ = (1 / 200000 : ℝ) * (y j : ℝ) ^ (δ / 2) := by
          rw [hε₀def]
          field_simp [show (C + 1 : ℝ) ≠ 0 by positivity]
      _ ≤ (1 / 200000 : ℝ) * (X : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left hrpow_mono (by norm_num)
  have hrate_err : 54 * (C + 1) * (j : ℝ) ^ 2 * (X : ℝ) ^ (-(δ / 2)) ≤ t / 200000 := by
    have hXδpos : 0 < (X : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hXR_pos _
    rw [Real.rpow_neg hXR_pos.le]
    dsimp [t]
    rw [← div_eq_mul_inv, div_le_iff₀ hXδpos]
    have hdiv : 54 * (C + 1) * (j : ℝ) ^ 2 ≤ ((1 / 200000 : ℝ) * (X : ℝ) ^ (δ / 2)) / (j : ℝ) := by
      rw [le_div_iff₀ hj0]
      calc 54 * (C + 1) * (j : ℝ) ^ 2 * (j : ℝ) = 54 * (C + 1) * (j : ℝ) ^ 3 := by ring
        _ ≤ (1 / 200000 : ℝ) * (X : ℝ) ^ (δ / 2) := hcoef_le
    calc 54 * (C + 1) * (j : ℝ) ^ 2 ≤ ((1 / 200000 : ℝ) * (X : ℝ) ^ (δ / 2)) / (j : ℝ) := hdiv
      _ = ((j : ℝ)⁻¹ / 200000) * (X : ℝ) ^ (δ / 2) := by field_simp
  have hexcess3 : S - K * V ≤ (t / 200000) * (q j : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hrate_err (sq_nonneg (q j : ℝ))
    linarith

  -- Lower bound the Bden slack term E^2 * (t / 100000) * Bden >= (t / 200000) * (q j)^2.
  have eqP : (Ioc 0 ⌊((y j) : ℝ)⌋₊).filter Nat.Prime = primesUpTo (y j) := by
    rw [Nat.floor_natCast]; ext p; simp only [mem_filter, mem_Ioc, mem_primesUpTo]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.pos, h.2⟩, h.1⟩⟩
  simp only [Function.comp_apply] at hM
  rw [eqP] at hM
  change |E * primeProduct (y j) * Y j - 1| ≤ D₀ / (Y j) ^ 2 at hM
  have hj_ge_4D : 4 * D₀ + 4 ≤ (j : ℝ) := by
    have h1 : 4 * D₀ ≤ (⌈4 * D₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 * D₀⌉₊ + 4 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjD
    push_cast at h2
    linarith
  have hY_ge_2D : 2 * D₀ + 2 ≤ Y j := by linarith [hYj.1, hj_ge_4D]
  have hDY_half : D₀ / (Y j) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hY)]
    nlinarith only [hD₀, hY_ge_2D]
  have hEM_half : 1 / 2 ≤ E * primeProduct (y j) * Y j := by
    linarith [(abs_le.mp hM).1, hDY_half]
  have hEMz_half : 1 / 2 ≤ E * primeProduct (z j) * Y j := by
    have hanti := primeProduct_anti hzy
    have hmul : E * primeProduct (y j) * Y j ≤ E * primeProduct (z j) * Y j := by
      have h1 : primeProduct (y j) * Y j ≤ primeProduct (z j) * Y j :=
        mul_le_mul_of_nonneg_right hanti hY.le
      calc E * primeProduct (y j) * Y j = E * (primeProduct (y j) * Y j) := by ring
        _ ≤ E * (primeProduct (z j) * Y j) := mul_le_mul_of_nonneg_left h1 he.le
        _ = E * primeProduct (z j) * Y j := by ring
    linarith
  have hEMz_sq : 1 / 4 ≤ E ^ 2 * (primeProduct (z j)) ^ 2 * (Y j) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hEMz_half 2
    linarith [show (E * primeProduct (z j) * Y j) ^ 2 = E ^ 2 * (primeProduct (z j)) ^ 2 * (Y j) ^ 2 by ring]
  have hY2_le : (Y j) ^ 2 ≤ 16 * (j : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ hY.le hYj.2 2
    linarith
  have hEMj_sq : 1 / 64 ≤ E ^ 2 * (primeProduct (z j)) ^ 2 * (j : ℝ) ^ 2 := by
    have h1 : E ^ 2 * (primeProduct (z j)) ^ 2 * (Y j) ^ 2 ≤
        E ^ 2 * (primeProduct (z j)) ^ 2 * (16 * (j : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hY2_le (by positivity)
    linarith
  have hZpos : 0 < primeProduct (z j) := primeProduct_pos (z j)
  have hBden_lb : 36 * (j : ℝ) ^ 2 * (primeProduct (z j)) ^ 2 * (q j : ℝ) ^ 2 ≤ Bden := by
    rw [hBdendef]
    have h1 : 6 * ((j : ℝ) ^ 2 * (q j : ℝ)) ≤ 6 * ((j : ℝ) ^ 2 * (q j : ℝ)) + 1 := by linarith
    have h2 : 3 * (q j : ℝ) ≤ 3 * (q j : ℝ) + 1 / primeProduct (z j) := by
      have : 0 ≤ 1 / primeProduct (z j) := by positivity
      linarith
    have h3 : (6 * ((j : ℝ) ^ 2 * (q j : ℝ))) * (3 * (q j : ℝ)) ≤
        (6 * ((j : ℝ) ^ 2 * (q j : ℝ)) + 1) * (3 * (q j : ℝ) + 1 / primeProduct (z j)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * (primeProduct (z j)) ^ 2 by positivity)
    linarith
  have hslack : (t / 200000) * (q j : ℝ) ^ 2 ≤ E ^ 2 * (t / 100000) * Bden := by
    have h1 : E ^ 2 * (t / 100000) * (36 * (j : ℝ) ^ 2 * (primeProduct (z j)) ^ 2 * (q j : ℝ) ^ 2) ≤
        E ^ 2 * (t / 100000) * Bden :=
      mul_le_mul_of_nonneg_left hBden_lb (by positivity)
    have h2 : (t / 200000) * (q j : ℝ) ^ 2 ≤
        E ^ 2 * (t / 100000) * (36 * (j : ℝ) ^ 2 * (primeProduct (z j)) ^ 2 * (q j : ℝ) ^ 2) := by
      have h0 : (t / 200000) * (q j : ℝ) ^ 2 ≤ (1 / 64 : ℝ) * (36 * (t / 100000) * (q j : ℝ) ^ 2) := by
        have hnn : 0 ≤ t * (q j : ℝ) ^ 2 := by positivity
        linarith
      calc (t / 200000) * (q j : ℝ) ^ 2
          ≤ (1 / 64 : ℝ) * (36 * (t / 100000) * (q j : ℝ) ^ 2) := h0
        _ ≤ (E ^ 2 * (primeProduct (z j)) ^ 2 * (j : ℝ) ^ 2) * (36 * (t / 100000) * (q j : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hEMj_sq (by positivity)
        _ = E ^ 2 * (t / 100000) * (36 * (j : ℝ) ^ 2 * (primeProduct (z j)) ^ 2 * (q j : ℝ) ^ 2) := by ring
    linarith
  have hKV_le : K * V ≤ E ^ 2 * w ^ 2 * Bden := by
    have hKeq : K = E ^ 2 * w ^ 2 := by dsimp [K]; ring
    rw [hKeq]
    exact mul_le_mul_of_nonneg_left hden (by positivity)
  have hraw : S ≤ E ^ 2 * (w ^ 2 + t / 100000) * Bden := by
    have hsplit : E ^ 2 * (w ^ 2 + t / 100000) * Bden =
        E ^ 2 * w ^ 2 * Bden + E ^ 2 * (t / 100000) * Bden := by ring
    linarith

  -- Finish with the same upper_bound comparison as Refute0ce3ec01c605bd20e252041d.
  have hzR : 0 < (z j : ℝ) := by exact_mod_cast (show 0 < z j by omega)
  have hMZ : 1 / primeProduct (z j) ≤ (z j : ℝ) := by
    apply (div_le_iff₀ hZpos).mpr
    have hh := cutoff_ratio 1 (z j) (by omega)
    simpa [primeProduct, primesUpTo_eq_empty_of_le_one (le_refl 1)] using hh
  have hmy : j ^ 2 ≤ y j := by
    dsimp [y]
    have h := Nat.mul_le_mul_left (18 * j ^ 2) (Nat.one_le_pow j 2 (by decide))
    omega
  have hsmall : 1 / primeProduct (z j) ≤ 3 * (q j : ℝ) * t ^ 2 := by
    apply hMZ.trans
    have hn' : z j * j ^ 2 ≤ q j := (Nat.mul_le_mul hzy hmy).trans (by simpa [sq] using hqs)
    have hh : (z j : ℝ) * (j : ℝ) ^ 2 ≤ (q j : ℝ) := by exact_mod_cast hn'
    dsimp [t]
    field_simp
    linarith only [hh, hqR]
  have hratioR : (j : ℝ) ^ 2 * (y j : ℝ) ≤ ((j : ℝ) ^ 2 + 1) * (z j : ℝ) := by exact_mod_cast hratio
  have hyy : (y j : ℝ) ≤ (1 + t ^ 2) * (z j : ℝ) := by dsimp [t]; field_simp; linarith only [hratioR]
  have hhM := cutoff_ratio (z j) (y j) hzy
  have hzz : primeProduct (z j) ≤ (1 + t ^ 2) * primeProduct (y j) := by
    apply (mul_le_mul_iff_right₀ hzR).mp
    nlinarith only [hhM, mul_le_mul_of_nonneg_right hyy (primeProduct_pos (y j)).le]
  have hYsq := pow_le_pow_left₀ (show 0 ≤ (j : ℝ) / 2 by positivity) hYj.1 2
  have hD' : D₀ / (Y j) ^ 2 ≤ 4 * D₀ * t ^ 2 := by
    apply (div_le_div_of_nonneg_left hD₀.le (sq_pos_of_pos (half_pos hj0)) hYsq).trans_eq
    dsimp [t]; field_simp; ring
  have hprodZ : E * primeProduct (z j) * Y j ≤ (1 + t ^ 2) * (1 + 4 * D₀ * t ^ 2) := by
    have hu : E * primeProduct (y j) * Y j ≤ 1 + 4 * D₀ * t ^ 2 := by linarith only [(abs_le.mp hM).2, hD']
    nlinarith only [mul_le_mul_of_nonneg_right hzz (mul_nonneg he.le hY.le),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 + t ^ 2 by positivity)]
  have hq1 : (1 : ℝ) ≤ q j := by exact_mod_cast hq
  have hup := BuchstabComparison.upper_bound (j : ℝ) (q j : ℝ) (Y j) (primeProduct (z j)) E w D₀ S
    (by linarith) hqR hY hZpos he hD₀.le hsmall (by linarith only [hq1])
    hprodZ hraw
  exact (not_lt_of_ge (hlow.trans hup)) hgap

end Refute2e91ShortWindow
end

theorem Conjectures.Cuts.Refute2e91b2e97a322e81ab5d7ab2 : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℝ := (Real.exp Real.eulerMascheroniConstant * ((1 : ℝ) + Real.log (2 : ℝ)) / (3 : ℝ)) ^ (2 : ℕ); ∃ (x7 : ℝ) (x8 : ℝ),   (0 : ℝ) < x8 ∧     (0 : ℝ) < x7 ∧       ∃ (x9 : ℕ),         ∀ (x10 x11 : ℕ),           x9 ≤ x10 →             x10 ≤ x11 ^ (2 : ℕ) →               x11 ≤ x10 →                 have x15 : Finset ℕ := Finset.filter Even (Finset.Icc x10 (x10 + x11));                 ∑ x16 ∈ x15, ((↑(x4 x16 (x5 x16)) : ℝ) / x3 x16 (x5 x16) - x6) ^ (2 : ℕ) ≤ x7 * (↑x10 : ℝ) ^ (-x8) * (↑x15.card : ℝ)) := by
  classical
  intro hyp
  apply Refute2e91ShortWindow.no_short_window_power_saving
  obtain ⟨C, δ, hδ, hC, T, hT⟩ := hyp
  refine ⟨C, δ, hδ, hC, T, ?_⟩
  intro X H hTX hXH2 hHX
  have h := hT X H hTX hXH2 hHX
  have primes_eq (z : ℕ) :
      (Finset.Icc 2 z).filter Nat.Prime = ErdosStraus.PrimeEstimates.Mertens.primesUpTo z := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
    exact ⟨fun hp => ⟨hp.2, hp.1.2⟩, fun hp => ⟨⟨hp.1.two_le, hp.2⟩, hp.1⟩⟩
  simp only [BuchstabWindowPairs.reflected, BuchstabWindowVolume.volume, ChenBalanced.J,
    BuchstabSlab.cutoff, GoldbachBuchstabCorrection.omega23, show (3 : ℝ) - 1 = 2 by norm_num,
    primes_eq, mul_div_assoc] at h ⊢
  convert h using 1
  congr!
