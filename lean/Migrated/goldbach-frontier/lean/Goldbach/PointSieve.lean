import Mathlib
import Goldbach.Defs
import Goldbach.Fourier

/-!
# Large sieve for bilinear sums on a finite point set

The Gram matrix of the exponential rows is bounded by sums of Dirichlet block norms.
Counting near-integer differences gives a single-cutoff bound and a dyadic refinement.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- `∑_{M ≤ m < 2M} ∑_{N ≤ n < 2N} a m · b n · e(m n α)`. -/
noncomputable def bilinSum (a b : ℕ → ℂ) (M N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Ico M (2 * M), ∑ n ∈ Ico N (2 * N), a m * b n * e ((m : ℝ) * (n : ℝ) * α)

/-- `∑_{M ≤ m < 2M} e(m θ)`. -/
noncomputable def dirBlock (M : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Ico M (2 * M), e ((m : ℝ) * θ)

private lemma card_block (M : ℕ) : (Ico M (2 * M)).card = M := by
  rw [Nat.card_Ico]
  omega

private lemma e_eq_exp_I_mul (θ : ℝ) :
    e θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
  unfold e
  congr 1
  push_cast
  ring

private lemma norm_e_eq_one (θ : ℝ) : ‖e θ‖ = 1 := by
  rw [e_eq_exp_I_mul, Complex.norm_exp_I_mul_ofReal]

/-- The triangle inequality bounds the block by its length. -/
theorem dirBlock_norm_le (M : ℕ) (θ : ℝ) : ‖dirBlock M θ‖ ≤ M := by
  calc
    ‖dirBlock M θ‖ ≤ ∑ m ∈ Ico M (2 * M), ‖e ((m : ℝ) * θ)‖ := norm_sum_le _ _
    _ = (M : ℝ) := by
      simp only [norm_e_eq_one, sum_const, nsmul_eq_mul, mul_one, card_block]

private lemma four_mul_abs_sub_round_le_norm_e_sub_one (θ : ℝ) :
    4 * |θ - round θ| ≤ ‖e θ - 1‖ := by
  let δ : ℝ := θ - round θ
  have hshift : e θ = e δ := by
    have hround : e (round θ : ℝ) = 1 :=
      (Fourier.e_eq_one_iff _).mpr ⟨round θ, rfl⟩
    calc
      e θ = e (δ + (round θ : ℝ)) := by rw [show δ + (round θ : ℝ) = θ by simp [δ]]
      _ = e δ := by rw [Fourier.e_add, hround, mul_one]
  have habs : |Real.pi * δ| = Real.pi * |δ| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin (x := Real.pi * δ) (by
    rw [habs, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_sub_round θ) Real.pi_pos.le)
  rw [habs, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hsin
  rw [hshift, e_eq_exp_I_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * δ / 2 = Real.pi * δ by ring, Real.norm_eq_abs, abs_mul, abs_two]
  change 4 * |δ| ≤ 2 * |Real.sin (Real.pi * δ)|
  linarith only [hsin]

/-- The geometric-sum bound in terms of distance to the nearest integer. -/
theorem dirBlock_norm_le_inv (M : ℕ) (θ : ℝ) (h : θ - round θ ≠ 0) :
    ‖dirBlock M θ‖ ≤ 1 / (2 * |θ - round θ|) := by
  have he (m : ℕ) : e ((m : ℝ) * θ) = e θ ^ m := by
    rw [mul_comm, Fourier.e_mul_nat]
  have hgeom : dirBlock M θ * (e θ - 1) = e θ ^ (2 * M) - e θ ^ M := by
    simp only [dirBlock, he]
    exact geom_sum_Ico_mul (e θ) (by omega)
  have hnum : ‖dirBlock M θ‖ * ‖e θ - 1‖ ≤ 2 := by
    calc
      ‖dirBlock M θ‖ * ‖e θ - 1‖ = ‖e θ ^ (2 * M) - e θ ^ M‖ := by rw [← norm_mul, hgeom]
      _ ≤ ‖e θ ^ (2 * M)‖ + ‖e θ ^ M‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, norm_e_eq_one]
  rw [le_div_iff₀ (mul_pos (by norm_num) (abs_pos.mpr h))]
  have hden := mul_le_mul_of_nonneg_left (four_mul_abs_sub_round_le_norm_e_sub_one θ)
    (norm_nonneg (dirBlock M θ))
  nlinarith only [hnum, hden]

/-! ## The Gram bound -/

private noncomputable def gram {κ ι : Type*} (S : Finset κ) (v : ι → κ → ℂ) (r s : ι) : ℂ :=
  ∑ m ∈ S, v r m * (starRingEnd ℂ) (v s m)

private lemma gram_norm_symm {κ ι : Type*} (S : Finset κ) (v : ι → κ → ℂ) (r s : ι) :
    ‖gram S v r s‖ = ‖gram S v s r‖ := by
  have h : (starRingEnd ℂ) (gram S v r s) = gram S v s r := by
    simp only [gram, map_sum, map_mul, starRingEnd_self_apply]
    exact sum_congr rfl fun m _ => mul_comm _ _
  rw [← h, Complex.norm_conj]

private lemma schur_bound {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (w : ι → ℝ)
    (hK : ∀ r s, 0 ≤ K r s) (hSymm : ∀ r s, K r s = K s r)
    (B : ℝ) (hB : ∀ r, ∑ s, K r s ≤ B) :
    ∑ r, ∑ s, w r * w s * K r s ≤ B * ∑ r, w r ^ 2 := by
  have hswap : (∑ r, ∑ s, w s ^ 2 * K r s) = ∑ r, ∑ s, w r ^ 2 * K r s := by
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [hSymm r s]
  calc
    ∑ r, ∑ s, w r * w s * K r s ≤ ∑ r, ∑ s, (w r ^ 2 + w s ^ 2) / 2 * K r s := by
      refine sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w r - w s)]) (hK r s)
    _ = ((∑ r, ∑ s, w r ^ 2 * K r s) + (∑ r, ∑ s, w s ^ 2 * K r s)) / 2 := by
      simp_rw [div_mul_eq_mul_div₀, add_mul, ← sum_div, sum_add_distrib]
    _ = ∑ r, w r ^ 2 * (∑ s, K r s) := by
      rw [hswap]
      simp only [mul_sum]
      ring
    _ ≤ B * ∑ r, w r ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun r _ => by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB r) (sq_nonneg _)

private lemma gram_energy_le {κ ι : Type*} [Fintype ι] (S : Finset κ) (v : ι → κ → ℂ)
    (c : ι → ℂ) (B : ℝ) (hB : ∀ r, ∑ s, ‖gram S v r s‖ ≤ B) :
    ∑ m ∈ S, ‖∑ r, c r * v r m‖ ^ 2 ≤ B * ∑ r, ‖c r‖ ^ 2 := by
  let u (m : κ) : ℂ := ∑ r, c r * v r m
  have hexpand : ((∑ m ∈ S, ‖u m‖ ^ 2 : ℝ) : ℂ) =
      ∑ r, ∑ s, (c r * (starRingEnd ℂ) (c s)) * gram S v r s := by
    calc
      ((∑ m ∈ S, ‖u m‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ S, ∑ r, ∑ s, (c r * (starRingEnd ℂ) (c s)) *
            (v r m * (starRingEnd ℂ) (v s m)) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
          u, map_sum, sum_mul_sum, map_mul]
        exact sum_congr rfl fun m _ => sum_congr rfl fun r _ =>
          sum_congr rfl fun s _ => mul_mul_mul_comm _ _ _ _
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        simp only [gram, mul_sum]
  calc
    ∑ m ∈ S, ‖u m‖ ^ 2 = ‖((∑ m ∈ S, ‖u m‖ ^ 2 : ℝ) : ℂ)‖ :=
      (Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)).symm
    _ = ‖∑ r, ∑ s, (c r * (starRingEnd ℂ) (c s)) * gram S v r s‖ := by rw [hexpand]
    _ ≤ ∑ r, ∑ s, ‖c r‖ * ‖c s‖ * ‖gram S v r s‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      simpa only [norm_mul, Complex.norm_conj] using
        (norm_sum_le univ fun s => (c r * (starRingEnd ℂ) (c s)) * gram S v r s)
    _ ≤ B * ∑ r, ‖c r‖ ^ 2 :=
      schur_bound (fun r s => ‖gram S v r s‖) (fun r => ‖c r‖) (fun _ _ => norm_nonneg _)
        (gram_norm_symm S v) B hB

private noncomputable def bilinRow (b : ℕ → ℂ) (N : ℕ) (α : ℝ) (m : ℕ) : ℂ :=
  ∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * (n : ℝ) * α)

private lemma bilinSum_eq_sum_mul_row (a b : ℕ → ℂ) (M N : ℕ) (α : ℝ) :
    bilinSum a b M N α = ∑ m ∈ Ico M (2 * M), a m * bilinRow b N α m := by
  simp only [bilinSum, bilinRow, mul_sum, mul_assoc]

private lemma gram_bilinRow (b : ℕ → ℂ) (M N : ℕ) (x y : ℝ) :
    ∑ m ∈ Ico M (2 * M), bilinRow b N x m * (starRingEnd ℂ) (bilinRow b N y m) =
      ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N), b n * (starRingEnd ℂ) (b n') *
        dirBlock M ((n : ℝ) * x - (n' : ℝ) * y) := by
  calc
    _ = ∑ m ∈ Ico M (2 * M), ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
        b n * (starRingEnd ℂ) (b n') * e ((m : ℝ) * ((n : ℝ) * x - (n' : ℝ) * y)) := by
      simp only [bilinRow, map_sum, sum_mul_sum, map_mul]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun n' _ => ?_
      rw [Fourier.conj_e, mul_mul_mul_comm, ← Fourier.e_add]
      congr 2
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [sum_comm]
      simp only [dirBlock, mul_sum]

private lemma norm_gram_bilinRow_le (b : ℕ → ℂ) (M N : ℕ) (hb : ∀ n, ‖b n‖ ≤ 1) (x y : ℝ) :
    ‖∑ m ∈ Ico M (2 * M), bilinRow b N x m * (starRingEnd ℂ) (bilinRow b N y m)‖ ≤
      ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
        ‖dirBlock M ((n : ℝ) * x - (n' : ℝ) * y)‖ := by
  rw [gram_bilinRow]
  refine ((norm_sum_le _ _).trans (sum_le_sum fun n _ => norm_sum_le _ _)).trans ?_
  refine sum_le_sum fun n _ => sum_le_sum fun n' _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have hbb : ‖b n‖ * ‖b n'‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (hb n) (hb n') (norm_nonneg _) zero_le_one
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hbb (norm_nonneg _)

/-- Gram form. The nonnegativity of `B` also covers an empty point set. -/
theorem pointset_large_sieve {ι : Type*} [Fintype ι] (a b : ℕ → ℂ) (M N : ℕ)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (α : ι → ℝ) (B : ℝ)
    (hB_nonneg : 0 ≤ B)
    (hB : ∀ r, ∑ s, ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
        ‖dirBlock M ((n : ℝ) * α r - (n' : ℝ) * α s)‖ ≤ B) :
    ∑ r, ‖bilinSum a b M N (α r)‖ ^ 2 ≤ M * B := by
  let T (r : ι) : ℂ := bilinSum a b M N (α r)
  let c (r : ι) : ℂ := (starRingEnd ℂ) (T r)
  let v (r : ι) : ℕ → ℂ := bilinRow b N (α r)
  let u (m : ℕ) : ℂ := ∑ r, c r * v r m
  let total : ℝ := ∑ r, ‖T r‖ ^ 2
  have htotal : 0 ≤ total := sum_nonneg fun _ _ => sq_nonneg _
  have hGram (r : ι) : ∑ s, ‖gram (Ico M (2 * M)) v r s‖ ≤ B :=
    (sum_le_sum fun s _ => norm_gram_bilinRow_le b M N hb (α r) (α s)).trans (hB r)
  have hdual : (total : ℂ) = ∑ m ∈ Ico M (2 * M), a m * u m := by
    calc
      (total : ℂ) = ∑ r, c r * T r := by
        simp only [total, Complex.ofReal_sum, Complex.ofReal_pow, c, Complex.conj_mul']
      _ = _ := by
        simp only [T, bilinSum_eq_sum_mul_row, u, v, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun m _ => sum_congr rfl fun r _ => by ring
  have hcoeff : ∑ m ∈ Ico M (2 * M), ‖a m‖ ^ 2 ≤ (M : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ Ico M (2 * M), (1 : ℝ) := by
        refine sum_le_sum fun m _ => ?_
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (ha m) 2
      _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_one, card_block]
  have henergy : ∑ m ∈ Ico M (2 * M), ‖u m‖ ^ 2 ≤ B * total := by
    simpa only [u, c, Complex.norm_conj, total] using
      gram_energy_le (Ico M (2 * M)) v c B hGram
  have htotalSq : total ^ 2 ≤ (M : ℝ) * B * total := by
    calc
      total ^ 2 = ‖∑ m ∈ Ico M (2 * M), a m * u m‖ ^ 2 := by
        rw [← hdual, Complex.norm_of_nonneg htotal]
      _ ≤ (∑ m ∈ Ico M (2 * M), ‖a m‖ * ‖u m‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [norm_mul] using norm_sum_le (Ico M (2 * M)) (fun m => a m * u m)) 2
      _ ≤ (∑ m ∈ Ico M (2 * M), ‖a m‖ ^ 2) * ∑ m ∈ Ico M (2 * M), ‖u m‖ ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (M : ℝ) * ∑ m ∈ Ico M (2 * M), ‖u m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ (M : ℝ) * (B * total) := mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg M)
      _ = _ := by ring
  change total ≤ (M : ℝ) * B
  by_cases ht : total = 0
  · rw [ht]
    exact mul_nonneg (Nat.cast_nonneg M) hB_nonneg
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using htotalSq)
      (lt_of_le_of_ne htotal (Ne.symm ht))

/-! ## Counting near-integer differences -/

private lemma dirBlock_norm_le_of_le_dist (M : ℕ) (θ cutoff : ℝ) (hcutoff : 0 < cutoff)
    (hd : cutoff ≤ |θ - round θ|) : ‖dirBlock M θ‖ ≤ 1 / (2 * cutoff) := by
  have hθ : θ - round θ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hd
    exact (not_le_of_gt hcutoff) hd
  exact (dirBlock_norm_le_inv M θ hθ).trans
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hd (by norm_num)))

private lemma sum_dirBlock_le_card_mul {κ : Type*} (S : Finset κ) (θ : κ → ℝ)
    (M Q : ℕ) (hQ : S.card ≤ Q) : ∑ k ∈ S, ‖dirBlock M (θ k)‖ ≤ (M : ℝ) * Q := by
  calc
    _ ≤ ∑ _ ∈ S, (M : ℝ) := sum_le_sum fun k _ => dirBlock_norm_le M (θ k)
    _ = (M : ℝ) * S.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hQ) (Nat.cast_nonneg M)

private lemma sum_dirBlock_le_cutoff {κ : Type*} (S : Finset κ) (θ : κ → ℝ)
    (M : ℕ) (cutoff : ℝ) (hcutoff : 0 < cutoff) :
    ∑ k ∈ S, ‖dirBlock M (θ k)‖ ≤
      (∑ k ∈ S.filter (fun k => |θ k - round (θ k)| < cutoff), ‖dirBlock M (θ k)‖) +
        (S.card : ℝ) / (2 * cutoff) := by
  let close (k : κ) : Prop := |θ k - round (θ k)| < cutoff
  change (∑ k ∈ S, _) ≤ (∑ k ∈ S.filter close, _) + _
  rw [← sum_filter_add_sum_filter_not S close (fun k => ‖dirBlock M (θ k)‖)]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _ ∈ S.filter (fun k => ¬ close k), (1 / (2 * cutoff) : ℝ) := by
      refine sum_le_sum fun k hk => ?_
      exact dirBlock_norm_le_of_le_dist M (θ k) cutoff hcutoff (not_lt.mp (mem_filter.mp hk).2)
    _ = ((S.filter (fun k => ¬ close k)).card : ℝ) / (2 * cutoff) := by
      simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

/-- Counting form with a uniform bound on triples at distance less than `lam` from an integer. -/
theorem pointset_large_sieve_count {ι : Type*} [Fintype ι] (a b : ℕ → ℂ) (M N : ℕ)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (α : ι → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (Q : ℕ)
    (hQ : ∀ r, ((univ ×ˢ (Ico N (2 * N) ×ˢ Ico N (2 * N))).filter
        (fun t : ι × ℕ × ℕ =>
          |((t.2.1 : ℝ) * α r - (t.2.2 : ℝ) * α t.1) -
            round ((t.2.1 : ℝ) * α r - (t.2.2 : ℝ) * α t.1)| < lam)).card ≤ Q) :
    ∑ r, ‖bilinSum a b M N (α r)‖ ^ 2
      ≤ M * (M * Q + (Fintype.card ι : ℝ) * (N : ℝ) ^ 2 / (2 * lam)) := by
  refine pointset_large_sieve a b M N ha hb α _ (by positivity) fun r => ?_
  let S : Finset (ι × ℕ × ℕ) := univ ×ˢ (Ico N (2 * N) ×ˢ Ico N (2 * N))
  let θ (t : ι × ℕ × ℕ) : ℝ := (t.2.1 : ℝ) * α r - (t.2.2 : ℝ) * α t.1
  have hcard : (S.card : ℝ) = (Fintype.card ι : ℝ) * (N : ℝ) ^ 2 := by
    simp only [S, card_product, card_univ, card_block, Nat.cast_mul, pow_two]
  calc
    _ = ∑ t ∈ S, ‖dirBlock M (θ t)‖ := by simp only [S, θ, sum_product]
    _ ≤ (∑ t ∈ S.filter (fun t => |θ t - round (θ t)| < lam), ‖dirBlock M (θ t)‖) +
        (S.card : ℝ) / (2 * lam) := sum_dirBlock_le_cutoff S θ M lam hlam
    _ ≤ (M : ℝ) * Q + (Fintype.card ι : ℝ) * (N : ℝ) ^ 2 / (2 * lam) := by
      rw [← hcard]
      exact add_le_add (sum_dirBlock_le_card_mul _ θ M Q (hQ r)) le_rfl

private lemma sum_dirBlock_dyadic {κ : Type*} (S : Finset κ) (θ : κ → ℝ) (M : ℕ)
    (lam : ℝ) (hlam : 0 < lam) (Q : ℕ → ℕ) (J : ℕ)
    (hQ : ∀ j ≤ J, (S.filter (fun k => |θ k - round (θ k)| < (2 : ℝ) ^ j * lam)).card ≤ Q j) :
    ∑ k ∈ S.filter (fun k => |θ k - round (θ k)| < (2 : ℝ) ^ J * lam), ‖dirBlock M (θ k)‖ ≤
      (M : ℝ) * Q 0 + ∑ j ∈ range J, (Q (j + 1) : ℝ) / ((2 : ℝ) ^ (j + 1) * lam) := by
  let threshold (j : ℕ) : ℝ := (2 : ℝ) ^ j * lam
  let close (j : ℕ) : Finset κ := S.filter (fun k => |θ k - round (θ k)| < threshold j)
  have hpos (j : ℕ) : 0 < threshold j := mul_pos (pow_pos (by norm_num) _) hlam
  have hstep (j : ℕ) : 2 * threshold j = threshold (j + 1) := by
    dsimp [threshold]
    rw [pow_succ]
    ring
  have hrestrict (j : ℕ) :
      (close (j + 1)).filter (fun k => |θ k - round (θ k)| < threshold j) = close j := by
    have hmono : threshold j ≤ threshold (j + 1) := by
      rw [← hstep j]
      linarith only [hpos j]
    ext k
    simp only [close, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hmono⟩, h.2⟩⟩
  have hbound (j : ℕ) (hj : j ≤ J) :
      ∑ k ∈ close j, ‖dirBlock M (θ k)‖ ≤
        (M : ℝ) * Q 0 + ∑ i ∈ range j, (Q (i + 1) : ℝ) / threshold (i + 1) := by
    induction j with
    | zero =>
      simpa only [sum_range_zero, add_zero] using sum_dirBlock_le_card_mul (close 0) θ M (Q 0)
        (hQ 0 hj)
    | succ j ih =>
      have hsplit := sum_dirBlock_le_cutoff (close (j + 1)) θ M (threshold j) (hpos j)
      rw [hrestrict j, hstep j] at hsplit
      rw [sum_range_succ]
      exact hsplit.trans (by
        rw [← add_assoc]
        exact add_le_add (ih (by omega)) (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (hQ (j + 1) hj)) (hpos (j + 1)).le))
  exact hbound J le_rfl

/-- Dyadic counting form. A final threshold above one half includes every triple. -/
theorem pointset_large_sieve_dyadic {ι : Type*} [Fintype ι] (a b : ℕ → ℂ) (M N : ℕ)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (α : ι → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (J : ℕ) (Q : ℕ → ℕ) (hJ : 1 / 2 < (2 : ℝ) ^ J * lam)
    (hQ : ∀ r j, j ≤ J → ((univ ×ˢ (Ico N (2 * N) ×ˢ Ico N (2 * N))).filter
        (fun t : ι × ℕ × ℕ =>
          |((t.2.1 : ℝ) * α r - (t.2.2 : ℝ) * α t.1) -
            round ((t.2.1 : ℝ) * α r - (t.2.2 : ℝ) * α t.1)| <
            (2 : ℝ) ^ j * lam)).card ≤ Q j) :
    ∑ r, ‖bilinSum a b M N (α r)‖ ^ 2
      ≤ M * (M * Q 0 + ∑ j ∈ range J, (Q (j + 1) : ℝ) / ((2 : ℝ) ^ (j + 1) * lam)) := by
  refine pointset_large_sieve a b M N ha hb α _ (by positivity) fun r => ?_
  let S : Finset (ι × ℕ × ℕ) := univ ×ˢ (Ico N (2 * N) ×ˢ Ico N (2 * N))
  let θ (t : ι × ℕ × ℕ) : ℝ := (t.2.1 : ℝ) * α r - (t.2.2 : ℝ) * α t.1
  have hfull : S.filter (fun t => |θ t - round (θ t)| < (2 : ℝ) ^ J * lam) = S :=
    filter_true_of_mem fun t _ => (abs_sub_round (θ t)).trans_lt hJ
  have hbound := sum_dirBlock_dyadic S θ M lam hlam Q J (fun j hj => hQ r j hj)
  rw [hfull] at hbound
  simpa only [S, θ, sum_product] using hbound

end Goldbach
