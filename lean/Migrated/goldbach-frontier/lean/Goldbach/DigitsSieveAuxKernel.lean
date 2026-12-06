import Goldbach.ModelMajorAux2
import Goldbach.Fourier
import Goldbach.DigitsSieveAuxFarey

/-!
# Goldbach.DigitsSieveAuxKernel: kernel bound, inversion on `ℤ/D`, abstract large sieve (module M6)

For `A ⊆ [0, D)` write `S_A(θ) = ∑_{a ∈ A} e(a θ)` and `P_D(t) = ∑_{a < D} e(a t)`.

* `norm_dirichlet_le`: `‖P_D(t)‖ ≤ D · env D t`, i.e. `min (D, 1/(2‖t‖))` (geometric sum and
  Jordan's inequality `sin(π x) ≥ 2 x` on `[0, 1/2]`).
* `inversion`: `D · S_A(θ) = ∑_{ℓ < D} S_A(ℓ/D) P_D(θ - ℓ/D)` (orthogonality of the `D`-th roots
  of unity, `Goldbach.Fourier.kernel_sum`; `A ⊆ [0, D)` is used so that `D ∣ a' - a ⇒ a = a'`).
* `norm_le_conv`: `‖S_A(θ)‖ ≤ ∑_ℓ ‖S_A(ℓ/D)‖ env D (θ - ℓ/D)`.
* `large_sieve_abstract`: for `1/N`-separated points `x i` and `N ≤ D`,
  `∑_i ‖S_A(x i)‖ ≤ (3 + log N) ∑_{ℓ<D} ‖S_A(ℓ/D)‖` (Gallagher-type large sieve).
-/

namespace Goldbach
namespace DigitsSieve

open Finset

lemma e_fract (u : ℝ) : e u = e (Int.fract u) := by
  have h : u = ((⌊u⌋ : ℤ) : ℝ) + Int.fract u := (Int.floor_add_fract u).symm
  have h1 : e ((⌊u⌋ : ℤ) : ℝ) = 1 := (Fourier.e_eq_one_iff _).2 ⟨⌊u⌋, rfl⟩
  calc e u = e (((⌊u⌋ : ℤ) : ℝ) + Int.fract u) := by rw [← h]
    _ = e (Int.fract u) := by rw [Fourier.e_add, h1, one_mul]

lemma two_nr_le_sin (u : ℝ) : 2 * nr u ≤ Real.sin (Real.pi * Int.fract u) := by
  have hf0 := Int.fract_nonneg u
  have hf1 := Int.fract_lt_one u
  unfold nr
  rcases le_total (Int.fract u) (1 - Int.fract u) with h | h
  · rw [min_eq_left h]
    exact ModelMajor.two_mul_le_sin_pi _ hf0 (by linarith)
  · rw [min_eq_right h]
    have h2 := ModelMajor.two_mul_le_sin_pi (1 - Int.fract u) (by linarith) (by linarith)
    have h3 : Real.sin (Real.pi * (1 - Int.fract u)) = Real.sin (Real.pi * Int.fract u) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [h3] at h2
    exact h2

lemma four_nr_le_norm (u : ℝ) : 4 * nr u ≤ ‖e u - 1‖ := by
  rw [e_fract u, ModelMajor.norm_e_sub_one]
  have h := two_nr_le_sin u
  have hs : 0 ≤ Real.sin (Real.pi * Int.fract u) :=
    le_trans (by have := nr_nonneg u; linarith) h
  rw [abs_of_nonneg hs]
  linarith

/-- The Dirichlet kernel bound `‖∑_{a<D} e(a u)‖ ≤ D / max 1 (2 D ‖u‖)`. -/
theorem norm_dirichlet_le (D : ℕ) (hD : 0 < D) (u : ℝ) :
    ‖∑ a ∈ range D, e ((a : ℝ) * u)‖ ≤ (D : ℝ) * env D u := by
  have hz : ‖e u‖ = 1 := ModelMajor.norm_e u
  have hP : ∑ a ∈ range D, e ((a : ℝ) * u) = ∑ a ∈ range D, (e u) ^ a :=
    sum_congr rfl (fun a _ => ModelMajor.e_nat_mul a u)
  obtain ⟨P, hPdef⟩ : ∃ P : ℂ, P = ∑ a ∈ range D, (e u) ^ a := ⟨_, rfl⟩
  rw [hP, ← hPdef]
  have h1 : ‖P‖ ≤ D := by
    rw [hPdef]
    calc ‖∑ a ∈ range D, (e u) ^ a‖ ≤ ∑ a ∈ range D, ‖(e u) ^ a‖ := norm_sum_le _ _
      _ = D := by simp [norm_pow, hz]
  have h2 : ‖P‖ * (4 * nr u) ≤ 2 := by
    have hgeom : P * (e u - 1) = (e u) ^ D - 1 := by
      rw [hPdef]; exact geom_sum_mul (e u) D
    have hn : ‖P‖ * ‖e u - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      calc ‖(e u) ^ D - 1‖ ≤ ‖(e u) ^ D‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_pow, hz]; norm_num
    calc ‖P‖ * (4 * nr u) ≤ ‖P‖ * ‖e u - 1‖ :=
          mul_le_mul_of_nonneg_left (four_nr_le_norm u) (norm_nonneg _)
      _ ≤ 2 := hn
  unfold env
  have hmax : 0 < max 1 (2 * (D : ℝ) * nr u) := one_le_max_pos _
  rw [mul_one_div, le_div_iff₀ hmax]
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  rcases le_total 1 (2 * (D : ℝ) * nr u) with h | h
  · rw [max_eq_right h]
    calc ‖P‖ * (2 * (D : ℝ) * nr u) = ((D : ℝ) / 2) * (‖P‖ * (4 * nr u)) := by ring
      _ ≤ ((D : ℝ) / 2) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = D := by ring
  · rw [max_eq_left h]
    linarith

/-- Inversion on `ℤ/D`: `D S_A(θ) = ∑_{ℓ<D} S_A(ℓ/D) P_D(θ - ℓ/D)` for `A ⊆ [0, D)`. -/
theorem inversion (A : Finset ℕ) (D : ℕ) (hD : 0 < D) (hA : A ⊆ range D) (θ : ℝ) :
    (D : ℂ) * ∑ a ∈ A, e ((a : ℝ) * θ) =
      ∑ ℓ ∈ range D, (∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))) *
        ∑ a ∈ range D, e ((a : ℝ) * (θ - (ℓ : ℝ) / D)) := by
  have key : ∑ ℓ ∈ range D, (∑ a' ∈ A, (1 : ℂ) * e ((a' : ℝ) * ((ℓ : ℝ) / D))) *
        (∑ a ∈ range D, e ((a : ℝ) * θ) * e (-((a : ℝ) * ((ℓ : ℝ) / D)))) * 1 =
      ∑ a' ∈ A, ∑ a ∈ range D, (1 : ℂ) * e ((a : ℝ) * θ) *
        (if (D : ℤ) ∣ ((a' : ℤ) - (a : ℤ)) then (D : ℂ) else 0) :=
    Fourier.kernel_sum D hD A (range D) (fun _ => (1 : ℂ)) (fun a => e ((a : ℝ) * θ))
      (fun a ℓ => e ((a : ℝ) * ((ℓ : ℝ) / D)))
      (fun a ℓ => e (-((a : ℝ) * ((ℓ : ℝ) / D))))
      (fun _ => (1 : ℂ)) (fun a' a => (a' : ℤ) - (a : ℤ)) (by
        intro a' a ℓ
        show e ((a' : ℝ) * ((ℓ : ℝ) / D)) * e (-((a : ℝ) * ((ℓ : ℝ) / D))) * 1 =
          e ((((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) * ℓ / D)
        rw [mul_one, ← Fourier.e_add]
        congr 1
        push_cast
        ring)
  have hL : ∀ ℓ ∈ range D, (∑ a' ∈ A, (1 : ℂ) * e ((a' : ℝ) * ((ℓ : ℝ) / D))) *
        (∑ a ∈ range D, e ((a : ℝ) * θ) * e (-((a : ℝ) * ((ℓ : ℝ) / D)))) * 1 =
      (∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))) *
        ∑ a ∈ range D, e ((a : ℝ) * (θ - (ℓ : ℝ) / D)) := by
    intro ℓ _
    rw [mul_one]
    congr 1
    · simp
    · refine sum_congr rfl (fun a _ => ?_)
      rw [← Fourier.e_add]
      congr 1
      ring
  rw [sum_congr rfl hL] at key
  rw [key, mul_sum]
  refine sum_congr rfl (fun a' ha' => ?_)
  have ha'D : a' < D := mem_range.1 (hA ha')
  rw [sum_eq_single a']
  · rw [sub_self, if_pos (dvd_zero _)]
    ring
  · intro a ha hne
    have haD : a < D := mem_range.1 ha
    rw [if_neg, mul_zero]
    intro hdvd
    have h0 : (a' : ℤ) - (a : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdvd
      rw [abs_lt]
      constructor <;> omega
    exact hne (by omega)
  · intro h
    exact absurd (hA ha') h

/-- `‖S_A(θ)‖ ≤ ∑_ℓ ‖S_A(ℓ/D)‖ env D (θ - ℓ/D)`. -/
theorem norm_le_conv (A : Finset ℕ) (D : ℕ) (hD : 0 < D) (hA : A ⊆ range D) (θ : ℝ) :
    ‖∑ a ∈ A, e ((a : ℝ) * θ)‖ ≤
      ∑ ℓ ∈ range D, ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ * env D (θ - (ℓ : ℝ) / D) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h := inversion A D hD hA θ
  have h2 : (D : ℝ) * ‖∑ a ∈ A, e ((a : ℝ) * θ)‖ ≤
      (D : ℝ) * ∑ ℓ ∈ range D,
        ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ * env D (θ - (ℓ : ℝ) / D) := by
    calc (D : ℝ) * ‖∑ a ∈ A, e ((a : ℝ) * θ)‖
        = ‖(D : ℂ) * ∑ a ∈ A, e ((a : ℝ) * θ)‖ := by
          rw [norm_mul]; simp
      _ = ‖∑ ℓ ∈ range D, (∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))) *
            ∑ a ∈ range D, e ((a : ℝ) * (θ - (ℓ : ℝ) / D))‖ := by rw [h]
      _ ≤ ∑ ℓ ∈ range D, ‖(∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))) *
            ∑ a ∈ range D, e ((a : ℝ) * (θ - (ℓ : ℝ) / D))‖ := norm_sum_le _ _
      _ = ∑ ℓ ∈ range D, ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ *
            ‖∑ a ∈ range D, e ((a : ℝ) * (θ - (ℓ : ℝ) / D))‖ :=
          sum_congr rfl (fun ℓ _ => norm_mul _ _)
      _ ≤ ∑ ℓ ∈ range D, ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ *
            ((D : ℝ) * env D (θ - (ℓ : ℝ) / D)) := by
          refine sum_le_sum (fun ℓ _ => ?_)
          exact mul_le_mul_of_nonneg_left (norm_dirichlet_le D hD _) (norm_nonneg _)
      _ = (D : ℝ) * ∑ ℓ ∈ range D,
            ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ * env D (θ - (ℓ : ℝ) / D) := by
          rw [mul_sum]
          refine sum_congr rfl (fun ℓ _ => ?_)
          ring
  exact le_of_mul_le_mul_left h2 hDpos

/-- **Abstract large sieve.** For `A ⊆ [0, D)` and points `x i` that are pairwise `1/N`-separated
modulo `1`, with `1 ≤ N ≤ D`:
`∑_i ‖S_A(x i)‖ ≤ (3 + log N) ∑_{ℓ<D} ‖S_A(ℓ/D)‖`. -/
theorem large_sieve_abstract {ι : Type*} (s : Finset ι) (x : ι → ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n : ℤ, (1 : ℝ) / N ≤ |x i - x j - n|)
    (A : Finset ℕ) (D : ℕ) (hD : 0 < D) (hA : A ⊆ range D) (hND : N ≤ D) :
    ∑ i ∈ s, ‖∑ a ∈ A, e ((a : ℝ) * x i)‖ ≤
      (3 + Real.log N) * ∑ ℓ ∈ range D, ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ := by
  have hND' : (N : ℝ) ≤ D := by exact_mod_cast hND
  calc ∑ i ∈ s, ‖∑ a ∈ A, e ((a : ℝ) * x i)‖
      ≤ ∑ i ∈ s, ∑ ℓ ∈ range D,
          ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ * env D (x i - (ℓ : ℝ) / D) :=
        sum_le_sum (fun i _ => norm_le_conv A D hD hA (x i))
    _ = ∑ ℓ ∈ range D, ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ *
          ∑ i ∈ s, env D (x i - (ℓ : ℝ) / D) := by
        rw [sum_comm]
        refine sum_congr rfl (fun ℓ _ => ?_)
        rw [mul_sum]
    _ ≤ ∑ ℓ ∈ range D, ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ * (3 + Real.log N) :=
        sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_left
          (farey_count s x N hN hsep ((ℓ : ℝ) / D) (D : ℝ) hND') (norm_nonneg _))
    _ = (3 + Real.log N) * ∑ ℓ ∈ range D, ‖∑ a ∈ A, e ((a : ℝ) * ((ℓ : ℝ) / D))‖ := by
        rw [mul_sum]
        refine sum_congr rfl (fun ℓ _ => ?_)
        ring

end DigitsSieve
end Goldbach
