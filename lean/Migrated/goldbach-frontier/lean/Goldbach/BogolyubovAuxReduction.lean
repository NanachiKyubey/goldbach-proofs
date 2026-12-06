import Goldbach.Defs4
import Goldbach.BogolyubovAuxBohr
import Goldbach.BogolyubovAuxModel
import Goldbach.BogolyubovAuxPullback

/-! Transfer of a quantitative Bohr theorem in a dense cyclic model to the integer statement. -/

namespace Goldbach.Bogolyubov
open Finset
open scoped Classical Pointwise

/-- The dense cyclic Bohr conclusion in the Croot–Sisask proof of Sanders,
*On the Bogolyubov–Ruzsa lemma* (2012). The integer `t` bounds the binary logarithm
of the reciprocal density. The rank and log inverse radius have polynomial product. -/
def CyclicBohrStatement : Prop :=
  ∀ (N : ℕ) [Fact N.Prime] (A : Finset (ZMod N)) (t : ℕ),
    A.Nonempty → N ≤ 2 ^ t * A.card →
    ∃ (F : Finset (AddChar (ZMod N) ℂ)) (K : ℕ), 0 < K ∧
      (∀ x, InBohr F (1 / (K : ℝ)) x → x ∈ (A + A) - (A + A)) ∧
      (F.card + 1 : ℝ) * (1 + Real.log (8 * (K : ℝ))) ≤ (2 : ℝ) ^ 38 * (t + 1 : ℝ) ^ (5 : ℕ)

private lemma bohr_log_length {N K L r : ℕ} (hN : 0 < N) (hK : 0 < K)
    (h : N ≤ (8 * K * (L + 1)) ^ (r + 1)) :
    Real.log N ≤ (r + 1 : ℝ) * (1 + Real.log (8 * (K : ℝ))) * (1 + Real.log (2 * (L : ℝ) + 1)) := by
  have hc : (N : ℝ) ≤ (8 * (K : ℝ) * (L + 1)) ^ (r + 1) := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < N) hc
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Nat.cast_add, Nat.cast_one] at hlog
  have h₁ : 0 ≤ Real.log (8 * (K : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith)
  have h₂ : 0 ≤ Real.log (2 * (L : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])
  have h₃ := Real.log_le_log (by positivity : (0 : ℝ) < (L : ℝ) + 1)
    (show (L : ℝ) + 1 ≤ 2 * L + 1 by linarith [Nat.cast_nonneg (α := ℝ) L])
  refine hlog.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [mul_nonneg h₁ h₂]

/-- The quantitative transfer retains degree five and gives an explicit absolute coefficient. -/
theorem integer_progression_of_cyclic (H : CyclicBohrStatement) (B : Finset ℤ) (D : ℝ)
    (hB : B.Nonempty) (hD : 1 ≤ D) (hdiff : ((B - B).card : ℝ) ≤ D * B.card) :
    ∃ (e : ℤ) (L : ℕ), (L = 0 ∨ e ≠ 0) ∧
      (∀ j : ℤ, |j| ≤ (L : ℤ) → j * e ∈ (B+B) - (B+B)) ∧
      Real.log B.card ≤ (2 : ℝ)^73 * (1 + Real.log D)^(5 : ℕ) * (1 + Real.log (2 * (L : ℝ) + 1)) := by
  classical
  obtain ⟨N, hN, S, f, hSB, hBS, hNS, hf⟩ := ruzsa_model B hB (s := 6) (by decide)
  let : Fact N.Prime := ⟨hN⟩
  let A := S.image f
  have hAcard : A.card = S.card := card_image_iff.mpr hf.bijOn.injOn
  have hA : A.Nonempty := card_pos.mp (by rw [hAcard]; have := hB.card_pos; omega)
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hNc : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hBS' : (B.card : ℝ) ≤ 6 * A.card := by exact_mod_cast (hAcard.symm ▸ hBS)
  have hAN : A.card ≤ N := by simpa [ZMod.card] using card_le_univ A
  have hNr : (N : ℝ) ≤ 48 * D ^ (12 : ℕ) * A.card := calc
    _ ≤ 8 * (((6 : ℕ) • B - (6 : ℕ) • B).card : ℝ) := by exact_mod_cast hNS
    _ ≤ 8 * (D ^ 12 * B.card) := by
      gcongr
      exact iterated_difference_card B hB hdiff 6
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hBS' (pow_nonneg (show 0 ≤ D by linarith) 12)]
  let b := 1 + Real.log D
  have hlogD := Real.log_nonneg hD
  have hb : 1 ≤ b := by dsimp [b]; linarith
  let t := ⌈100 * b⌉₊
  have ht : 100 * b ≤ (t : ℝ) := Nat.le_ceil _
  have ht' : (t : ℝ) + 1 ≤ 102 * b := by
    have hh := Nat.ceil_lt_add_one (by positivity [hb] : 0 ≤ 100 * b)
    dsimp [t]
    linarith
  have h48 : 48 * D ^ (12 : ℕ) ≤ (2 : ℝ) ^ t := by
    apply (Real.log_le_log_iff (by positivity [hD] : 0 < 48 * D ^ (12 : ℕ)) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity [hD]), Real.log_pow, Real.log_pow]
    have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h₄₈ := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 48)
    dsimp [b] at ht
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) t)]
  have htA : N ≤ 2 ^ t * A.card := by exact_mod_cast hNr.trans (mul_le_mul_of_nonneg_right h48 hAc.le)
  obtain ⟨F, K, hK, hin, hsize⟩ := H N A t hA htA
  obtain ⟨d, L, hd, hdir, hlength⟩ := bohr_progression F hK
  obtain ⟨e, he, hmem⟩ := pullback_progression hf.invFunOn hd
    (fun j hj => hin _ (hdir j hj))
  refine ⟨e, L, he, fun j hj => sub_subset_sub (add_subset_add hSB hSB) (add_subset_add hSB hSB) (hmem j hj), ?_⟩
  let l := 1 + Real.log (2 * (L : ℝ) + 1)
  have hl : 1 ≤ l := by
    have := Real.log_nonneg (show 1 ≤ 2 * (L : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) L])
    dsimp [l]
    linarith
  have hlogN : Real.log (N : ℝ) ≤ (2 : ℝ)^38 * ((t : ℝ) + 1) ^ (5 : ℕ) * l :=
    (bohr_log_length hN.pos hK (by simpa [ZMod.card] using hlength)).trans
      (mul_le_mul_of_nonneg_right hsize (by linarith))
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hBN : Real.log (B.card : ℝ) ≤ Real.log 6 + Real.log N := by
    rw [← Real.log_mul (by norm_num) hNc.ne']
    exact Real.log_le_log hBpos (hBS'.trans (by gcongr))
  have hp : ((t : ℝ) + 1) ^ 5 ≤ (102 : ℝ)^5 * b^5 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) ht' 5
  have hb5 : 1 ≤ b^(5 : ℕ) := one_le_pow₀ hb
  have hl' : 1 ≤ b^5 * l := one_le_mul_of_one_le_of_one_le hb5 hl
  have h₆ := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 6)
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ (2 : ℝ)^38)) (show 0 ≤ l by linarith)
  change Real.log B.card ≤ (2 : ℝ)^73 * b^5 * l
  linarith only [hBN, hlogN, hw, hl', h₆]

end Goldbach.Bogolyubov
