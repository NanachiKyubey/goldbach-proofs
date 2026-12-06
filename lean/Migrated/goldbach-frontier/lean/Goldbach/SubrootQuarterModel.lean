import Goldbach.Bogolyubov
import Goldbach.ACInputAux1

/-! The logarithms of the Bohr inverse radius and of the progression length add
when one takes logarithms in Dirichlet's bound. -/

namespace Goldbach.SubrootQuarter
open Finset Bogolyubov
open scoped Classical Pointwise

/-- Common quantitative data for the order-six and order-nine Freiman models. -/
theorem model_data (B : Finset ℤ) (hB : B.Nonempty) {s : ℕ} (hs : 0 < s) (hs' : s ≤ 9)
    {D : ℝ} (hD : 1 ≤ D) (hdiff : ((B - B).card : ℝ) ≤ D * B.card) :
    ∃ (N : ℕ) (_ : N.Prime) (S : Finset ℤ) (f : ℤ → ZMod N) (t : ℕ),
      S ⊆ B ∧ IsAddFreimanIso s (S : Set ℤ) (↑(S.image f) : Set (ZMod N)) f ∧
      (S.image f).Nonempty ∧ N ≤ 2 ^ t * (S.image f).card ∧
      B.card ≤ 9 * N ∧ (t : ℝ) + 1 ≤ 202 * (1 + Real.log D) := by
  classical
  obtain ⟨N, hN, S, f, hSB, hBS, hNS, hf⟩ := ruzsa_model B hB hs
  let : Fact N.Prime := ⟨hN⟩
  let A := S.image f
  have hcard : A.card = S.card := card_image_iff.mpr hf.bijOn.injOn
  have hBS9 : B.card ≤ 9 * A.card := by
    rw [hcard]
    exact hBS.trans (Nat.mul_le_mul_right _ hs')
  have hA : A.Nonempty := card_pos.mp (by have := hB.card_pos; omega)
  have hAN : A.card ≤ N := by simpa [ZMod.card] using card_le_univ A
  have hBSr : (B.card : ℝ) ≤ 9 * A.card := by exact_mod_cast hBS9
  have hNr : (N : ℝ) ≤ 72 * D ^ (18 : ℕ) * A.card := calc
    _ ≤ 8 * ((s • B - s • B).card : ℝ) := by exact_mod_cast hNS
    _ ≤ 8 * (D ^ (s+s) * B.card) := by gcongr; exact iterated_difference_card B hB hdiff s
    _ ≤ 8 * (D ^ (18 : ℕ) * (9 * A.card)) := by
      gcongr
      omega
    _ = _ := by ring
  let b := 1 + Real.log D
  have hb : 1 ≤ b := by dsimp [b]; linarith [Real.log_nonneg hD]
  let t := ⌈200 * b⌉₊
  have ht : 200 * b ≤ (t : ℝ) := Nat.le_ceil _
  have ht' : (t : ℝ) + 1 ≤ 202 * b := by
    have hh := Nat.ceil_lt_add_one (by positivity [hb] : 0 ≤ 200 * b)
    dsimp [t]
    linarith
  have h72 : 72 * D ^ (18 : ℕ) ≤ (2 : ℝ) ^ t := by
    apply (Real.log_le_log_iff (by positivity [hD]) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity [hD]), Real.log_pow, Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) t)
    dsimp [b] at ht
    push_cast
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 72), Real.log_nonneg hD]
  have hden : N ≤ 2 ^ t * A.card := by
    exact_mod_cast hNr.trans (mul_le_mul_of_nonneg_right h72 (Nat.cast_nonneg (α := ℝ) A.card))
  exact ⟨N, hN, S, f, t, hSB, hf, hA, hden, hBS9.trans (Nat.mul_le_mul_left _ hAN), ht'⟩

/-- Quantitative Dirichlet estimate in a Freiman model. A degree-`k` rank
and a linear log inverse radius give total degree `k+1`. -/
theorem model_log_bound {N K L r t k b : ℕ} {D R Q : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hb : 0 < b) (hbN : b ≤ 9 * N) (hD : 1 ≤ D)
    (ht : (t : ℝ) + 1 ≤ 202 * (1 + Real.log D))
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hr : (r : ℝ) + 1 ≤ R * ((t : ℝ) + 1) ^ k)
    (hq : Real.log (8 * (K : ℝ)) ≤ Q * ((t : ℝ) + 1))
    (hlen : N ≤ (8 * K * (L + 1)) ^ (r+1)) :
    Real.log b ≤ (9 + R * 202 ^ k * (Q * 202 + 1)) *
      (1 + Real.log D + Real.log (2 * (L : ℝ) + 1)) ^ (k+1) := by
  let v := 1 + Real.log D + Real.log (2 * (L : ℝ) + 1)
  have hl := Real.log_nonneg (show 1 ≤ 2 * (L : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) L])
  have hv : 1 ≤ v := by dsimp [v]; linarith [Real.log_nonneg hD]
  have ht' : (t : ℝ) + 1 ≤ 202 * v := by dsimp [v]; linarith
  have hr' : (r : ℝ) + 1 ≤ (R * 202 ^ k) * v ^ k := calc
    _ ≤ R * ((t : ℝ)+1) ^ k := hr
    _ ≤ R * (202 * v) ^ k := by gcongr
    _ = _ := by rw [mul_pow]; ring
  have hlogL := Real.log_le_log (by positivity : 0 < (L : ℝ) + 1)
    (show (L : ℝ) + 1 ≤ 2 * L + 1 by linarith [Nat.cast_nonneg (α := ℝ) L])
  have hq' : Real.log (8 * (K : ℝ)) + Real.log ((L : ℝ) + 1) ≤ (Q * 202 + 1) * v := by
    have h := hq.trans (mul_le_mul_of_nonneg_left ht' hQ)
    have : Real.log (2 * (L : ℝ) + 1) ≤ v := by dsimp [v]; linarith [Real.log_nonneg hD]
    linarith
  have hc : (N : ℝ) ≤ (8 * (K : ℝ) * ((L : ℝ) + 1)) ^ (r+1) := by exact_mod_cast hlen
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < N) hc
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Nat.cast_add, Nat.cast_one] at hlog
  have hp : Real.log N ≤ (R * 202 ^ k * (Q * 202 + 1)) * v ^ (k+1) := calc
    _ ≤ _ := hlog
    _ ≤ ((r : ℝ) + 1) * ((Q * 202 + 1) * v) := by gcongr
    _ ≤ (R * 202 ^ k * v ^ k) * ((Q * 202 + 1) * v) := by gcongr
    _ = _ := by rw [pow_succ]; ring
  have hBN : Real.log (b : ℝ) ≤ Real.log 9 + Real.log N := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hbN)
  change Real.log b ≤ (9 + _) * v ^ (k+1)
  rw [add_mul]
  linarith only [hBN, hp, Real.log_le_self (by norm_num : (0 : ℝ) ≤ 9), one_le_pow₀ hv (n := k+1)]

/-- The covered progression used by the real-variable deduction. -/
def Covered (n : ℕ) (W : ℝ) : Prop :=
  ∀ (B : Finset ℤ) (D : ℝ), B.Nonempty → 1 ≤ D → ((B-B).card : ℝ) ≤ D * B.card →
    ∃ (a d : ℤ) (H : ℕ), d ≠ 0 ∧ 1 ≤ H ∧
      Real.log B.card ≤ W * (1 + Real.log D + Real.log H) ^ n ∧
      (H : ℝ) ≤ D ^ 7 * (((range H).filter (fun j : ℕ => a + d * (j : ℤ) ∈ B)).card : ℝ)

end Goldbach.SubrootQuarter
