import Goldbach.ParityAux

/-!
# The divisor formula for `y² + 2x²`, part 1: the Hecke recursion in `ℤ[√-2]`

`Bq n` is the set of `z = Y + X√-2 ∈ ℤ[√-2]` of norm `Y² + 2X² = n`.  For an odd prime `p`:
* inert (`-2` not a square mod `p`): `|Bq (p n)| = |W(n)|`, with `W(n) = p · Bq (n/p)`;
* split (`t² = -2` in `ZMod p`): `|Bq (p n)| + |W(n)| = 2 |Bq n|`.
The split case uses the two ring homs `ψ, ψ' : ℤ[√-2] → ZMod p` (`√-2 ↦ t, -t`), a Thue pigeonhole for
an element of norm `p` in `ker ψ`, and `z ↦ z · π` as a bijection `Bq n → ker ψ ∩ Bq (p n)`.
-/

open Finset

namespace Goldbach.Parity

noncomputable section

open scoped Classical

/-- All integer solutions `(X, Y)` of `Y² + 2X² = n`. -/
def sqB (n : ℕ) : Finset (ℤ × ℤ) := (box2 n).filter (fun q => q.2 ^ 2 + 2 * q.1 ^ 2 = (n : ℤ))

lemma mem_sqB {n : ℕ} {q : ℤ × ℤ} : q ∈ sqB n ↔ q.2 ^ 2 + 2 * q.1 ^ 2 = (n : ℤ) := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    refine mem_filter.2 ⟨?_, h⟩
    have b1 := abs_le_of_sq_le' (x := q.1) (M := n) (by nlinarith [sq_nonneg q.2, sq_nonneg q.1])
    have b2 := abs_le_of_sq_le' (x := q.2) (M := n) (by nlinarith [sq_nonneg q.2, sq_nonneg q.1])
    simp only [box2, mem_product, mem_Icc]
    exact ⟨b1, b2⟩

/-- The same set inside `ℤ[√-2]`: the elements `Y + X √-2` of norm `n`. -/
def Bq (n : ℕ) : Finset (ℤ√(-2)) := (sqB n).image (fun q => (⟨q.2, q.1⟩ : ℤ√(-2)))

lemma norm_z2 (z : ℤ√(-2)) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma mem_Bq {n : ℕ} {z : ℤ√(-2)} : z ∈ Bq n ↔ z.norm = (n : ℤ) := by
  unfold Bq
  rw [mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_sqB] at hq
    rw [norm_z2]; exact hq
  · intro h
    refine ⟨(z.im, z.re), ?_, rfl⟩
    rw [mem_sqB]
    rw [norm_z2] at h
    exact h

lemma card_Bq (n : ℕ) : (Bq n).card = (sqB n).card := by
  unfold Bq
  refine card_image_of_injective _ ?_
  intro s t h
  simp only [Zsqrtd.mk.injEq] at h
  exact Prod.ext h.2 h.1

/-- For `n ≡ 3 (mod 8)` every representation by `y² + 2x²` has odd coordinates. -/
lemma sqB_eq_OS {n : ℕ} (hn : n % 8 = 3) : sqB n = OS n := by
  ext q
  rw [mem_sqB, mem_OS]
  constructor
  · intro h
    have hy : q.2 % 2 = 1 := by
      rcases sq_mod4 q.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exfalso; have := sq_nonneg q.1; omega
      · exact a2
    have hx : q.1 % 2 = 1 := by
      rcases sq_mod4 q.1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exfalso
        have := sq_mod8 q.2 hy
        omega
      · exact a2
    exact ⟨hx, hy, h⟩
  · rintro ⟨-, -, h⟩; exact h

lemma norm_sc (c : ℤ) (w : ℤ√(-2)) :
    (⟨c * w.re, c * w.im⟩ : ℤ√(-2)).norm = c ^ 2 * w.norm := by
  rw [norm_z2, norm_z2]; ring

lemma sc_cancel {c : ℤ} (hc : c ≠ 0) {w w' : ℤ√(-2)}
    (h : (⟨c * w.re, c * w.im⟩ : ℤ√(-2)) = ⟨c * w'.re, c * w'.im⟩) : w = w' := by
  simp only [Zsqrtd.mk.injEq] at h
  exact Zsqrtd.ext (mul_left_cancel₀ hc h.1) (mul_left_cancel₀ hc h.2)

/-- The elements of `Bq (p n)` divisible by `p`. -/
def Wb (p n : ℕ) : Finset (ℤ√(-2)) :=
  (Bq (p * n)).filter (fun z => (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im)

lemma mem_Wb {p n : ℕ} {z : ℤ√(-2)} :
    z ∈ Wb p n ↔ z.norm = ((p * n : ℕ) : ℤ) ∧ (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  rw [Wb, mem_filter, mem_Bq]

lemma Wb_subset {p n : ℕ} : Wb p n ⊆ Bq (p * n) := fun z hz => (mem_filter.1 hz).1

/-- `W(n) = p · Bq (n/p)`, and it is empty if `p ∤ n`. -/
lemma card_Wb {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Wb p n).card = if p ∣ n then (Bq (n / p)).card else 0 := by
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hk : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
    rw [hk]
    symm
    refine card_bij (fun w _ => (⟨(p : ℤ) * w.re, (p : ℤ) * w.im⟩ : ℤ√(-2))) ?_ ?_ ?_
    · intro w hw
      rw [mem_Bq] at hw
      rw [mem_Wb]
      refine ⟨?_, ⟨w.re, rfl⟩, ⟨w.im, rfl⟩⟩
      rw [norm_sc, hw]; push_cast; ring
    · intro w₁ _ w₂ _ h
      exact sc_cancel hpne h
    · intro z hz
      rw [mem_Wb] at hz
      obtain ⟨hzN, ⟨c₀, h₀⟩, ⟨c₁, h₁⟩⟩ := hz
      have hz' : z = ⟨(p : ℤ) * c₀, (p : ℤ) * c₁⟩ := Zsqrtd.ext h₀ h₁
      refine ⟨⟨c₀, c₁⟩, ?_, hz'.symm⟩
      rw [mem_Bq]
      have e := hzN
      rw [hz'] at e
      have e2 := norm_sc (p : ℤ) ⟨c₀, c₁⟩
      simp only at e2
      push_cast at e
      have : ((p : ℤ) * p) * (⟨c₀, c₁⟩ : ℤ√(-2)).norm = ((p : ℤ) * p) * k := by
        nlinarith [e, e2]
      exact mul_left_cancel₀ (mul_ne_zero hpne hpne) this
  · rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro z hz
    rw [mem_Wb] at hz
    obtain ⟨hzN, ⟨c₀, h₀⟩, ⟨c₁, h₁⟩⟩ := hz
    have hz' : z = ⟨(p : ℤ) * c₀, (p : ℤ) * c₁⟩ := Zsqrtd.ext h₀ h₁
    have e2 := norm_sc (p : ℤ) ⟨c₀, c₁⟩
    simp only at e2
    rw [hz'] at hzN
    push_cast at hzN
    have : (p : ℤ) * (⟨c₀, c₁⟩ : ℤ√(-2)).norm = n := by
      have : (p : ℤ) * ((p : ℤ) * (⟨c₀, c₁⟩ : ℤ√(-2)).norm) = (p : ℤ) * n := by
        nlinarith [hzN, e2]
      exact mul_left_cancel₀ hpne (by linarith)
    refine hdvd ⟨(⟨c₀, c₁⟩ : ℤ√(-2)).norm.toNat, ?_⟩
    have h0 : 0 ≤ (⟨c₀, c₁⟩ : ℤ√(-2)).norm := by rw [norm_z2]; positivity
    zify
    rw [Int.toNat_of_nonneg h0]
    exact this.symm

/-- Inert primes: every element of norm divisible by `p` is divisible by `p`. -/
lemma card_Bq_inert {p : ℕ} (hp : p.Prime) (hns : ¬ IsSquare (-2 : ZMod p)) (n : ℕ) :
    (Bq (p * n)).card = (Wb p n).card := by
  have := Fact.mk hp
  congr 1
  apply le_antisymm
  · intro z hz
    rw [mem_Wb]
    have hzN := mem_Bq.1 hz
    refine ⟨hzN, ?_⟩
    have h0 : ((z.re ^ 2 + 2 * z.im ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [← norm_z2, hzN]; push_cast
      simp
    push_cast at h0
    have him : (z.im : ZMod p) = 0 := by
      by_contra hne
      apply hns
      refine ⟨(z.re : ZMod p) / z.im, ?_⟩
      field_simp
      linear_combination -h0
    have hre : (z.re : ZMod p) ^ 2 = 0 := by
      rw [him] at h0; linear_combination h0
    have hre' : (z.re : ZMod p) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hre
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hre', (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 him⟩
  · exact Wb_subset

/-! ### Split primes -/

section Split

variable {p : ℕ} [hp : Fact p.Prime] (t : ZMod p) (ht : t * t = -2)

/-- `ψ : ℤ[√-2] → ZMod p`, `√-2 ↦ t`. -/
def psi : ℤ√(-2) →+* ZMod p := Zsqrtd.lift ⟨t, by rw [ht]; simp⟩

/-- `ψ' : ℤ[√-2] → ZMod p`, `√-2 ↦ -t`. -/
def psi' : ℤ√(-2) →+* ZMod p := Zsqrtd.lift ⟨-t, by rw [neg_mul_neg, ht]; simp⟩

lemma psi_apply (z : ℤ√(-2)) : psi t ht z = (z.re : ZMod p) + z.im * t := by
  simp [psi]

lemma psi'_apply (z : ℤ√(-2)) : psi' t ht z = (z.re : ZMod p) - z.im * t := by
  simp [psi']
  ring

lemma psi_mul_psi' (z : ℤ√(-2)) : psi t ht z * psi' t ht z = ((z.norm : ℤ) : ZMod p) := by
  rw [psi_apply t ht, psi'_apply t ht, norm_z2]
  push_cast
  linear_combination (-((z.im : ZMod p) ^ 2)) * ht

lemma psi'_star (z : ℤ√(-2)) : psi' t ht (star z) = psi t ht z := by
  rw [psi_apply t ht, psi'_apply t ht]
  simp

lemma psi_star (z : ℤ√(-2)) : psi t ht (star z) = psi' t ht z := by
  rw [psi_apply t ht, psi'_apply t ht]
  simp [sub_eq_add_neg]

lemma two_ne_zero_zmod' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

lemma t_ne_zero (hp2 : p ≠ 2) (ht : t * t = -2) : t ≠ 0 := by
  intro h
  rw [h, zero_mul] at ht
  apply two_ne_zero_zmod' hp2
  linear_combination ht

/-- `ψ z = ψ' z = 0` exactly when `p` divides both coordinates. -/
lemma psi_psi'_zero_iff (hp2 : p ≠ 2) (z : ℤ√(-2)) :
    (psi t ht z = 0 ∧ psi' t ht z = 0) ↔ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im) := by
  rw [psi_apply t ht, psi'_apply t ht, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h1, h2⟩
    have hre : (z.re : ZMod p) = 0 := by
      have : 2 * (z.re : ZMod p) = 0 := by linear_combination h1 + h2
      exact (mul_eq_zero.1 this).resolve_left (two_ne_zero_zmod' hp2)
    have him : (z.im : ZMod p) = 0 := by
      have : (2 * t) * (z.im : ZMod p) = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (two_ne_zero_zmod' hp2) (t_ne_zero t hp2 ht))
    exact ⟨hre, him⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp

/-- Thue: an element of norm `p` in `ker ψ`. -/
lemma exists_pi (hp2 : p ≠ 2) : ∃ π : ℤ√(-2), π.norm = p ∧ psi t ht π = 0 := by
  obtain ⟨T, hT⟩ : ∃ T, T = Nat.sqrt p := ⟨_, rfl⟩
  have hTp : p < (T + 1) * (T + 1) := by rw [hT]; exact Nat.lt_succ_sqrt p
  have hTT : T * T ≤ p := by rw [hT]; exact Nat.sqrt_le p
  let D : Finset (ℕ × ℕ) := range (T + 1) ×ˢ range (T + 1)
  let f : ℕ × ℕ → ZMod p := fun q => (q.2 : ZMod p) + (q.1 : ZMod p) * t
  have hcard : (Finset.univ : Finset (ZMod p)).card < D.card := by
    rw [card_univ, ZMod.card]
    simp only [D, card_product, card_range]
    exact hTp
  obtain ⟨q₁, hq₁, q₂, hq₂, hne, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [D, mem_product, mem_range] at hq₁ hq₂
  simp only [f] at hf
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (q₁.1 : ℤ) - q₂.1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = (q₁.2 : ℤ) - q₂.2 := ⟨_, rfl⟩
  have hXY : (Y : ZMod p) + X * t = 0 := by
    rw [hX, hY]; push_cast; linear_combination hf
  have hne' : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    exact Prod.ext (by omega) (by omega)
  have hXb : X ^ 2 ≤ (T : ℤ) ^ 2 := by
    nlinarith [(by omega : (-(T : ℤ)) ≤ X), (by omega : X ≤ T)]
  have hYb : Y ^ 2 ≤ (T : ℤ) ^ 2 := by
    nlinarith [(by omega : (-(T : ℤ)) ≤ Y), (by omega : Y ≤ T)]
  have hTT' : (T : ℤ) ^ 2 ≤ p := by
    have : ((T * T : ℕ) : ℤ) ≤ p := by exact_mod_cast hTT
    push_cast at this; nlinarith
  have hpsi : psi t ht (⟨Y, X⟩ : ℤ√(-2)) = 0 := by
    rw [psi_apply t ht]; simpa using hXY
  have hdet : ((⟨Y, X⟩ : ℤ√(-2)).norm : ZMod p) = 0 := by
    rw [← psi_mul_psi' t ht, hpsi, zero_mul]
  have hdvd : (p : ℤ) ∣ (⟨Y, X⟩ : ℤ√(-2)).norm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hdet
  obtain ⟨m, hm⟩ := hdvd
  have hnorm : (⟨Y, X⟩ : ℤ√(-2)).norm = Y ^ 2 + 2 * X ^ 2 := norm_z2 _
  rw [hnorm] at hm
  have hpos : 0 < Y ^ 2 + 2 * X ^ 2 := by
    rcases hne' with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg Y]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg X]
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hm_pos : 0 < m := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hpz.le hcon
    linarith
  have hm_le : m ≤ 3 := by
    by_contra hcon
    push Not at hcon
    have h4 : (4 : ℤ) ≤ m := by omega
    have := mul_le_mul_of_nonneg_left h4 hpz.le
    linarith
  have hm3 : m = 3 → False := by
    intro h3
    subst h3
    have hX2 : X ^ 2 = (T : ℤ) ^ 2 := by linarith
    have hTpp : (T : ℤ) ^ 2 = p := by linarith
    have hTN : T * T = p := by
      have : ((T * T : ℕ) : ℤ) = p := by push_cast; linarith
      exact_mod_cast this
    have := (Nat.prime_mul_iff).1 (hTN ▸ hp.out)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Nat.not_prime_one (h2 ▸ h1)
  have hm3' : m ≠ 3 := hm3
  have hcases : m = 1 ∨ m = 2 := by omega
  rcases hcases with rfl | rfl
  · exact ⟨⟨Y, X⟩, by rw [hnorm]; linarith, hpsi⟩
  · have hYeven : Y % 2 = 0 := by
      rcases sq_mod4 Y with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact a2
      · exfalso; omega
    obtain ⟨Y₁, hY₁⟩ : ∃ Y₁, Y = 2 * Y₁ := ⟨Y / 2, by omega⟩
    refine ⟨⟨X, -Y₁⟩, ?_, ?_⟩
    · rw [norm_z2]; simp only
      rw [hY₁] at hm
      nlinarith [hm]
    · rw [psi_apply t ht]
      simp only [Int.cast_neg]
      have h2 : (2 : ZMod p) * ((X : ZMod p) + -(Y₁ : ZMod p) * t) = 0 := by
        have hY2 : (Y : ZMod p) = 2 * (Y₁ : ZMod p) := by rw [hY₁]; push_cast; ring
        rw [hY2] at hXY
        linear_combination (-t) * hXY + (X : ZMod p) * ht
      exact (mul_eq_zero.1 h2).resolve_left (two_ne_zero_zmod' hp2)

end Split

lemma mul_star_eq_norm (z : ℤ√(-2)) : z * star z = ⟨z.norm, 0⟩ := by
  apply Zsqrtd.ext
  · simp [Zsqrtd.re_mul, norm_z2]; ring
  · simp [Zsqrtd.im_mul]; ring

lemma z2_norm_ne_zero {c : ℤ√(-2)} (hc : c ≠ 0) : c.norm ≠ 0 :=
  fun h => hc ((Zsqrtd.norm_eq_zero_iff (by norm_num) c).1 h)

lemma z2_mul_cancel {a b c : ℤ√(-2)} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : (a - b) * c = 0 := by rw [sub_mul, h, sub_self]
  have h2 := congrArg Zsqrtd.norm h1
  rw [Zsqrtd.norm_mul] at h2
  have h3 : (a - b).norm = 0 := by
    have : (a - b).norm * c.norm = 0 := by rw [h2]; simp [norm_z2]
    exact (mul_eq_zero.1 this).resolve_right (z2_norm_ne_zero hc)
  exact sub_eq_zero.1 ((Zsqrtd.norm_eq_zero_iff (by norm_num) _).1 h3)

lemma z2_mul_cancel_left {a b c : ℤ√(-2)} (hc : c ≠ 0) (h : c * a = c * b) : a = b :=
  z2_mul_cancel hc (by rw [mul_comm a c, mul_comm b c]; exact h)

section Split2

variable {p : ℕ} [hp : Fact p.Prime] (t : ZMod p) (ht : t * t = -2)

/-- The elements of `Bq (p n)` in `ker ψ`. -/
def Yp (n : ℕ) : Finset (ℤ√(-2)) := (Bq (p * n)).filter (fun z => psi t ht z = 0)

/-- The elements of `Bq (p n)` in `ker ψ'`. -/
def Ym (n : ℕ) : Finset (ℤ√(-2)) := (Bq (p * n)).filter (fun z => psi' t ht z = 0)

lemma mem_Yp {n : ℕ} {z : ℤ√(-2)} :
    z ∈ Yp t ht n ↔ z.norm = ((p * n : ℕ) : ℤ) ∧ psi t ht z = 0 := by
  rw [Yp, mem_filter, mem_Bq]

lemma mem_Ym {n : ℕ} {z : ℤ√(-2)} :
    z ∈ Ym t ht n ↔ z.norm = ((p * n : ℕ) : ℤ) ∧ psi' t ht z = 0 := by
  rw [Ym, mem_filter, mem_Bq]

lemma card_Yp (hp2 : p ≠ 2) (n : ℕ) : (Yp t ht n).card = (Bq n).card := by
  obtain ⟨π, hπN, hπψ⟩ := exists_pi t ht hp2
  have hpz : ((p : ℤ)) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h] at hπN
    have : ((0 : ℤ√(-2)).norm) = 0 := by simp [norm_z2]
    rw [this] at hπN
    exact hpz hπN.symm
  symm
  refine card_bij (fun w _ => w * π) ?_ ?_ ?_
  · intro w hw
    rw [mem_Bq] at hw
    rw [mem_Yp]
    refine ⟨?_, by rw [map_mul, hπψ, mul_zero]⟩
    rw [Zsqrtd.norm_mul, hw, hπN]; push_cast; ring
  · intro w₁ _ w₂ _ h
    exact z2_mul_cancel hπ0 h
  · intro z hz
    rw [mem_Yp] at hz
    obtain ⟨hzN, hzψ⟩ := hz
    have h1 : psi t ht (z * star π) = 0 := by rw [map_mul, hzψ, zero_mul]
    have h2 : psi' t ht (z * star π) = 0 := by rw [map_mul, psi'_star, hπψ, mul_zero]
    obtain ⟨⟨c₀, h₀⟩, ⟨c₁, h₁⟩⟩ := (psi_psi'_zero_iff t ht hp2 _).1 ⟨h1, h2⟩
    have hw : z * star π = (⟨(p : ℤ), 0⟩ : ℤ√(-2)) * ⟨c₀, c₁⟩ := by
      apply Zsqrtd.ext
      · rw [h₀]; simp [Zsqrtd.re_mul]
      · rw [h₁]; simp [Zsqrtd.im_mul]
    have hπs : π * star π = (⟨(p : ℤ), 0⟩ : ℤ√(-2)) := by rw [mul_star_eq_norm, hπN]
    have hpz' : (⟨(p : ℤ), 0⟩ : ℤ√(-2)) ≠ 0 := by
      intro h
      have := congrArg Zsqrtd.re h
      exact hpz this
    have hzw : z = (⟨c₀, c₁⟩ : ℤ√(-2)) * π := by
      apply z2_mul_cancel_left hpz'
      calc (⟨(p : ℤ), 0⟩ : ℤ√(-2)) * z = z * (π * star π) := by rw [hπs]; exact mul_comm _ _
        _ = (z * star π) * π := by ring
        _ = (⟨(p : ℤ), 0⟩ : ℤ√(-2)) * ((⟨c₀, c₁⟩ : ℤ√(-2)) * π) := by rw [hw]; ring
    refine ⟨⟨c₀, c₁⟩, ?_, hzw.symm⟩
    rw [mem_Bq]
    have e := congrArg Zsqrtd.norm hzw
    rw [Zsqrtd.norm_mul, hπN] at e
    rw [hzN] at e
    push_cast at e
    have : (n : ℤ) * p = (⟨c₀, c₁⟩ : ℤ√(-2)).norm * p := by linarith
    exact (mul_right_cancel₀ hpz this).symm

lemma card_Ym (hp2 : p ≠ 2) (n : ℕ) : (Ym t ht n).card = (Yp t ht n).card := by
  refine card_bij (fun z _ => star z) ?_ ?_ ?_
  · intro z hz
    rw [mem_Ym] at hz
    rw [mem_Yp]
    refine ⟨?_, by rw [psi_star t ht, hz.2]⟩
    rw [norm_z2] at hz ⊢
    simpa using hz.1
  · intro z₁ _ z₂ _ h
    simpa using congrArg star h
  · intro z hz
    rw [mem_Yp] at hz
    refine ⟨star z, ?_, by simp⟩
    rw [mem_Ym]
    refine ⟨?_, by rw [psi'_star t ht, hz.2]⟩
    rw [norm_z2] at hz ⊢
    simpa using hz.1
  
/-- The Hecke recursion at a split prime. -/
theorem card_Bq_split (t : ZMod p) (ht : t * t = -2) (hp2 : p ≠ 2) (n : ℕ) :
    (Bq (p * n)).card + (Wb p n).card = 2 * (Bq n).card := by
  have hunion : Bq (p * n) = Yp t ht n ∪ Ym t ht n := by
    ext z
    constructor
    · intro hz
      have hzN := mem_Bq.1 hz
      have h0 : psi t ht z * psi' t ht z = 0 := by
        rw [psi_mul_psi' t ht, hzN]; push_cast; simp
      rcases mul_eq_zero.1 h0 with h | h
      · exact mem_union_left _ (mem_Yp t ht |>.2 ⟨hzN, h⟩)
      · exact mem_union_right _ (mem_Ym t ht |>.2 ⟨hzN, h⟩)
    · intro hz
      rcases mem_union.1 hz with h | h
      · exact mem_Bq.2 ((mem_Yp t ht).1 h).1
      · exact mem_Bq.2 ((mem_Ym t ht).1 h).1
  have hinter : Yp t ht n ∩ Ym t ht n = Wb p n := by
    ext z
    rw [mem_inter, mem_Yp t ht, mem_Ym t ht, mem_Wb]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩
      exact ⟨h1, (psi_psi'_zero_iff t ht hp2 z).1 ⟨h2, h3⟩⟩
    · rintro ⟨h1, h2⟩
      have := (psi_psi'_zero_iff t ht hp2 z).2 h2
      exact ⟨⟨h1, this.1⟩, ⟨h1, this.2⟩⟩
  have := card_union_add_card_inter (Yp t ht n) (Ym t ht n)
  rw [← hunion, hinter, card_Ym t ht hp2, card_Yp t ht hp2] at this
  omega

end Split2

end

end Goldbach.Parity
