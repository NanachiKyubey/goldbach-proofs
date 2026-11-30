import Mathlib

open Finset

/-!
# Premise 1/3 of the cut `L-quadratic-primes-cut-0764ef2cc282b9761015a627`

The first conjunct is the elementary cube-root sandwich for `x6 n = ⌊(4 n²)^(1/3)⌋ + 1`.
The second conjunct is a termwise injection: every window point `k` counted on the left, with
`p = (4 k² + 1).minFac` and prime cofactor `q = (4 k² + 1) / p`, contributes the triple `(p, k, n)`
on the right, and there the Möbius divisor sum collapses to `1` because `q` is prime and
`x6 n < 2 x6 n < p < q`, so that `q` is coprime to `primorial (x6 n)`.  The map `(n, k) ↦ (p, k, n)`
is injective, and every term of the right-hand side is a square, hence nonnegative.
-/

namespace Conjectures.Cuts.Task22d76832486e72da8ca0103d_aux

def val (k : ℕ) : ℕ := 4 * k ^ 2 + 1

def X6 (n : ℕ) : ℕ := Nat.nthRoot 3 (4 * n ^ 2) + 1

def X7 (n : ℕ) : ℕ := n / Nat.log 2 (2 + n) ^ 2

def good (n k : ℕ) : Prop :=
  let p := (val k).minFac
  let q := val k / p
  2 * X6 n < p ∧ p < q ∧ q.Prime ∧ X7 n < q - p

instance instDecidableGood (n k : ℕ) : Decidable (good n k) := by
  unfold good
  infer_instance

def S (n : ℕ) : Finset ℕ := (Ioc (n / 2) n).filter (fun k => good n k)

def cond (p k n : ℕ) : Prop :=
  k ∈ Ioc (n / 2) n ∧ p ∣ val k ∧ 2 * X6 n < p ∧ p < val k / p ∧ X7 n < val k / p - p

instance instDecidableCond (p k n : ℕ) : Decidable (cond p k n) := by
  unfold cond
  infer_instance

def w (p k n : ℕ) : ℝ :=
  (∑ d ∈ (primorial (X6 n)).divisors with d ∣ val k / p, (ArithmeticFunction.moebius d : ℝ)) ^ 2

lemma cube_bounds (n : ℕ) : (X6 n - 1) ^ 3 < val n ∧ val n ≤ (X6 n) ^ 3 := by
  have h1 : Nat.nthRoot 3 (4 * n ^ 2) ^ 3 ≤ 4 * n ^ 2 :=
    Nat.pow_nthRoot_le (Or.inl (by decide))
  have h2 : 4 * n ^ 2 < (Nat.nthRoot 3 (4 * n ^ 2) + 1) ^ 3 :=
    Nat.lt_pow_nthRoot_add_one (by decide) (4 * n ^ 2)
  have h3 : X6 n - 1 = Nat.nthRoot 3 (4 * n ^ 2) := by unfold X6; omega
  have h4 : X6 n = Nat.nthRoot 3 (4 * n ^ 2) + 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [h3]; unfold val; omega
  · rw [h4]; unfold val; omega

lemma w_nonneg (p k n : ℕ) : 0 ≤ w p k n := by
  unfold w
  positivity

lemma filter_divisors_prime (W q : ℕ) (hq : q.Prime) (hW : W ≠ 0) (hn : ¬ q ∣ W) :
    W.divisors.filter (fun d => d ∣ q) = {1} := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_singleton]
  constructor
  · rintro ⟨⟨hdW, _⟩, hdq⟩
    rcases (Nat.dvd_prime hq).mp hdq with rfl | rfl
    · rfl
    · exact absurd hdW hn
  · rintro rfl
    exact ⟨⟨one_dvd W, hW⟩, one_dvd q⟩

lemma w_eq_one {p k n : ℕ} (hq : (val k / p).Prime) (hlt : X6 n < val k / p) :
    w p k n = 1 := by
  unfold w
  have hnd : ¬ (val k / p) ∣ primorial (X6 n) := by
    intro h
    have := hq.dvd_primorial_iff.mp h
    omega
  rw [filter_divisors_prime _ _ hq (primorial_ne_zero _) hnd]
  simp

def Tset (x1 : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  ((4 * x1).primesLE).sigma (fun p => (range (2 * x1 + 1)).sigma
    (fun k => (Ioc x1 (2 * x1)).filter (cond p k)))

def w' (t : Σ _ : ℕ, Σ _ : ℕ, ℕ) : ℝ := w t.1 t.2.1 t.2.2

def Fm (z : Σ _ : ℕ, ℕ) : Σ _ : ℕ, Σ _ : ℕ, ℕ := ⟨(val z.2).minFac, ⟨z.2, z.1⟩⟩

lemma w'_nonneg (t : Σ _ : ℕ, Σ _ : ℕ, ℕ) : 0 ≤ w' t := w_nonneg _ _ _

lemma pair_bound (x1 : ℕ) (hx1 : 1 ≤ x1) (n k : ℕ)
    (hn : n ∈ Ioc x1 (2 * x1)) (hk : k ∈ S n) :
    Fm ⟨n, k⟩ ∈ Tset x1 ∧ w' (Fm ⟨n, k⟩) = 1 := by
  have hn' := mem_Ioc.mp hn
  unfold S at hk
  have hk' := mem_filter.mp hk
  have hkk := mem_Ioc.mp hk'.1
  have hg := hk'.2
  simp only [good] at hg
  set p := (val k).minFac
  set q := val k / p
  have hg1 : 2 * X6 n < p := hg.1
  have hg2 : p < q := hg.2.1
  have hg3 : q.Prime := hg.2.2.1
  have hg4 : X7 n < q - p := hg.2.2.2
  have hk2 : 2 ≤ k := by omega
  have hval : 1 < val k := by unfold val; nlinarith
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ val k := Nat.minFac_dvd (val k)
  have hpq : p * q = val k := Nat.mul_div_cancel' hpd
  have hp2 : 2 ≤ p := hp.two_le
  have hpp : p * p < val k := by
    have h := (Nat.mul_lt_mul_left (by omega : 0 < p)).mpr hg2
    omega
  have hkle : k ≤ 2 * x1 := by omega
  have hk2 : k ^ 2 ≤ (2 * x1) ^ 2 := Nat.pow_le_pow_left hkle 2
  have hval2 : val k ≤ 16 * x1 ^ 2 + 1 := by
    unfold val
    nlinarith
  have hpp2 : p * p ≤ 16 * x1 ^ 2 := by omega
  have hple : p ≤ 4 * x1 := by
    by_contra h
    have hlt : 4 * x1 < p := Nat.lt_of_not_ge h
    have hmul : (4 * x1 + 1) * (4 * x1 + 1) ≤ p * p :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hFm : Fm ⟨n, k⟩ = (⟨p, ⟨k, n⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) := rfl
  have hmem : Fm ⟨n, k⟩ ∈ Tset x1 := by
    rw [hFm]
    refine mem_sigma.mpr ⟨?_, mem_sigma.mpr ⟨?_, mem_filter.mpr ⟨hn, ?_⟩⟩⟩
    · exact Nat.mem_primesLE.mpr ⟨hple, hp⟩
    · simp only [mem_range]
      omega
    · exact ⟨mem_Ioc.mpr hkk, hpd, hg1, hg2, hg4⟩
  refine ⟨hmem, ?_⟩
  have hqlt : X6 n < q := by omega
  rw [hFm]
  exact w_eq_one hg3 hqlt

lemma main (x1 : ℕ) (hx1 : 1 ≤ x1) :
    (∑ n ∈ Ioc x1 (2 * x1), ((S n).card : ℝ)) ≤ ∑ t ∈ Tset x1, w' t := by
  have hL : (∑ n ∈ Ioc x1 (2 * x1), ((S n).card : ℝ)) =
      ∑ z ∈ (Ioc x1 (2 * x1)).sigma S, (1 : ℝ) := by
    rw [sum_sigma]
    refine sum_congr rfl fun n _ => ?_
    have : ((S n).card : ℝ) = ∑ _k ∈ S n, (1 : ℝ) := by
      rw [card_eq_sum_ones]
      simp
    exact this
  have hstep : (∑ z ∈ (Ioc x1 (2 * x1)).sigma S, (1 : ℝ)) =
      ∑ z ∈ (Ioc x1 (2 * x1)).sigma S, w' (Fm z) := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨n, k⟩ := z
    have hz' : n ∈ Ioc x1 (2 * x1) ∧ k ∈ S n := mem_sigma.mp hz
    exact ((pair_bound x1 hx1 n k hz'.1 hz'.2).2).symm
  have hinj : Set.InjOn Fm ((Ioc x1 (2 * x1)).sigma S : Set _) := by
    intro a _ b _ hab
    have h1 : a.2 = b.2 := congrArg (fun t : Σ _ : ℕ, Σ _ : ℕ, ℕ => t.2.1) hab
    have h2 : a.1 = b.1 := congrArg (fun t : Σ _ : ℕ, Σ _ : ℕ, ℕ => t.2.2) hab
    exact Sigma.ext h2 (heq_of_eq h1)
  rw [hL, hstep, ← sum_image (f := w') (g := Fm) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    obtain ⟨n, k⟩ := z
    have hz' : n ∈ Ioc x1 (2 * x1) ∧ k ∈ S n := mem_sigma.mp hz
    exact (pair_bound x1 hx1 n k hz'.1 hz'.2).1
  · intro t _ _
    exact w'_nonneg t

end Conjectures.Cuts.Task22d76832486e72da8ca0103d_aux

theorem Conjectures.Cuts.Task22d76832486e72da8ca0103d :
∀ (x1 : ℕ),   (1 : ℕ) ≤ x1 →     have x3 : Finset ℕ := Finset.Ioc x1 ((2 : ℕ) * x1);     have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => Finset.Ioc (x4 / (2 : ℕ)) x4;     have x5 : ℕ → ℕ := fun (x5 : ℕ) => (4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ);     have x6 : ℕ → ℕ := fun (x6 : ℕ) => Nat.nthRoot (3 : ℕ) ((4 : ℕ) * x6 ^ (2 : ℕ)) + (1 : ℕ);     have x7 : ℕ → ℕ := fun (x7 : ℕ) => x7 / Nat.log (2 : ℕ) ((2 : ℕ) + x7) ^ (2 : ℕ);     have x8 : ℕ → ℝ := fun (x8 : ℕ) =>       ↑{x9 ∈ x4 x8 |             have x10 : ℕ := (x5 x9).minFac;             have x11 : ℕ := x5 x9 / x10;             (2 : ℕ) * x6 x8 < x10 ∧ x10 < x11 ∧ Nat.Prime x11 ∧ x7 x8 < x11 - x10}.card;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => (∑ x11 ∈ (primorial x9).divisors with x11 ∣ x10, ↑(ArithmeticFunction.moebius x11)) ^ (2 : ℕ);     have x10 : ℝ :=       ∑ x10 ∈ ((4 : ℕ) * x1).primesLE,         ∑ x11 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)),           have x12 : ℕ := x5 x11 / x10;           ∑ x13 ∈ x3 with x11 ∈ x4 x13 ∧ x10 ∣ x5 x11 ∧ (2 : ℕ) * x6 x13 < x10 ∧ x10 < x12 ∧ x7 x13 < x12 - x10, x9 (x6 x13) x12;     (∀ x11 ∈ x3, (x6 x11 - (1 : ℕ)) ^ (3 : ℕ) < x5 x11 ∧ x5 x11 ≤ x6 x11 ^ (3 : ℕ)) ∧ ∑ x11 ∈ x3, x8 x11 ≤ x10 := by
  intro x1 hx1
  dsimp only
  refine ⟨fun n _ => Conjectures.Cuts.Task22d76832486e72da8ca0103d_aux.cube_bounds n, ?_⟩
  have h := Conjectures.Cuts.Task22d76832486e72da8ca0103d_aux.main x1 hx1
  unfold Conjectures.Cuts.Task22d76832486e72da8ca0103d_aux.Tset at h
  simp only [sum_sigma] at h
  exact h
