import GBLinnikAngularSharedEval
open Finset
namespace GBLinnikAngularSharedGrid
open GBLinnikAngularFiniteRadii

def rawBand (K d q l u : ℕ) : ℕ :=
  ∑ a ∈ (Ico l u).filter (fun a => q.Coprime a), rawGridEnv K d q a

theorem rawBand_join (K d q l m u : ℕ) (hl : l≤m) (hu : m≤u) :
    rawBand K d q l m + rawBand K d q m u = rawBand K d q l u := by
  unfold rawBand
  simp only [sum_filter]
  exact sum_Ico_consecutive _ hl hu

def boundedBand (K d q b i : ℕ) : ℕ :=
  rawBand K d q (min q (b*i)) (min q (b*(i+1)))

theorem band_sum (K d q b n : ℕ) (hb : q≤b*n) (u : ℕ → ℕ)
    (hrow : ∀ i < n, boundedBand K d q b i ≤ u i) :
    rawBand K d q 0 q ≤ ∑ i ∈ range n, u i := by
  have hp (k : ℕ) (hk : k≤n) :
      rawBand K d q 0 (min q (b*k)) ≤ ∑ i ∈ range k, u i := by
    induction k with
    | zero => simp [rawBand]
    | succ k ih =>
      rw [sum_range_succ,←rawBand_join K d q 0 (min q (b*k)) (min q (b*(k+1)))
        (by omega) (min_le_min_left _ (Nat.mul_le_mul_left _ (Nat.le_succ k)))]
      exact add_le_add (ih (by omega)) (hrow k (by omega))
  simpa [min_eq_left hb] using hp n (le_refl n)

def divisor (K q : ℕ) : ℕ := 1000000*(denA K)^12*q.totient^2

/-- Only small raw numerator blocks are evaluated by the kernel. Full q totals
are assembled through exact arithmetic, without computing a whole q at once. -/
theorem charge_of_band (K d q b n : ℕ) (hb : q≤b*n) (u : ℕ → ℕ)
    (hrow : ∀ i < n, boundedBand K d q b i ≤ u i) {U : ℚ}
    (hcap : (∑ i ∈ range n, u i : ℕ) ≤ U*(divisor K q:ℚ)) (hdiv : 0<divisor K q) :
    charge K d q ≤ U := by
  have hcut := band_sum K d q b n hb u hrow
  have hcap' : (rawBand K d q 0 q:ℚ) ≤ U*(divisor K q:ℚ) :=
    ((Nat.cast_le (α:=ℚ)).mpr hcut).trans hcap
  unfold charge divisor at *
  have he : aSet q = (Ico 0 q).filter (fun a => q.Coprime a) := by simp [aSet]
  rw [he]
  push_cast at hcap'
  have hh : (0:ℚ)<1000000*(denA K:ℚ)^12*(q.totient:ℚ)^2 := by exact_mod_cast hdiv
  apply (div_le_iff₀ hh).mpr
  simpa [rawBand] using hcap'


theorem charge_of_scaled_bands (K d q b n : ℕ) (hb : q≤b*n) (u : ℕ → ℚ)
    (hrow : ∀ i < n, (boundedBand K d q b i:ℚ)/(divisor K q:ℚ) ≤ u i)
    (hdiv : 0<divisor K q) :
    charge K d q ≤ ∑ i ∈ range n, u i := by
  have hl : 0<(divisor K q:ℚ) := by exact_mod_cast hdiv
  have hp (k : ℕ) (hk : k≤n) :
      (rawBand K d q 0 (min q (b*k)):ℚ)/(divisor K q:ℚ) ≤ ∑ i ∈ range k, u i := by
    induction k with
    | zero => simp [rawBand]
    | succ k ih =>
      rw [sum_range_succ,←rawBand_join K d q 0 (min q (b*k)) (min q (b*(k+1)))
        (by omega) (min_le_min_left _ (Nat.mul_le_mul_left _ (Nat.le_succ k)))]
      push_cast
      rw [add_div]
      exact add_le_add (ih (by omega)) (hrow k (by omega))
  have hh := hp n (le_refl n)
  rw [min_eq_left hb] at hh
  unfold charge rawBand at *
  simp only [Nat.Ico_zero_eq_range] at hh
  unfold aSet
  have hD : (divisor K q:ℚ) = 1000000*(denA K:ℚ)^12*(q.totient:ℚ)^2 := by
    unfold divisor
    push_cast
    rfl
  rw [hD] at hh
  exact hh
end GBLinnikAngularSharedGrid
