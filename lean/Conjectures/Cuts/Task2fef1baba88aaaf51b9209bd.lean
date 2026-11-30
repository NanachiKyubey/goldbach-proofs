import Mathlib
import Conjectures.Goldbach.Type2FixedTargetReciprocalError

open Finset GoldbachTransitionSquare DyadicMixedB4Fourier

namespace GoldbachB33Packets

noncomputable section

def centralEnd (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/3:ℝ)⌋₊

def primePast (K b : ℕ) : ℝ := if K<b then primeWeight b else 0

def packetCoeff (U L B p a : ℕ) : ℂ :=
  if L<a ∧ a≤B ∧ U<p then ((lowMoebiusWeight U a * Real.log p : ℝ) : ℂ) else 0

def packet (n U L B p : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ range (n/p+1), packetCoeff U L B p a * mode (a:ℤ) t

def packetPair (n U L B L' B' p : ℕ) (t : ℝ) : ℂ :=
  packet n U L B p t * packet n U L' B' p t

def primesAbove (n K : ℕ) : Finset ℕ := (Icc 1 n).filter fun p => p.Prime ∧ K<p

theorem hyperbola_comm {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n/a), f a p) =
      ∑ p ∈ Icc 1 n, ∑ a ∈ Icc 1 (n/p), f a p := by
  classical
  have hside (a : ℕ) (ha : a∈Icc 1 n) :
      Icc 1 (n/a) = (Icc 1 n).filter (fun p => a*p≤n) := by
    ext p
    simp only [mem_Icc,mem_filter]
    have apos : 0<a := (mem_Icc.mp ha).1
    constructor
    · rintro ⟨h0,h1⟩
      have hp := (Nat.le_div_iff_mul_le apos).mp h1
      exact ⟨⟨h0,h1.trans (Nat.div_le_self n a)⟩,by simpa only [mul_comm] using hp⟩
    · rintro ⟨⟨h0,_⟩,h1⟩
      exact ⟨h0,(Nat.le_div_iff_mul_le apos).mpr (by simpa [mul_comm] using h1)⟩
  calc
    _ = ∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 n, if a*p≤n then f a p else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [hside a ha,sum_filter]
    _ = ∑ p ∈ Icc 1 n, ∑ a ∈ Icc 1 n, if a*p≤n then f a p else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      rw [hside p hp,sum_filter]
      exact sum_congr rfl fun a _ => by rw [mul_comm a p]

theorem phase_mode_nat (a p : ℕ) (t : ℝ) :
    phase ((a:ℝ)*(p:ℝ)*t) = mode (a:ℤ) ((p:ℝ)*t) := by
  unfold phase mode frequency
  push_cast
  congr 1
  ring

theorem phase_mode_neg (n : ℕ) (t : ℝ) : phase (-(n:ℝ)*t) = mode (-(n:ℤ)) t := by
  unfold phase mode frequency
  push_cast
  congr 1
  ring

theorem range_eq_zero_Icc (n : ℕ) : range (n+1) = insert 0 (Icc 1 n) := by
  ext m
  simp only [mem_range,mem_insert,mem_Icc]
  omega

theorem trimmed_packet_sum (n U L B K : ℕ) (t : ℝ) :
    fourierSum n (band U L B (primePast K)) t =
      ∑ p ∈ primesAbove n K, packet n U L B p ((p:ℝ)*t) := by
  classical
  let f (a p : ℕ) : ℂ := if L<a ∧ a≤B ∧ U<p then
    ((lowMoebiusWeight U a * primePast K p : ℝ):ℂ)*phase ((a:ℝ)*(p:ℝ)*t) else 0
  have hf (m : ℕ) : ((band U L B (primePast K) m:ℝ):ℂ)*phase ((m:ℝ)*t) =
      ∑ a ∈ m.divisors, f a (m/a) := by
    unfold band
    rw [Complex.ofReal_sum,sum_mul,sum_filter]
    refine sum_congr rfl fun a ha => ?_
    have hNat : a*(m/a) = m := by
      rw [mul_comm]
      exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha)
    have hReal : (a:ℝ)*((m/a:ℕ):ℝ) = m := by exact_mod_cast hNat
    by_cases h : L < a ∧ a≤B ∧ U < m/a
    · simp only [f,ite_eq_left h,hReal]
    · simp only [f,ite_eq_right h]
  have hz : band U L B (primePast K) 0=0 := by simp [band]
  have group (p : ℕ) : (∑ a ∈ Icc 1 (n/p), f a p) =
      if p.Prime ∧ K<p then packet n U L B p ((p:ℝ)*t) else 0 := by
    by_cases hp : p.Prime ∧ K<p
    · rw [ite_eq_left hp,packet,range_eq_zero_Icc,sum_insert (by simp)]
      have hzero : packetCoeff U L B p 0=0 := by simp [packetCoeff]
      rw [hzero,zero_mul,zero_add]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : L<a ∧ a≤B ∧ U<p
      · simp only [f,packetCoeff,ite_eq_left h,primePast,ite_eq_left hp.2,primeWeight,ite_eq_left hp.1]
        rw [phase_mode_nat]
      · simp only [f,packetCoeff,ite_eq_right h,zero_mul]
    · rw [ite_eq_right hp]
      have hweight : primePast K p=0 := by
        classical
        by_cases h : K<p
        · have h' : ¬p.Prime := fun hp' => hp ⟨hp',h⟩
          simp [primePast,primeWeight,h,h']
        · simp [primePast,h]
      refine sum_eq_zero fun a _ => ?_
      simp [f,hweight]
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, f a (m/a) := by
      unfold fourierSum
      rw [range_eq_zero_Icc,sum_insert (by simp),hz,Complex.ofReal_zero,zero_mul,zero_add]
      exact sum_congr rfl fun m _ => hf m
    _ = ∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n/a), f a p := finite_divisor_hyperbola n f
    _ = ∑ p ∈ Icc 1 n, ∑ a ∈ Icc 1 (n/p), f a p := hyperbola_comm n f
    _ = ∑ p ∈ Icc 1 n, if p.Prime ∧ K<p then packet n U L B p ((p:ℝ)*t) else 0 := by
      exact sum_congr rfl fun p _ => group p
    _ = _ := (sum_filter ..).symm



private theorem primePast_eq (K : ℕ) : primePast K =
    fun p : ℕ => if p.Prime ∧ K < p then Real.log (p:ℝ) else 0 := by
  funext p
  by_cases hp : p.Prime <;> by_cases hk : K < p <;> simp [primePast,primeWeight,hp,hk]

def row (n p : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ range (n/p+1),
    (if cutoffB n < a ∧ a ≤ centralEnd n ∧ cutoffU n < p then
      ((lowMoebiusWeight (cutoffU n) a*Real.log (p:ℝ):ℝ):ℂ) else 0) *
      phase ((a:ℝ)*(p:ℝ)*t)

private theorem row_eq (n p : ℕ) (t : ℝ) : row n p t =
    packet n (cutoffU n) (cutoffB n) (centralEnd n) p ((p:ℝ)*t) := by
  unfold row packet
  exact sum_congr rfl fun a _ => by rw [phase_mode_nat]; rfl

end

end GoldbachB33Packets

open GoldbachB33Packets

theorem Conjectures.Cuts.Task2fef1baba88aaaf51b9209bd :
  (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => ∑ x5 ∈ x4.divisors with x2 x3 (1 / 16 : ℝ) < x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℝ); have x4 : ℕ → (ℕ → ℝ) → ℕ → ℝ := fun (x4 : ℕ) (x5 : ℕ → ℝ) (x6 : ℕ) => ∑ x7 ∈ x6.divisors with x2 x4 (1 / 3 : ℝ) < x7 ∧ x7 ≤ x2 x4 (2 / 3 : ℝ) ∧ x2 x4 (1 / 16 : ℝ) < x6 / x7, x3 x4 x7 * x5 (x6 / x7); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => if Nat.Prime x6 ∧ x2 x5 (1 / 4 : ℝ) < x6 then Real.log (↑x6 : ℝ) else (0 : ℝ); have x6 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℕ → ℝ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)), (↑(x7 x9) : ℂ) * x1 ((↑x9 : ℝ) * x8); have x7 : ℕ → Finset ℕ := fun (x7 : ℕ) => {x8 ∈ Finset.Icc (1 : ℕ) x7 | Nat.Prime x8 ∧ x2 x7 (1 / 4 : ℝ) < x8}; have x8 : ℕ → ℕ → ℝ → ℂ := fun (x8 x9 : ℕ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x8 / x9 + (1 : ℕ)), (if x2 x8 (1 / 3 : ℝ) < x11 ∧ x11 ≤ x2 x8 (2 / 3 : ℝ) ∧ x2 x8 (1 / 16 : ℝ) < x9 then (↑(x3 x8 x11 * Real.log (↑x9 : ℝ)) : ℂ) else (0 : ℂ)) * x1 ((↑x11 : ℝ) * (↑x9 : ℝ) * x10); have x9 : ℕ → ℝ → ℂ := fun (x9 : ℕ) (x10 : ℝ) => ∑ x11 ∈ x7 x9, x8 x9 x11 x10; ∀ (x10 : ℕ), (1 : ℕ) ≤ x10 → ∀ (x12 : ℝ), x6 x10 (x4 x10 (x5 x10)) x12 = x9 x10 x12) := by
  dsimp only
  intro n _ t
  have h := trimmed_packet_sum n (cutoffU n) (cutoffB n) (centralEnd n) (cutoffL n) t
  rw [primePast_eq] at h
  rw [show (∑ p ∈ primesAbove n (cutoffL n),
    packet n (cutoffU n) (cutoffB n) (centralEnd n) p ((p:ℝ)*t)) =
      ∑ p ∈ primesAbove n (cutoffL n), row n p t by
        exact sum_congr rfl fun p _ => (row_eq n p t).symm] at h
  exact h
