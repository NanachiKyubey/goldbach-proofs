import GoldbachBridge.RankSevenCrossingArithmetic
import GoldbachBridge.AdverseSingularScale

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Ordered seven-prime products in the crossing region up to a multiplicative width of `2^J`. -/
def InRankSevenCrossing (J m : ℕ) : Prop :=
  ∃ a b c w x y z : ℕ, (∀ n ∈ [a,b,c,w,x,y,z], Nat.Prime n) ∧
    [a,b,c,w,x,y,z].Nodup ∧ a ≤ b ∧ b ≤ c ∧ c ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧
    a*b*c*(w*x*y*z) = m ∧ (a*b*c*w)*y ≤ x*z ∧ x*y ≤ 2^J*z

/-- The per-cofactor weight used in the reflected sum `rankSevenPositiveMass`. -/
noncomputable def rankSevenPositiveWeight (Y m : ℕ) : ℝ :=
  if m.primeFactors.card = 7 then
    max (squareRootCompositeTest Y (primorial ⌊Real.log Y/(Real.log (Real.log Y))^2⌋₊) m) 0
  else 0

/-- The compact lower cutoff, expressed in logarithms of the central target. -/
noncomputable def crossingRoughPrimes (Y : ℕ) : Finset ℕ :=
  (Nat.primesLE Y).filter (fun p : ℕ => Real.log Y ≤ (10^8 : ℝ)*Real.log p)

private theorem positive_weight_compact {Y m : ℕ} (hpos : 0 < rankSevenPositiveWeight Y m) :
    rankSevenPositiveWeight Y m = divisorFunctional m (fun t => rootWeight 2 (t / Real.log m)) ∧
    ∀ p ∈ m.primeFactors, (2:ℝ)/10^8 * Real.log m ≤ Real.log p := by
  by_cases hr : m.primeFactors.card = 7
  · simp only [rankSevenPositiveWeight, if_pos hr] at hpos ⊢
    unfold squareRootCompositeTest at hpos ⊢
    dsimp only at hpos ⊢
    split at hpos
    · rename_i hgate
      rw [if_pos hgate]
      have hc := hgate.2.2.resolve_left (by rintro ⟨hbad,_⟩; omega)
      exact ⟨max_eq_left ((lt_max_iff.mp hpos).resolve_right (lt_irrefl _)).le,
        fun p hp => (hc.2 p hp).1⟩
    · simp at hpos
  · simp [rankSevenPositiveWeight, hr] at hpos

private theorem dyadic_cover {u z J : ℕ} (hlo : z < u) (hhi : u ≤ 2^J*z) :
    ∃ j < J, 2^j*z ≤ u ∧ u ≤ 2*2^j*z := by
  induction J with
  | zero => simp at hhi; omega
  | succ k ih =>
    by_cases hk : u ≤ 2^k*z
    · obtain ⟨j,hj,hl,hu⟩ := ih hk
      exact ⟨j,hj.trans k.lt_succ_self,hl,hu⟩
    · exact ⟨k,k.lt_succ_self,(lt_of_not_ge hk).le,by
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hhi⟩

/-- A positive central cofactor in the crossing region has a small weight and admits a
dyadic factorization over the target's rough primes. Both conclusions use the same target. -/
theorem rank_seven_crossing_support {Y J m : ℕ} (hY : 12 ≤ Y) (hm : m ∈ central Y)
    (hcross : InRankSevenCrossing J m) (hpos : 0 < rankSevenPositiveWeight Y m) :
    rankSevenPositiveWeight Y m ≤ 64*(J:ℝ)/Real.log Y ∧
    ∃ (j : ℕ) (f : Fin 5 → ℕ) (y z : ℕ), j < J ∧
      (∀ i, f i ∈ crossingRoughPrimes Y) ∧ y ∈ crossingRoughPrimes Y ∧
      z ∈ crossingRoughPrimes Y ∧ (∏ i, f i)*y*z = m ∧
      (2:ℝ)^j*z ≤ (f 4:ℝ)*y ∧ (f 4:ℝ)*y ≤ 2*(2:ℝ)^j*z := by
  obtain ⟨a,b,c,w,x,y,z,hp,hd,hab,hbc,hcw,hwx,hxy,hyz,hprod,hsep,hband⟩ := hcross
  obtain ⟨hweight,hcompact⟩ := positive_weight_compact hpos
  have hmY := (central_reflect Y m hm).1
  have hthird : Y ≤ 3*m := (mem_filter.mp hm).2.1
  have hm3 : 3 ≤ m := by omega
  have hLY : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hLm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlogs : Real.log Y ≤ 2*Real.log m := by
    have hsq : Y ≤ m^2 := hthird.trans (by simpa [pow_two] using Nat.mul_le_mul_right m hm3)
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < Y) : (0:ℝ) < Y)
      (by exact_mod_cast hsq : (Y:ℝ) ≤ (m:ℝ)^2)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have px := (hp x (by simp)).pos
  have py := (hp y (by simp)).pos
  have pz := (hp z (by simp)).pos
  constructor
  · have hbound := rank_seven_arithmetic_crossing_bound hp hd hab hbc hcw hwx hxy hyz hsep
    dsimp only at hbound
    rw [hprod] at hbound
    have hcast : (x:ℝ)*y ≤ (2:ℝ)^J*z := by exact_mod_cast hband
    have hl := Real.log_le_log (by positivity : 0 < (x:ℝ)*y) hcast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at hl
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hgap : max (Real.log (x:ℝ) + Real.log (y:ℝ) - Real.log (z:ℝ)) 0 ≤ (J:ℝ) :=
      max_le (by linarith only [hl, mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg J : (0:ℝ) ≤ J)])
        (by positivity)
    rw [hweight]
    calc
      _ ≤ _ := hbound
      _ ≤ 32*(J:ℝ)/Real.log m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by norm_num)) hLm.le
      _ ≤ 64*(J:ℝ)/Real.log Y := (div_le_div_iff₀ hLm hLY).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg J : (0:ℝ) ≤ J)])
  · have hstrict : z < x*y := by
      by_contra! h
      have hn := rank_seven_arithmetic_crossing_nonpos hp hd hab hbc hcw hwx hxy hyz hsep h
      dsimp only at hn
      rw [hprod, ← hweight] at hn
      exact (not_le_of_gt hpos) hn
    have rough (t : ℕ) (ht : t ∈ [a,b,c,w,x,y,z]) : t ∈ crossingRoughPrimes Y := by
      have hpf := rank_seven_mem_primeFactors hp t ht
      rw [hprod] at hpf
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors hpf).trans hmY, hp t ht⟩, ?_⟩
      linarith only [hlogs,hcompact t hpf]
    obtain ⟨j,hj,hl,hu⟩ := dyadic_cover hstrict hband
    let f : Fin 5 → ℕ := ![a,b,c,w,x]
    have hmem (i : Fin 5) : f i ∈ [a,b,c,w,x,y,z] := by fin_cases i <;> simp [f]
    refine ⟨j,f,y,z,hj,fun i => rough _ (hmem i),rough y (by simp),rough z (by simp),?_,?_,?_⟩
    · simpa [f, Fin.prod_univ_succ, mul_assoc] using hprod
    · change (2:ℝ)^j*z ≤ (x:ℝ)*y
      exact_mod_cast hl
    · change (x:ℝ)*y ≤ 2*(2:ℝ)^j*z
      exact_mod_cast hu

end GoldbachBridge.RoughReflection
