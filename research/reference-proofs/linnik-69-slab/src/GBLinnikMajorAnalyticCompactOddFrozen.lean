import GBLinnikMajorAnalyticCompactPrimePower
import GBLinnikPaperInterface

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactOddFrozen
open GBLinnikCircle GBLinnikPrimePower GBLinnikSigned GBLinnikWeights GBLinnikSlabs
open GBLinnikFrozenAssembly GBLinnikPaperInterface GBLinnikFourier
open GBLinnikMajorAnalyticCompactPrimePower (oddPrime)
noncomputable section

def oddPrimeLog (n : ℕ) : ℝ := if n=2 then 0 else primeLog n

lemma oddPrime_spectrum (N : ℕ) (x : ℝ) : oddPrime N x=primeSpectrum N oddPrimeLog x := by
  unfold oddPrime primeSpectrum GBLinnikCircle.spectrum
  have hRange : Finset.range (N+1) = insert 0 (Ico 1 (N+1)) := by
    ext n
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico]
    omega
  rw [hRange,Finset.sum_insert (by simp)]
  simp only [show ¬(0:ℕ).Prime by decide,false_and,ite_false,zero_add]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h2 : n=2
  · simp [h2,oddPrimeLog,GBLinnikCircle.sineCoeff]
  by_cases hp : n.Prime
  · simp [h2,hp,oddPrimeLog,primeLog,GBLinnikCircle.sineCoeff,
      GBLinnikMajorAnalyticCompactGauss.sineCoeff,vonMangoldt_apply_prime hp,mul_comm]
  · simp [h2,hp,oddPrimeLog,primeLog,GBLinnikCircle.sineCoeff]

lemma shifts_even {L j : ℕ} (v : Fin j → Fin L) : Even (shift v) := by
  unfold shift
  apply even_iff_two_dvd.mpr
  apply Finset.dvd_sum
  intro i _
  exact dvd_pow_self 2 (by omega : ((v i).val+1)≠0)

private lemma prime_of_even {n : ℕ} (h : n.Prime) (he : Even n) : n=2 := by
  by_contra hn
  exact (Nat.not_even_iff_odd.mpr (h.odd_of_ne_two hn)) he

private lemma sin_weight_le (N a b : ℕ) :
    Real.sin (Real.pi*(a:ℝ)/N)^2 * Real.sin (Real.pi*(b:ℝ)/N)^2 ≤ 1 := by
  exact (mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _) (sq_nonneg _) (by norm_num)).trans_eq (by ring)

lemma conv_prime_minus_odd {N M : ℕ} (hM : Even M) :
    0≤conv N M primeLog-conv N M oddPrimeLog ∧ conv N M primeLog-conv N M oddPrimeLog≤1 := by
  let w (n : ℕ) := Real.sin (Real.pi*(n:ℝ)/N)^2
  let e (n : ℕ) := primeLog n*primeLog (M-n)*w n*w (M-n) -
      oddPrimeLog n*oddPrimeLog (M-n)*w n*w (M-n)
  have hcon : conv N M primeLog-conv N M oddPrimeLog = ∑ n ∈ Ico 1 M,e n := by
    unfold conv e w
    rw [← sum_sub_distrib]
  have hp (n : ℕ) (hn : n ∈ Ico 1 M) : 0≤e n ∧ e n ≤ (if n=2 then 1 else 0) := by
    have hnm : n≤M := (Finset.mem_Ico.mp hn).2.le
    by_cases h1 : n.Prime
    · by_cases h2 : (M-n).Prime
      · by_cases ht : n=2
        · subst n
          have he : Even (M-2) := by
            obtain ⟨k,hk⟩ := hM
            exact ⟨k-1,by omega⟩
          have he2 := prime_of_even h2 he
          have hL : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
          have hU : Real.log 2≤1 := Real.log_two_lt_d9.le.trans (by norm_num)
          have hS : 0≤w 2*w 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
          have hP : (Real.log 2)^2≤1 := (pow_le_pow_left₀ hL hU 2).trans_eq (by norm_num)
          have hx : e 2 = (Real.log 2)^2*(w 2*w 2) := by
            unfold e oddPrimeLog
            rw [he2]
            simp only [ite_true,zero_mul,sub_zero,primeLog,Nat.prime_two, Nat.cast_ofNat]
            ring
          rw [hx,if_pos rfl]
          exact ⟨by positivity,(mul_le_mul hP (sin_weight_le N 2 2) hS (by norm_num)).trans_eq (by ring)⟩
        · have ht' : M-n≠2 := by
            intro hc
            have hn' : Even n := by
              obtain ⟨k,hk⟩ := hM
              exact ⟨k-1,by omega⟩
            exact ht (prime_of_even h1 hn')
          simp [e,oddPrimeLog,ht,ht']
      · have hh : primeLog (M-n)=0 := by simp [primeLog,h2]
        have hh' : oddPrimeLog (M-n)=0 := by unfold oddPrimeLog; split <;> simp [hh]
        constructor
        · simp [e,hh,hh']
        · simp only [e,hh,hh',mul_zero,zero_mul,sub_zero]
          split <;> norm_num
    · have hh : primeLog n=0 := by simp [primeLog,h1]
      have hh' : oddPrimeLog n=0 := by unfold oddPrimeLog; split <;> simp [hh]
      constructor
      · simp [e,hh,hh']
      · simp only [e,hh,hh',zero_mul,sub_zero]
        split <;> norm_num
  rw [hcon]
  refine ⟨sum_nonneg (fun n hn => (hp n hn).1),(sum_le_sum (fun n hn => (hp n hn).2)).trans ?_⟩
  rw [Finset.sum_ite_eq']
  split <;> norm_num

lemma moment_prime_minus_odd {N L j : ℕ} (hN : Even N) (hL : 4≤L) :
    0≤moment N L j primeLog-moment N L j oddPrimeLog ∧
      moment N L j primeLog-moment N L j oddPrimeLog≤1 := by
  let wt : (Fin j→Fin L)→ℝ := fun v => ∏ i, weight L (v i)
  let e : (Fin j→Fin L)→ℝ := fun v =>
    if shift v<N then conv N (N-shift v) primeLog-conv N (N-shift v) oddPrimeLog else 0
  have he : moment N L j primeLog-moment N L j oddPrimeLog =
      ∑ v, wt v*e v := by
    unfold moment
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    by_cases ht : shift v<N <;> simp [wt,e,ht,mul_sub]
  have hE (v : Fin j→Fin L) : 0≤e v ∧ e v≤1 := by
    by_cases h : shift v<N
    · obtain ⟨a,ha⟩ := hN
      obtain ⟨b,hb⟩ := shifts_even v
      have he : Even (N-shift v) := ⟨a-b,by omega⟩
      simpa [e,h] using conv_prime_minus_odd (N:=N) he
    · simp [e,h]
  have hW (v : Fin j→Fin L) : 0≤wt v := prod_nonneg (fun i _ => weight_nonneg _ _)
  rw [he]
  refine ⟨sum_nonneg (fun v _ => mul_nonneg (hW v) (hE v).1),?_⟩
  calc
    _ ≤ ∑ v, wt v := sum_le_sum (fun v _ => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hE v).2 (hW v))
    _ = 1 := tuple_weight_sum_one L j hL

theorem weighted_prime_minus_odd {N d : ℕ} (hN : baseN<N)
    (hEven : Even N) (hd : d≤10) :
    |W N d-weighted N d oddPrimeLog|≤58 := by
  rw [← eq_frozen_W,weighted,weighted,← sum_sub_distrib]
  let e (r : ℕ) := moment N (slab N) (12-r) primeLog-moment N (slab N) (12-r) oddPrimeLog
  have hh (r : ℕ) : 0≤e r ∧ e r≤1 := moment_prime_minus_odd hEven ((by decide : 4≤71).trans (minSlab hN))
  simp_rw [← mul_sub]
  change |∑ r ∈ range (d+1),signedCoeff d r*e r|≤58
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun r _ => ?_).trans (coeff_sum_le hd)
  rw [abs_mul,abs_of_nonneg (hh r).1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hh r).2 (abs_nonneg (signedCoeff d r))

theorem frozen_from_actual_odd_integral
    (h : printedGRH → ∀ N : ℕ, baseN<N → Even N → slab N ∈ Finset.Icc 71 139 →
      ∃ d, 7≤d ∧ d≤10 ∧ (1/6750:ℝ) <
        (∫ t in (0:ℝ)..1, (oddPrime N t)^2 *
          shiftedPolynomial d (shiftSpectrum (slab N) t) * wave (-(N:ℤ)) t).re/(2*E2 N)) :
    frozen := by
  apply frozen_from_lower
  intro hG N hN hNeven hSlab
  obtain ⟨d,hd,hD,hA⟩ := h hG N hN hNeven hSlab
  have hp := normalized_margin_implies_raw hN hA
  simp_rw [oddPrime_spectrum] at hp
  rw [weighted_circle N d (hD.trans (by decide))] at hp
  simp only [Complex.ofReal_re] at hp
  have hW := (abs_le.mp (weighted_prime_minus_odd hN hNeven hD)).1
  have hCap : (5220000:ℝ)≤N := by
    have hh : (5220000:ℕ)≤N := (show 5220000≤baseN by decide).trans hN.le
    exact_mod_cast hh
  exact ⟨d,hd,hD,by linarith only [hp,hW,hCap]⟩
end
end GBLinnikMajorAnalyticCompactOddFrozen
#print axioms GBLinnikMajorAnalyticCompactOddFrozen.frozen_from_actual_odd_integral
