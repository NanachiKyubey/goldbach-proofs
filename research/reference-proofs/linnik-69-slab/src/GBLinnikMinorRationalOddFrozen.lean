import GBLinnikMinorRationalFrozen
import GBLinnikMinorPrimeSpectrum
import GBLinnikMajorAnalyticCompactOddFrozen
import GBLinnikTableWitness

open Real MeasureTheory Set Finset
namespace GBLinnikMinorRationalCaps
open GBLinnikMGlobPointwise GBLinnikMajorAnalyticCompletedZeros GBLinnikSlabs
open GBLinnikCircle GBLinnikPrimePower GBLinnikPaperInterface GBLinnikFourier
open GBLinnikMajorAnalyticCompactPrimePower (oddPrime)
open GBLinnikMajorAnalyticCompactOddFrozen (oddPrimeLog oddPrime_spectrum)
noncomputable section

theorem prime_two_error {N : ℕ} (hN : 2≤N) (θ : ℝ) :
    ‖oddPrime N θ-primeSpectrum N primeLog θ‖ ≤ Real.log 2 := by
  classical
  rw [oddPrime_spectrum]
  unfold primeSpectrum GBLinnikCircle.spectrum
  rw [← Finset.sum_sub_distrib]
  have he : (∑ n ∈ Ico 1 (N+1),
      (sineCoeff N oddPrimeLog n*wave (n:ℤ) θ - sineCoeff N primeLog n*wave (n:ℤ) θ)) =
      -(sineCoeff N primeLog 2 * wave 2 θ) := by
    rw [Finset.sum_eq_single 2]
    · simp [oddPrimeLog,sineCoeff]
    · intro n _ hn
      simp [oddPrimeLog,sineCoeff,hn]
    · intro h
      exact (h (Finset.mem_Ico.mpr ⟨by decide, by omega⟩)).elim
  rw [he,norm_neg,norm_mul,GBLinnikMajor.wave_norm,mul_one]
  unfold sineCoeff
  have hL : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hp : Nat.Prime 2 := Nat.prime_two
  simp only [primeLog,hp,ite_true,Complex.norm_real]
  change ‖Real.log 2 * Real.sin (π * (2:ℝ)/(N:ℝ))^2‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hL (sq_nonneg _))]
  exact mul_le_of_le_one_right hL (Real.sin_sq_le_one _)

theorem odd_spectrum_discrepancy {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    (hmax : N≤2^143) (θ : ℝ) :
    ‖oddPrime N θ-primeSpectrum N ArithmeticFunction.vonMangoldt θ‖ ≤ 2*√(N:ℝ) := by
  have h2 : 2≤N := (show 2≤(2^13-2)*2^61+4*10^18 by decide).trans hN.le
  have h4 : (4:ℝ) ≤ N := by exact_mod_cast
    (show 4≤(2^13-2)*2^61+4*10^18 by decide).trans hN.le
  have hS : 2≤√(N:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith)
  have hp2 : Real.log 2 ≤ 0.5738*√(N:ℝ) := by linarith [Real.log_two_lt_d9]
  have hA := prime_two_error h2 θ
  have hB := GBLinnikMinorPrimeSpectrum.spectrum_error hN hmax θ
  calc
    _ = ‖(oddPrime N θ-primeSpectrum N primeLog θ) +
      (primeSpectrum N primeLog θ-primeSpectrum N ArithmeticFunction.vonMangoldt θ)‖ := by
        congr 1
        ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

theorem odd_prime_minor_row_frozen (hGRH : rightNonvanishing) {N : ℕ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hsl : slab N≤139)
    {r : Row} (hr : r∈rows) (hlo : r.lo≤N) (hhi : N≤r.hi) {θ : ℝ}
    (hθ : θ∈Ioc (-((r.D:ℝ)/(N:ℝ))) (1-(r.D:ℝ)/(N:ℝ)))
    (hminor : θ∉LinnikMajorIndex.major r.q ((r.D:ℝ)/(N:ℝ))) :
    ‖oddPrime N θ‖^2/(2*E2 N) ≤ ((8000/7576:ℚ)^2*r.oldS2 : ℚ) := by
  have hmax : N≤2^143 := (GBLinnikMGlobPointwise.N_lt_of_dyadic_log hsl).le
  have hg := good_of_mem hr
  have hQ : 0<(r.q:ℝ) := by exact_mod_cast hg.2.2.1
  have hD : 16≤(r.D:ℝ) := by exact_mod_cast hg.2.2.2.1
  have hM : θ∉LinnikMajorIndex.major ⌊(r.q:ℝ)⌋₊ ((r.D:ℝ)/(N:ℝ)) := by
    simpa only [Nat.floor_natCast] using hminor
  have hΛ := GBLinnikMinorFullSpectrum.tapered_minor hGRH hN hmax hQ hD
    (row_disjoint hr hlo) hθ hM
  have hp := odd_spectrum_discrepancy hN hmax θ
  have ht := norm_add_le (oddPrime N θ-primeSpectrum N ArithmeticFunction.vonMangoldt θ)
    (primeSpectrum N ArithmeticFunction.vonMangoldt θ)
  rw [sub_add_cancel] at ht
  apply square_from_amplitude hN hg hlo hhi
  exact ht.trans ((add_le_add hp hΛ).trans ((add_comm _ _).le.trans
    (analytic_amp_row hN hmax hg hlo hhi)))

def Row.cell (r : Row) : GBLinnikTable.Cell := ⟨r.slab,r.lo,r.hi⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem manuscript_cells_match :
    rows.map Row.cell = manuscriptTable.map (fun r => r.cell) := by decide +kernel

theorem row_for_manuscript {t : GBLinnikTableArithmetic.Record} (ht : t∈manuscriptTable) :
    ∃ r ∈ rows, r.cell=t.cell := by
  have h : t.cell∈manuscriptTable.map (fun r => r.cell) := List.mem_map.mpr ⟨t,ht,rfl⟩
  rw [←manuscript_cells_match] at h
  exact List.mem_map.mp h

theorem row_record_same_index {i : ℕ} {r : Row} {t : GBLinnikTableArithmetic.Record}
    (hr : rows[i]? = some r) (ht : manuscriptTable[i]? = some t) : r.cell=t.cell := by
  have h := congrArg (fun s : List GBLinnikTable.Cell => s[i]?) manuscript_cells_match
  simpa only [List.getElem?_map,hr,ht,Option.map_some,Option.some.injEq] using h

#print axioms odd_prime_minor_row_frozen
#print axioms manuscript_cells_match
end
end GBLinnikMinorRationalCaps
