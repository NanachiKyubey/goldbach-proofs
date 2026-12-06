import Goldbach.Linnik4SelbergAuxUpper
import Goldbach.Linnik5SelbergAuxAnalytic
import Goldbach.Linnik5SelbergAuxWeights
import Goldbach.Linnik5SieveMass
import Goldbach.LinnikConstants

/-!
# 4S · Linnik4Selberg: the Selberg Λ² sieve for prime pairs in a class mod 3

Port of `Linnik5Selberg` (module 5S) with the condition `p ≡ r (mod 3)` on the smaller prime.
Fix `ε`, put `δ = min(1/100, ε/1000)`, `z = ⌊N^{1/4-δ}⌋` and `y = N / N^δ`, and apply the three
sieve inputs of K = 5 at the shift `3h`:

* `lk5_selberg_weights` at `3h`: weights on `sieveSupport (3h) z`, form `≤ 1/H_{3h}(z)`;
* `Linnik4Sel.sieve_upper3_of` (`Linnik4SelbergAuxUpper`): the class-restricted Λ² bound
  `siftedPairs3 ≤ ((N-h)/2)·form + K z² √N log² N`;
* `lk5_mass_lower` and `lk5_mass_split` at `3h`: `(1-δ) log z ≤ 2C₂ shiftFactor(3h) H_{3h}(z)`,
  with `shiftFactor (3h) = 2 · shiftFactor3 h`.

The main term is `(N/2)/H ≤ (4+ε/4) · (A/2) N / log² N` with `A = 2C₂ shiftFactor (3h)`, so that
`jtPairs3 ≤ (4 + ε/2) · 2C₂ shiftFactor3 h · N / log² N = (8+ε) C₂ shiftFactor3 h · N / log² N`.
The bookkeeping of the level and the threshold (`params_of`, `final_bound`) is that of K = 5,
applied with `Nr = N/2`. The hypothesis `(r + h) % 3 ≠ 0` of `PairBound3` is not needed.
-/

namespace Goldbach

open Filter Finset Linnik Linnik5 Linnik4
open scoped Classical Topology

noncomputable section

namespace Linnik4Sel

/-- `shiftFactor (3h) = 2 · shiftFactor3 h`: the prime `3` contributes the factor `(3-1)/(3-2)`. -/
lemma shiftFactor_three_mul {h : ℕ} (hh : 0 < h) :
    shiftFactor (3 * h) = 2 * shiftFactor3 h := by
  unfold shiftFactor shiftFactor3
  have hset : (3 * h).primeFactors.filter (2 < ·) =
      insert 3 (h.primeFactors.filter (3 < ·)) := by
    ext p
    simp only [mem_filter, mem_insert, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hp2⟩
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h3 | hh'
      · left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      · by_cases hp3 : p = 3
        · left
          exact hp3
        · right
          exact ⟨⟨hp, hh', hh.ne'⟩, by omega⟩
    · rintro (rfl | ⟨⟨hp, hdvd, _⟩, hp3⟩)
      · exact ⟨⟨Nat.prime_three, dvd_mul_right 3 h, by omega⟩, by norm_num⟩
      · exact ⟨⟨hp, Dvd.dvd.mul_left hdvd 3, by omega⟩, by omega⟩
  rw [hset, prod_insert (by simp)]
  norm_num

end Linnik4Sel

/-- 4S · the class-restricted prime-pair bound `PairBound3 8` from GRH (Selberg Λ² sieve at the
shift `3h`). The weights, the mass lower bound and the coprime split are the K = 5 interfaces. -/
theorem lk4_pair_bound3_of (hlow : lk5_mass_lower) (hsplit : lk5_mass_split)
    (hweights : lk5_selberg_weights) : lk4_pair_bound3 := by
  intro hGRH ε hε
  obtain ⟨K, hK, hup⟩ := Linnik4Sel.sieve_upper3_of hGRH
  have hC₂ : (6601 / 10000 : ℝ) < C₂ := lk_twin_of.2.1
  set δ : ℝ := min (1 / 100) (ε / 1000) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 100 := min_le_left _ _
  have hδε : δ ≤ ε / 1000 := min_le_right _ _
  have hc : (0 : ℝ) < 33 / 200 * ε := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlow δ hδ)
  have hθ : 0 < 1 / 4 - δ := by linarith
  have tS : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 - δ)) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have tL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 3).and
    ((tS.eventually_ge_atTop (max 2 (T₀ : ℝ))).and
      ((tL.eventually_ge_atTop (1 / δ)).and
        (tL.eventually_ge_atTop (256 * (1 + 2 * K) / (33 / 200 * ε * δ ^ 4))))))
  refine ⟨N₀, fun N hN h r hh hhN heven hr _hrh => ?_⟩
  obtain ⟨hN3, hs, hL1, hL2⟩ := hN₀ N hN
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hz1, hzT, hzN, hzy, hy1, hly, hlz, herr⟩ :=
    Linnik5Sel.params_of hδ hδ1 hK hc hN2 hs hL1 hL2
  have h3h : 0 < 3 * h := by omega
  obtain ⟨ξ, hξ1, hξsupp, hξabs, hform⟩ :=
    hweights (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ h3h hz1
  have hsp := hup N h r ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ξ hh hhN hN3 hr hz1 hzN hξ1 hξsupp hξabs
  have hHm := Linnik5Sel.sieveMass_pos (h := 3 * h) hz1
  have hsf := Linnik5Sel.shiftFactor_ge_one (3 * h)
  have hm1 := hT₀ ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ hzT
  have hm2 := hsplit (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ h3h (heven.mul_left 3)
  have hmass : (1 - δ) * Real.log ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ≤
      (2 * C₂ * shiftFactor (3 * h)) * sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ := by
    calc _ ≤ 2 * C₂ * ∑ d ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊, hWeight d := hm1
      _ ≤ 2 * C₂ * (shiftFactor (3 * h) * sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) :=
          mul_le_mul_of_nonneg_left hm2 (by linarith)
      _ = _ := by ring
  have hsp' : Linnik4Sel.siftedPairs3 N h r ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ≤
      ((N : ℝ) / 2) * (1 / sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) +
        K * ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 := by
    have h1 : ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ξ ≤
        ((N : ℝ) / 2) * (1 / sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) := by
      calc _ ≤ ((N - h : ℕ) : ℝ) / 2 * (1 / sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) :=
            mul_le_mul_of_nonneg_left hform (by positivity)
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (one_div_pos.mpr hHm).le
            have : ((N - h : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N h
            linarith
    linarith
  have hcount := Linnik4Sel.jtPairs3_mul_log_le N h r ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ hy1 hzy
  have hA : (132 / 100 : ℝ) ≤ 2 * C₂ * shiftFactor (3 * h) := by
    have : C₂ ≤ C₂ * shiftFactor (3 * h) := le_mul_of_one_le_right (by linarith) hsf
    linarith
  have hL0 : 0 < Real.log N := by
    have : 0 < 1 / δ := by positivity
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) / 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have herr' : (N : ℝ) / (N : ℝ) ^ δ +
      K * ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 /
        Real.log ((N : ℝ) / (N : ℝ) ^ δ) ≤ 33 / 100 * ε * ((N : ℝ) / 2) / Real.log N ^ 2 := by
    have e : 33 / 100 * ε * ((N : ℝ) / 2) / Real.log N ^ 2 =
        33 / 200 * ε * N / Real.log N ^ 2 := by ring
    rw [e]
    exact herr
  have hfin := Linnik5Sel.final_bound hε hδ hδ1 hδε hN0 hL0 hA hHm hcount hsp' hmass hlz hly herr'
  have hsf3 := Linnik4Sel.shiftFactor_three_mul hh
  calc (jtPairs3 N h r : ℝ)
      ≤ (4 + ε / 2) * (2 * C₂ * shiftFactor (3 * h)) * ((N : ℝ) / 2) / Real.log N ^ 2 := hfin
    _ = (selbergC₁ + ε) * C₂ * (N : ℝ) / (Real.log N) ^ 2 * shiftFactor3 h := by
        rw [hsf3]
        unfold selbergC₁
        ring

/-- 4S · `lk4_pair_bound3` with the three K = 5 interfaces discharged by their proved theorems
(`Linnik5SieveMass`, `Linnik5SelbergAuxWeights`): the only hypothesis is the one inside the
statement, `DirichletLZerosOnLine`. -/
theorem lk4_pair_bound3_closed : lk4_pair_bound3 :=
  lk4_pair_bound3_of lk5_mass_lower_of lk5_mass_split_of lk5_selberg_weights_of

end

end Goldbach
