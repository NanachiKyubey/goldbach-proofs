import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.FareySieveTerminalFloor
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio

open Filter
open ErdosStraus.PrimeEstimates.Mertens

private abbrev middle (n : ℕ) := Finset.Icc ((n+2)/3) (2*n/3)

private noncomputable def lowBound (n : ℕ) : ℝ := (n:ℝ) ^ (1/3:ℝ)

private noncomputable def bigFactors (n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter (fun p => lowBound n < (p : ℝ))

private theorem bigFactors_card (n : ℕ) (hn : 2 ≤ n) :
    (bigFactors n).card ≤ 3 := by
  classical
  let D := bigFactors n
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hp (p : ℕ) (hm : p ∈ D) : Nat.Prime p ∧ lowBound n < (p:ℝ) := by
    have h := Finset.mem_filter.mp hm
    exact ⟨(Nat.mem_primeFactors.mp h.1).1,h.2⟩
  have hdvd : (∏ p ∈ D, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset D n.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have hle : (∏ p ∈ D, (p:ℝ)) ≤ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega : 0<n) hdvd
  have hprod := Real.log_le_log (Finset.prod_pos (fun p hm => by exact_mod_cast (hp p hm).1.pos)) hle
  rw [Real.log_prod (fun p hm => by exact_mod_cast (hp p hm).1.ne_zero)] at hprod
  have hsum : (D.card:ℝ) * ((1/3:ℝ)*Real.log n) ≤ Real.log n := by
    apply le_trans _ hprod
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hm
    rw [← Real.log_rpow hpos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hpos _) (hp p hm).2.le
  change D.card ≤ 3
  exact_mod_cast (show (D.card : ℝ) ≤ 3 by nlinarith)

private theorem bad_count (n : ℕ) (hn : 12 ≤ n) :
    (((middle n).filter (fun u => ⌊lowBound n⌋₊ < u.minFac ∧ ¬u.Coprime n)).card : ℝ)
      ≤ 3 * ((n : ℝ) / lowBound n) := by
  classical
  let D := bigFactors n
  let S := (middle n).filter (fun u => ⌊lowBound n⌋₊ < u.minFac ∧ ¬u.Coprime n)
  let M := fun p : ℕ => (Finset.Ioc 0 n).filter (fun u => p ∣ u)
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < lowBound n := Real.rpow_pos_of_pos hpos _
  have hsub : S ⊆ D.biUnion M := by
    intro u hu
    obtain ⟨huI, huF, huC⟩ := Finset.mem_filter.mp hu
    obtain ⟨huL,huU⟩ := Finset.mem_Icc.mp huI
    have hune : 0 < u := by omega
    let g := u.gcd n
    have hg : g ≠ 1 := huC
    let p := g.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hg
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hpu : p ∣ u := hpg.trans (Nat.gcd_dvd_left u n)
    have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_right u n)
    have hup : u.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpu
    have hpL : lowBound n < (p:ℝ) := (Nat.lt_of_floor_lt huF).trans_le (by exact_mod_cast hup)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩, hpL⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hune,by omega⟩,hpu⟩⟩
  have hnat : S.card ≤ ∑ p ∈ D, (M p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ D, ((M p).card : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ _p ∈ D, (n:ℝ) / lowBound n := by
      apply Finset.sum_le_sum
      intro p hpD
      have hp := (Finset.mem_filter.mp hpD).2
      have hp0 : (0:ℝ) < p := hl.trans hp
      rw [show (M p).card = n/p from Nat.Ioc_filter_dvd_card_eq_div n p]
      exact (Nat.cast_div_le).trans (div_le_div_of_nonneg_left hpos.le hl hp.le)
    _ = (D.card:ℝ) * ((n:ℝ) / lowBound n) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast bigFactors_card n (by omega))
      (by positivity)

private noncomputable def volume (n : ℕ) :=
  ((middle n).card:ℝ)*(n.totient:ℝ)/n *
    ∏ p ∈ ((Finset.Icc 2 n.sqrt).filter Nat.Prime).filter (fun p => ¬p ∣ n),
      (1-2/(p:ℝ))

private theorem volume_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 12 ≤ n → Even n →
      c * (n:ℝ) / (Real.log n)^4 ≤ volume n := by
  classical
  obtain ⟨C, hC, hM⟩ := mertensSecond
  let D := |mertensSecondConstant| + C / Real.log 2
  let K := Real.exp (-2*D)
  have hK : 0 < K := Real.exp_pos _
  refine ⟨K^2/6, by positivity, ?_⟩
  intro n hn he
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2n : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hnR
  have hlog : 0 < Real.log (n:ℝ) := hlog2.trans_le hlog2n
  have hm := (abs_le.mp (hM (n:ℝ) hnR)).2
  simp only [Nat.floor_natCast] at hm
  have hrec : primeReciprocalSum n ≤ Real.log (Real.log (n:ℝ)) + D := by
    have hh := div_le_div_of_nonneg_left hC.le hlog2 hlog2n
    dsimp [D]
    linarith [le_abs_self mertensSecondConstant]
  let P := (Finset.Icc 2 n.sqrt).filter Nat.Prime
  let E := ∏ p ∈ P, (1-(p:ℝ)⁻¹)
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ n := by
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    exact ⟨hpp, (Finset.mem_Icc.mp hpI).2.trans (Nat.sqrt_le_self n)⟩
  have hpos (p : ℕ) (hm : p ∈ P) : 0 < 1-(p:ℝ)⁻¹ := by
    simpa [one_div] using primeFactor_pos (hp p hm).1
  have hEpos : 0 < E := Finset.prod_pos hpos
  have hrecP : ∑ p ∈ P, (1:ℝ)/(p:ℝ) ≤ Real.log (Real.log (n:ℝ)) + D := by
    apply le_trans _ hrec
    unfold primeReciprocalSum
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hm => mem_primesUpTo.mpr (hp p hm)) (fun p _ _ => by positivity)
  have hEl : -2*(Real.log (Real.log (n:ℝ)) + D) ≤ Real.log E := by
    have hterm : ∀ p ∈ P, -2 * ((1:ℝ)/(p:ℝ)) ≤ Real.log (1-(p:ℝ)⁻¹) := by
      intro p hpm
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p hpm).1.two_le
      have hx : 0 < (1:ℝ)/(p:ℝ) := by positivity
      have hhalf : (1:ℝ)/(p:ℝ) ≤ 1/2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
      have hb := (abs_le.mp (abs_log_one_sub_add_le hx hhalf)).1
      rw [← one_div]
      nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hhalf)]
    unfold E
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    have hl : -2 * (Real.log (Real.log (n:ℝ)) + D) ≤ -2 * (∑ p ∈ P, (1:ℝ)/(p:ℝ)) := by
      nlinarith only [hrecP]
    calc
      _ ≤ -2 * (∑ p ∈ P, (1:ℝ)/(p:ℝ)) := hl
      _ = ∑ p ∈ P, -2 * ((1:ℝ)/(p:ℝ)) := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum hterm
  have hE : K / (Real.log n)^2 ≤ E := by
    apply (Real.log_le_log_iff (by positivity) hEpos).mp
    rw [Real.log_div hK.ne' (pow_ne_zero _ hlog.ne'), Real.log_pow]
    dsimp [K]
    rw [Real.log_exp]
    linarith
  have hI : (n : ℝ)/4 ≤ ((middle n).card : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).2
    exact_mod_cast (show n ≤ (middle n).card * 4 by
      simp only [middle, Nat.card_Icc]; omega)
  have hv := Conjectures.Goldbach.FareySieveTerminalFloor n hn he
  change (2/3:ℝ) * ((middle n).card:ℝ) * E^2 ≤ volume n at hv
  calc
    _ = (2/3:ℝ) * ((n:ℝ)/4) * (K/(Real.log n)^2)^2 := by field_simp; ring
    _ ≤ (2/3:ℝ) * ((middle n).card:ℝ) * E^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hI (by norm_num))
        ((sq_le_sq₀ (by positivity) hEpos.le).2 hE) (by positivity) (by positivity)
    _ ≤ _ := hv

open Classical in
theorem Conjectures.Cuts.Taske0a61a77b659cbde5c1e083e :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℝ := fun (x2 : ℕ) => (↑(x1 x2).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x3 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x3 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x3 : ℝ)); ∃ (x3 : ℕ), ∀ x4 ≥ x3, Even x4 → (↑{x7 ∈ x1 x4 | ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x7.minFac ∧ ¬x7.Coprime x4}.card : ℝ) ≤ (3 / 1000 : ℝ) * x2 x4 := by
  obtain ⟨c,hc,hvol⟩ := volume_lower
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s := (1/3:ℝ)) 4 (by norm_num)).def
    (show 0 < 3/1000*c/3 by positivity)
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨max 12 ⌈a⌉₊, ?_⟩
  intro n hn he
  have hn12 := (le_max_left _ _).trans hn
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hp : 0 < lowBound n := Real.rpow_pos_of_pos hnR _
  have han : a ≤ (n:ℝ) := (Nat.le_ceil a).trans
    (by exact_mod_cast (le_max_right 12 ⌈a⌉₊).trans hn)
  have ht := ha (n:ℝ) han
  rw [Real.rpow_ofNat] at ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog.le _),
    abs_of_nonneg (Real.rpow_nonneg hnR.le _)] at ht
  change (Real.log (n:ℝ))^4 ≤ (3/1000*c/3) * lowBound n at ht
  have hv := hvol n hn12 he
  change (((middle n).filter (fun u => ⌊lowBound n⌋₊ < u.minFac ∧ ¬u.Coprime n)).card : ℝ) ≤
    (3/1000:ℝ) * volume n
  refine (bad_count n hn12).trans ?_
  calc
    _ ≤ (3/1000:ℝ) * (c * (n:ℝ) / (Real.log n)^4) := by
      have hlogp : 0 < (Real.log (n:ℝ))^4 := pow_pos hlog _
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hp hlogp]
      have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ (3:ℝ)*(n:ℝ) by positivity)
      nlinarith only [hmul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by norm_num)
