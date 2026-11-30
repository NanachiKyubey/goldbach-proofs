import Mathlib

open scoped BigOperators

namespace Conjectures.Cuts.Taskf86e6eb19a2da0df7677d3cfAux

private lemma card_multiples_Icc (n d : ℕ) :
    ((Finset.Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
  have hs : (Finset.Icc 1 n).filter (fun m => d ∣ m) =
      (Finset.range n.succ).filter (fun m => m ≠ 0 ∧ d ∣ m) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hs, Nat.card_multiples']

private lemma large_primeFactors_card_le_two {n : ℕ} (hn : 2 ≤ n) :
    let z : ℕ := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
    (n.primeFactors.filter (fun p => z < p)).card ≤ 2 := by
  intro z
  set P : Finset ℕ := n.primeFactors.filter (fun p => z < p)
  by_contra! hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hr_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_nonneg hn_pos.le _
  have hu_gt : (n : ℝ) ^ (2 / 5 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
    Real.one_le_rpow hn_one (by norm_num)
  have hu_ge_one : (1 : ℝ) ≤ (z : ℝ) + 1 := by linarith
  have hprod_dvd : (∏ p ∈ P, p) ∣ n :=
    dvd_trans (Finset.prod_dvd_prod_of_subset P n.primeFactors id (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd n)
  have hprod_le_nat : (∏ p ∈ P, p) ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
  have hpow_le_nat : (z + 1) ^ P.card ≤ n := by
    calc
      (z + 1) ^ P.card = ∏ _p ∈ P, (z + 1) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ n := hprod_le_nat
  have hpow_le_prod : ((z : ℝ) + 1) ^ P.card ≤ (n : ℝ) := by exact_mod_cast hpow_le_nat
  have hcube_le : ((z : ℝ) + 1) ^ 3 ≤ ((z : ℝ) + 1) ^ P.card :=
    pow_le_pow_right₀ hu_ge_one hgt
  have hcube_gt : ((n : ℝ) ^ (2 / 5 : ℝ)) ^ 3 < ((z : ℝ) + 1) ^ 3 :=
    pow_lt_pow_left₀ hu_gt hr_nonneg (by decide)
  have hrpow_six_fifths : ((n : ℝ) ^ (2 / 5 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ (6 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hn_le_six_fifths : (n : ℝ) ≤ (n : ℝ) ^ (6 / 5 : ℝ) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (6 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_one (by norm_num)
  linarith

end Conjectures.Cuts.Taskf86e6eb19a2da0df7677d3cfAux

open Conjectures.Cuts.Taskf86e6eb19a2da0df7677d3cfAux

theorem Conjectures.Cuts.Taskf86e6eb19a2da0df7677d3cf :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ));
    have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (2 / 5 : ℝ)⌋₊;
    ∃ (x3 : ℕ), ∀ x4 ≥ x3, Even x4 →
      (↑{x7 ∈ x1 x4 | ¬x7.Coprime (x4 - x7) ∧ (x2 x4 < x7.minFac ∨ x2 x4 < (x4 - x7).minFac)}.card : ℝ)
        ≤ (↑x4 : ℝ) ^ (2 / 3 : ℝ) := by
  dsimp only
  refine ⟨32768, fun n hn _hEven => ?_⟩
  set z : ℕ := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊
  set I : Finset ℕ := Finset.Icc ((n + 2) / 3) (2 * n / 3)
  set B : Finset ℕ := I.filter (fun m => ¬m.Coprime (n - m) ∧ (z < m.minFac ∨ z < (n - m).minFac))
  set P : Finset ℕ := n.primeFactors.filter (fun p => z < p)
  set M : ℕ → Finset ℕ := fun p => (Finset.Icc 1 n).filter (fun m => p ∣ m)
  have hcover : B ⊆ P.biUnion M := by
    intro m hm
    obtain ⟨hmI, hncop, hmin⟩ := Finset.mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmI
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := by omega
    let g : ℕ := Nat.gcd m (n - m)
    have hg_ne_one : g ≠ 1 := hncop
    have hg_ne_zero : g ≠ 0 := Nat.gcd_ne_zero_left (by omega)
    let p : ℕ := g.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hg_ne_one
    have hpm : p ∣ m := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left m (n - m))
    have hpnm : p ∣ n - m := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right m (n - m))
    have hpn : p ∣ n := by
      have hadd := dvd_add hpm hpnm
      rwa [Nat.add_sub_of_le hmn] at hadd
    have hzp : z < p := by
      rcases hmin with h1 | h2
      · exact lt_of_lt_of_le h1 (Nat.minFac_le_of_dvd hp.two_le hpm)
      · exact lt_of_lt_of_le h2 (Nat.minFac_le_of_dvd hp.two_le hpnm)
    have hpP : p ∈ P :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩, hzp⟩
    exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmn⟩, hpm⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (n : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hu_gt : (n : ℝ) ^ (2 / 5 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcard_nat : B.card ≤ ∑ p ∈ P, n / p := by
    calc
      B.card ≤ (P.biUnion M).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ P, (M p).card := Finset.card_biUnion_le
      _ = ∑ p ∈ P, n / p := by
        refine Finset.sum_congr rfl fun p _ => card_multiples_Icc n p
  have hterm : ∀ p ∈ P, ((n / p : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) := by
    intro p hp
    have hzp : z + 1 ≤ p := by
      have := (Finset.mem_filter.mp hp).2
      omega
    have hp_gt : (n : ℝ) ^ (2 / 5 : ℝ) < (p : ℝ) :=
      lt_of_lt_of_le hu_gt (by exact_mod_cast hzp)
    calc
      ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
      _ ≤ (n : ℝ) / (n : ℝ) ^ (2 / 5 : ℝ) :=
        div_le_div_of_nonneg_left hn_pos.le hr_pos hp_gt.le
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (2 / 5 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (3 / 5 : ℝ) := by
        rw [← Real.rpow_sub hn_pos]
        norm_num
  have hP_card : (P.card : ℝ) ≤ 2 := by
    exact_mod_cast large_primeFactors_card_le_two (show 2 ≤ n by omega)
  have htwo_le : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 15 : ℝ) := by
    have h2 : (2 : ℝ) = ((32768 : ℝ) ^ (1 / 15 : ℝ)) := by
      rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h2]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
  calc
    (B.card : ℝ) ≤ ((∑ p ∈ P, n / p : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = ∑ p ∈ P, ((n / p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _p ∈ P, (n : ℝ) ^ (3 / 5 : ℝ) := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (n : ℝ) ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right hP_card (Real.rpow_nonneg hn_pos.le _)
    _ ≤ (n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right htwo_le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
