import Mathlib
import Conjectures.Goldbach.FareySemiprimeFactorRectangle
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.FareyInitialSieveLower

/- Refutation of L-goldbach-cut-d91bff2b69889074a08399fc.

The counted set (both least prime factors in (n^(2/5), n^(1/2 - eps)], neither side a square,
left least prime factor strictly larger) has mean value about
  (9/4) * (e^gamma / 3)^2 * log(3/2)^2 / 2 = 0.0652
of the terminal volume V(n, sqrt n), well above 157/4000 = 0.03925, so no threshold x13 works.

The lower bound is proved, with eps = theta = 1/1000, from the accepted mean-square law
Conjectures.Goldbach.FareySemiprimeFactorRectangle on eight factor rectangles whose v-bands are
pairwise disjoint and whose u-bands sit above the v-bands (so each counted pair is in the
statement's set up to at most 2 * sqrt n squares), from the 9/4 volume ratio
Conjectures.Goldbach.FareyCubeSqrtDensityRatio and from the polynomial volume floor
FareyBrun.terminal_floor_power.  The rational mass of the eight rectangles is at least 3/50
and e^gamma >= 1753/1000, which gives the numeric contradiction. -/

namespace Refuted91bff2b69889074a08399fcAux

open Finset Real Filter Topology Classical
open scoped BigOperators
noncomputable section

/- The objects of the statement, specialised to x8 = x9 = 1/1000. -/

def win (n : ℕ) : Finset ℕ := Finset.Icc ((n + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * n / (3 : ℕ))
def cubeCut (n : ℕ) : ℕ := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def capCut (n : ℕ) : ℕ := ⌊(↑n : ℝ) ^ ((1 / 2 : ℝ) - (1 / 1000 : ℝ))⌋₊
def fifthCut (n : ℕ) : ℕ := ⌊(↑n : ℝ) ^ (2 / 5 : ℝ)⌋₊

def side3 (n : ℕ) : Finset ℕ :=
  {u ∈ win n | (cubeCut n < u.minFac ∧ Nat.Prime u.minFac ∧ Nat.Prime (u / u.minFac)) ∧
               cubeCut n < (n - u).minFac ∧ Nat.Prime (n - u).minFac ∧ Nat.Prime ((n - u) / (n - u).minFac)}

def seven (n : ℕ) : Finset ℕ :=
  {u ∈ side3 n | u.minFac ≤ capCut n ∧ (n - u).minFac ≤ capCut n ∧ fifthCut n < u.minFac ∧
                 ((n - u).minFac : ℝ) * (↑n : ℝ) ^ (1 / 1000 : ℝ) < (u.minFac : ℝ)}

def targetSet (n : ℕ) : Finset ℕ :=
  {u ∈ seven n | fifthCut n < (n - u).minFac ∧
                 ¬(u.minFac = u / u.minFac ∨ (n - u).minFac = (n - u) / (n - u).minFac) ∧
                 ¬ u.minFac ≤ (n - u).minFac}

def volTerm (n : ℕ) : ℝ :=
  (↑(win n).card : ℝ) * (↑n.totient : ℝ) / (↑n : ℝ) *
    ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) n.sqrt) with ¬ p ∣ n, ((1 : ℝ) - (2 : ℝ) / (↑p : ℝ))

/- The factor rectangles: the v-band is (cJ j, dJ j], the u-band is (aJ j, bJ j], the u-band
   sits above the v-band by 1/1000, and the v-bands are pairwise disjoint. -/

def aJ (j : ℕ) : ℝ := (412 + 11 * (j : ℝ)) / 1000
def bJ (_j : ℕ) : ℝ := 499 / 1000
def cJ (j : ℕ) : ℝ := (400 + 11 * (j : ℝ)) / 1000
def dJ (j : ℕ) : ℝ := (411 + 11 * (j : ℝ)) / 1000

abbrev box (n u : ℕ) (a b : ℝ) : Prop :=
  u.primeFactorsList.length = 2 ∧ (n : ℝ) ^ a < (u.minFac : ℝ) ∧ (u.minFac : ℝ) ≤ (n : ℝ) ^ b

def Rj (j n : ℕ) : Finset ℕ :=
  (win n).filter (fun u => u.Coprime n ∧ box n u (aJ j) (bJ j) ∧ box n (n - u) (cJ j) (dJ j))

def w (a b : ℝ) : ℝ := Real.log ((b * (1 - a)) / (a * (1 - b)))

def Kj (j : ℕ) : ℝ :=
  (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 * w (aJ j) (bJ j) * w (cJ j) (dJ j)

def P (z : ℕ) : Finset ℕ := (Finset.Icc (2 : ℕ) z).filter Nat.Prime

def VV (n z : ℕ) : ℝ :=
  (↑(win n).card : ℝ) * (↑n.totient : ℝ) / (↑n : ℝ) *
    ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ))

def Z1 (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

def BX (X : ℕ) : Finset ℕ := (Finset.Icc X (2 * X)).filter Even

def sqU (n : ℕ) : Finset ℕ := (win n).filter (fun u => ∃ p, u = p * p)
def sqV (n : ℕ) : Finset ℕ := (win n).filter (fun u => ∃ p, n - u = p * p)

lemma band_bounds (j : ℕ) (hj : j ∈ range 8) :
    1 / 3 ≤ aJ j ∧ aJ j < bJ j ∧ bJ j ≤ 1 / 2 ∧ 1 / 3 ≤ cJ j ∧ cJ j < dJ j ∧ dJ j ≤ 1 / 2 ∧
    2 / 5 ≤ cJ j ∧ 2 / 5 ≤ aJ j ∧ bJ j ≤ 1 / 2 - 1 / 1000 ∧ dJ j ≤ 1 / 2 - 1 / 1000 ∧
    dJ j + 1 / 1000 ≤ aJ j := by
  have hj7 : j ≤ 7 := by have := mem_range.mp hj; omega
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj7r : (j : ℝ) ≤ 7 := by exact_mod_cast hj7
  unfold aJ bJ cJ dJ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma band_pos (j : ℕ) (hj : j ∈ range 8) :
    0 < aJ j ∧ aJ j < bJ j ∧ bJ j < 1 ∧ 0 < cJ j ∧ cJ j < dJ j ∧ dJ j < 1 := by
  have hj7 : j ≤ 7 := by have := mem_range.mp hj; omega
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj7r : (j : ℝ) ≤ 7 := by exact_mod_cast hj7
  unfold aJ bJ cJ dJ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/- Semiprimes with two prime factors. -/

lemma exists_pair_of_length_two {u : ℕ} (h : u.primeFactorsList.length = 2) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ u = p * q := by
  have hu : u ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have hprod := Nat.prod_primeFactorsList hu
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp h
  refine ⟨p, q, ?_, ?_, ?_⟩
  · have hp : p ∈ u.primeFactorsList := by rw [hpq]; simp
    exact Nat.prime_of_mem_primeFactorsList hp
  · have hq : q ∈ u.primeFactorsList := by rw [hpq]; simp
    exact Nat.prime_of_mem_primeFactorsList hq
  · rw [← hprod, hpq]
    simp

lemma least_of_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p * q).minFac = p := by
  have hn : p * q ≠ 1 := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have h := Nat.minFac_prime hn
  have d := Nat.minFac_dvd (p * q)
  have u : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases h.dvd_mul.mp d with d1 | d1
  · exact (Nat.prime_dvd_prime_iff_eq h hp).mp d1
  · have e := (Nat.prime_dvd_prime_iff_eq h hq).mp d1
    omega

lemma minFac_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).minFac = min p q ∧ (p * q) / (p * q).minFac = max p q := by
  rcases le_total p q with h | h
  · have hm := least_of_pair hp hq h
    refine ⟨by rw [hm, min_eq_left h], ?_⟩
    rw [hm, Nat.mul_div_cancel_left _ hp.pos, max_eq_right h]
  · have hm := least_of_pair hq hp h
    refine ⟨by rw [mul_comm, hm, min_eq_right h], ?_⟩
    rw [mul_comm, hm, Nat.mul_div_cancel_left _ hq.pos, max_eq_left h]

lemma prime_min {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : Nat.Prime (min p q) := by
  rcases le_total p q with h | h
  · rw [min_eq_left h]; exact hp
  · rw [min_eq_right h]; exact hq

lemma prime_max {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : Nat.Prime (max p q) := by
  rcases le_total p q with h | h
  · rw [max_eq_right h]; exact hq
  · rw [max_eq_left h]; exact hp

lemma min_max_eq {p q : ℕ} (h : min p q = max p q) : p = q := by
  rcases le_total p q with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at h; exact h
  · rw [min_eq_right hle, max_eq_left hle] at h; exact h.symm

lemma floor_rpow_lt {n m : ℕ} {x y : ℝ} (hn : (1 : ℝ) ≤ (n : ℝ)) (hxy : x ≤ y)
    (h : (n : ℝ) ^ y < (m : ℝ)) : ⌊(n : ℝ) ^ x⌋₊ < m := by
  have h1 : (⌊(n : ℝ) ^ x⌋₊ : ℝ) ≤ (n : ℝ) ^ x := Nat.floor_le (by positivity)
  have h2 : (n : ℝ) ^ x ≤ (n : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le hn hxy
  exact Nat.cast_lt.mp (lt_of_le_of_lt (h1.trans h2) h)

lemma le_floor_rpow {n m : ℕ} {y : ℝ} (h : (m : ℝ) ≤ (n : ℝ) ^ y) : m ≤ ⌊(n : ℝ) ^ y⌋₊ :=
  Nat.le_floor h

lemma mem_target_or_sq {j n u : ℕ} (hj : j ∈ range 8) (hn : 2 ≤ n) (hu : u ∈ Rj j n) :
    u ∈ targetSet n ∨ (∃ p, u = p * p) ∨ (∃ p, n - u = p * p) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11⟩ := band_bounds j hj
  obtain ⟨huw, _, hbu, hbv⟩ := mem_filter.mp hu
  obtain ⟨hlen_u, hlo_u, hhi_u⟩ := hbu
  obtain ⟨hlen_v, hlo_v, hhi_v⟩ := hbv
  obtain ⟨p, q, hp, hq, hupq⟩ := exists_pair_of_length_two hlen_u
  obtain ⟨r, s, hr, hs, hvrs⟩ := exists_pair_of_length_two hlen_v
  have hmu1 : u.minFac = min p q := by rw [hupq]; exact (minFac_pair hp hq).1
  have hmu2 : u / u.minFac = max p q := by rw [hupq]; exact (minFac_pair hp hq).2
  have hmv1 : (n - u).minFac = min r s := by rw [hvrs]; exact (minFac_pair hr hs).1
  have hmv2 : (n - u) / (n - u).minFac = max r s := by rw [hvrs]; exact (minFac_pair hr hs).2
  have hpu1 : Nat.Prime u.minFac := by rw [hmu1]; exact prime_min hp hq
  have hpu2 : Nat.Prime (u / u.minFac) := by rw [hmu2]; exact prime_max hp hq
  have hpv1 : Nat.Prime (n - u).minFac := by rw [hmv1]; exact prime_min hr hs
  have hpv2 : Nat.Prime ((n - u) / (n - u).minFac) := by rw [hmv2]; exact prime_max hr hs
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hmono : ∀ {x y : ℝ}, x ≤ y → (n : ℝ) ^ x ≤ (n : ℝ) ^ y :=
    fun h => Real.rpow_le_rpow_of_exponent_le hnn h
  have hcube_u : cubeCut n < u.minFac := floor_rpow_lt hnn hb1 hlo_u
  have hcube_v : cubeCut n < (n - u).minFac := floor_rpow_lt hnn hb4 hlo_v
  have hfifth_u : fifthCut n < u.minFac := floor_rpow_lt hnn hb8 hlo_u
  have hfifth_v : fifthCut n < (n - u).minFac := floor_rpow_lt hnn hb7 hlo_v
  have hcap_u : u.minFac ≤ capCut n := by
    refine le_floor_rpow ?_
    calc (u.minFac : ℝ) ≤ (n : ℝ) ^ (bJ j) := hhi_u
      _ ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / 1000) := hmono hb9
  have hcap_v : (n - u).minFac ≤ capCut n := by
    refine le_floor_rpow ?_
    calc ((n - u).minFac : ℝ) ≤ (n : ℝ) ^ (dJ j) := hhi_v
      _ ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - 1 / 1000) := hmono hb10
  have horient : ((n - u).minFac : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) < (u.minFac : ℝ) := by
    calc ((n - u).minFac : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ)
        ≤ (n : ℝ) ^ (dJ j) * (n : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hhi_v (by positivity)
      _ = (n : ℝ) ^ (dJ j + 1 / 1000) := (Real.rpow_add (by positivity) _ _).symm
      _ ≤ (n : ℝ) ^ (aJ j) := hmono hb11
      _ < (u.minFac : ℝ) := hlo_u
  have hnotle : ¬ u.minFac ≤ (n - u).minFac := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := Real.one_le_rpow hnn (by norm_num)
    have h2 : ((n - u).minFac : ℝ) ≤ ((n - u).minFac : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) h1
    have h3 : ((n - u).minFac : ℝ) < (u.minFac : ℝ) := lt_of_le_of_lt h2 horient
    have h4 : (n - u).minFac < u.minFac := Nat.cast_lt.mp h3
    omega
  by_cases h1 : u.minFac = u / u.minFac
  · right; left
    have h1b : min p q = max p q := hmu1.symm.trans (h1.trans hmu2)
    have hpq : p = q := min_max_eq h1b
    exact ⟨p, by rw [hupq, hpq]⟩
  · by_cases h2 : (n - u).minFac = (n - u) / (n - u).minFac
    · right; right
      have h2b : min r s = max r s := hmv1.symm.trans (h2.trans hmv2)
      have hrs : r = s := min_max_eq h2b
      exact ⟨r, by rw [hvrs, hrs]⟩
    · left
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨huw,
        ⟨hcube_u, hpu1, hpu2⟩, hcube_v, hpv1, hpv2⟩,
        hcap_u, hcap_v, hfifth_u, horient⟩,
        hfifth_v, fun h => h.elim h1 h2, hnotle⟩

lemma Rj_disjoint {j j2 n : ℕ} (hn : 2 ≤ n) (hne : j ≠ j2) : Disjoint (Rj j n) (Rj j2 n) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  obtain ⟨_, _, hbv1⟩ := mem_filter.mp hu1
  obtain ⟨_, _, hbv2⟩ := mem_filter.mp hu2
  have hhi1 : ((n - u).minFac : ℝ) ≤ (n : ℝ) ^ (dJ j) := hbv1.2.2.2
  have hlo1 : (n : ℝ) ^ (cJ j) < ((n - u).minFac : ℝ) := hbv1.2.2.1
  have hhi2 : ((n - u).minFac : ℝ) ≤ (n : ℝ) ^ (dJ j2) := hbv2.2.2.2
  have hlo2 : (n : ℝ) ^ (cJ j2) < ((n - u).minFac : ℝ) := hbv2.2.2.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : dJ j ≤ cJ j2 := by
      have h1 : j + 1 ≤ j2 := by omega
      have h2 : (j : ℝ) + 1 ≤ (j2 : ℝ) := by exact_mod_cast h1
      unfold dJ cJ; linarith
    have h3 : (n : ℝ) ^ (dJ j) ≤ (n : ℝ) ^ (cJ j2) := Real.rpow_le_rpow_of_exponent_le hn1 hle
    linarith
  · have hle : dJ j2 ≤ cJ j := by
      have h1 : j2 + 1 ≤ j := by omega
      have h2 : (j2 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h1
      unfold dJ cJ; linarith
    have h3 : (n : ℝ) ^ (dJ j2) ≤ (n : ℝ) ^ (cJ j) := Real.rpow_le_rpow_of_exponent_le hn1 hle
    linarith

lemma card_sqU_le (n : ℕ) (hn : 2 ≤ n) : (sqU n).card ≤ n.sqrt := by
  have h := card_le_card_of_injOn (s := sqU n) (t := Finset.Icc 1 n.sqrt) (fun u => u.sqrt) ?_ ?_
  · simpa using h
  · intro u hu
    obtain ⟨huw, ⟨p, hp⟩⟩ := mem_filter.mp hu
    have hu1 : 1 ≤ u := by have := (mem_Icc.mp huw).1; omega
    have hpn : 1 ≤ p := by rw [hp] at hu1; nlinarith
    dsimp only
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · exact Nat.sqrt_pos.mpr (by omega)
    · exact Nat.sqrt_le_sqrt (by have := (mem_Icc.mp huw).2; omega)
  · intro u hu u2 hu2 h
    obtain ⟨huw, ⟨p, hp⟩⟩ := mem_filter.mp hu
    obtain ⟨hu2w, ⟨q, hq⟩⟩ := mem_filter.mp hu2
    have hpe : (p * p).sqrt = p := by
      have h1 : p ≤ (p * p).sqrt := Nat.le_sqrt.mpr le_rfl
      have h2 : (p * p).sqrt < p + 1 := Nat.sqrt_lt.mpr (by nlinarith)
      omega
    have hqe : (q * q).sqrt = q := by
      have h1 : q ≤ (q * q).sqrt := Nat.le_sqrt.mpr le_rfl
      have h2 : (q * q).sqrt < q + 1 := Nat.sqrt_lt.mpr (by nlinarith)
      omega
    have h1 : (p * p).sqrt = (q * q).sqrt := by
      have h2 : u.sqrt = u2.sqrt := h
      rwa [hp, hq] at h2
    have hpq : p = q := by
      rw [hpe, hqe] at h1
      exact h1
    rw [hp, hq, hpq]

lemma card_sqV_le (n : ℕ) (hn : 2 ≤ n) : (sqV n).card ≤ n.sqrt := by
  have h := card_le_card_of_injOn (s := sqV n) (t := Finset.Icc 1 n.sqrt)
      (fun u => (n - u).sqrt) ?_ ?_
  · simpa using h
  · intro u hu
    obtain ⟨huw, ⟨p, hp⟩⟩ := mem_filter.mp hu
    have h1 : 1 ≤ n - u := by have := (mem_Icc.mp huw).2; omega
    dsimp only
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · rw [hp]; exact Nat.sqrt_pos.mpr (by omega)
    · rw [hp]; exact Nat.sqrt_le_sqrt (by omega)
  · intro u hu u2 hu2 h
    obtain ⟨huw, ⟨p, hp⟩⟩ := mem_filter.mp hu
    obtain ⟨hu2w, ⟨q, hq⟩⟩ := mem_filter.mp hu2
    have hpe : (p * p).sqrt = p := by
      have h1 : p ≤ (p * p).sqrt := Nat.le_sqrt.mpr le_rfl
      have h2 : (p * p).sqrt < p + 1 := Nat.sqrt_lt.mpr (by nlinarith)
      omega
    have hqe : (q * q).sqrt = q := by
      have h1 : q ≤ (q * q).sqrt := Nat.le_sqrt.mpr le_rfl
      have h2 : (q * q).sqrt < q + 1 := Nat.sqrt_lt.mpr (by nlinarith)
      omega
    have h1 : (p * p).sqrt = (q * q).sqrt := by
      have h2 : (n - u).sqrt = (n - u2).sqrt := h
      rwa [hp, hq] at h2
    have hpq : p = q := by
      rw [hpe, hqe] at h1
      exact h1
    have hu_le : u ≤ n := by have := (mem_Icc.mp huw).2; omega
    have hu2_le : u2 ≤ n := by have := (mem_Icc.mp hu2w).2; omega
    calc u = n - (n - u) := by omega
      _ = n - p * p := by rw [hp]
      _ = n - q * q := by rw [hpq]
      _ = n - (n - u2) := by rw [hq]
      _ = u2 := by omega

lemma rect_sum_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ range 8, (Rj j n).card ≤ (targetSet n).card + 2 * n.sqrt := by
  have hdisj : (↑(range 8) : Set ℕ).PairwiseDisjoint (fun j => Rj j n) := by
    intro j hj j2 hj2 hne
    exact Rj_disjoint hn hne
  have hsum : ∑ j ∈ range 8, (Rj j n).card = ((range 8).biUnion (fun j => Rj j n)).card :=
    (card_biUnion hdisj).symm
  have hsub : (range 8).biUnion (fun j => Rj j n) ⊆ targetSet n ∪ (sqU n ∪ sqV n) := by
    intro u hu
    obtain ⟨j, hj, huj⟩ := mem_biUnion.mp hu
    rcases mem_target_or_sq hj hn huj with h | h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp huj).1, h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp huj).1, h⟩))
  calc ∑ j ∈ range 8, (Rj j n).card = ((range 8).biUnion (fun j => Rj j n)).card := hsum
    _ ≤ (targetSet n ∪ (sqU n ∪ sqV n)).card := card_le_card hsub
    _ ≤ (targetSet n).card + (sqU n ∪ sqV n).card := card_union_le _ _
    _ ≤ (targetSet n).card + ((sqU n).card + (sqV n).card) := by
        have := card_union_le (sqU n) (sqV n); omega
    _ ≤ (targetSet n).card + 2 * n.sqrt := by
        have := card_sqU_le n hn; have := card_sqV_le n hn; omega

lemma mean_thm (j : ℕ) (hj : j ∈ range 8) :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ∑ n ∈ BX X, |((Rj j n).card : ℝ) / VV n (Z1 n) - Kj j| ≤ (1 / 100000 : ℝ) * ((BX X).card : ℝ) := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, _, _, _, _, _⟩ := band_bounds j hj
  obtain ⟨T, hT⟩ := Conjectures.Goldbach.FareySemiprimeFactorRectangle
    (aJ j) (bJ j) (cJ j) (dJ j) hb1 hb2 hb3 hb4 hb5 hb6 (1 / 100000 : ℝ) (by norm_num)
  refine ⟨T, fun X hX => ?_⟩
  have h := hT X hX
  dsimp only at h
  exact h

lemma w_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (b - a) / (b * (1 - a)) ≤ w a b := by
  have hx : 0 < (b * (1 - a)) / (a * (1 - b)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos ha (by linarith))
  have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
  rw [one_div, Real.log_inv] at h1
  have hne : b * (1 - a) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  have h2 : 1 - ((b * (1 - a)) / (a * (1 - b)))⁻¹ = (b - a) / (b * (1 - a)) := by
    rw [inv_div]
    calc 1 - a * (1 - b) / (b * (1 - a))
        = b * (1 - a) / (b * (1 - a)) - a * (1 - b) / (b * (1 - a)) := by rw [div_self hne]
      _ = (b * (1 - a) - a * (1 - b)) / (b * (1 - a)) := by ring
      _ = (b - a) / (b * (1 - a)) := by ring
  unfold w
  linarith

lemma exp_gamma_lower : (1753 / 1000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  have rat : (40272 / 10000 : ℚ) < harmonic 31 := by norm_num [harmonic, Finset.sum_range_succ]
  have hr : (40272 / 10000 : ℝ) < (harmonic 31 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr rat
  unfold Real.eulerMascheroniSeq at h
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at h
  have hp := Real.log_pow (2 : ℝ) 5
  norm_num at hp
  have hgam : (5614 / 10000 : ℝ) < Real.eulerMascheroniConstant := by
    linarith [Real.log_two_lt_d9]
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5614 / 10000) 6
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at e
  have eg := Real.exp_lt_exp.mpr hgam
  linarith

lemma K_lower (j : ℕ) (hj : j ∈ range 8) :
    (1753 / 3000 : ℝ) ^ 2 *
      ((bJ j - aJ j) / (bJ j * (1 - aJ j)) * ((dJ j - cJ j) / (dJ j * (1 - cJ j)))) ≤ Kj j := by
  obtain ⟨ha0, hab, hb1, hc0, hcd, hd1⟩ := band_pos j hj
  have h1 : (bJ j - aJ j) / (bJ j * (1 - aJ j)) ≤ w (aJ j) (bJ j) := w_lower ha0 hab hb1
  have h2 : (dJ j - cJ j) / (dJ j * (1 - cJ j)) ≤ w (cJ j) (dJ j) := w_lower hc0 hcd hd1
  have hX : 0 ≤ (bJ j - aJ j) / (bJ j * (1 - aJ j)) :=
    div_nonneg (by linarith) (mul_pos (by linarith) (by linarith)).le
  have hY : 0 ≤ (dJ j - cJ j) / (dJ j * (1 - cJ j)) :=
    div_nonneg (by linarith) (mul_pos (by linarith) (by linarith)).le
  have hg : (1753 / 3000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant / 3 := by
    have := exp_gamma_lower; linarith
  have hgsq : (1753 / 3000 : ℝ) ^ 2 ≤ (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hg 2
  have hmul : (bJ j - aJ j) / (bJ j * (1 - aJ j)) * ((dJ j - cJ j) / (dJ j * (1 - cJ j))) ≤
      w (aJ j) (bJ j) * w (cJ j) (dJ j) := mul_le_mul h1 h2 hY (le_trans hX h1)
  unfold Kj
  calc (1753 / 3000 : ℝ) ^ 2 *
        ((bJ j - aJ j) / (bJ j * (1 - aJ j)) * ((dJ j - cJ j) / (dJ j * (1 - cJ j))))
      ≤ (1753 / 3000 : ℝ) ^ 2 * (w (aJ j) (bJ j) * w (cJ j) (dJ j)) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ ≤ (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 *
        (w (aJ j) (bJ j) * w (cJ j) (dJ j)) :=
        mul_le_mul_of_nonneg_right hgsq (mul_nonneg (le_trans hX h1) (le_trans hY h2))
    _ = (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 * w (aJ j) (bJ j) *
        w (cJ j) (dJ j) := by ring

lemma mass_cert :
    (3 / 50 : ℝ) ≤
      ∑ j ∈ range 8, ((bJ j - aJ j) / (bJ j * (1 - aJ j)) * ((dJ j - cJ j) / (dJ j * (1 - cJ j)))) := by
  norm_num [Finset.sum_range_succ, aJ, bJ, cJ, dJ]

end
end Refuted91bff2b69889074a08399fcAux

section
open Finset Real Filter Topology Classical
open scoped BigOperators
open Refuted91bff2b69889074a08399fcAux

theorem refutation_main : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ¬(x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac) ∧ ¬x17.minFac ≤ (x14 - x17).minFac}.card : ℝ) ≤ (157 / 4000 : ℝ) * x4 x14) := by
  intro hS
  have h2 := hS (1 / 1000 : ℝ) (1 / 1000 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x13, hx13⟩ := h2
  dsimp only at hx13
  have hbound : ∀ n : ℕ, x13 ≤ n → Even n →
      ((targetSet n).card : ℝ) ≤ (157 / 4000 : ℝ) * VV n n.sqrt := by
    intro n hn he
    have hraw := hx13 n hn he
    exact hraw
  obtain ⟨N1, hN1ge, hN1⟩ := Conjectures.Goldbach.FareyCubeSqrtDensityRatio (1 / 1000 : ℝ) (by norm_num)
  obtain ⟨c0, hc0, hfloor⟩ := FareyBrun.terminal_floor_power
  have hmean : ∀ j : ℕ, ∃ T : ℕ, ∀ X : ℕ, T ≤ X → j ∈ range 8 →
      ∑ n ∈ BX X, |((Rj j n).card : ℝ) / VV n (Z1 n) - Kj j| ≤
        (1 / 100000 : ℝ) * ((BX X).card : ℝ) := by
    intro j
    by_cases hj : j ∈ range 8
    · obtain ⟨T, hT⟩ := mean_thm j hj
      exact ⟨T, fun X hX _ => hT X hX⟩
    · exact ⟨0, fun X hX h => absurd h hj⟩
  let Tf : ℕ → ℕ := fun j => Classical.choose (hmean j)
  have hTf : ∀ j ∈ range 8, ∀ X : ℕ, Tf j ≤ X →
      ∑ n ∈ BX X, |((Rj j n).card : ℝ) / VV n (Z1 n) - Kj j| ≤
        (1 / 100000 : ℝ) * ((BX X).card : ℝ) := by
    intro j hj X hX
    exact Classical.choose_spec (hmean j) X hX hj
  let Tmax : ℕ := ∑ j ∈ range 8, Tf j
  have hTmax : ∀ j ∈ range 8, Tf j ≤ Tmax :=
    fun j hj => Finset.single_le_sum (f := Tf) (fun _ _ => Nat.zero_le _) hj
  have htend : Tendsto (fun X : ℕ => ((X : ℝ)) ^ (3 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (htend.eventually_ge_atTop (10000 / c0))
  let X : ℕ := max (max (max x13 Tmax) (max N1 N2)) 64
  have hX13 : x13 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hXT : Tmax ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hXN1 : N1 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hXN2 : N2 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX64 : 64 ≤ X := le_max_right _ _
  have hX1 : 1 ≤ X := by omega
  have hcard : 0 < (BX X).card := by
    by_cases hXe : Even X
    · refine card_pos.mpr ⟨X, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, hXe⟩⟩
    · have hodd : Odd X := Nat.not_even_iff_odd.mp hXe
      obtain ⟨k, hk⟩ := hodd
      refine card_pos.mpr ⟨X + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k + 1, by omega⟩⟩⟩
  have hcardR : (0 : ℝ) < ((BX X).card : ℝ) := by exact_mod_cast hcard
  have hM : ∀ j ∈ range 8, (Kj j - 1 / 100000) * ((BX X).card : ℝ) ≤
      ∑ n ∈ BX X, ((Rj j n).card : ℝ) / VV n (Z1 n) := by
    intro j hj
    have h := hTf j hj X (le_trans (hTmax j hj) hXT)
    have hsub : ∀ n ∈ BX X, Kj j - |((Rj j n).card : ℝ) / VV n (Z1 n) - Kj j| ≤
        ((Rj j n).card : ℝ) / VV n (Z1 n) := by
      intro n hn
      have h1 : -(((Rj j n).card : ℝ) / VV n (Z1 n) - Kj j) ≤
          |((Rj j n).card : ℝ) / VV n (Z1 n) - Kj j| := neg_le_abs _
      linarith
    calc (Kj j - 1 / 100000) * ((BX X).card : ℝ)
        = Kj j * ((BX X).card : ℝ) - (1 / 100000 : ℝ) * ((BX X).card : ℝ) := by ring
      _ ≤ Kj j * ((BX X).card : ℝ) -
          ∑ n ∈ BX X, |((Rj j n).card : ℝ) / VV n (Z1 n) - Kj j| := by linarith
      _ = ∑ n ∈ BX X, (Kj j - |((Rj j n).card : ℝ) / VV n (Z1 n) - Kj j|) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ BX X, ((Rj j n).card : ℝ) / VV n (Z1 n) := Finset.sum_le_sum hsub
  have hL : (∑ j ∈ range 8, Kj j - 8 / 100000) * ((BX X).card : ℝ) ≤
      ∑ n ∈ BX X, ∑ j ∈ range 8, ((Rj j n).card : ℝ) / VV n (Z1 n) := by
    have h1 : (∑ j ∈ range 8, (Kj j - 1 / 100000 : ℝ)) = (∑ j ∈ range 8, Kj j) - 8 / 100000 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    calc (∑ j ∈ range 8, Kj j - 8 / 100000) * ((BX X).card : ℝ)
        = ∑ j ∈ range 8, (Kj j - 1 / 100000) * ((BX X).card : ℝ) := by
          rw [← Finset.sum_mul, h1]
      _ ≤ ∑ j ∈ range 8, ∑ n ∈ BX X, ((Rj j n).card : ℝ) / VV n (Z1 n) :=
          Finset.sum_le_sum (fun j hj => hM j hj)
      _ = ∑ n ∈ BX X, ∑ j ∈ range 8, ((Rj j n).card : ℝ) / VV n (Z1 n) := Finset.sum_comm
  have hU : ∀ n ∈ BX X, ∑ j ∈ range 8, ((Rj j n).card : ℝ) / VV n (Z1 n) ≤
      (157 / 4000) / (9 / 4 - 1 / 1000) + 1 / (c0 * (X : ℝ) ^ (3 / 8 : ℝ)) := by
    intro n hn
    obtain ⟨hnIcc, he⟩ := mem_filter.mp hn
    have hnX : X ≤ n := (mem_Icc.mp hnIcc).1
    have hn64 : 64 ≤ n := le_trans hX64 hnX
    have hn2 : 2 ≤ n := by omega
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hratio : |VV n (Z1 n) / VV n n.sqrt - 9 / 4| ≤ 1 / 1000 :=
      hN1 n (le_trans hXN1 hnX) he
    have hfl : c0 * (n : ℝ) ^ (7 / 8 : ℝ) ≤ VV n n.sqrt := hfloor n hn64 he
    have hpos_sqrt : 0 < VV n n.sqrt := lt_of_lt_of_le (by positivity) hfl
    have hlo : (9 / 4 - 1 / 1000 : ℝ) * VV n n.sqrt ≤ VV n (Z1 n) := by
      have hq : (9 / 4 - 1 / 1000 : ℝ) ≤ VV n (Z1 n) / VV n n.sqrt := by
        linarith [(abs_le.mp hratio).1]
      exact (le_div_iff₀ hpos_sqrt).mp hq
    have hVge : 2 * c0 * (n : ℝ) ^ (7 / 8 : ℝ) ≤ VV n (Z1 n) := by
      calc 2 * c0 * (n : ℝ) ^ (7 / 8 : ℝ)
          ≤ (9 / 4 - 1 / 1000 : ℝ) * (c0 * (n : ℝ) ^ (7 / 8 : ℝ)) := by
            have : 0 ≤ c0 * (n : ℝ) ^ (7 / 8 : ℝ) := by positivity
            nlinarith
        _ ≤ (9 / 4 - 1 / 1000 : ℝ) * VV n n.sqrt :=
            mul_le_mul_of_nonneg_left hfl (by norm_num)
        _ ≤ VV n (Z1 n) := hlo
    have hVpos : 0 < VV n (Z1 n) := lt_of_lt_of_le (by positivity) hVge
    have hVs : VV n n.sqrt ≤ VV n (Z1 n) / (9 / 4 - 1 / 1000 : ℝ) := by
      rw [le_div_iff₀ (by norm_num)]
      linarith [hlo]
    have hq1 : ((targetSet n).card : ℝ) / VV n (Z1 n) ≤ (157 / 4000) / (9 / 4 - 1 / 1000) := by
      have hb := hbound n (le_trans hX13 hnX) he
      have hq2 : VV n n.sqrt / VV n (Z1 n) ≤ 1 / (9 / 4 - 1 / 1000 : ℝ) := by
        rw [div_le_iff₀ hVpos]
        have h3 : VV n (Z1 n) / (9 / 4 - 1 / 1000 : ℝ) =
            1 / (9 / 4 - 1 / 1000 : ℝ) * VV n (Z1 n) := by ring
        linarith [hVs, h3]
      calc ((targetSet n).card : ℝ) / VV n (Z1 n)
          ≤ (157 / 4000 : ℝ) * VV n n.sqrt / VV n (Z1 n) := by gcongr
        _ = (157 / 4000 : ℝ) * (VV n n.sqrt / VV n (Z1 n)) := by ring
        _ ≤ (157 / 4000 : ℝ) * (1 / (9 / 4 - 1 / 1000 : ℝ)) := by gcongr
        _ = (157 / 4000 : ℝ) / (9 / 4 - 1 / 1000 : ℝ) := by ring
    have hsq : 2 * ((n.sqrt : ℕ) : ℝ) / VV n (Z1 n) ≤ 1 / (c0 * (X : ℝ) ^ (3 / 8 : ℝ)) := by
      have hn12 : ((n.sqrt : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
      have hstep1 : 2 * ((n.sqrt : ℕ) : ℝ) / VV n (Z1 n) ≤
          2 * (n : ℝ) ^ (1 / 2 : ℝ) / (2 * c0 * (n : ℝ) ^ (7 / 8 : ℝ)) := by
        have : 0 < 2 * c0 * (n : ℝ) ^ (7 / 8 : ℝ) := by positivity
        gcongr
      have hstep2 : 2 * (n : ℝ) ^ (1 / 2 : ℝ) / (2 * c0 * (n : ℝ) ^ (7 / 8 : ℝ)) =
          1 / (c0 * (n : ℝ) ^ (3 / 8 : ℝ)) := by
        have h1 : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (7 / 8 : ℝ) = ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹ := by
          rw [← Real.rpow_sub hnpos, show (1 / 2 - 7 / 8 : ℝ) = -(3 / 8) by norm_num,
            Real.rpow_neg hnpos.le]
        calc 2 * (n : ℝ) ^ (1 / 2 : ℝ) / (2 * c0 * (n : ℝ) ^ (7 / 8 : ℝ))
            = ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (7 / 8 : ℝ)) / c0 := by ring
          _ = ((n : ℝ) ^ (3 / 8 : ℝ))⁻¹ / c0 := by rw [h1]
          _ = 1 / (c0 * (n : ℝ) ^ (3 / 8 : ℝ)) := by ring
      have hstep3 : 1 / (c0 * (n : ℝ) ^ (3 / 8 : ℝ)) ≤ 1 / (c0 * (X : ℝ) ^ (3 / 8 : ℝ)) := by
        apply one_div_le_one_div_of_le
        · positivity
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnX) (by norm_num)) hc0.le
      linarith
    have hsum1 : (∑ j ∈ range 8, ((Rj j n).card : ℝ)) ≤
        ((targetSet n).card : ℝ) + 2 * ((n.sqrt : ℕ) : ℝ) := by
      have := rect_sum_le n hn2
      exact_mod_cast this
    rw [← Finset.sum_div]
    calc (∑ j ∈ range 8, ((Rj j n).card : ℝ)) / VV n (Z1 n)
        ≤ (((targetSet n).card : ℝ) + 2 * ((n.sqrt : ℕ) : ℝ)) / VV n (Z1 n) :=
          div_le_div_of_nonneg_right hsum1 hVpos.le
      _ = ((targetSet n).card : ℝ) / VV n (Z1 n) + 2 * ((n.sqrt : ℕ) : ℝ) / VV n (Z1 n) := by ring
      _ ≤ (157 / 4000) / (9 / 4 - 1 / 1000) + 1 / (c0 * (X : ℝ) ^ (3 / 8 : ℝ)) := by
          linarith [hq1, hsq]
  have hXp : 1 / (c0 * (X : ℝ) ^ (3 / 8 : ℝ)) ≤ 1 / 10000 := by
    have h1 : 10000 / c0 ≤ (X : ℝ) ^ (3 / 8 : ℝ) := hN2 X hXN2
    have h2 : (10000 : ℝ) ≤ c0 * (X : ℝ) ^ (3 / 8 : ℝ) := by
      have := (div_le_iff₀ hc0).mp h1
      linarith
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hUpper : ∑ n ∈ BX X, ∑ j ∈ range 8, ((Rj j n).card : ℝ) / VV n (Z1 n) ≤
      ((157 / 4000) / (9 / 4 - 1 / 1000) + 1 / 10000) * ((BX X).card : ℝ) := by
    calc ∑ n ∈ BX X, ∑ j ∈ range 8, ((Rj j n).card : ℝ) / VV n (Z1 n)
        ≤ ∑ _n ∈ BX X,
            ((157 / 4000) / (9 / 4 - 1 / 1000) + 1 / (c0 * (X : ℝ) ^ (3 / 8 : ℝ))) :=
          Finset.sum_le_sum hU
      _ = ((157 / 4000) / (9 / 4 - 1 / 1000) + 1 / (c0 * (X : ℝ) ^ (3 / 8 : ℝ))) *
            ((BX X).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ((157 / 4000) / (9 / 4 - 1 / 1000) + 1 / 10000) * ((BX X).card : ℝ) := by
          have := hXp
          gcongr
  have hK : (1753 / 3000 : ℝ) ^ 2 * (3 / 50) ≤ ∑ j ∈ range 8, Kj j := by
    calc (1753 / 3000 : ℝ) ^ 2 * (3 / 50)
        ≤ (1753 / 3000 : ℝ) ^ 2 * ∑ j ∈ range 8,
            ((bJ j - aJ j) / (bJ j * (1 - aJ j)) * ((dJ j - cJ j) / (dJ j * (1 - cJ j)))) := by
          have := mass_cert
          nlinarith
      _ = ∑ j ∈ range 8, (1753 / 3000 : ℝ) ^ 2 *
            ((bJ j - aJ j) / (bJ j * (1 - aJ j)) * ((dJ j - cJ j) / (dJ j * (1 - cJ j)))) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ range 8, Kj j := Finset.sum_le_sum (fun j hj => K_lower j hj)
  have hnum : (1753 / 3000 : ℝ) ^ 2 * (3 / 50) - 8 / 100000 >
      (157 / 4000) / (9 / 4 - 1 / 1000) + 1 / 10000 := by norm_num
  have hchain := le_trans hL hUpper
  have hfin : (∑ j ∈ range 8, Kj j - 8 / 100000) ≤ (157 / 4000) / (9 / 4 - 1 / 1000) + 1 / 10000 :=
    le_of_mul_le_mul_right hchain hcardR
  linarith [hK]
end

open Refuted91bff2b69889074a08399fcAux in
theorem Conjectures.Cuts.Refuted631e93bf85686e489b2dc5a : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | (x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)) ∧ x2 x3 < (x3 - x4).minFac ∧ Nat.Prime (x3 - x4).minFac ∧ Nat.Prime ((x3 - x4) / (x3 - x4).minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → ℝ → ℕ := fun (x5 : ℕ) (x6 : ℝ) => ⌊(↑x5 : ℝ) ^ ((1 / 2 : ℝ) - x6)⌋₊; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (2 / 5 : ℝ)⌋₊; have x7 : ℕ → ℝ → ℝ → Finset ℕ := fun (x7 : ℕ) (x8 x9 : ℝ) => {x10 ∈ x3 x7 | x10.minFac ≤ x5 x7 x8 ∧ (x7 - x10).minFac ≤ x5 x7 x8 ∧ x6 x7 < x10.minFac ∧ (↑(x7 - x10).minFac : ℝ) * (↑x7 : ℝ) ^ x9 < (↑x10.minFac : ℝ)}; ∀ (x8 x9 : ℝ), (0 : ℝ) < x8 → x8 < (1 / 10 : ℝ) → (0 : ℝ) < x9 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (↑{x17 ∈ x7 x14 x8 x9 | x6 x14 < (x14 - x17).minFac ∧ ¬(x17.minFac = x17 / x17.minFac ∨ (x14 - x17).minFac = (x14 - x17) / (x14 - x17).minFac) ∧ ¬x17.minFac ≤ (x14 - x17).minFac}.card : ℝ) ≤ (157 / 4000 : ℝ) * x4 x14) := by
  first
  | exact refutation_main
