import Goldbach.Linnik4SeriesAuxLaws
import Goldbach.LinnikSeriesAuxTailMain

/-!
# 4T · the tail of the weighted series and the uniform estimate (plan §2.7, items 4–6)

* `kbar_sum_le`: `Σ_{d ∈ T} K̄(o_d) h(d) / o_d ≤ σ` for eligible `d` prime to 3
  (`σ = Σ_{3 ∤ d} K̄(o_d) h(d) / o_d`, via `h(3d) = h(d)` and `o_{3d} = lcm(2, o_d)`).
* `localMass3_split`: retained moduli, moderate moduli `d ≤ B`, and the Rankin remainder.
* `uniform_main`: for a fixed finite family of retained moduli with periods, uniformly in the
  kinds `ks` of length `1 … 4`, the normalized pattern sum of `localMass3` lies between the
  retained part `Y` and `Y + 2^(-k) (σ - retained4) + ε`, and `Y` is within `ε` of the limit
  `Z = 2^(-k) Σ h(d) lawZ / o^k`.
-/

namespace Goldbach.Lk4T

open Finset Filter Goldbach.Linnik Goldbach.Linnik4 Goldbach.LkG
open scoped Classical Topology

noncomputable section

/-! ### `σ` over the moduli prime to 3 -/

lemma orderOf_two_zmod3 : orderOf (2 : ZMod 3) = 2 :=
  orderOf_eq_prime (by decide) (by decide)

lemma ord_three_mul {d : ℕ} (hd : ¬ 3 ∣ d) : ord (3 * d) = Nat.lcm 2 (ord d) := by
  have hcop : Nat.Coprime 3 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd
  rw [ord_eq_orderOf, ord_eq_orderOf]
  have e := MulEquiv.orderOf_eq (ZMod.chineseRemainder hcop).toMulEquiv 2
  rw [← e]
  have h2 : (ZMod.chineseRemainder hcop).toMulEquiv 2 = ((2 : ZMod 3), (2 : ZMod d)) := by
    show (ZMod.chineseRemainder hcop) 2 = _
    rw [map_ofNat]; rfl
  rw [h2, Prod.orderOf_mk, orderOf_two_zmod3]

lemma hWeight_three_mul {d : ℕ} (he : eligible d) (hd : ¬ 3 ∣ d) :
    eligible (3 * d) ∧ hWeight (3 * d) = hWeight d := by
  have hcop : Nat.Coprime 3 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd
  have he3 : eligible (3 * d) :=
    ⟨Odd.mul (by decide) he.1, (Nat.squarefree_mul hcop).mpr
      ⟨Irreducible.squarefree Nat.prime_three, he.2⟩⟩
  refine ⟨he3, ?_⟩
  unfold hWeight
  rw [if_pos he3, if_pos he, Nat.Coprime.primeFactors_mul hcop,
    Nat.Prime.primeFactors Nat.prime_three]
  have hdisj : Disjoint ({3} : Finset ℕ) d.primeFactors := by
    rw [disjoint_singleton_left]
    intro h
    exact hd (Nat.dvd_of_mem_primeFactors h)
  rw [prod_union hdisj, prod_singleton]
  norm_num

lemma kbar_term {d : ℕ} (he : eligible d) (hd : ¬ 3 ∣ d) :
    Kbar (ord d) * hWeight d / ord d = orderTerm d + orderTerm (3 * d) := by
  obtain ⟨_, hw⟩ := hWeight_three_mul he hd
  unfold orderTerm
  rw [hw, ord_three_mul hd]
  have ho : 0 < ord d := (ord_pos_and_pow he).1
  have hoR : (0 : ℝ) < ord d := by exact_mod_cast ho
  unfold Kbar
  rcases Nat.even_or_odd (ord d) with h | h
  · have hm : ord d % 2 ≠ 1 := by rw [Nat.even_iff] at h; omega
    rw [Nat.lcm_eq_right (even_iff_two_dvd.mp h), if_neg hm]
    ring
  · have hm : ord d % 2 = 1 := Nat.odd_iff.mp h
    rw [Nat.Coprime.lcm_eq_mul (Nat.coprime_two_left.mpr h), if_pos hm]
    push_cast
    field_simp
    ring

theorem kbar_sum_le (hs : lk_order_sum) (T : Finset ℕ) (hT : ∀ d ∈ T, eligible d ∧ ¬ 3 ∣ d) :
    ∑ d ∈ T, Kbar (ord d) * hWeight d / ord d ≤ sigma := by
  rw [sum_congr rfl fun d hd => kbar_term (hT d hd).1 (hT d hd).2, sum_add_distrib]
  have hinj : Set.InjOn (fun d => 3 * d) (T : Set ℕ) := fun a _ b _ h => by
    simpa using h
  rw [← sum_image (f := orderTerm) hinj]
  have hdisj : Disjoint T (T.image fun d => 3 * d) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := mem_image.mp hb
    exact (hT _ ha).2 (dvd_mul_right 3 b)
  rw [← sum_union hdisj]
  exact hs.1.sum_le_tsum _ (fun d _ => orderTerm_nonneg d)

/-! ### Splitting the local mass -/

lemma localMass3_split {n : ℕ} (hn : n ≠ 0) (Ds : Finset ℕ) (hDs : ∀ d ∈ Ds, ¬ 3 ∣ d)
    {B : ℝ} (hB : 0 ≤ B) :
    localMass3 n = ∑ d ∈ Ds, (if d ∣ n then hWeight d else 0) +
      ∑ d ∈ (Icc 1 ⌊B⌋₊).filter (fun d => d ∉ Ds ∧ ¬ 3 ∣ d), (if d ∣ n then hWeight d else 0) +
      ∑ d ∈ n.divisors.filter (fun d : ℕ => ¬ 3 ∣ d ∧ d ∉ Ds ∧ B < (d : ℝ)), hWeight d := by
  have hpos : ∀ d, d ∣ n → 1 ≤ d := fun d h => Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn)
  have e1 : ∑ d ∈ Ds, (if d ∣ n then hWeight d else 0) =
      ∑ d ∈ n.divisors.filter (fun d => ¬ 3 ∣ d ∧ d ∈ Ds), hWeight d := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, hdn⟩; exact ⟨⟨hdn, hn⟩, hDs d hd, hd⟩
    · rintro ⟨⟨hdn, -⟩, -, hd⟩; exact ⟨hd, hdn⟩
  have e2 : ∑ d ∈ (Icc 1 ⌊B⌋₊).filter (fun d => d ∉ Ds ∧ ¬ 3 ∣ d),
      (if d ∣ n then hWeight d else 0) =
      ∑ d ∈ n.divisors.filter (fun d : ℕ => ¬ 3 ∣ d ∧ d ∉ Ds ∧ (d : ℝ) ≤ B), hWeight d := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    have hfl : d ≤ ⌊B⌋₊ ↔ (d : ℝ) ≤ B := Nat.le_floor_iff hB
    constructor
    · rintro ⟨⟨⟨_, h2⟩, hdD, h3⟩, hdn⟩
      exact ⟨⟨hdn, hn⟩, h3, hdD, hfl.mp h2⟩
    · rintro ⟨⟨hdn, -⟩, h3, hdD, hdB⟩
      exact ⟨⟨⟨hpos d hdn, hfl.mpr hdB⟩, hdD, h3⟩, hdn⟩
  have e3 : ∑ d ∈ n.divisors.filter (fun d : ℕ => ¬ 3 ∣ d ∧ d ∉ Ds ∧ (d : ℝ) ≤ B), hWeight d +
      ∑ d ∈ n.divisors.filter (fun d : ℕ => ¬ 3 ∣ d ∧ d ∉ Ds ∧ B < (d : ℝ)), hWeight d =
      ∑ d ∈ n.divisors.filter (fun d => ¬ 3 ∣ d ∧ d ∉ Ds), hWeight d := by
    rw [← sum_filter_add_sum_filter_not (n.divisors.filter (fun d => ¬ 3 ∣ d ∧ d ∉ Ds))
      (fun d : ℕ => (d : ℝ) ≤ B), filter_filter, filter_filter]
    congr 2
    · ext d; simp only [mem_filter]; tauto
    · ext d; simp only [mem_filter, not_le]; tauto
  have e4 : ∑ d ∈ n.divisors.filter (fun d => ¬ 3 ∣ d ∧ d ∈ Ds), hWeight d +
      ∑ d ∈ n.divisors.filter (fun d => ¬ 3 ∣ d ∧ d ∉ Ds), hWeight d = localMass3 n := by
    unfold localMass3
    rw [← sum_filter_add_sum_filter_not (n.divisors.filter (fun d => ¬ 3 ∣ d)) (fun d => d ∈ Ds),
      filter_filter, filter_filter]
  rw [e1, e2, add_assoc, e3, e4]

/-! ### Small list lemmas -/

lemma list_abs_sum_le {α : Type*} (l : List α) (f : α → ℝ) :
    |(l.map f).sum| ≤ (l.map fun a => |f a|).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

lemma list_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_sum_div {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum / c = (l.map fun a => f a / c).sum := by
  rw [div_eq_mul_inv, ← List.sum_map_mul_right]
  rfl

lemma list_sum_comm {α β : Type*} (as : List α) (bs : List β) (f : α → β → ℝ) :
    (as.map fun a => (bs.map fun b => f a b).sum).sum =
      (bs.map fun b => (as.map fun a => f a b).sum).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

lemma prod_div_pow (L : ℕ → ℕ) (l : ℝ) :
    ∀ ks : List ℕ, (((ks.map L).prod : ℕ) : ℝ) / l ^ ks.length =
      (ks.map fun k => (L k : ℝ) / l).prod
  | [] => by simp
  | k :: ks => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul]
    rw [← prod_div_pow L l ks, pow_succ]
    by_cases hl : l = 0
    · subst hl; simp
    · field_simp

lemma list_prod_le_one : ∀ as : List ℝ, (∀ a ∈ as, 0 ≤ a ∧ a ≤ 1) → as.prod ≤ 1
  | [], _ => by simp
  | a :: as, h => by
    rw [List.prod_cons]
    have h1 := h a List.mem_cons_self
    have h2 := list_prod_le_one as fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h3 : 0 ≤ as.prod := List.prod_nonneg fun b hb => (h b (List.mem_cons_of_mem _ hb)).1
    nlinarith

lemma prod_close {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ as : List ℝ, (∀ a ∈ as, 0 ≤ a ∧ a ≤ 1 ∧ |a - 1 / 2| ≤ δ) →
      |as.prod - (1 / 2) ^ as.length| ≤ as.length * δ
  | [], _ => by simp
  | a :: as, h => by
    obtain ⟨h0, h1, h2⟩ := h a List.mem_cons_self
    have ih := prod_close hδ as fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hP0 : 0 ≤ as.prod := List.prod_nonneg fun b hb => (h b (List.mem_cons_of_mem _ hb)).1
    have hP1 : as.prod ≤ 1 := list_prod_le_one as fun b hb =>
      ⟨(h b (List.mem_cons_of_mem _ hb)).1, (h b (List.mem_cons_of_mem _ hb)).2.1⟩
    simp only [List.prod_cons, List.length_cons, pow_succ]
    have e : a * as.prod - (1 / 2) ^ as.length * (1 / 2) =
        (a - 1 / 2) * as.prod + (1 / 2) * (as.prod - (1 / 2) ^ as.length) := by ring
    rw [e]
    calc |(a - 1 / 2) * as.prod + 1 / 2 * (as.prod - (1 / 2) ^ as.length)|
        ≤ |a - 1 / 2| * as.prod + 1 / 2 * |as.prod - (1 / 2) ^ as.length| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ δ * 1 + 1 / 2 * (as.length * δ) := by gcongr
      _ ≤ ((as.length + 1 : ℕ) : ℝ) * δ := by
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg as.length : (0 : ℝ) ≤ as.length) hδ]

/-! ### The weighted series along a pattern -/

lemma lam3_mod (κ : ℝ) (n : ℕ) : lam3 κ n = lam3 κ (n % 3) := by
  simp [lam3]

/-- The class factor of a list of kinds for a target class `t`. -/
def lamK (κ : ℝ) (t : ℕ) (ks : List ℕ) : ℝ := lam3 κ ((((t : ℤ) + sh ks) % 3).toNat)

lemma lenK_lt {l : ℕ} (k : ℕ) : lenK l k ≤ l ∧ l / 2 ≤ lenK l k ∧ 2 * lenK l k + 1 ≥ l ∧
    2 * lenK l k ≤ l + 1 := by
  unfold lenK; split_ifs <;> omega

lemma dZ_le {l : ℕ} : ∀ k j, j < lenK l k → |dZ k j| ≤ 2 ^ l := fun _ _ hj => dZ_abs hj

/-- The class factor comes out of the pattern sum. -/
theorem patCount_seriesW {N : ℕ} (κ : ℝ) (m : Mono) (hlen : (kinds m).length ≤ 4)
    (hN : 4 * 2 ^ ell N < N) :
    patCount N m (seriesW κ) =
      lamK κ (N % 3) (kinds m) * TS (lenK (ell N)) (kinds m) (fun y => localMass3 y.toNat) N := by
  rw [patCount_eq]
  set φ : ℤ → ℝ := fun z => lam3 κ z.toNat
  have hwin : ∀ y : ℤ, |y - N| ≤ (kinds m).length * (2 : ℤ) ^ ell N →
      seriesW κ y.toNat = φ (y % 3) * localMass3 y.toNat := by
    intro y hy
    have h1 : ((kinds m).length : ℤ) * 2 ^ ell N ≤ 4 * 2 ^ ell N := by
      gcongr; exact_mod_cast hlen
    have h2 : (4 : ℤ) * 2 ^ ell N < N := by exact_mod_cast hN
    have hy0 : 0 ≤ y := by have := abs_le.mp hy; linarith
    simp only [seriesW, φ]
    congr 1
    rw [lam3_mod]
    congr 1
    omega
  rw [TS_congr (lenK (ell N)) dZ_le (kinds m) _ _ _ hwin, TS_mod3]
  congr 1
  simp only [φ, lamK]
  congr 2
  omega

/-! ### Pieces of the uniform estimate -/

lemma lenK_half {l : ℕ} (hl : 0 < l) (k : ℕ) :
    0 ≤ (lenK l k : ℝ) / l ∧ (lenK l k : ℝ) / l ≤ 1 ∧ |(lenK l k : ℝ) / l - 1 / 2| ≤ 1 / l := by
  obtain ⟨h1, _, h3, h4⟩ := lenK_lt (l := l) k
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have h1' : (lenK l k : ℝ) ≤ l := by exact_mod_cast h1
  have h3' : (l : ℝ) ≤ 2 * lenK l k + 1 := by exact_mod_cast h3
  have h4' : 2 * (lenK l k : ℝ) ≤ l + 1 := by exact_mod_cast h4
  refine ⟨by positivity, (div_le_one hlR).mpr h1', ?_⟩
  have e : (lenK l k : ℝ) / l - 1 / 2 = (2 * lenK l k - l) / (2 * l) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * l), div_le_div_iff₀ (by positivity) hlR]
  have : |2 * (lenK l k : ℝ) - l| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

lemma rho_bounds {l : ℕ} (hl : 0 < l) (ks : List ℕ) (hk4 : ks.length ≤ 4) :
    0 ≤ (((ks.map (lenK l)).prod : ℕ) : ℝ) / (l : ℝ) ^ ks.length ∧
      (((ks.map (lenK l)).prod : ℕ) : ℝ) / (l : ℝ) ^ ks.length ≤ 1 ∧
      |(((ks.map (lenK l)).prod : ℕ) : ℝ) / (l : ℝ) ^ ks.length - (1 / 2) ^ ks.length| ≤ 4 / l := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  rw [prod_div_pow (lenK l) l ks]
  have hall : ∀ a ∈ ks.map fun k => (lenK l k : ℝ) / l, 0 ≤ a ∧ a ≤ 1 ∧ |a - 1 / 2| ≤ 1 / l := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    exact lenK_half hl k
  refine ⟨List.prod_nonneg fun a ha => (hall a ha).1,
    list_prod_le_one _ fun a ha => ⟨(hall a ha).1, (hall a ha).2.1⟩, ?_⟩
  have h := prod_close (by positivity) _ hall
  rw [List.length_map] at h
  have hkR : (ks.length : ℝ) ≤ 4 := by exact_mod_cast hk4
  calc _ ≤ (ks.length : ℝ) * (1 / l) := h
    _ ≤ 4 * (1 / l) := by gcongr
    _ = 4 / l := by ring

lemma window_pos {N l : ℕ} (hN : 4 * 2 ^ l < N) {ks : List ℕ} (hk4 : ks.length ≤ 4) {y : ℤ}
    (hy : |y - N| ≤ ks.length * (2 : ℤ) ^ l) : 0 < y ∧ y.toNat ≤ 2 * N := by
  have h1 : (ks.length : ℤ) * 2 ^ l ≤ 4 * 2 ^ l := by gcongr; exact_mod_cast hk4
  have h2 : (4 : ℤ) * 2 ^ l < N := by exact_mod_cast hN
  have hy' := abs_le.mp hy
  constructor <;> omega

/-- Moderate moduli outside the retained family. -/
def SBf (Ds : Finset ℕ) (B : ℝ) : Finset ℕ := (Icc 1 ⌊B⌋₊).filter (fun d => d ∉ Ds ∧ ¬ 3 ∣ d)
/-- The Rankin remainder of the local mass. -/
def RBf (Ds : Finset ℕ) (B : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d : ℕ => ¬ 3 ∣ d ∧ d ∉ Ds ∧ B < (d : ℝ)), hWeight d

lemma ind_eq {d : ℕ} {y : ℤ} (hy : 0 ≤ y) :
    (if d ∣ y.toNat then hWeight d else 0) = hWeight d * (if ((y : ZMod d) = 0) then 1 else 0) := by
  have : d ∣ y.toNat ↔ ((y : ZMod d) = 0) := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.toNat_of_nonneg hy]
    exact Int.natCast_dvd_natCast.symm
  by_cases h : d ∣ y.toNat
  · rw [if_pos h, if_pos (this.mp h), mul_one]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h')), mul_zero]

theorem TS_decomp {N : ℕ} (hN : 4 * 2 ^ ell N < N) {ks : List ℕ} (hk4 : ks.length ≤ 4)
    (Ds : Finset ℕ) (hDs : ∀ d ∈ Ds, 0 < d ∧ ¬ 3 ∣ d) {B : ℝ} (hB : 0 ≤ B) :
    TS (lenK (ell N)) ks (fun y => localMass3 y.toNat) N =
      ∑ d ∈ Ds, hWeight d * (cntG (lenK (ell N)) d ks (N : ZMod d) : ℝ) +
      ∑ d ∈ SBf Ds B, hWeight d * (cntG (lenK (ell N)) d ks (N : ZMod d) : ℝ) +
      TS (lenK (ell N)) ks (fun y => RBf Ds B y.toNat) N := by
  set L := lenK (ell N)
  have hwin : ∀ y : ℤ, |y - N| ≤ ks.length * (2 : ℤ) ^ ell N →
      localMass3 y.toNat = (∑ d ∈ Ds, hWeight d * (if ((y : ZMod d) = 0) then 1 else 0) +
        ∑ d ∈ SBf Ds B, hWeight d * (if ((y : ZMod d) = 0) then 1 else 0)) + RBf Ds B y.toNat := by
    intro y hy
    obtain ⟨hy0, _⟩ := window_pos hN hk4 hy
    have hyn : y.toNat ≠ 0 := by omega
    rw [localMass3_split hyn Ds (fun d hd => (hDs d hd).2) hB]
    simp only [ind_eq hy0.le]
    rfl
  rw [TS_congr L dZ_le ks _ _ _ hwin, TS_add, TS_add, TS_sum, TS_sum]
  have e1 : ∀ d ∈ Ds, TS L ks (fun y => hWeight d * (if ((y : ZMod d) = 0) then 1 else 0)) N =
      hWeight d * (cntG L d ks (N : ZMod d) : ℝ) := fun d hd => by
    rw [TS_smul, TS_ind (hDs d hd).1, Int.cast_natCast]
  have e2 : ∀ d ∈ SBf Ds B, TS L ks (fun y => hWeight d * (if ((y : ZMod d) = 0) then 1 else 0))
      N = hWeight d * (cntG L d ks (N : ZMod d) : ℝ) := fun d hd => by
    have : 0 < d := by simp only [SBf, mem_filter, mem_Icc] at hd; omega
    rw [TS_smul, TS_ind this, Int.cast_natCast]
  rw [sum_congr rfl e1, sum_congr rfl e2]

lemma cnt_atom {d : ℕ} (he : eligible d) {l : ℕ} (hl : 2 ≤ l) (k₀ : ℕ) (ks' : List ℕ)
    (c : ZMod d) :
    (cntG (lenK l) d (k₀ :: ks') c : ℝ) ≤
      (((k₀ :: ks').map (lenK l)).prod : ℕ) * (Kbar (ord d) / ord d + 1 / ((l / 2 : ℕ) : ℝ)) := by
  have hE1 : 0 < l / 2 := by omega
  have hLE : ∀ k, l / 2 ≤ lenK l k := fun k => (lenK_lt k).2.1
  have h := pG_atom he.1 (lenK l) hE1 ks' k₀ c fun k _ => hLE k
  have h2 := inv_ord4_le he.1
  have hP : 0 < ((k₀ :: ks').map (lenK l)).prod := List.prod_pos fun x hx => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact lt_of_lt_of_le hE1 (hLE k)
  have hPR : (0 : ℝ) < (((k₀ :: ks').map (lenK l)).prod : ℕ) := by exact_mod_cast hP
  have hcnt : (cntG (lenK l) d (k₀ :: ks') c : ℝ) =
      (((k₀ :: ks').map (lenK l)).prod : ℕ) * pG (lenK l) d (k₀ :: ks') c := by
    unfold pG; field_simp
  rw [hcnt]
  apply mul_le_mul_of_nonneg_left _ hPR.le
  linarith

lemma main_err_row {d o l : ℕ} (he : eligible d) (ho : 0 < o) (h4 : (4 : ZMod d) ^ o = 1)
    (hl : 2 ≤ l) (ks : List ℕ) (hk4 : ks.length ≤ 4) (c : ZMod d) :
    |(cntG (lenK l) d ks c : ℝ) / (l : ℝ) ^ ks.length -
      (1 / 2) ^ ks.length * (lawZ d o ks c : ℝ) / (o : ℝ) ^ ks.length| ≤ (16 * o + 4) / l := by
  have hd0 : 0 < d := he.1.pos
  have hl0 : 0 < l := by omega
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl0
  have hoR : (0 : ℝ) < o := by exact_mod_cast ho
  have hE1 : 0 < l / 2 := by omega
  have hLE : ∀ k, l / 2 ≤ lenK l k := fun k => (lenK_lt k).2.1
  have hLpos : ∀ k, 0 < lenK l k := fun k => lt_of_lt_of_le hE1 (hLE k)
  obtain ⟨hρ0, hρ1, hρc⟩ := rho_bounds hl0 ks hk4
  set ρ := (((ks.map (lenK l)).prod : ℕ) : ℝ) / (l : ℝ) ^ ks.length with hρ
  have hcnt : (cntG (lenK l) d ks c : ℝ) / (l : ℝ) ^ ks.length = ρ * pG (lenK l) d ks c := by
    rw [hρ]; unfold pG
    have : (0 : ℝ) < ((ks.map (lenK l)).prod : ℕ) := by
      exact_mod_cast List.prod_pos fun x hx => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hLpos k
    field_simp
  have hlaw : (1 / 2) ^ ks.length * (lawZ d o ks c : ℝ) / (o : ℝ) ^ ks.length =
      (1 / 2) ^ ks.length * pG (fun _ => o) d ks c := by
    unfold pG lawZ
    simp only [List.map_const', List.prod_replicate, Nat.cast_pow]
    ring
  have hhyb := pG_hybrid (lenK l) ho hE1 (posN_period hd0 h4) ks c fun k _ => hLE k
  have hq0 := pG_nonneg (fun _ => o) d ks c
  have hq1 := pG_le_one (L := fun _ => o) (ks := ks) (fun _ _ => ho) c
  rw [hcnt, hlaw]
  have e : ρ * pG (lenK l) d ks c - (1 / 2) ^ ks.length * pG (fun _ => o) d ks c =
      ρ * (pG (lenK l) d ks c - pG (fun _ => o) d ks c) +
        (ρ - (1 / 2) ^ ks.length) * pG (fun _ => o) d ks c := by ring
  rw [e]
  have hkR : (ks.length : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hEl : (l : ℝ) ≤ 4 * ((l / 2 : ℕ) : ℝ) := by
    have : l ≤ 4 * (l / 2) := by omega
    exact_mod_cast this
  have hER : (0 : ℝ) < ((l / 2 : ℕ) : ℝ) := by exact_mod_cast hE1
  have e2 : (ks.length : ℝ) * o / ((l / 2 : ℕ) : ℝ) ≤ 16 * o / l := by
    rw [div_le_div_iff₀ hER hlR]
    nlinarith [mul_le_mul_of_nonneg_right hkR (by positivity : (0 : ℝ) ≤ o * l),
      mul_le_mul_of_nonneg_left hEl (by positivity : (0 : ℝ) ≤ 4 * o)]
  calc |ρ * (pG (lenK l) d ks c - pG (fun _ => o) d ks c) +
        (ρ - (1 / 2) ^ ks.length) * pG (fun _ => o) d ks c|
      ≤ ρ * |pG (lenK l) d ks c - pG (fun _ => o) d ks c| +
          |ρ - (1 / 2) ^ ks.length| * pG (fun _ => o) d ks c := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg hq0]
    _ ≤ 1 * (16 * o / l) + 4 / l * 1 := by
        gcongr
        exact hhyb.trans e2
    _ = (16 * o + 4) / l := by ring

/-! ### The uniform estimate -/

/-- Hypotheses on the retained moduli `(d, o)`: eligible, prime to 3, `4^o ≡ 1 (mod d)`. -/
def RowsOK (rows : List (ℕ × ℕ)) : Prop :=
  (rows.map Prod.fst).Nodup ∧ ∀ p ∈ rows, eligible p.1 ∧ ¬ 3 ∣ p.1 ∧ 0 < p.2 ∧
    (4 : ZMod p.1) ^ p.2 = 1

/-- The normalized pattern sum of the local mass. -/
def Tn (N : ℕ) (ks : List ℕ) : ℝ :=
  TS (lenK (ell N)) ks (fun y => localMass3 y.toNat) N / (ell N : ℝ) ^ ks.length

/-- Its retained part. -/
def Yn (rows : List (ℕ × ℕ)) (N : ℕ) (ks : List ℕ) : ℝ :=
  (rows.map fun p => hWeight p.1 * (cntG (lenK (ell N)) p.1 ks (N : ZMod p.1) : ℝ)).sum /
    (ell N : ℝ) ^ ks.length

/-- The limit of the retained part. -/
def Zn (rows : List (ℕ × ℕ)) (N : ℕ) (ks : List ℕ) : ℝ :=
  (rows.map fun p => hWeight p.1 * ((1 / 2) ^ ks.length * (lawZ p.1 p.2 ks (N : ZMod p.1) : ℝ) /
    (p.2 : ℝ) ^ ks.length)).sum

lemma TS_nonneg (L : ℕ → ℕ) (ks : List ℕ) (g : ℤ → ℝ) (x : ℤ) (h : ∀ y, 0 ≤ g y) :
    0 ≤ TS L ks g x := by
  induction ks generalizing x with
  | nil => exact h x
  | cons k ks ih => exact sum_nonneg fun j _ => ih _

lemma Yn_Zn {rows : List (ℕ × ℕ)} (hrow : ∀ p ∈ rows, eligible p.1 ∧ ¬ 3 ∣ p.1 ∧ 0 < p.2 ∧
    (4 : ZMod p.1) ^ p.2 = 1) {N : ℕ} (hl : 2 ≤ ell N) (ks : List ℕ) (hk4 : ks.length ≤ 4) :
    |Yn rows N ks - Zn rows N ks| ≤
      (rows.map fun p => hWeight p.1 * (16 * (p.2 : ℝ) + 4)).sum / ell N := by
  unfold Yn Zn
  rw [list_sum_div, ← list_sum_sub]
  refine (list_abs_sum_le _ _).trans ?_
  rw [list_sum_div]
  refine List.sum_le_sum fun p hp => ?_
  obtain ⟨he, _, ho, h4⟩ := hrow p hp
  have hW := hW_nonneg p.1
  have h := main_err_row he ho h4 hl ks hk4 (N : ZMod p.1)
  have e : hWeight p.1 * (cntG (lenK (ell N)) p.1 ks (N : ZMod p.1) : ℝ) / (ell N : ℝ) ^ ks.length -
      hWeight p.1 * ((1 / 2) ^ ks.length * (lawZ p.1 p.2 ks (N : ZMod p.1) : ℝ) /
        (p.2 : ℝ) ^ ks.length) = hWeight p.1 * ((cntG (lenK (ell N)) p.1 ks (N : ZMod p.1) : ℝ) /
          (ell N : ℝ) ^ ks.length - (1 / 2) ^ ks.length * (lawZ p.1 p.2 ks (N : ZMod p.1) : ℝ) /
            (p.2 : ℝ) ^ ks.length) := by ring
  rw [e, abs_mul, abs_of_nonneg hW]
  calc _ ≤ hWeight p.1 * ((16 * (p.2 : ℝ) + 4) / ell N) := mul_le_mul_of_nonneg_left h hW
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem uniform_main (hc : lk_cutoff) (ha : lk_arithmetic) (hs : lk_order_sum)
    {rows : List (ℕ × ℕ)} (hrows : RowsOK rows)
    (hret : retained4 ≤ (rows.map fun p => Kbar (ord p.1) * hWeight p.1 / ord p.1).sum) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, 4 * 2 ^ ell N < N ∧ ∀ ks : List ℕ, 1 ≤ ks.length →
      ks.length ≤ 4 → Yn rows N ks ≤ Tn N ks ∧
        Tn N ks ≤ Yn rows N ks + (1 / 2) ^ ks.length * (sigma - retained4) + ε ∧
        |Yn rows N ks - Zn rows N ks| ≤ ε := by
  intro ε hε
  obtain ⟨hnd, hrow⟩ := hrows
  set Ds : Finset ℕ := (rows.map Prod.fst).toFinset with hDs
  have hDs3 : ∀ d ∈ Ds, eligible d ∧ ¬ 3 ∣ d := by
    intro d hd
    rw [hDs, List.mem_toFinset, List.mem_map] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    exact ⟨(hrow p hp).1, (hrow p hp).2.1⟩
  have hDsum : ∀ f : ℕ → ℝ, ∑ d ∈ Ds, f d = (rows.map fun p => f p.1).sum := by
    intro f
    rw [hDs, List.sum_toFinset _ hnd, List.map_map]
    rfl
  obtain ⟨C, hC, hCb⟩ := ha.2.1
  obtain ⟨j, hj⟩ := exists_nat_gt (32 * C / ε)
  have hj0 : 0 < j := by
    have : (0 : ℝ) < 32 * C / ε := by positivity
    exact_mod_cast this.trans hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * 6 ^ (6 ^ j + 1) / ε + 1 := ⟨_, rfl⟩
  have hK0 : 0 ≤ 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε := by positivity
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  set A : ℝ := (rows.map fun p => hWeight p.1 * (16 * (p.2 : ℝ) + 4)).sum with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hW_nonneg _) (by positivity)
  have hsig : sigma < 1952 / 1000 := hs.2
  have hM0 : 0 ≤ 32 / ε + 16 * C * (1 + Real.log K) / ε + A / ε := by positivity
  filter_upwards [tail_eventually hc (k := 4) (by norm_num)
    (2 + 32 / ε + 16 * C * (1 + Real.log K) / ε + A / ε)] with N hN
  obtain ⟨hM1, hN2, hN3⟩ := hN
  refine ⟨hN2, ?_⟩
  intro ks hk1 hk4
  set l := ell N with hl
  have hl2 : (2 : ℝ) ≤ l := by linarith
  have hlR : (0 : ℝ) < l := by linarith
  have hl0 : 2 ≤ l := by exact_mod_cast hl2
  have hE1 : 0 < l / 2 := by omega
  have hER : (0 : ℝ) < ((l / 2 : ℕ) : ℝ) := by exact_mod_cast hE1
  have hEl : (l : ℝ) ≤ 4 * ((l / 2 : ℕ) : ℝ) := by
    have : l ≤ 4 * (l / 2) := by omega
    exact_mod_cast this
  have hlk : (0 : ℝ) < (l : ℝ) ^ ks.length := by positivity
  obtain ⟨hρ0, hρ1, hρc⟩ := rho_bounds (by omega : 0 < l) ks hk4
  set P : ℕ := (ks.map (lenK l)).prod with hP
  set ρ := (P : ℝ) / (l : ℝ) ^ ks.length with hρ
  have hNR : (1 : ℝ) ≤ N := by
    have : 0 < 4 * 2 ^ l := by positivity
    exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K * ((2 * N : ℕ) : ℝ) ^ ((j : ℝ)⁻¹) := ⟨_, rfl⟩
  have h2N : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith
  have hNj : 1 ≤ ((2 * N : ℕ) : ℝ) ^ ((j : ℝ)⁻¹) := Real.one_le_rpow h2N (by positivity)
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 < B := by linarith
  have hRB0 : ∀ n, 0 ≤ RBf Ds B n := fun n => sum_nonneg fun d _ => hW_nonneg d
  have hRB1 : ∀ n, n ≠ 0 → n ≤ 2 * N → RBf Ds B n ≤ ε / 4 := by
    intro n hn hnN
    calc RBf Ds B n ≤ ∑ d ∈ n.divisors.filter (fun d : ℕ => B < (d : ℝ)), hWeight d := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro d hd; simp only [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.2.2⟩
          · intro d _ _; exact hW_nonneg d
      _ ≤ 6 ^ (6 ^ j + 1) * ((2 * N : ℕ) : ℝ) ^ ((j : ℝ)⁻¹) / B := rankin_tail hn hnN hj0 hB0
      _ ≤ ε / 4 := by
          rw [div_le_iff₀ hB0, hB]
          have hKe : (6 : ℝ) ^ (6 ^ j + 1) ≤ ε / 4 * K := by
            have e : 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε * ε = 4 * 6 ^ (6 ^ j + 1) := by field_simp
            rw [hK]; nlinarith
          nlinarith
  have hdec := TS_decomp hN2 hk4 Ds (fun d hd => ⟨(hDs3 d hd).1.1.pos, (hDs3 d hd).2⟩) hB0.le
  have hRBts : 0 ≤ TS (lenK l) ks (fun y => RBf Ds B y.toNat) N ∧
      TS (lenK l) ks (fun y => RBf Ds B y.toNat) N ≤ ε / 4 * P := by
    refine ⟨TS_nonneg _ _ _ _ fun y => hRB0 _, ?_⟩
    have := TS_mono (lenK l) dZ_le ks (fun y => RBf Ds B y.toNat) (fun _ => ε / 4) N (by
      intro y hy
      obtain ⟨hy0, hy2⟩ := window_pos hN2 hk4 hy
      exact hRB1 _ (by omega) hy2)
    rwa [TS_const] at this
  have hSB0 : 0 ≤ ∑ d ∈ SBf Ds B, hWeight d * (cntG (lenK l) d ks (N : ZMod d) : ℝ) :=
    sum_nonneg fun d _ => mul_nonneg (hW_nonneg d) (Nat.cast_nonneg _)
  have hYeq : Yn rows N ks = (∑ d ∈ Ds, hWeight d * (cntG (lenK l) d ks (N : ZMod d) : ℝ)) /
      (l : ℝ) ^ ks.length := by
    rw [hDsum]; rfl
  have hTeq : Tn N ks = TS (lenK l) ks (fun y => localMass3 y.toNat) N / (l : ℝ) ^ ks.length :=
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hYeq, hTeq, hdec]
    gcongr
    linarith [hRBts.1]
  · -- the tail
    obtain ⟨k₀, ks', rfl⟩ : ∃ k₀ ks', ks = k₀ :: ks' := by
      cases ks with
      | nil => simp at hk1
      | cons k₀ ks' => exact ⟨k₀, ks', rfl⟩
    have hatom : ∀ d ∈ SBf Ds B, hWeight d * (cntG (lenK l) d (k₀ :: ks') (N : ZMod d) : ℝ) ≤
        P * (hWeight d * (Kbar (ord d) / ord d) + hWeight d * (1 / ((l / 2 : ℕ) : ℝ))) := by
      intro d _
      by_cases he : eligible d
      · have h := cnt_atom he hl0 k₀ ks' (N : ZMod d)
        have hW := hW_nonneg d
        rw [← hP] at h
        calc hWeight d * (cntG (lenK l) d (k₀ :: ks') (N : ZMod d) : ℝ)
            ≤ hWeight d * (P * (Kbar (ord d) / ord d + 1 / ((l / 2 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left h hW
          _ = _ := by ring
      · rw [hW_of_not he]; simp
    have hSBelig : ∀ d ∈ Ds ∪ (SBf Ds B).filter eligible, eligible d ∧ ¬ 3 ∣ d := by
      intro d hd
      rcases mem_union.mp hd with h | h
      · exact hDs3 d h
      · simp only [SBf, mem_filter] at h; exact ⟨h.2, h.1.2.2⟩
    have hdisj : Disjoint Ds ((SBf Ds B).filter eligible) := by
      rw [disjoint_left]; intro d hd h; simp only [SBf, mem_filter] at h; exact h.1.2.1 hd
    have hX := kbar_sum_le hs _ hSBelig
    rw [sum_union hdisj, hDsum] at hX
    set X := ∑ d ∈ SBf Ds B, hWeight d * (Kbar (ord d) / ord d) with hXdef
    have hXf : X = ∑ d ∈ (SBf Ds B).filter eligible, Kbar (ord d) * hWeight d / ord d := by
      rw [hXdef, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      split_ifs with he
      · ring
      · rw [hW_of_not he]; ring
    have hX0 : 0 ≤ X := sum_nonneg fun d _ => mul_nonneg (hW_nonneg d) (by
      unfold Kbar; split_ifs <;> positivity)
    have hXle : X ≤ sigma - retained4 := by rw [hXf]; linarith
    have hr0 : (0 : ℝ) ≤ retained4 := by unfold retained4; norm_num
    have hsig0 : X ≤ 2 := by linarith
    have hmod : (∑ d ∈ SBf Ds B, hWeight d) * (1 / ((l / 2 : ℕ) : ℝ)) ≤ ε / 2 := by
      have hfloor1 : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by exact_mod_cast hB1)
      have hS : ∑ d ∈ SBf Ds B, hWeight d ≤ C * (1 + Real.log B) := by
        calc ∑ d ∈ SBf Ds B, hWeight d ≤ ∑ d ∈ Icc 1 ⌊B⌋₊, hWeight d :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => hW_nonneg d)
          _ ≤ C * (1 + Real.log ⌊B⌋₊) := hCb _ hfloor1
          _ ≤ C * (1 + Real.log B) := by
              have hf0 : (0 : ℝ) < ⌊B⌋₊ := by exact_mod_cast hfloor1
              gcongr
              exact Nat.floor_le hB0.le
      have h2NR : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by linarith
      have hlogB : Real.log B = Real.log K + (j : ℝ)⁻¹ * Real.log ((2 * N : ℕ) : ℝ) := by
        rw [hB, Real.log_mul (by linarith) (by linarith), Real.log_rpow h2NR]
      have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * l := by
        push_cast
        rw [Real.log_mul (by norm_num) (by linarith)]
        have : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9; norm_num at this; linarith
        linarith
      have hCj : C / j ≤ ε / 32 := by
        rw [div_le_iff₀ hjR]
        have := hj
        rw [div_lt_iff₀ hε] at this
        linarith
      have hfirst : 4 * C * (1 + Real.log K) / l ≤ ε / 4 := by
        rw [div_le_iff₀ hlR]
        have : 16 * C * (1 + Real.log K) / ε ≤ l := by
          have : (0 : ℝ) ≤ 32 / ε + A / ε := by positivity
          linarith
        rw [div_le_iff₀ hε] at this
        linarith
      have hS0 : 0 ≤ ∑ d ∈ SBf Ds B, hWeight d := sum_nonneg fun d _ => hW_nonneg d
      have hinvE : 1 / ((l / 2 : ℕ) : ℝ) ≤ 4 / l := by
        rw [div_le_div_iff₀ hER hlR]; linarith
      calc (∑ d ∈ SBf Ds B, hWeight d) * (1 / ((l / 2 : ℕ) : ℝ))
          ≤ C * (1 + Real.log B) * (4 / l) := mul_le_mul hS hinvE (by positivity)
            (mul_nonneg hC.le (by linarith [Real.log_nonneg hB1]))
        _ = 4 * C * (1 + Real.log K) / l + 4 * (C / j) * (Real.log ((2 * N : ℕ) : ℝ) / l) := by
            rw [hlogB]; field_simp; ring
        _ ≤ ε / 4 + 4 * (ε / 32) * 2 := by
            have h1 : Real.log ((2 * N : ℕ) : ℝ) / l ≤ 2 := by rw [div_le_iff₀ hlR]; linarith
            have h2 : 0 ≤ C / j := by positivity
            have h3 : 4 * (C / j) * (Real.log ((2 * N : ℕ) : ℝ) / l) ≤ 4 * (ε / 32) * 2 := by
              have : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) / l :=
                div_nonneg (Real.log_nonneg (by linarith)) hlR.le
              have := mul_le_mul hCj h1 this (by positivity)
              linarith
            linarith
        _ = ε / 2 := by ring
    rw [hYeq, hTeq, hdec, add_div, add_div]
    have hsum := sum_le_sum hatom
    rw [← mul_sum, sum_add_distrib, ← sum_mul] at hsum
    rw [← hXdef] at hsum
    have h1 : (∑ d ∈ SBf Ds B, hWeight d * (cntG (lenK l) d (k₀ :: ks') (N : ZMod d) : ℝ)) /
        (l : ℝ) ^ (k₀ :: ks').length ≤ ρ * X + ρ * (ε / 2) := by
      rw [show ρ * X + ρ * (ε / 2) = (P : ℝ) * (X + ε / 2) / (l : ℝ) ^ (k₀ :: ks').length by
        rw [hρ]; ring]
      apply div_le_div_of_nonneg_right _ hlk.le
      calc _ ≤ (P : ℝ) * (X + (∑ d ∈ SBf Ds B, hWeight d) * (1 / ((l / 2 : ℕ) : ℝ))) := hsum
        _ ≤ (P : ℝ) * (X + ε / 2) := by gcongr
    have h2 : TS (lenK l) (k₀ :: ks') (fun y => RBf Ds B y.toNat) N /
        (l : ℝ) ^ (k₀ :: ks').length ≤ ρ * (ε / 4) := by
      rw [show ρ * (ε / 4) = ε / 4 * (P : ℝ) / (l : ℝ) ^ (k₀ :: ks').length by rw [hρ]; ring]
      exact div_le_div_of_nonneg_right hRBts.2 hlk.le
    have h3 : ρ * X ≤ (1 / 2) ^ (k₀ :: ks').length * (sigma - retained4) + 4 / l * 2 := by
      have hρup : ρ ≤ (1 / 2) ^ (k₀ :: ks').length + 4 / l := by
        have := (abs_le.mp hρc).2; linarith
      have h4l : (0 : ℝ) ≤ 4 / l := by positivity
      calc ρ * X ≤ ((1 / 2) ^ (k₀ :: ks').length + 4 / l) * X :=
            mul_le_mul_of_nonneg_right hρup hX0
        _ = (1 / 2) ^ (k₀ :: ks').length * X + 4 / l * X := by ring
        _ ≤ (1 / 2) ^ (k₀ :: ks').length * (sigma - retained4) + 4 / l * 2 := by
            have := mul_le_mul_of_nonneg_left hXle (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (k₀ :: ks').length)
            have := mul_le_mul_of_nonneg_left hsig0 h4l
            linarith
    have h4 : 4 / (l : ℝ) * 2 ≤ ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlR]
      have : 32 / ε ≤ l := by
        have : (0 : ℝ) ≤ 16 * C * (1 + Real.log K) / ε + A / ε := by positivity
        linarith
      rw [div_le_iff₀ hε] at this; linarith
    have h5 : ρ * (ε / 2) + ρ * (ε / 4) ≤ 3 * ε / 4 := by
      calc ρ * (ε / 2) + ρ * (ε / 4) = ρ * (3 * ε / 4) := by ring
        _ ≤ 1 * (3 * ε / 4) := mul_le_mul_of_nonneg_right hρ1 (by positivity)
        _ = 3 * ε / 4 := by ring
    linarith
  · refine (Yn_Zn hrow hl0 ks hk4).trans ?_
    rw [← hA, div_le_iff₀ hlR]
    have : A / ε ≤ l := by
      have : (0 : ℝ) ≤ 32 / ε + 16 * C * (1 + Real.log K) / ε := by positivity
      linarith
    rw [div_le_iff₀ hε] at this; linarith

end

end Goldbach.Lk4T
