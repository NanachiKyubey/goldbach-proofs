import Mathlib
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/- Generalizes the verified Chen sieve and bilinear Fourier machinery from
   Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d to two independent nonzero even
   shifts h and k of polylogarithmic size on locally admissible even targets. -/

namespace ChenPairAdmissibleShifts
noncomputable section

open Finset Filter
open ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open scoped BigOperators Classical Topology

/-! ### Part 1: Shift arithmetic, local admissibility, L2 Parseval, and two-shift lower sieve -/

private def shiftNat (n : ℕ) (s : ℤ) : ℕ := ((n : ℤ) + s).toNat

private theorem shiftNat_pos {n : ℕ} {s : ℤ} (h : s.natAbs < n) : 0 < shiftNat n s := by
  unfold shiftNat
  have habs : -(s.natAbs : ℤ) ≤ s := by rw [Int.natCast_natAbs]; exact neg_abs_le s
  omega

private theorem shiftNat_gt_one {n : ℕ} {s : ℤ} (h : s.natAbs + 1 < n) : 1 < (n : ℤ) + s := by
  have habs : -(s.natAbs : ℤ) ≤ s := by rw [Int.natCast_natAbs]; exact neg_abs_le s
  omega

private theorem shiftNat_cast {n : ℕ} {s : ℤ} (h : s.natAbs < n) :
    ((shiftNat n s : ℕ) : ℤ) = (n : ℤ) + s := by
  unfold shiftNat
  have habs : -(s.natAbs : ℤ) ≤ s := by rw [Int.natCast_natAbs]; exact neg_abs_le s
  exact Int.toNat_of_nonneg (by omega)

private theorem shiftNat_neg_cancel {n : ℕ} {s : ℤ} (h : s.natAbs < n) :
    shiftNat (shiftNat n s) (-s) = n := by
  have h1 := shiftNat_cast h
  change (((shiftNat n s : ℕ) : ℤ) + -s).toNat = n
  rw [h1]
  have h2 : (n : ℤ) + s + -s = (n : ℤ) := by ring
  rw [h2, Int.toNat_natCast]

private theorem shiftNat_le_add {n : ℕ} {s : ℤ} : shiftNat n s ≤ n + s.natAbs := by
  unfold shiftNat
  have habs : s ≤ (s.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self s
  omega

private theorem shiftNat_ge_sub {n : ℕ} {s : ℤ} (h : s.natAbs ≤ n) :
    n - s.natAbs ≤ shiftNat n s := by
  unfold shiftNat
  have habs : -(s.natAbs : ℤ) ≤ s := by rw [Int.natCast_natAbs]; exact neg_abs_le s
  omega

private theorem shiftNat_inj {n₁ n₂ : ℕ} {s : ℤ} (h₁ : s.natAbs < n₁) (h₂ : s.natAbs < n₂)
    (heq : shiftNat n₁ s = shiftNat n₂ s) : n₁ = n₂ := by
  have hc : ((shiftNat n₁ s : ℕ) : ℤ) = ((shiftNat n₂ s : ℕ) : ℤ) := congrArg Nat.cast heq
  rw [shiftNat_cast h₁, shiftNat_cast h₂] at hc
  omega

private theorem shiftNat_eq_add {n : ℕ} {s : ℤ} (hs : 0 ≤ s) :
    shiftNat n s = n + s.natAbs := by
  unfold shiftNat
  have hs' : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg hs
  omega

private theorem shiftNat_eq_sub {n : ℕ} {s : ℤ} (hs : s < 0) :
    shiftNat n s = n - s.natAbs := by
  unfold shiftNat
  have hs' : -(s.natAbs : ℤ) = s := by
    have := Int.ofNat_natAbs_of_nonpos hs.le
    omega
  omega

private def shiftClass (D : ℕ) (s : ℤ) : ℕ :=
  if 0 ≤ s then (s.natAbs + 1) * Nat.factorial D - s.natAbs else s.natAbs

private theorem shiftClass_coprime {D d : ℕ} {s : ℤ} (hd1 : 1 ≤ d) (hdD : d ≤ D) :
    (shiftClass D s).Coprime d ↔ s.natAbs.Coprime d := by
  unfold shiftClass
  split_ifs with hs
  · have hfac : 1 ≤ Nat.factorial D := Nat.factorial_pos D
    have hdvd : d ∣ (s.natAbs + 1) * Nat.factorial D :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hd1 hdD) _
    have hlt : s.natAbs ≤ (s.natAbs + 1) * Nat.factorial D :=
      (Nat.le_succ s.natAbs).trans (Nat.le_mul_of_pos_right _ hfac)
    have hadd : ((s.natAbs + 1) * Nat.factorial D - s.natAbs) + s.natAbs =
        (s.natAbs + 1) * Nat.factorial D := Nat.sub_add_cancel hlt
    constructor <;> intro hc
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpa : p ∣ s.natAbs := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_right _ _)
      have hpM : p ∣ (s.natAbs + 1) * Nat.factorial D := hpd.trans hdvd
      have hpsub : p ∣ (s.natAbs + 1) * Nat.factorial D - s.natAbs :=
        (Nat.dvd_add_left hpa).mp (hadd.symm ▸ hpM)
      have h1 : p ∣ 1 := by simpa only [Nat.coprime_iff_gcd_eq_one.mp hc] using Nat.dvd_gcd hpsub hpd
      exact hp.not_dvd_one h1
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpsub : p ∣ (s.natAbs + 1) * Nat.factorial D - s.natAbs := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_right _ _)
      have hpM : p ∣ (s.natAbs + 1) * Nat.factorial D := hpd.trans hdvd
      have hpa : p ∣ s.natAbs := (Nat.dvd_add_right hpsub).mp (hadd.symm ▸ hpM)
      have h1 : p ∣ 1 := by simpa only [Nat.coprime_iff_gcd_eq_one.mp hc] using Nat.dvd_gcd hpa hpd
      exact hp.not_dvd_one h1
  · rfl

private theorem zmod_shiftNat_iff {d n : ℕ} {s : ℤ} (hn : s.natAbs < n) :
    d ∣ shiftNat n s ↔ (n : ZMod d) = (-s : ZMod d) := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hc : ((shiftNat n s : ℕ) : ZMod d) = (n : ZMod d) + (s : ZMod d) := by
    have h1 := congrArg (fun z : ℤ => (z : ZMod d)) (shiftNat_cast hn)
    simpa only [Int.cast_natCast, Int.cast_add] using h1
  rw [hc]
  exact add_eq_zero_iff_eq_neg

private theorem dvd_shiftNat_iff {D d n : ℕ} {s : ℤ} (hd1 : 1 ≤ d) (hdD : d ≤ D)
    (hn : s.natAbs < n) : d ∣ shiftNat n s ↔ Nat.ModEq d n (shiftClass D s) := by
  rw [zmod_shiftNat_iff hn, ← ZMod.natCast_eq_natCast_iff]
  have hcast : ((shiftClass D s : ℕ) : ZMod d) = (-s : ZMod d) := by
    unfold shiftClass
    split_ifs with hs
    · have hfac : 1 ≤ Nat.factorial D := Nat.factorial_pos D
      have hdvd : d ∣ (s.natAbs + 1) * Nat.factorial D :=
        dvd_mul_of_dvd_right (Nat.dvd_factorial hd1 hdD) _
      have hlt : s.natAbs ≤ (s.natAbs + 1) * Nat.factorial D :=
      (Nat.le_succ s.natAbs).trans (Nat.le_mul_of_pos_right _ hfac)
      have h0 : (((s.natAbs + 1) * Nat.factorial D : ℕ) : ZMod d) = 0 :=
        (ZMod.natCast_eq_zero_iff _ d).mpr hdvd
      rw [Nat.cast_sub hlt, h0, zero_sub]
      have hs' : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg hs
      have h2 := congrArg (fun z : ℤ => -(z : ZMod d)) hs'
      simpa only [Int.cast_natCast] using h2
    · push Not at hs
      have hs' : (s.natAbs : ℤ) = -s := by
        have := Int.ofNat_natAbs_of_nonpos hs.le
        omega
      have h2 := congrArg (fun z : ℤ => (z : ZMod d)) hs'
      simpa only [Int.cast_natCast, Int.cast_neg] using h2
  rw [hcast]

private theorem coprime_shiftNat_of_coprime {a n : ℕ} {s : ℤ} (h : s.natAbs < n)
    (ha : a ∣ s.natAbs) (hcn : a.Coprime n) : a.Coprime (shiftNat n s) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpm : p ∣ shiftNat n s := hpg.trans (Nat.gcd_dvd_right _ _)
  have hps : (p : ℤ) ∣ s := by
    have h1 : p ∣ s.natAbs := hpa.trans ha
    exact Int.natCast_dvd.mpr h1
  have hpmz : (p : ℤ) ∣ (n : ℤ) + s := by
    rw [← shiftNat_cast h]
    exact Int.natCast_dvd_natCast.mpr hpm
  have hpnz : (p : ℤ) ∣ (n : ℤ) := (dvd_add_left hps).mp hpmz
  have hpn : p ∣ n := Int.natCast_dvd_natCast.mp hpnz
  have h1 : p ∣ 1 := by simpa only [Nat.coprime_iff_gcd_eq_one.mp hcn] using Nat.dvd_gcd hpa hpn
  exact hp.not_dvd_one h1

private theorem coprime_of_clean_gt {w a n : ℕ} (ha0 : 0 < a) (ha : a ≤ w) (hc : Clean w n) : a.Coprime n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpw : p ≤ w := (Nat.le_of_dvd ha0 hpa).trans ha
  exact hc p (Nat.mem_primesLE.mpr ⟨hpw, hp⟩) hpn

private theorem coprime_of_prime_gt {a n : ℕ} (ha0 : 0 < a) (hp : n.Prime) (hgt : a < n) : a.Coprime n := by
  rw [Nat.coprime_comm]
  exact hp.coprime_iff_not_dvd.mpr (fun hd => hgt.not_ge (Nat.le_of_dvd ha0 hd))

def okShift (n : ℕ) (h k : ℤ) : Prop :=
  ∀ l : ℕ, Nat.Prime l → ∃ a : ℤ, ¬ (l : ℤ) ∣ a * (a + h) * ((n : ℤ) - a) * ((n : ℤ) - a + k)

private def forbiddenPair (T : ℕ) (h k : ℤ) (p : ℕ) : Finset (ZMod p) :=
  {0, (-h : ZMod p), (T : ZMod p), ((T : ℤ) + k : ZMod p)}

private theorem primes_eq (z : ℕ) : FareyBrun.primes z = z.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

private theorem density_nonneg (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ)
    (hr : ∀ p, p.Prime → localMass R p ≤ 4 / 5) : 0 ≤ density R z := by
  apply prod_nonneg
  intro p hp
  linarith only [hr p (Nat.prime_of_mem_primesLE hp)]

private theorem admissible_pair {T : ℕ} {h k : ℤ} (hok : okShift T h k) (p : ℕ) (hp : p.Prime) :
    (forbiddenPair T h k p).card ≤ 4 ∧ localMass (forbiddenPair T h k) p ≤ 4 / 5 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hcard4 : (forbiddenPair T h k p).card ≤ 4 := by
    have h1 := card_insert_le (0 : ZMod p) ({(-h : ZMod p), (T : ZMod p), ((T : ℤ) + k : ZMod p)} : Finset (ZMod p))
    have h2 := card_insert_le (-h : ZMod p) ({(T : ZMod p), ((T : ℤ) + k : ZMod p)} : Finset (ZMod p))
    have h3 := card_insert_le (T : ZMod p) ({((T : ℤ) + k : ZMod p)} : Finset (ZMod p))
    simp only [card_singleton] at h3
    unfold forbiddenPair
    omega
  refine ⟨hcard4, ?_⟩
  obtain ⟨a, ha⟩ := hok p hp
  have ha_not : (a : ZMod p) ∉ forbiddenPair T h k p := by
    intro hmem
    apply ha
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    simp only [forbiddenPair, mem_insert, mem_singleton] at hmem
    rcases hmem with h0 | h1 | h2 | h3
    · rw [h0]; ring
    · rw [h1]; ring
    · rw [h2]; ring
    · have h3' : (a : ZMod p) = (T : ZMod p) + (k : ZMod p) := by simpa only [Int.cast_add, Int.cast_natCast] using h3
      rw [h3']; ring
  have hlt_p : (forbiddenPair T h k p).card < p := by
    have hsub : forbiddenPair T h k p ⊂ (univ : Finset (ZMod p)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq => ha_not (heq ▸ mem_univ _)⟩
    simpa only [Finset.card_univ, ZMod.card] using Finset.card_lt_card hsub
  change ((forbiddenPair T h k p).card : ℝ) / (p : ℝ) ≤ 4 / 5
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [div_le_div_iff₀ hp0 (by norm_num)]
  by_cases h2 : p = 2
  · subst p
    have hc : (forbiddenPair T h k 2).card ≤ 1 := by omega
    have hc' : ((forbiddenPair T h k 2).card : ℝ) ≤ 1 := by exact_mod_cast hc
    norm_num; linarith only [hc']
  by_cases h3 : p = 3
  · subst p
    have hc : (forbiddenPair T h k 3).card ≤ 2 := by omega
    have hc' : ((forbiddenPair T h k 3).card : ℝ) ≤ 2 := by exact_mod_cast hc
    norm_num; linarith only [hc']
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 5 ≤ p)
  have hc' : ((forbiddenPair T h k p).card : ℝ) ≤ 4 := by exact_mod_cast hcard4
  linarith

private theorem forbiddenPair_symm_card (T : ℕ) (h k : ℤ) (p : ℕ) :
    (forbiddenPair T h k p).card = (forbiddenPair T k h p).card := by
  let f : ZMod p → ZMod p := fun x => (T : ZMod p) - x
  have hinv : Function.Injective f := fun x y hxy => by
    dsimp only [f] at hxy
    linear_combination -hxy
  have himg : (forbiddenPair T h k p).image f = forbiddenPair T k h p := by
    ext z
    simp only [mem_image, forbiddenPair, mem_insert, mem_singleton, f, Int.cast_natCast]
    constructor
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · right; right; left; ring
      · right; right; right; ring
      · left; ring
      · right; left; ring
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(T : ZMod p), Or.inr (Or.inr (Or.inl rfl)), by ring⟩
      · exact ⟨(T : ZMod p) + (k : ZMod p), Or.inr (Or.inr (Or.inr rfl)), by ring⟩
      · exact ⟨0, Or.inl rfl, by ring⟩
      · exact ⟨-(h : ZMod p), Or.inr (Or.inl rfl), by ring⟩
  rw [← himg, card_image_of_injective _ hinv]

private theorem density_forbiddenPair_symm (T : ℕ) (h k : ℤ) (z : ℕ) :
    density (forbiddenPair T h k) z = density (forbiddenPair T k h) z := by
  unfold density localMass
  apply prod_congr rfl
  intro p _
  rw [forbiddenPair_symm_card]

private theorem okShift_symm {T : ℕ} {h k : ℤ} (hok : okShift T h k) : okShift T k h := by
  intro l hl
  obtain ⟨a, ha⟩ := hok l hl
  refine ⟨(T : ℤ) - a, ?_⟩
  intro hd
  apply ha
  have heq : ((T : ℤ) - a) * ((T : ℤ) - a + k) * ((T : ℤ) - ((T : ℤ) - a)) * ((T : ℤ) - ((T : ℤ) - a) + h) =
      a * (a + h) * ((T : ℤ) - a) * ((T : ℤ) - a + k) := by ring
  rwa [heq] at hd

private def restrictAt (R : (p : ℕ) → Finset (ZMod p)) (y p : ℕ) : Finset (ZMod p) :=
  if p ≤ y then R p else ∅

private theorem restrict_admissible (R : (p : ℕ) → Finset (ZMod p)) (y : ℕ)
    (hr : ∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) :
    ∀ p, p.Prime → (restrictAt R y p).card ≤ 4 ∧ localMass (restrictAt R y) p ≤ 4 / 5 := by
  intro p hp
  by_cases h : p ≤ y
  · simpa only [localMass, restrictAt, if_pos h] using hr p hp
  · simp [restrictAt, h, localMass]; norm_num

private theorem restrict_density (R : (p : ℕ) → Finset (ZMod p)) {y z : ℕ} (h : y ≤ z) :
    (∏ p ∈ FareyBrun.primes z, (1 - localMass (restrictAt R y) p)) = density R y := by
  rw [primes_eq]
  have hs : y.primesLE ⊆ z.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h, (Nat.mem_primesLE.mp hp).2⟩
  have he := prod_subset (f := fun p => 1 - localMass (restrictAt R y) p) hs (fun p hp hpy => by
    have h' : ¬p ≤ y := fun hh => hpy (Nat.mem_primesLE.mpr ⟨hh, Nat.prime_of_mem_primesLE hp⟩)
    simp [restrictAt, localMass, h'])
  rw [← he]
  exact prod_congr rfl (fun p hp => by simp [restrictAt, localMass, (Nat.mem_primesLE.mp hp).1])

private theorem restrict_sifted (R : (p : ℕ) → Finset (ZMod p)) {y z : ℕ} (h : y ≤ z) (lo hi : ℕ) :
    sifted (restrictAt R y) z lo hi = sifted R y lo hi := by
  unfold sifted
  apply filter_congr
  intro n _
  simp only [primes_eq]
  constructor
  · intro hn p hp
    have hh := hn p (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h, (Nat.mem_primesLE.mp hp).2⟩)
    simpa only [restrictAt, if_pos (Nat.mem_primesLE.mp hp).1] using hh
  · intro hn p hp
    by_cases hh : p ≤ y
    · simpa only [restrictAt, if_pos hh] using hn p (Nat.mem_primesLE.mpr ⟨hh, (Nat.mem_primesLE.mp hp).2⟩)
    · simp [restrictAt, hh]

private def roughWeightS (N w : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  onBlock N (fun m => ind (Clean w m ∧ Clean w (shiftNat m s))) n

private theorem roughWeightS_bounds (N w : ℕ) (s : ℤ) (n : ℕ) :
    0 ≤ roughWeightS N w s n ∧ roughWeightS N w s n ≤ 1 := by
  unfold roughWeightS onBlock ind
  by_cases h1 : n ∈ Ioc N (2 * N) <;> by_cases h2 : Clean w n ∧ Clean w (shiftNat n s) <;> simp [h1, h2]

private theorem sifted_le_conv_shift (N T w : ℕ) (h k : ℤ) (hhN : h.natAbs < N) (hkN : k.natAbs < N) :
    let lo := max (N + 1) (T - 2 * N)
    let hi := min (2 * N) (T - (N + 1))
    ((sifted (forbiddenPair T h k) w lo hi).card : ℝ) ≤
      ∑ a ∈ range (T + 1), roughWeightS N w h a * roughWeightS N w k (T - a) := by
  intro lo hi
  have hsub : sifted (forbiddenPair T h k) w lo hi ⊆ range (T + 1) := by
    intro a ha
    have hI := mem_Icc.mp (mem_filter.mp ha).1
    have hhi : hi ≤ T := le_trans (min_le_right _ _) (Nat.sub_le _ _)
    exact mem_range.mpr (by omega)
  have hnonneg : ∀ a ∈ range (T + 1), 0 ≤ roughWeightS N w h a * roughWeightS N w k (T - a) :=
    fun a _ => mul_nonneg (roughWeightS_bounds N w h a).1 (roughWeightS_bounds N w k (T - a)).1
  calc
    ((sifted (forbiddenPair T h k) w lo hi).card : ℝ) =
        ∑ _a ∈ sifted (forbiddenPair T h k) w lo hi, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ sifted (forbiddenPair T h k) w lo hi, roughWeightS N w h a * roughWeightS N w k (T - a) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hI, hgood⟩ := mem_filter.mp ha
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
      have haI : a ∈ Ioc N (2 * N) := mem_Ioc.mpr ⟨by dsimp [lo] at hlo; omega, hhi.trans (min_le_left _ _)⟩
      have hTaI : T - a ∈ Ioc N (2 * N) := mem_Ioc.mpr ⟨by dsimp [hi] at hhi; omega, by dsimp [lo] at hlo; omega⟩
      have haT : a ≤ T := by dsimp [hi] at hhi; omega
      have hha : h.natAbs < a := hhN.trans (mem_Ioc.mp haI).1
      have hka : k.natAbs < T - a := hkN.trans (mem_Ioc.mp hTaI).1
      have hcl : Clean w a ∧ Clean w (shiftNat a h) ∧ Clean w (T - a) ∧ Clean w (shiftNat (T - a) k) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p hp hd
          apply hgood p (primes_eq w ▸ hp)
          simp only [forbiddenPair, mem_insert, mem_singleton]
          exact Or.inl ((ZMod.natCast_eq_zero_iff a p).mpr hd)
        · intro p hp hd
          apply hgood p (primes_eq w ▸ hp)
          simp only [forbiddenPair, mem_insert, mem_singleton]
          exact Or.inr (Or.inl ((zmod_shiftNat_iff hha).mp hd))
        · intro p hp hd
          apply hgood p (primes_eq w ▸ hp)
          simp only [forbiddenPair, mem_insert, mem_singleton]
          have h0 : ((T - a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (T - a) p).mpr hd
          rw [Nat.cast_sub haT] at h0
          exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h0).symm))
        · intro p hp hd
          apply hgood p (primes_eq w ▸ hp)
          simp only [forbiddenPair, mem_insert, mem_singleton]
          have h1 := (zmod_shiftNat_iff hka).mp hd
          rw [Nat.cast_sub haT] at h1
          right; right; right
          simp only [Int.cast_natCast]
          linear_combination -h1
      simp only [roughWeightS, onBlock, if_pos haI, if_pos hTaI, ind, if_pos (And.intro hcl.1 hcl.2.1),
        if_pos (And.intro hcl.2.2.1 hcl.2.2.2), mul_one, le_rfl]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hnonneg a ha)

private theorem model_pair_lower_shift :
    ∀ᶠ N : ℕ in atTop, ∀ (T w : ℕ) (h k : ℤ) (m : ℝ),
      w ≤ FareyBrun.cut (2 * N) 131072 →
      h.natAbs < N → k.natAbs < N →
      5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) → okShift T h k →
      m ^ 2 * ((2 * N : ℕ) : ℝ) * density (forbiddenPair T h k) w / 32 ≤
        ∑ a ∈ range (T + 1), (m * roughWeightS N w h a) * (m * roughWeightS N w k (T - a)) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp sifted_at_cut
  filter_upwards [eventually_ge_atTop (max A 64)] with N hN T w h k m hw hhN hkN hlo hhi hok
  have h2N : A ≤ 2 * N := (le_max_left A 64).trans (hN.trans (by omega))
  have h64 : 64 ≤ 2 * N := (le_max_right A 64).trans (hN.trans (by omega))
  let lo := max (N + 1) (T - 2 * N)
  let hi := min (2 * N) (T - (N + 1))
  have hI : lo ≤ hi := by dsimp [lo, hi]; omega
  have hlen : 2 * N ≤ 8 * (hi - lo + 1) := by dsimp [lo, hi]; omega
  have hadm := admissible_pair hok
  have hV := density_nonneg (forbiddenPair T h k) w (fun p hp => (hadm p hp).2)
  have hh := hA (2 * N) h2N (restrictAt (forbiddenPair T h k) w) (restrict_admissible _ _ hadm) lo hi hI hlen
  dsimp only at hh
  rw [restrict_density _ hw, restrict_sifted _ hw] at hh
  have hx : ((2 * N : ℕ) : ℝ) ≤ 8 * ((hi - lo + 1 : ℕ) : ℝ) := by exact_mod_cast hlen
  have hbase : ((2 * N : ℕ) : ℝ) * density (forbiddenPair T h k) w / 32 ≤
      ∑ a ∈ range (T + 1), roughWeightS N w h a * roughWeightS N w k (T - a) := by
    apply le_trans _ (hh.trans (sifted_le_conv_shift N T w h k hhN hkN))
    linarith only [mul_le_mul_of_nonneg_right hx hV]
  have hmul : m ^ 2 * (∑ a ∈ range (T + 1), roughWeightS N w h a * roughWeightS N w k (T - a)) =
      ∑ a ∈ range (T + 1), (m * roughWeightS N w h a) * (m * roughWeightS N w k (T - a)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [← hmul]
  exact (show m ^ 2 * ((2 * N : ℕ) : ℝ) * density (forbiddenPair T h k) w / 32 =
      m ^ 2 * (((2 * N : ℕ) : ℝ) * density (forbiddenPair T h k) w / 32) by ring).le.trans
    (mul_le_mul_of_nonneg_left hbase (sq_nonneg m))

private theorem four_clean_pair {X z T n : ℕ} {h k : ℤ} (hn : n ≤ T) (hx : n ≤ X)
    (hhn : h.natAbs < n) (hkTn : k.natAbs < T - n)
    (h1 : Clean z n) (h2 : Clean z (shiftNat n h))
    (h3 : Clean z (T - n)) (h4 : Clean z (shiftNat (T - n) k)) :
    n ∈ sifted (forbiddenPair T h k) z 0 X := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hx⟩, ?_⟩
  rw [primes_eq]
  intro p hp hbad
  simp only [forbiddenPair, mem_insert, mem_singleton] at hbad
  rcases hbad with e0 | e1 | e2 | e3
  · exact h1 p hp ((ZMod.natCast_eq_zero_iff n p).mp e0)
  · exact h2 p hp ((zmod_shiftNat_iff hhn).mpr e1)
  · apply h3 p hp
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hn, sub_eq_zero]
    exact e2.symm
  · apply h4 p hp
    rw [zmod_shiftNat_iff hkTn, Nat.cast_sub hn]
    simp only [Int.cast_natCast] at e3
    linear_combination -e3

private theorem range_pair_comm (n : ℕ) (u v : ℕ → ℝ) : pairValue n u v = pairValue n v u := by
  unfold pairValue
  rw [← sum_range_reflect (fun a => v a * u (n - a)) (n + 1)]
  apply sum_congr rfl
  intro a ha
  have h : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [show n + 1 - 1 - a = n - a by omega, show n - (n - a) = a by omega, mul_comm]

private theorem lower_sieve_pair_two (T : ℕ) (ν₁ m₁ u₁ v₁ ν₂ m₂ u₂ v₂ : ℕ → ℝ)
    (hν₂ : ∀ n, 0 ≤ ν₂ n) (hm₁ : ∀ n, 0 ≤ m₁ n)
    (hlow₁ : ∀ n, m₁ n + u₁ n - v₁ n ≤ ν₁ n) (hlow₂ : ∀ n, m₂ n + u₂ n - v₂ n ≤ ν₂ n) :
    pairValue T m₁ m₂ + pairValue T u₁ ν₂ + pairValue T u₂ m₁ -
      pairValue T v₁ ν₂ - pairValue T v₂ m₁ ≤ pairValue T ν₁ ν₂ := by
  have step (m u v ν w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hlow : ∀ n, m n + u n - v n ≤ ν n) :
      pairValue T m w + pairValue T u w - pairValue T v w ≤ pairValue T ν w := by
    simp only [pairValue, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro n _
    simpa only [sub_mul, add_mul] using mul_le_mul_of_nonneg_right (hlow n) (hw (T - n))
  have h1 := step m₁ u₁ v₁ ν₁ ν₂ hν₂ hlow₁
  have h2 := step m₂ u₂ v₂ ν₂ m₁ hm₁ hlow₂
  have sym1 : pairValue T m₂ m₁ = pairValue T m₁ m₂ := range_pair_comm T m₂ m₁
  have sym2 : pairValue T ν₂ m₁ = pairValue T m₁ ν₂ := range_pair_comm T ν₂ m₁
  linarith only [h1, h2, sym1, sym2]

private theorem primeSum_eq_sum (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    primeSum S w x = ∑ a ∈ S, (w a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) :=
  rfl

private theorem primeSum_continuous (S : Finset ℕ) (w : ℕ → ℝ) : Continuous (primeSum S w) := by
  have heq : primeSum S w = fun x => ∑ a ∈ S, (w a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) :=
    funext (primeSum_eq_sum S w)
  rw [heq]
  apply continuous_finsetSum
  intro a _
  unfold GoldbachTripleMomentCharacter.E
  fun_prop

private theorem primeSum_mul_eq_conv (N : ℕ) (u g : ℕ → ℝ)
    (hu : ∀ n, n ∉ Ioc N (2 * N) → u n = 0) (hg : ∀ n, n ∉ Ioc N (2 * N) → g n = 0) (x : ℝ) :
    primeSum (Ioc N (2 * N)) u x * primeSum (Ioc N (2 * N)) g x =
      primeSum (range (4 * N + 1)) (fun T => pairValue T u g) x := by
  let I := Ioc N (2 * N)
  let F : ℕ × ℕ → ℂ := fun p => ((u p.1 * g p.2 : ℝ) : ℂ) *
    GoldbachTripleMomentCharacter.E (((-((p.1 + p.2 : ℕ) : ℤ) : ℤ) : ℝ) * x)
  have hmaps : ∀ p ∈ I ×ˢ I, p.1 + p.2 ∈ range (4 * N + 1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have ha := (mem_Ioc.mp h1).2
    have hb := (mem_Ioc.mp h2).2
    exact mem_range.mpr (by omega)
  have hlhs : primeSum I u x * primeSum I g x = ∑ p ∈ I ×ˢ I, F p := by
    simp only [primeSum_eq_sum, sum_mul_sum, Finset.sum_product]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    dsimp only [F]
    rw [Complex.ofReal_mul]
    have hph : GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) *
        GoldbachTripleMomentCharacter.E (((-(b : ℤ) : ℤ) : ℝ) * x) =
        GoldbachTripleMomentCharacter.E (((-((a + b : ℕ) : ℤ) : ℤ) : ℝ) * x) := by
      rw [← GoldbachTripleMomentCharacter.phase_add]
      congr 1; push_cast; ring
    calc
      (u a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) *
          ((g b : ℂ) * GoldbachTripleMomentCharacter.E (((-(b : ℤ) : ℤ) : ℝ) * x)) =
          ((u a : ℂ) * (g b : ℂ)) *
          (GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) *
            GoldbachTripleMomentCharacter.E (((-(b : ℤ) : ℤ) : ℝ) * x)) := by ring
      _ = _ := by rw [hph]
  rw [hlhs, ← Finset.sum_fiberwise_of_maps_to hmaps, primeSum_eq_sum]
  apply sum_congr rfl
  intro T _
  have hfib : (∑ p ∈ (I ×ˢ I).filter (fun p => p.1 + p.2 = T), F p) =
      ∑ a ∈ (range (T + 1)).filter (fun a => a ∈ I ∧ T - a ∈ I),
        ((u a * g (T - a) : ℝ) : ℂ) * GoldbachTripleMomentCharacter.E (((-(T : ℤ) : ℤ) : ℝ) * x) := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hprod, heq⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hprod
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), h1, ?_⟩
      simpa only [show T - p.1 = p.2 by omega] using h2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (mem_filter.mp hp₁).2
      have h2 := (mem_filter.mp hp₂).2
      exact Prod.ext heq (by omega)
    · intro a ha
      obtain ⟨hr, h1, h2⟩ := mem_filter.mp ha
      have haT := mem_range.mp hr
      exact ⟨(a, T - a), mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, by omega⟩, rfl⟩
    · intro p hp
      have heq := (mem_filter.mp hp).2
      dsimp only [F]
      rw [heq, show T - p.1 = p.2 by omega]
  rw [hfib]
  have hsub : (∑ a ∈ (range (T + 1)).filter (fun a => a ∈ I ∧ T - a ∈ I),
        ((u a * g (T - a) : ℝ) : ℂ) * GoldbachTripleMomentCharacter.E (((-(T : ℤ) : ℤ) : ℝ) * x)) =
      ∑ a ∈ range (T + 1),
        ((u a * g (T - a) : ℝ) : ℂ) * GoldbachTripleMomentCharacter.E (((-(T : ℤ) : ℤ) : ℝ) * x) := by
    apply sum_subset (filter_subset ..)
    intro a ha hnot
    have hzero : u a * g (T - a) = 0 := by
      by_cases h1 : a ∈ I
      · have h2 : T - a ∉ I := fun h2 => hnot (mem_filter.mpr ⟨ha, h1, h2⟩)
        rw [hg (T - a) h2, mul_zero]
      · rw [hu a h1, zero_mul]
    simp [hzero]
  rw [hsub, ← sum_mul, ← Complex.ofReal_sum]
  rfl

private theorem l2_conv_bound (N : ℕ) (u g : ℕ → ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hu : ∀ n, n ∉ Ioc N (2 * N) → u n = 0) (hg : ∀ n, n ∉ Ioc N (2 * N) → g n = 0)
    (hF : FourierBound (Ioc N (2 * N)) u M) :
    (∑ T ∈ range (4 * N + 1), (pairValue T u g) ^ 2) ≤ M ^ 2 * (∑ n ∈ Ioc N (2 * N), (g n) ^ 2) := by
  let I := Ioc N (2 * N)
  rw [← prime_sum_energy (range (4 * N + 1)) (fun T => pairValue T u g),
    ← prime_sum_energy I g, ← intervalIntegral.integral_const_mul]
  have heq : (fun x => ‖primeSum (range (4 * N + 1)) (fun T => pairValue T u g) x‖ ^ 2) =
      fun x => ‖primeSum I u x‖ ^ 2 * ‖primeSum I g x‖ ^ 2 := by
    funext x
    rw [← primeSum_mul_eq_conv N u g hu hg x, norm_mul, mul_pow]
  rw [heq]
  have hc1 : Continuous (fun x => ‖primeSum I u x‖ ^ 2 * ‖primeSum I g x‖ ^ 2) :=
    ((primeSum_continuous I u).norm.pow 2).mul ((primeSum_continuous I g).norm.pow 2)
  have hc2 : Continuous (fun x => M ^ 2 * ‖primeSum I g x‖ ^ 2) :=
    continuous_const.mul ((primeSum_continuous I g).norm.pow 2)
  refine intervalIntegral.integral_mono zero_le_one (hc1.intervalIntegrable ..) (hc2.intervalIntegrable ..) ?_
  intro x
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF x) 2) (sq_nonneg _)

/-! ### Part 2: Shift-general divisor moments and physical presieve leakage -/

private theorem tau_pos {n : ℕ} (hn : 0 < n) : 1 ≤ n.divisors.card :=
  card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

private theorem tau_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    obtain ⟨hdiv, _⟩ := Nat.mem_divisors.mp hd
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hv, hb.ne'⟩⟩, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_product]))

private theorem tau_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : a.divisors.card ≤ b.divisors.card := by
  apply card_le_card
  intro n hn
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hn).1.trans h, hb.ne'⟩

private theorem absorb_progression_round_local :
    ∀ᶠ X : ℕ in atTop, ∀ (R : (p : ℕ) → Finset (ZMod p)) (y D : ℕ), 0 < D →
      y ≤ FareyBrun.cut X 131072 → (D : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) →
      (∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) →
      ((y ^ (8 * (128 + 2)) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) / D * density R y := by
  obtain ⟨c, hc, hfloor⟩ := euler_subpower (by norm_num : (0 : ℝ) < 1 / 8)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (1 / c), eventually_ge_atTop (2 : ℕ)] with X hbig hX R y D hD hy hd hr
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hyX := hy.trans ((FareyBrun.cut_le_sqrt X 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self X))
  have hy₁ : (y : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 131072) := (Nat.cast_le.mpr hy).trans (Nat.floor_le (Real.rpow_nonneg hx.le _))
  have hV := hfloor R X y hX hyX hr
  rw [primes_eq] at hV
  change c * (X : ℝ) ^ (-(1 / 8 : ℝ)) ≤ density R y at hV
  have hs : ((y ^ (8 * (128 + 2)) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
    push_cast
    rw [← pow_mul]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hy₁ _).trans
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  apply hs.trans
  have hbig' : 1 ≤ c * (X : ℝ) ^ (1 / 2 : ℝ) := by
    change 1 / c ≤ (X : ℝ) ^ (1 / 2 : ℝ) at hbig
    have h' := (div_le_iff₀ hc).mp hbig
    linarith only [h']
  calc
    _ ≤ (c * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 / 8 : ℝ) := le_mul_of_one_le_left (Real.rpow_nonneg hx.le _) hbig'
    _ = ((X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) * (c * (X : ℝ) ^ (-(1 / 8 : ℝ))) := by
      rw [show (X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (1 - 1 / 4 : ℝ) by rw [Real.rpow_sub hx, Real.rpow_one]]
      rw [mul_assoc, ← Real.rpow_add hx,
        show (X : ℝ) ^ (1 - 1 / 4 : ℝ) * (c * (X : ℝ) ^ (-(1 / 8 : ℝ))) =
          c * ((X : ℝ) ^ (1 - 1 / 4 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) by ring, ← Real.rpow_add hx]
      norm_num
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left hx.le (Nat.cast_pos.mpr hD) hd) hV
      (mul_nonneg hc.le (Real.rpow_nonneg hx.le _)) (div_nonneg hx.le (Nat.cast_nonneg _))

private theorem double_divisor_count_shift (R : (p : ℕ) → Finset (ZMod p)) (y X d e : ℕ) (s : ℤ)
    (A : Finset ℕ) (hs0 : s ≠ 0)
    (hr : ∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) (hA : A ⊆ sifted R y 0 X)
    (hgt : ∀ n ∈ A, s.natAbs < n)
    (hd : 0 < d) (he : 0 < e) (ht : d * e ≤ X)
    (hdp : ∀ p ∈ d.primeFactors, y < p)
    (hcost : ((y ^ (8 * (128 + 2)) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) / ((d * e : ℕ) : ℝ) * density R y) :
    let fac : ℝ := if s.natAbs ≤ y then 1 else (s.natAbs : ℝ)
    ((A.filter (fun n => d ∣ n ∧ e ∣ shiftNat n s)).card : ℝ) ≤
      17 * fac * ((X : ℝ) / ((d * e : ℕ) : ℝ)) * density R y *
        (d.divisors.card : ℝ) ^ 3 * (e.divisors.card : ℝ) ^ 3 := by
  intro fac
  let B := A.filter (fun n => d ∣ n ∧ e ∣ shiftNat n s)
  let l := d.lcm e
  let g := d.gcd e
  let V := density R y
  let D := (d * e : ℕ)
  have hV : 0 ≤ V := density_nonneg R y (fun p hp => (hr p hp).2)
  have hD : 0 < D := Nat.mul_pos hd he
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hl : 0 < l := Nat.lcm_pos hd he
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hld : l ∣ D := Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
  have hτ := (tau_dvd hD hld).trans (tau_mul_le hd he)
  have hτ' : (l.divisors.card : ℝ) ^ 3 ≤ (d.divisors.card : ℝ) ^ 3 * (e.divisors.card : ℝ) ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hτ) 3
  have htau : (1 : ℝ) ≤ (l.divisors.card : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr (tau_pos hl))
  have ha_pos : 0 < s.natAbs := Int.natAbs_pos.mpr hs0
  have hfac1 : 1 ≤ fac := by
    dsimp only [fac]
    split_ifs
    · exact le_rfl
    · exact_mod_cast ha_pos
  have hfac0 : 0 ≤ fac := zero_le_one.trans hfac1
  change (B.card : ℝ) ≤ 17 * fac * ((X : ℝ) / D) * V * (d.divisors.card : ℝ) ^ 3 * (e.divisors.card : ℝ) ^ 3
  rcases B.eq_empty_or_nonempty with hz | hne
  · rw [hz, card_empty, Nat.cast_zero]; positivity
  obtain ⟨n₀, hn₀⟩ := hne
  obtain ⟨ha₀, hd₀, he₀⟩ := mem_filter.mp hn₀
  have hg₁ : g ∣ n₀ := (Nat.gcd_dvd_left ..).trans hd₀
  have hg₂ : g ∣ shiftNat n₀ s := (Nat.gcd_dvd_right ..).trans he₀
  have hg_dvd_a : g ∣ s.natAbs := by
    have h1 : (g : ℤ) ∣ (n₀ : ℤ) := Int.natCast_dvd_natCast.mpr hg₁
    have h2 : (g : ℤ) ∣ (n₀ : ℤ) + s := by
      rw [← shiftNat_cast (hgt n₀ ha₀)]
      exact Int.natCast_dvd_natCast.mpr hg₂
    have h3 : (g : ℤ) ∣ s := (dvd_add_right h1).mp h2
    exact Int.natCast_dvd.mp h3
  have hg_le : (g : ℝ) ≤ fac := by
    dsimp only [fac]
    split_ifs with hay
    · have hg1 : g = 1 := by
        by_contra hne1
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
        have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_left _ _)
        have hpa : p ∣ s.natAbs := hpg.trans hg_dvd_a
        have hpy : y < p := hdp p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩)
        have hple : p ≤ s.natAbs := Nat.le_of_dvd ha_pos hpa
        omega
      rw [hg1]; norm_num
    · exact_mod_cast Nat.le_of_dvd ha_pos hg_dvd_a
  have hsub : B ⊆ (sifted R y 0 X).filter (fun n => Nat.ModEq l n n₀) := by
    intro n hn
    obtain ⟨ha, hd', he'⟩ := mem_filter.mp hn
    have h₁ : Nat.ModEq d n n₀ := hd'.modEq_zero_nat.trans hd₀.modEq_zero_nat.symm
    have h₂ : Nat.ModEq e n n₀ := by
      rw [← ZMod.natCast_eq_natCast_iff]
      rw [(zmod_shiftNat_iff (hgt n ha)).mp he', (zmod_shiftNat_iff (hgt n₀ ha₀)).mp he₀]
    exact mem_filter.mpr ⟨hA ha, Nat.mod_lcm h₁ h₂⟩
  have hsum := (Nat.cast_le.mpr (card_le_card hsub)).trans (sifted_progression R y X n₀ hl hr)
  have hDX : (l : ℝ) ≤ X := Nat.cast_le.mpr ((Nat.le_of_dvd hD hld).trans ht)
  have h₁ : 1 ≤ (X : ℝ) / l := (one_le_div hl').mpr hDX
  have hmul : (g : ℝ) * (l : ℝ) = D := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hratio : (X : ℝ) / l ≤ fac * ((X : ℝ) / D) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hl' hD']
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg_le hl'.le) (Nat.cast_nonneg X)
    rw [hmul] at hh
    linarith only [hh]
  have hhead : 4 * ((X : ℝ) / l + 1) ≤ 8 * fac * ((X : ℝ) / D) := by linarith only [h₁, hratio]
  have hc := (hcost.trans (le_mul_of_one_le_right (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hD'.le) hV) htau)).trans
    (le_mul_of_one_le_left (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hD'.le) hV) (by positivity)) hfac1)
  have hh := mul_le_mul_of_nonneg_right hhead (mul_nonneg hV (pow_nonneg (Nat.cast_nonneg (α := ℝ) l.divisors.card) 3))
  have ht₃ : (B.card : ℝ) ≤ 17 * fac * ((X : ℝ) / D) * V * (l.divisors.card : ℝ) ^ 3 := by
    change (B.card : ℝ) ≤ 4 * ((X : ℝ) / l + 1) * (V * (l.divisors.card : ℝ) ^ 3) + _ at hsum
    have hnn : 0 ≤ fac * ((X : ℝ) / D) * V * (l.divisors.card : ℝ) ^ 3 := by positivity
    linarith only [hsum, hc, hh, hnn]
  exact ht₃.trans ((mul_le_mul_of_nonneg_left hτ' (by positivity : 0 ≤ 17 * fac * ((X : ℝ) / D) * V)).trans_eq (by ring))

private theorem expand_short_divisors_local (P : Finset ℕ) (n D : ℕ) (hn : 0 < n)
    (hP : n.primeFactors ⊆ P) (F : ℕ → ℝ) :
    (∑ d ∈ n.divisors.filter (fun d => d ≤ D), F d) =
      ∑ d ∈ (Icc 1 D).filter (fun d => d.primeFactors ⊆ P), if d ∣ n then F d else 0 := by
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hd'⟩
    exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hn, hd'⟩, (Nat.primeFactors_mono hd hn.ne').trans hP⟩, hd⟩
  · rintro ⟨⟨⟨_, hd⟩, _⟩, hd'⟩
    exact ⟨⟨hd', hn.ne'⟩, hd⟩

private theorem double_divisor_expand_shift (A U : Finset ℕ) (s : ℤ) (F : ℕ → ℝ) :
    (∑ n ∈ A, (∑ d ∈ U, if d ∣ n then F d else 0) * (∑ e ∈ U, if e ∣ shiftNat n s then F e else 0)) =
      ∑ d ∈ U, ∑ e ∈ U, (F d * F e) * ((A.filter (fun n => d ∣ n ∧ e ∣ shiftNat n s)).card : ℝ) := by
  simp_rw [sum_mul_sum]
  rw [sum_comm (s := A) (t := U)]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have he (n : ℕ) : (if d ∣ n then F d else 0) * (if e ∣ shiftNat n s then F e else 0) =
      if d ∣ n ∧ e ∣ shiftNat n s then F d * F e else 0 := by split_ifs <;> simp_all
  simp_rw [he]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private theorem rough_divisor_moment_shift (m : ℕ) : ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (y : ℕ) (s : ℤ),
      s ≠ 0 → s.natAbs ≤ X → y ≤ FareyBrun.cut X 131072 →
      (∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) → A ⊆ sifted R y 0 X →
      (∀ n ∈ A, s.natAbs < n ∧ ∀ p ∈ y.primesLE, ¬p ∣ n ∧ ¬p ∣ shiftNat n s) →
      let fac : ℝ := if s.natAbs ≤ y then 1 else (s.natAbs : ℝ)
      (∑ n ∈ A, (n.divisors.card : ℝ) ^ m * ((shiftNat n s).divisors.card : ℝ) ^ m) ≤
        C * fac * (X : ℝ) * density R y * (primeProduct ((2 * X).primesLE \ y.primesLE)) ^ D := by
  let k := 64 * m
  obtain ⟨D, hE⟩ := divisor_euler_bound (k + 3)
  let c := (2 : ℝ) ^ k
  refine ⟨17 * c ^ 2, 2 * D, by dsimp only [c]; positivity, ?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [absorb_progression_round_local, ht.eventually_ge_atTop 2, eventually_ge_atTop (4 : ℕ)]
    with X hround hpow hX R A y s hs0 hsX hy hr hA hrough fac
  let V := (X : ℝ) ^ (1 / 32 : ℝ)
  let Y := ⌈V⌉₊
  let P := (2 * X).primesLE \ y.primesLE
  let U := (Icc 1 (Y ^ 2)).filter (fun d => d.primeFactors ⊆ P)
  let F := fun n : ℕ => (n.divisors.card : ℝ) ^ k
  let G := fun n : ℕ => (n.divisors.card : ℝ) ^ (k + 3) / n
  let Ω := density R y
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hV : 2 ≤ V := hpow
  have hY : 2 ≤ Y := by exact_mod_cast hV.trans (Nat.le_ceil V)
  have hY' : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) := by
    have he : V ^ 2 = (X : ℝ) ^ (1 / 16 : ℝ) := by dsimp only [V]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
    rw [← he]
    nlinarith only [Nat.ceil_lt_add_one (show 0 ≤ V by linarith only [hV]), hV, sq_nonneg (V - 2)]
  have hlarge : 2 * X < Y ^ 64 := by
    have he : V ^ 64 = (X : ℝ) ^ 2 := by dsimp only [V]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
    have hh := pow_le_pow_left₀ (show 0 ≤ V by linarith only [hV]) (Nat.le_ceil V) 64
    rw [he] at hh
    have hx' : 2 * (X : ℝ) < (X : ℝ) ^ 2 := by nlinarith only [show (4 : ℝ) ≤ X by exact_mod_cast hX, sq_nonneg ((X : ℝ) - 3)]
    by_contra! hle
    have hcast : ((Y ^ 64 : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := Nat.cast_le.mpr hle
    push_cast at hcast
    linarith only [hcast, hx', hh]
  have hends (d : ℕ) (hd : d ∈ U) := mem_Icc.mp (mem_filter.mp hd).1
  have hlev (d e : ℕ) (hd : d ∈ U) (he : e ∈ U) : ((d * e : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h₀ := Nat.mul_le_mul (hends d hd).2 (hends e he).2
    have hh : d * e ≤ Y ^ 4 := h₀.trans_eq (by ring)
    apply (Nat.cast_le.mpr hh).trans
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg Y) hY' 4).trans_eq (by rw [← Real.rpow_mul_natCast hx.le]; norm_num)
  have hC₀ : 0 ≤ c := by dsimp only [c]; positivity
  have hΩ : 0 ≤ Ω := density_nonneg R y (fun p hp => (hr p hp).2)
  have hs (n : ℕ) (hn : 0 < n) (hbound : n ≤ 2 * X) (hr' : ∀ p ∈ y.primesLE, ¬p ∣ n) :
      (n.divisors.card : ℝ) ^ m ≤ c * ∑ d ∈ U, if d ∣ n then F d else 0 := by
    have hp' : n.primeFactors ⊆ P := by
      intro p hp
      refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hbound, Nat.prime_of_mem_primeFactors hp⟩,
        fun hh => hr' p hh (Nat.dvd_of_mem_primeFactors hp)⟩
    have hh := short_divisor_sum hn hY (hbound.trans_lt hlarge) m
    change _ ≤ c * (∑ d ∈ n.divisors.filter (fun d => d ≤ Y ^ 2), F d) at hh
    rwa [expand_short_divisors_local P n (Y ^ 2) hn hp' F] at hh
  have hF (n : ℕ) : 0 ≤ F n := pow_nonneg (Nat.cast_nonneg _) _
  have hpoint (n : ℕ) (hn : n ∈ A) :
      (n.divisors.card : ℝ) ^ m * ((shiftNat n s).divisors.card : ℝ) ^ m ≤
        c ^ 2 * ((∑ d ∈ U, if d ∣ n then F d else 0) * (∑ e ∈ U, if e ∣ shiftNat n s then F e else 0)) := by
    have hnx := (mem_Icc.mp (mem_filter.mp (hA hn)).1).2
    obtain ⟨hn_gt, hh⟩ := hrough n hn
    have hsh_le : shiftNat n s ≤ 2 * X := shiftNat_le_add.trans (by omega)
    exact (mul_le_mul (hs n (by omega) (by omega) (fun p hp => (hh p hp).1))
      (hs (shiftNat n s) (shiftNat_pos hn_gt) hsh_le (fun p hp => (hh p hp).2))
      (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hC₀ (sum_nonneg (fun d _ => by split_ifs <;> simp_all)))).trans_eq (by ring)
  have hb (d e : ℕ) (hd : d ∈ U) (he : e ∈ U) :
      (F d * F e) * ((A.filter (fun n => d ∣ n ∧ e ∣ shiftNat n s)).card : ℝ) ≤ (17 * fac * (X : ℝ) * Ω) * (G d * G e) := by
    have hd' : 0 < d := (hends d hd).1
    have he' : 0 < e := (hends e he).1
    have hDX : d * e ≤ X := Nat.cast_le.mp ((hlev d e hd he).trans
      ((Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one _)))
    have hdp : ∀ p ∈ d.primeFactors, y < p := by
      intro p hp
      have hpP := (mem_filter.mp hd).2 hp
      obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hpP
      by_contra! hle
      exact hp2 (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hp1⟩)
    have hh := double_divisor_count_shift R y X d e s A hs0 hr hA (fun n hn => (hrough n hn).1) hd' he' hDX hdp
      (hround R y (d * e) (Nat.mul_pos hd' he') hy (hlev d e hd he) hr)
    apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (hF d) (hF e))).trans_eq
    simp only [F, G, Ω, pow_add, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  have hEuler := hE P U (Y ^ 2) (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
    (fun d hd => ⟨(hends d hd).1, (hends d hd).2, (mem_filter.mp hd).2⟩)
  change (∑ d ∈ U, G d) ≤ primeProduct P ^ D at hEuler
  have hSum := sum_le_sum (s := U) (fun d hd => sum_le_sum (s := U) (fun e he => hb d e hd he))
  simp only [← mul_sum, ← sum_mul] at hSum
  apply (sum_le_sum hpoint).trans
  rw [← mul_sum, double_divisor_expand_shift]
  have hfac0 : 0 ≤ fac := by dsimp only [fac]; split_ifs <;> positivity
  have hsq := pow_le_pow_left₀ (sum_nonneg (fun d _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg d))) hEuler 2
  calc
    _ ≤ c ^ 2 * ((17 * fac * (X : ℝ) * Ω) * ((∑ d ∈ U, G d) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hSum.trans_eq (by ring)) (sq_nonneg c)
    _ ≤ c ^ 2 * ((17 * fac * (X : ℝ) * Ω) * (primeProduct P ^ D) ^ 2) := by gcongr
    _ = _ := by
      rw [← pow_mul (primeProduct P), Nat.mul_comm D 2]
      change c ^ 2 * (17 * fac * (X : ℝ) * Ω * primeProduct P ^ (2 * D)) =
        17 * c ^ 2 * fac * (X : ℝ) * Ω * primeProduct P ^ (2 * D)
      ring

private theorem relative_divisor_moment_shift (m : ℕ) : ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (y z : ℕ) (s : ℤ),
      s ≠ 0 → s.natAbs ≤ X → y ≤ z → z ≤ FareyBrun.cut X 131072 →
      (∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) → A ⊆ sifted R y 0 X →
      (∀ n ∈ A, s.natAbs < n ∧ ∀ p ∈ y.primesLE, ¬p ∣ n ∧ ¬p ∣ shiftNat n s) →
      let fac : ℝ := if s.natAbs ≤ y then 1 else (s.natAbs : ℝ)
      (∑ n ∈ A, (n.divisors.card : ℝ) ^ m * ((shiftNat n s).divisors.card : ℝ) ^ m) ≤
        C * fac * (X : ℝ) * density R z * ((1 + Real.log ((X : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1))) ^ D := by
  obtain ⟨C, D, hC, hm⟩ := rough_divisor_moment_shift m
  obtain ⟨K, hK, hband⟩ := prime_product_band
  refine ⟨C * (2 * K) ^ (20 + D), 20 + D, by positivity, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (4 : ℕ)] with X hX hX4 R A y z s hs0 hsX hyz hz hr hA hn fac
  have hzX : z ≤ X := hz.trans ((FareyBrun.cut_le_sqrt X 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self X))
  let L := (1 + Real.log ((X : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1))
  have hden : 0 < 1 + Real.log ((y : ℝ) + 1) := by
    have h := Real.log_nonneg (show 1 ≤ (y : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
    linarith only [h]
  have hL : 0 ≤ L := div_nonneg (by have := Real.log_nonneg (show 1 ≤ (X : ℝ) + 3 by linarith only [Nat.cast_nonneg (α := ℝ) X]); linarith) hden.le
  have hlog2X : 1 + Real.log (((2 * X : ℕ) : ℝ) + 1) ≤ 2 * (1 + Real.log ((X : ℝ) + 3)) := by
    have hle : ((2 * X : ℕ) : ℝ) + 1 ≤ ((X : ℝ) + 3) ^ 2 := by
      push_cast
      nlinarith only [show (4 : ℝ) ≤ X by exact_mod_cast hX4]
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hl
    push_cast at hl ⊢
    linarith only [hl]
  have h₁ : primeProduct ((2 * X).primesLE \ y.primesLE) ≤ 2 * K * L := by
    have hb := hband (2 * X) y (by omega)
    rw [mul_div_assoc] at hb
    apply hb.trans
    have hd : (1 + Real.log (((2 * X : ℕ) : ℝ) + 1)) / (1 + Real.log ((y : ℝ) + 1)) ≤ 2 * L := by
      dsimp only [L]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog2X hden.le
    calc
      K * ((1 + Real.log (((2 * X : ℕ) : ℝ) + 1)) / (1 + Real.log ((y : ℝ) + 1))) ≤ K * (2 * L) :=
        mul_le_mul_of_nonneg_left hd (zero_le_one.trans hK)
      _ = 2 * K * L := by ring
  have h₂ : primeProduct (z.primesLE \ y.primesLE) ≤ 2 * K * L := by
    apply (hband z y hyz).trans
    rw [mul_div_assoc]
    have hd : (1 + Real.log ((z : ℝ) + 1)) / (1 + Real.log ((y : ℝ) + 1)) ≤ L := by
      apply div_le_div_of_nonneg_right _ hden.le
      have hg := Real.log_le_log (by positivity : 0 < (z : ℝ) + 1)
        (show (z : ℝ) + 1 ≤ (X : ℝ) + 3 by linarith only [show (z : ℝ) ≤ X from Nat.cast_le.mpr hzX])
      linarith only [hg]
    calc
      K * ((1 + Real.log ((z : ℝ) + 1)) / (1 + Real.log ((y : ℝ) + 1))) ≤ K * L :=
        mul_le_mul_of_nonneg_left hd (zero_le_one.trans hK)
      _ ≤ 2 * K * L := by nlinarith only [hK, hL]
  have hprod (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) : 0 ≤ primeProduct S :=
    prod_nonneg (fun p hp => by
      have hh : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (hs p hp).two_le
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith only [hh])))
  have hp (w : ℕ) : 0 ≤ primeProduct (w.primesLE \ y.primesLE) :=
    hprod _ (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have hV := density_nonneg R z (fun p hp => (hr p hp).2)
  have hfac0 : 0 ≤ fac := by dsimp only [fac]; split_ifs <;> positivity
  have hd := (density_cut R hyz hr).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp z) h₂ 20) hV)
  apply (hX R A y s hs0 hsX (hyz.trans hz) hr hA hn).trans
  calc
    _ ≤ C * fac * (X : ℝ) * (density R z * (2 * K * L) ^ 20) * (2 * K * L) ^ D :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
        (pow_le_pow_left₀ (hp (2 * X)) h₁ D) (pow_nonneg (hp (2 * X)) _) (by positivity)
    _ = _ := by
      dsimp only [L]
      rw [pow_add, pow_add]
      simp only [mul_pow]
      ring

private def pairEnvelopeS (z b K : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  envelope z b K n * envelope z b K (shiftNat n s)

private def divisorMomentS (m : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  (n.divisors.card : ℝ) ^ m * ((shiftNat n s).divisors.card : ℝ) ^ m

private def toleranceS (z : ℕ) (s : ℤ) (n : ℕ) (δ : ℝ) : ℝ :=
  if Clean z n ∧ Clean z (shiftNat n s) then δ else 1

private def errorWeightS (w b K : ℕ) (s : ℤ) (δ : ℝ) (n : ℕ) : ℝ :=
  toleranceS w s n δ * pairEnvelopeS w b K s n * divisorMomentS 2 s n

private theorem envelope_nonneg_local (z b K n : ℕ) : 0 ≤ envelope z b K n :=
  (abs_nonneg _).trans (envelope_bounds z b K n).1

private theorem errorWeightS_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (w b K : ℕ) (s : ℤ) (n : ℕ) :
    0 ≤ errorWeightS w b K s δ n := by
  unfold errorWeightS toleranceS pairEnvelopeS divisorMomentS
  have ht : 0 ≤ if Clean w n ∧ Clean w (shiftNat n s) then δ else 1 := by split_ifs <;> linarith
  exact mul_nonneg (mul_nonneg ht (mul_nonneg (envelope_nonneg_local ..) (envelope_nonneg_local ..))) (by positivity)

private theorem block_cover_local {z : ℕ} (hz : 2 ≤ z) : univ.biUnion (block z) = z.primesLE := by
  rw [show univ.biUnion (block z) = FareyBrun.good 1 z from FareyBrun.block_cover 1 z hz]
  unfold FareyBrun.good
  rw [primes_eq]
  exact filter_eq_self.mpr (fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one)

private theorem clean_blocks_local {z n : ℕ} (hz : 2 ≤ z) :
    Clean z n ↔ ∀ j : Index z, hits (block z j) n = ∅ := by
  constructor
  · intro h j
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, hn⟩ := mem_filter.mp hp
    apply h p _ hn
    rw [← block_cover_local hz]
    exact mem_biUnion.mpr ⟨j, mem_univ j, hp⟩
  · intro h p hp hn
    rw [← block_cover_local hz] at hp
    obtain ⟨j, _, hp⟩ := mem_biUnion.mp hp
    have hh : p ∈ hits (block z j) n := mem_filter.mpr ⟨hp, hn⟩
    simp only [h j, notMem_empty] at hh

private theorem deep_tau_local {z n : ℕ} (hn : 0 < n) (b K : ℕ) (i : Index z)
    (hi : hits (block z i) n ≠ ∅) (he : envelope z b K n ≠ 0) :
    (2 : ℝ) ^ (deg b K i) ≤ n.divisors.card := by
  have hh : deg b K i ≤ (hits (block z i) n).card := le_of_lt (lt_of_not_ge (fun hk => he (envelope_zero b K i hi hk)))
  have hs : hits (block z i) n ⊆ n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨FareyBrun.blocks_prime 1 z i.val p (mem_filter.mp hp).1, (mem_filter.mp hp).2, hn.ne'⟩
  have hpow : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (n.primeFactors.powerset : Finset (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have hp1 : ∀ p ∈ S₁, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₁ hp)
      have hp2 : ∀ p ∈ S₂, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₂ hp)
      have h1 := Nat.primeFactors_prod hp1
      have h2 := Nat.primeFactors_prod hp2
      dsimp only at heq
      rw [← h1, ← h2, heq]
    have hsub : (n.primeFactors.powerset).image (fun S : Finset ℕ => ∏ p ∈ S, p) ⊆ n.divisors := by
      intro d hd
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
      refine Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩
      apply Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp)).prime)
      intro p hp
      exact Nat.dvd_of_mem_primeFactors (mem_powerset.mp hS hp)
    calc
      2 ^ n.primeFactors.card = n.primeFactors.powerset.card := (Finset.card_powerset _).symm
      _ = ((n.primeFactors.powerset).image (fun S : Finset ℕ => ∏ p ∈ S, p)).card := (card_image_of_injOn hinj).symm
      _ ≤ n.divisors.card := card_le_card hsub
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans (card_le_card hs))).trans hpow

private theorem clean_below_local {z n : ℕ} (hz : 2 ≤ z) (j : Index z)
    (hj : ∀ i : Index z, j < i → hits (block z i) n = ∅) :
    Clean (bottom j) n := by
  intro p hp hn
  have hed := FareyBrun.edge_antitone (show 1 ≤ z by omega)
  have hw : 0 ≤ FareyBrun.edge (z : ℝ) (j.val + 1) := (Real.exp_pos _).le
  have h₁ : (p : ℝ) ≤ FareyBrun.edge (z : ℝ) (j.val + 1) :=
    (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1).trans (Nat.floor_le hw)
  have h₀ : FareyBrun.edge (z : ℝ) 0 = (z : ℝ) := by unfold FareyBrun.edge; simp [Real.exp_log (by positivity : 0 < (z : ℝ))]
  have hpz : p ∈ z.primesLE :=
    Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp ((h₁.trans (hed (Nat.zero_le _))).trans_eq h₀), (Nat.mem_primesLE.mp hp).2⟩
  rw [← block_cover_local hz] at hpz
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hpz
  have hlt := (mem_filter.mp hi).2.1
  have hij : j < i := by
    by_contra! h
    exact hlt.not_ge (h₁.trans (hed (Nat.succ_le_succ h)))
  have hmem : p ∈ hits (block z i) n := mem_filter.mpr ⟨hi, hn⟩
  simp only [hj i hij, notMem_empty] at hmem

private theorem last_occupied_shift {z n : ℕ} {s : ℤ} (hz : 2 ≤ z) (hn : s.natAbs < n) (b K m : ℕ)
    (hmiss : ¬(Clean z n ∧ Clean z (shiftNat n s))) (he : pairEnvelopeS z b K s n ≠ 0) :
    ∃ j : Index z, Clean (bottom j) n ∧ Clean (bottom j) (shiftNat n s) ∧
      pairEnvelopeS z b K s n * divisorMomentS m s n ≤
        ((2 * (j.val : ℝ) + 3) ^ 2 / (2 : ℝ) ^ (deg b K j)) * divisorMomentS (m + 2) s n := by
  classical
  have hn0 : 0 < n := by omega
  have hns0 : 0 < shiftNat n s := shiftNat_pos hn
  let S := univ.filter (fun j : Index z => hits (block z j) n ≠ ∅ ∨ hits (block z j) (shiftNat n s) ≠ ∅)
  have hS : S.Nonempty := by
    by_contra! h
    apply hmiss
    rw [clean_blocks_local hz, clean_blocks_local hz]
    have h' (i : Index z) : hits (block z i) n = ∅ ∧ hits (block z i) (shiftNat n s) = ∅ := by
      have hi : i ∉ S := by rw [h]; exact notMem_empty _
      simpa only [S, mem_filter, mem_univ, true_and, not_or, not_not] using hi
    exact ⟨fun i => (h' i).1, fun i => (h' i).2⟩
  let j := S.max' hS
  have hj := (mem_filter.mp (S.max'_mem hS)).2
  have clear (i : Index z) (hi : j < i) : hits (block z i) n = ∅ ∧ hits (block z i) (shiftNat n s) = ∅ := by
    have h : i ∉ S := fun h => hi.not_ge (S.le_max' i h)
    simpa only [S, mem_filter, mem_univ, true_and, not_or, not_not] using h
  refine ⟨j, clean_below_local hz j (fun i hi => (clear i hi).1),
    clean_below_local hz j (fun i hi => (clear i hi).2), ?_⟩
  let a := (n.divisors.card : ℝ)
  let d := ((shiftNat n s).divisors.card : ℝ)
  let L := 2 * (j.val : ℝ) + 3
  let v := (2 : ℝ) ^ (deg b K j)
  have ha : 1 ≤ a := Nat.one_le_cast.mpr (tau_pos hn0)
  have hd : 1 ≤ d := Nat.one_le_cast.mpr (tau_pos hns0)
  have hv : 0 < v := pow_pos (by norm_num) _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hm₀ : 0 ≤ d := zero_le_one.trans hd
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hne := mul_ne_zero_iff.mp he
  have hpay : v ≤ a * d := by
    rcases hj with hj | hj
    · exact (deep_tau_local hn0 b K j hj hne.1).trans (le_mul_of_one_le_right ha₀ hd)
    · exact (deep_tau_local hns0 b K j hj hne.2).trans (le_mul_of_one_le_left hm₀ ha)
  have henv : pairEnvelopeS z b K s n ≤ L ^ 2 * (a * d) :=
    (mul_le_mul (envelope_deep hz hn0 b K j (fun i hi => (clear i hi).1))
      (envelope_deep hz hns0 b K j (fun i hi => (clear i hi).2))
      (envelope_nonneg_local ..) (mul_nonneg hL ha₀)).trans_eq (by ring)
  change pairEnvelopeS z b K s n * (a ^ m * d ^ m) ≤ L ^ 2 / v * (a ^ (m + 2) * d ^ (m + 2))
  calc
    _ ≤ (L ^ 2 * (a * d)) * (a ^ m * d ^ m) := mul_le_mul_of_nonneg_right henv (by positivity)
    _ ≤ (L ^ 2 * (a * d)) * (a ^ m * d ^ m) * (a * d / v) :=
      le_mul_of_one_le_right (by positivity) ((one_le_div hv).mpr hpay)
    _ = _ := by rw [pow_add a m 2, pow_add d m 2]; ring

private theorem rank_sum_local {z : ℕ} (b K D : ℕ) (hb : D + 3 ≤ b) {α : ℝ} (hα : 0 < α) :
    (∑ j : Index z, ((2 * (j.val : ℝ) + 3) ^ 2 / (2 : ℝ) ^ (deg b K j)) * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) ≤
      18 / ((2 : ℝ) ^ K * α ^ D) := by
  have hpol (j : ℕ) : 2 * (j : ℝ) + 3 ≤ 3 * (2 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      have h' := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)
      linarith only [ih, h']
  have hpt (j : Index z) : ((2 * (j.val : ℝ) + 3) ^ 2 / (2 : ℝ) ^ (deg b K j)) * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D ≤
      (9 / ((2 : ℝ) ^ K * α ^ D)) * (1 / 2 : ℝ) ^ j.val := by
    have hh : K + ((j.val + 1) * D + 2 * j.val + j.val) ≤ deg b K j := by
      have h₁ := Nat.mul_le_mul_right (K + j.val + 1) hb
      dsimp only [deg]
      nlinarith only [h₁, Nat.zero_le (D * K), Nat.zero_le K, Nat.zero_le j.val, Nat.zero_le D]
    have hex := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hh
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * (j.val : ℝ) + 3 by positivity) (hpol j.val) 2
    rw [mul_pow, ← pow_mul] at hsq
    simp only [pow_add, pow_mul] at hex
    rw [div_pow, one_div_pow]
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ (2 : ℝ) ^ (deg b K j)))
      (show 0 ≤ ((2 : ℝ) ^ (j.val + 1)) ^ D / α ^ D by positivity)).trans
    field_simp
    ring_nf at hex ⊢
    have hfour : (4 : ℝ) ^ j.val = 2 ^ (j.val * 2) := by rw [Nat.mul_comm j.val 2, pow_mul]; norm_num
    have hthree : (2 : ℝ) ^ (j.val * 3) = 2 ^ j.val * 2 ^ (j.val * 2) := by rw [← pow_add]; congr 1; omega
    rw [hfour] at hex
    rw [hthree]
    nlinarith only [hex]
  apply (sum_le_sum (fun j _ => hpt j)).trans
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 2 : ℝ) ^ j)]
  have H := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hh := H.summable.sum_le_tsum (range (FareyBrun.blockCount z)) (fun i _ => by positivity)
  rw [H.tsum_eq] at hh
  norm_num at hh
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 9 / ((2 : ℝ) ^ K * α ^ D))).trans_eq
  ring

private def partnersS (X T z : ℕ) (h k : ℤ) : Finset ℕ :=
  (Icc 1 (min T X)).filter (fun n => h.natAbs < n ∧ k.natAbs < T - n ∧ Clean z (T - n) ∧ Clean z (shiftNat (T - n) k))

private theorem bottom_cancel_factor (H : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ X : ℕ in atTop, ∀ (z a b₀ K : ℕ) (j : Index z),
      2 ≤ z → α * Real.log ((X : ℝ) + 3) ≤ Real.log (z : ℝ) →
      (a : ℝ) ≤ (Real.log (X : ℝ)) ^ H → a < z → bottom j < a →
      (a : ℝ) / (2 : ℝ) ^ (deg (b₀ + H) K j) ≤ 1 / (2 : ℝ) ^ (deg b₀ K j) := by
  have hll : Tendsto (fun x : ℝ => (Real.log (2 : ℝ) + (H : ℝ) * Real.log (Real.log x)) / (Real.log x) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.log 2 / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have h2 : Tendsto (fun u : ℝ => (H : ℝ) * (Real.log u / u ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      simpa only [mul_zero] using h0.const_mul (H : ℝ)
    have hsum : Tendsto (fun u : ℝ => (Real.log 2 + (H : ℝ) * Real.log u) / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa only [add_div, mul_div_assoc, add_zero] using h1.add h2
    exact hsum.comp Real.tendsto_log_atTop
  have hnat := (hll.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hsmall := hnat.eventually (gt_mem_nhds hα)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop 2
  filter_upwards [hsmall, hlog, eventually_ge_atTop (4 : ℕ)] with X hsm hlg hX z a b₀ K j hz hscale ha haz hbot
  have hL2 : 2 ≤ Real.log (X : ℝ) := hlg
  have hLpos : 0 < Real.log (X : ℝ) := by linarith only [hL2]
  have hLsqrt : 0 < (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hpow1 : 1 ≤ (Real.log (X : ℝ)) ^ H := one_le_pow₀ (by linarith only [hL2])
  have hlog_a : Real.log ((a : ℝ) + 1) ≤ Real.log 2 + (H : ℝ) * Real.log (Real.log (X : ℝ)) := by
    have ha1 : (a : ℝ) + 1 ≤ 2 * (Real.log (X : ℝ)) ^ H := by linarith only [ha, hpow1]
    have hle := Real.log_le_log (by positivity : 0 < (a : ℝ) + 1) ha1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hle
    exact hle
  have hedge : FareyBrun.edge (z : ℝ) (j.val + 1) < (a : ℝ) + 1 := by
    have h1 : (bottom j : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hbot
    have h2 : FareyBrun.edge (z : ℝ) (j.val + 1) < (bottom j : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h1, h2]
  have hlog_edge : Real.log (z : ℝ) / (2 : ℝ) ^ (j.val + 1) < Real.log ((a : ℝ) + 1) := by
    have h := Real.log_lt_log (Real.exp_pos _) hedge
    rwa [Real.log_exp] at h
  have hlogX3 : Real.log (X : ℝ) ≤ Real.log ((X : ℝ) + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hnum : α * Real.log (X : ℝ) < (2 : ℝ) ^ (j.val + 1) * (Real.log 2 + (H : ℝ) * Real.log (Real.log (X : ℝ))) := by
    have h1 : α * Real.log (X : ℝ) ≤ Real.log (z : ℝ) := (mul_le_mul_of_nonneg_left hlogX3 hα.le).trans hscale
    have h2 : Real.log (z : ℝ) / (2 : ℝ) ^ (j.val + 1) < Real.log 2 + (H : ℝ) * Real.log (Real.log (X : ℝ)) :=
      hlog_edge.trans_le hlog_a
    have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j.val + 1))).mp h2
    linarith only [h1, h3]
  have hden_ub : Real.log 2 + (H : ℝ) * Real.log (Real.log (X : ℝ)) < α * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by
    change (Real.log 2 + (H : ℝ) * Real.log (Real.log (X : ℝ))) / (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) < α at hsm
    exact (div_lt_iff₀ hLsqrt).mp hsm
  have h2pow : (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (j.val + 1) := by
    by_contra! hlt
    have hden_nn : 0 ≤ Real.log 2 + (H : ℝ) * Real.log (Real.log (X : ℝ)) := by
      have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith only [hL2])
      positivity
    have hprod : (2 : ℝ) ^ (j.val + 1) * (Real.log 2 + (H : ℝ) * Real.log (Real.log (X : ℝ))) ≤
        (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) * (α * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hlt.le hden_ub.le hden_nn hLsqrt.le
    have hsq : (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) * (α * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ)) = α * Real.log (X : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hLpos]
      norm_num
    linarith only [hnum, hprod, hsq]
  have hextra : (a : ℝ) ≤ (2 : ℝ) ^ (2 * H * (j.val + 1)) := by
    have h1 := pow_le_pow_left₀ hLsqrt.le h2pow (2 * H)
    rw [← Real.rpow_mul_natCast hLpos.le, ← pow_mul] at h1
    have hexp : (1 / 2 : ℝ) * ((2 * H : ℕ) : ℝ) = (H : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast] at h1
    rw [show (j.val + 1) * (2 * H) = 2 * H * (j.val + 1) by ring] at h1
    exact ha.trans h1
  have hdeg_split : deg b₀ K j + 2 * H * (j.val + 1) ≤ deg (b₀ + H) K j := by
    unfold deg
    nlinarith only [Nat.zero_le (H * K)]
  have hpow_le : (2 : ℝ) ^ (deg b₀ K j) * (2 : ℝ) ^ (2 * H * (j.val + 1)) ≤ (2 : ℝ) ^ (deg (b₀ + H) K j) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdeg_split
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    (a : ℝ) * (2 : ℝ) ^ (deg b₀ K j) ≤ (2 : ℝ) ^ (2 * H * (j.val + 1)) * (2 : ℝ) ^ (deg b₀ K j) :=
      mul_le_mul_of_nonneg_right hextra (by positivity)
    _ = (2 : ℝ) ^ (deg b₀ K j) * (2 : ℝ) ^ (2 * H * (j.val + 1)) := by ring
    _ ≤ _ := hpow_le

private theorem physical_presieve_shift (m : ℕ) : ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ (H : ℕ) {α : ℝ}, 0 < α → α ≤ 1 →
    ∀ᶠ X : ℕ in atTop, ∀ (T z b K : ℕ) (h k : ℤ) (A : Finset ℕ) (δ : ℝ),
      okShift T h k → h ≠ 0 → k ≠ 0 →
      (h.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ H → h.natAbs < z → h.natAbs ≤ X →
      2 ≤ z → z ≤ FareyBrun.cut X 131072 → D + 3 + H ≤ b → A ⊆ partnersS X T z h k →
      α * Real.log ((X : ℝ) + 3) ≤ Real.log (z : ℝ) → 0 ≤ δ →
      (∑ n ∈ A, toleranceS z h n δ * pairEnvelopeS z b K h n * divisorMomentS m h n) ≤
        C * (X : ℝ) * density (forbiddenPair T h k) z * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D) := by
  obtain ⟨C, D, hC, hm⟩ := relative_divisor_moment_shift (m + 2)
  refine ⟨C, D, hC, ?_⟩
  intro H α hα ha
  filter_upwards [hm, bottom_cancel_factor H hα] with X hX hbot T z b K h k A δ hok hh0 hk0 hha hhz hhX hz hzX hb hA hscale hδ
  let R := forbiddenPair T h k
  let V := C * (X : ℝ) * density R z
  let b₀ := D + 3
  have hb_ge : b₀ + H ≤ b := hb
  let coeff' := fun j : Index z => (2 * (j.val : ℝ) + 3) ^ 2 / (2 : ℝ) ^ (deg b K j)
  let coeff₀ := fun j : Index z => (2 * (j.val : ℝ) + 3) ^ 2 / (2 : ℝ) ^ (deg b₀ K j)
  let G := fun n : ℕ => divisorMomentS (m + 2) h n
  let incl := fun y n : ℕ => if Clean y n ∧ Clean y (shiftNat n h) then G n else 0
  have hG (n : ℕ) : 0 ≤ G n := by dsimp only [G, divisorMomentS]; positivity
  have hI (y n : ℕ) : 0 ≤ incl y n := by dsimp only [incl]; split_ifs <;> simp_all
  have hc (j : Index z) : 0 ≤ coeff' j := by dsimp only [coeff']; positivity
  have hadm := admissible_pair hok
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (density_nonneg R z (fun p hp => (hadm p hp).2))
  have hpt (n : ℕ) (hn : n ∈ A) : toleranceS z h n δ * pairEnvelopeS z b K h n * divisorMomentS m h n ≤
      δ * incl z n + ∑ j : Index z, coeff' j * incl (bottom j) n := by
    have hmem := mem_filter.mp (hA hn)
    have hn_gt : h.natAbs < n := hmem.2.1
    have hn' : 0 < n := by omega
    have hns' : 0 < shiftNat n h := shiftNat_pos hn_gt
    have hrest : 0 ≤ ∑ j : Index z, coeff' j * incl (bottom j) n := sum_nonneg (fun j _ => mul_nonneg (hc j) (hI _ _))
    by_cases hcl : Clean z n ∧ Clean z (shiftNat n h)
    · have hm' : divisorMomentS m h n ≤ G n := by
        apply mul_le_mul
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (tau_pos hn')) (by omega)
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (tau_pos hns')) (by omega)
        · positivity
        · positivity
      simp only [toleranceS, if_pos hcl, pairEnvelopeS, (envelope_clean hz hcl.1 b K).1,
        (envelope_clean hz hcl.2 b K).1, mul_one, incl] at *
      exact (mul_le_mul_of_nonneg_left hm' hδ).trans (by linarith only [hrest])
    · simp only [toleranceS, if_neg hcl, one_mul]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hδ (hI z n)))
      by_cases he : pairEnvelopeS z b K h n = 0
      · rw [he, zero_mul]; exact hrest
      obtain ⟨j, h₁, h₂, hj⟩ := last_occupied_shift hz hn_gt b K m hcl he
      have hsingle := single_le_sum (s := (univ : Finset (Index z))) (f := fun i => coeff' i * incl (bottom i) n)
        (fun i _ => mul_nonneg (hc i) (hI _ _)) (mem_univ j)
      apply le_trans _ hsingle
      simpa only [incl, if_pos (And.intro h₁ h₂), coeff', G] using hj
  have hrow (y : ℕ) (hy : y ≤ z) :
      let fac : ℝ := if h.natAbs ≤ y then 1 else (h.natAbs : ℝ)
      (∑ n ∈ A, incl y n) ≤ fac * V * ((1 + Real.log ((X : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1))) ^ D := by
    intro fac
    dsimp only [incl]
    rw [← sum_filter]
    have hslice := hX R (A.filter (fun n => Clean y n ∧ Clean y (shiftNat n h))) y z h hh0 hhX hy hzX hadm
      (by
        intro n hn
        obtain ⟨hnA, h1, h2⟩ := mem_filter.mp hn
        obtain ⟨hI, hgt_h, hgt_k, h3, h4⟩ := mem_filter.mp (hA hnA)
        obtain ⟨hnT, hnX⟩ := le_min_iff.mp (mem_Icc.mp hI).2
        exact four_clean_pair hnT hnX hgt_h hgt_k h1 h2 (clean_mono hy h3) (clean_mono hy h4))
      (by
        intro n hn
        obtain ⟨hnA, h1, h2⟩ := mem_filter.mp hn
        exact ⟨(mem_filter.mp (hA hnA)).2.1, fun p hp => ⟨h1 p hp, h2 p hp⟩⟩)
    apply hslice.trans_eq
    dsimp only [V, R, fac]
    ring
  have hratio (y : ℕ) : 0 ≤ (1 + Real.log ((X : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1)) := by
    have h₁ := Real.log_nonneg (show 1 ≤ (X : ℝ) + 3 by linarith only [Nat.cast_nonneg (α := ℝ) X])
    have h₂ := Real.log_nonneg (show 1 ≤ (y : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
    exact div_nonneg (by linarith only [h₁]) (by linarith only [h₂])
  have hzrow : (∑ n ∈ A, incl z n) ≤ V * (1 / α) ^ D := by
    have h1 := hrow z le_rfl
    dsimp only at h1
    rw [if_pos hhz.le, one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hratio z) (full_log_ratio hα ha (by omega) hscale) D) hV)
  have hjrow (j : Index z) :
      coeff' j * (∑ n ∈ A, incl (bottom j) n) ≤ coeff₀ j * (V * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) := by
    have h1 := hrow (bottom j) (bottom_le hz j)
    dsimp only at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hratio (bottom j)) (edge_log_ratio hα ha (by omega) hscale (j.val + 1)) D)
      (by
        have hfac : (0 : ℝ) ≤ if h.natAbs ≤ bottom j then 1 else (h.natAbs : ℝ) := by split_ifs <;> positivity
        exact mul_nonneg hfac hV))
    have hcf : coeff' j * (if h.natAbs ≤ bottom j then (1 : ℝ) else (h.natAbs : ℝ)) ≤ coeff₀ j := by
      dsimp only [coeff', coeff₀]
      split_ifs with hle
      · rw [mul_one]
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        unfold deg
        nlinarith only [hb_ge]
      · push Not at hle
        have hdeg_mono : (2 : ℝ) ^ (deg (b₀ + H) K j) ≤ (2 : ℝ) ^ (deg b K j) := by
          apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          unfold deg
          nlinarith only [hb_ge]
        have hcan := hbot z h.natAbs b₀ K j hz hscale hha hhz hle
        calc
          (2 * (j.val : ℝ) + 3) ^ 2 / (2 : ℝ) ^ (deg b K j) * (h.natAbs : ℝ) =
              (2 * (j.val : ℝ) + 3) ^ 2 * ((h.natAbs : ℝ) / (2 : ℝ) ^ (deg b K j)) := by ring
          _ ≤ (2 * (j.val : ℝ) + 3) ^ 2 * ((h.natAbs : ℝ) / (2 : ℝ) ^ (deg (b₀ + H) K j)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdeg_mono) (sq_nonneg _)
          _ ≤ (2 * (j.val : ℝ) + 3) ^ 2 * (1 / (2 : ℝ) ^ (deg b₀ K j)) :=
            mul_le_mul_of_nonneg_left hcan (sq_nonneg _)
          _ = (2 * (j.val : ℝ) + 3) ^ 2 / (2 : ℝ) ^ (deg b₀ K j) := by ring
    calc
      coeff' j * (∑ n ∈ A, incl (bottom j) n) ≤
          coeff' j * ((if h.natAbs ≤ bottom j then (1 : ℝ) else (h.natAbs : ℝ)) * V *
            (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) := mul_le_mul_of_nonneg_left h2 (hc j)
      _ = (coeff' j * (if h.natAbs ≤ bottom j then (1 : ℝ) else (h.natAbs : ℝ))) *
            (V * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) := by ring
      _ ≤ coeff₀ j * (V * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) :=
        mul_le_mul_of_nonneg_right hcf (mul_nonneg hV (by positivity))
  apply (sum_le_sum hpt).trans
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left hzrow hδ) (sum_le_sum (fun j _ => hjrow j))).trans
  have hterm (j : Index z) : coeff₀ j * (V * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) =
      V * (coeff₀ j * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) := by ring
  simp_rw [hterm]
  rw [← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (rank_sum_local (z := z) b₀ K D le_rfl hα) hV
  apply (add_le_add le_rfl hh).trans_eq
  change δ * (V * (1 / α) ^ D) + V * (18 / ((2 : ℝ) ^ K * α ^ D)) = V * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D)
  rw [one_div_pow]
  field_simp


/-! ### Part 3: Shift-general Fourier minor and major arc sieve removal -/

section SieveFourierShift
open ChenSquareSample.SieveFourier ChenSquareSample.ChenSieve ChenSquareSample.RosserPacking
open OAI.Problem337
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

private def resMult (c D : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d), if Nat.ModEq d n c then w d else 0

private def resModuli (c D : ℕ) (w : ℕ → ℂ) : Finset ℕ :=
  ((Icc 1 D).filter (fun d => c.Coprime d)).filter (fun d => w d ≠ 0)

private def resMean (c D : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ resModuli c D w, w d * (1 / (d.totient : ℂ))

private def realResMult (c D : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d ∧ Nat.ModEq d n c), w d

private def realResMean (c D : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d), w d * (1 / (d.totient : ℝ))

private theorem res_support (c D : ℕ) (w f : ℕ → ℂ) :
    (∑ d ∈ resModuli c D w, w d * f d) =
      ∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d), w d * f d := by
  apply sum_subset (filter_subset _ _)
  intro d hd hnot
  by_cases hz : w d = 0
  · rw [hz, zero_mul]
  · exact (hnot (mem_filter.mpr ⟨hd, hz⟩)).elim

private theorem resMult_eq_presieveAt (c D : ℕ) (w : ℕ → ℂ) (n : ℕ) :
    presieveAt (resModuli c D w) (fun _ => c) w n = resMult c D w n := by
  unfold presieveAt resMult
  have h1 : ∀ d : ℕ, (if Nat.ModEq d n c then w d else 0) =
      w d * (if Nat.ModEq d n c then 1 else 0) := fun d => by split_ifs <;> simp
  simp_rw [h1]
  exact res_support c D w _

private theorem centeredSieve_res_eq (c D : ℕ) (w : ℕ → ℂ) (n : ℕ) :
    centeredSieve (resModuli c D w) (fun _ => c) w n = resMult c D w n - resMean c D w := by
  have h1 : resMult c D w n = ∑ d ∈ resModuli c D w, w d * (if Nat.ModEq d n c then 1 else 0) := by
    rw [← resMult_eq_presieveAt, presieveAt]
    apply sum_congr rfl
    intro d _
    split_ifs <;> simp
  simp only [centeredSieve, mul_sub, sum_sub_distrib, resMean, h1]

private theorem residuePhase_eq (α : ℝ) (c D : ℕ) (w : ℕ → ℂ) (k : ℕ) :
    residuePhase α c D w k = RealPhase.phase (α * k) * resMult c D w k := rfl

private theorem res_bilinear_identity (D Y l u c : ℕ) (T : Finset ℕ) (α : ℝ) (w v z : ℕ → ℂ) :
    (∑ m ∈ Icc l u, ∑ n ∈ T, if m * n ≤ Y then (v m * z n) * residuePhase α c D w (m * n) else 0) =
      ∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d),
        w d * ∑ m ∈ Icc l u, ∑ n ∈ T, (v m * z n) * sievedColumn α Y c d n m := by
  let S := (Icc 1 D).filter (fun d => c.Coprime d)
  have row (m n : ℕ) : (if m * n ≤ Y then (v m * z n) * residuePhase α c D w (m * n) else 0) =
      ∑ d ∈ S, w d * ((v m * z n) * sievedColumn α Y c d n m) := by
    by_cases he : m * n ≤ Y
    · simp only [if_pos he, residuePhase, ← mul_assoc, mul_sum, sievedColumn, Nat.cast_mul, S]
      have hephase : α * (m : ℝ) * n = α * n * m := by ring
      rw [hephase]
      apply sum_congr rfl
      intro d _
      split_ifs <;> ring
    · simp [he, sievedColumn]
  simp_rw [row]
  calc
    _ = ∑ m ∈ Icc l u, ∑ d ∈ S, ∑ n ∈ T, w d * ((v m * z n) * sievedColumn α Y c d n m) :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by rw [sum_comm]; simp_rw [mul_sum]; rfl

private theorem res_typeI_identity (α : ℝ) (c D Y : ℕ) (w v z : ℕ → ℂ) (T : Finset ℕ) :
    (∑ m ∈ T, v m * ∑ n ∈ Icc 1 (Y / m), z n * residuePhase α c D w (m * n)) =
      ∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d),
        ∑ m ∈ T, (w d * v m) *
          ∑ n ∈ (Icc 1 (Y / m)).filter (fun n => Nat.ModEq d (m * n) c),
            z n * RealPhase.phase (α * m * n) := by
  let S := (Icc 1 D).filter (fun d => c.Coprime d)
  have inner (m : ℕ) : (v m * ∑ n ∈ Icc 1 (Y / m), z n * residuePhase α c D w (m * n)) =
      ∑ d ∈ S, (w d * v m) *
        ∑ n ∈ (Icc 1 (Y / m)).filter (fun n => Nat.ModEq d (m * n) c),
          z n * RealPhase.phase (α * m * n) := by
    have hterm (n : ℕ) : z n * residuePhase α c D w (m * n) =
        ∑ d ∈ S, w d * (if Nat.ModEq d (m * n) c then z n * RealPhase.phase (α * m * n) else 0) := by
      simp only [residuePhase, S, mul_sum, Nat.cast_mul]
      apply sum_congr rfl
      intro d _
      have hp : α * ((m : ℝ) * (n : ℝ)) = α * (m : ℝ) * (n : ℝ) := by ring
      rw [hp]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [sum_filter, mul_sum, mul_sum]
    apply sum_congr rfl
    intro n _
    split_ifs <;> ring
  simp_rw [inner]
  rw [sum_comm]

private theorem level_support_c (R S : ℕ) (f g : ℕ → ℂ) (d : ℕ) (hd : R * S < d) :
    levelConvolution R S f g d = 0 := by
  unfold levelConvolution
  apply sum_eq_zero
  intro r hr
  apply sum_eq_zero
  intro s hs
  have hr' := (mem_Icc.mp hr).2
  have hs' := (mem_Icc.mp hs).2
  have hle : r * s ≤ R * S := Nat.mul_le_mul hr' hs'
  exact if_neg (by omega)

private theorem apply_level_convolution_c (D R S c : ℕ) (w γ δ F : ℕ → ℂ)
    (hd : D ≤ R * S) (hsupp : ∀ d : ℕ, D < d → w d = 0) (hf : ∀ d, w d = levelConvolution R S γ δ d) :
    (∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d), w d * F d) =
      ∑ r ∈ (Icc 1 R).filter (fun r => c.Coprime r),
        ∑ s ∈ (Icc 1 S).filter (fun s => c.Coprime s), (γ r * δ s) * F (r * s) := by
  let A := Icc 1 R ×ˢ Icc 1 S
  let G (d : ℕ) := if c.Coprime d then F d else 0
  have hlhs : (∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d), w d * F d) =
      ∑ d ∈ Icc 1 (R * S), levelConvolution R S γ δ d * G d := by
    rw [sum_filter]
    have hsub : (∑ d ∈ Icc 1 D, if c.Coprime d then w d * F d else 0) =
        ∑ d ∈ Icc 1 (R * S), if c.Coprime d then w d * F d else 0 := by
      apply sum_subset (Icc_subset_Icc le_rfl hd)
      intro d hd1 hnot
      have hgt : D < d := by by_contra! hle; exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hd1).1, hle⟩)
      simp [hsupp d hgt]
    rw [hsub]
    apply sum_congr rfl
    intro d _
    rw [hf d]
    by_cases hc : c.Coprime d <;> simp [G, hc]
  rw [hlhs]
  have hexp : (∑ d ∈ Icc 1 (R * S), levelConvolution R S γ δ d * G d) =
      ∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S, (γ r * δ s) * G (r * s) := by
    simp only [levelConvolution, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro r hr
    rw [sum_comm]
    apply sum_congr rfl
    intro s hs
    have hmem : r * s ∈ Icc 1 (R * S) := mem_Icc.mpr
      ⟨Nat.mul_pos (mem_Icc.mp hr).1 (mem_Icc.mp hs).1, Nat.mul_le_mul (mem_Icc.mp hr).2 (mem_Icc.mp hs).2⟩
    have h1 : ∀ d ∈ Icc 1 (R * S), (if r * s = d then γ r * δ s else 0) * G d =
        if d = r * s then (γ r * δ s) * G (r * s) else 0 := fun d _ => by
      by_cases h : r * s = d
      · subst h; simp
      · have h' : d ≠ r * s := Ne.symm h
        simp [h, h']
    rw [sum_congr rfl h1, sum_ite_eq' (Icc 1 (R * S)) (r * s), if_pos hmem]
  rw [hexp, sum_filter]
  apply sum_congr rfl
  intro r _
  rw [sum_filter]
  by_cases hcr : c.Coprime r
  · rw [if_pos hcr]
    apply sum_congr rfl
    intro s _
    by_cases hcs : c.Coprime s
    · rw [if_pos hcs]; simp [G, hcr.mul_right hcs]
    · rw [if_neg hcs]
      have hnc : ¬c.Coprime (r * s) := fun h => hcs (Nat.coprime_mul_iff_right.mp h).2
      simp [G, hnc]
  · rw [if_neg hcr]
    apply sum_eq_zero
    intro s _
    have hnc : ¬c.Coprime (r * s) := fun h => hcr (Nat.coprime_mul_iff_right.mp h).1
    simp [G, hnc]

private theorem disjoint_res_product (c H D : ℕ) (v w : ℕ → ℂ) (n : ℕ)
    (hc : ∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D w, e.Coprime d) :
    resMult c H v n * resMult c D w n = resMult c (H * D) (levelConvolution H D v w) n := by
  let B (d : ℕ) : ℂ := if Nat.ModEq d n c then 1 else 0
  have expand (L : ℕ) (f : ℕ → ℂ) : resMult c L f n =
      ∑ d ∈ (Icc 1 L).filter (fun d => c.Coprime d), f d * B d := by
    unfold resMult
    apply sum_congr rfl
    intro d _
    by_cases hd : Nat.ModEq d n c <;> simp [B, hd]
  rw [expand, expand, expand,
    apply_level_convolution_c (H * D) H D c _ v w B le_rfl (level_support_c H D v w) (fun _ => rfl),
    sum_mul_sum]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro d hd
  by_cases hv : v e = 0
  · simp [hv]
  by_cases hw : w d = 0
  · simp [hw]
  have hcd := hc e (mem_filter.mpr ⟨he, hv⟩) d (mem_filter.mpr ⟨hd, hw⟩)
  by_cases er : Nat.ModEq e n c <;> by_cases dr : Nat.ModEq d n c <;>
    simp [B, ← Nat.modEq_and_modEq_iff_modEq_mul hcd, er, dr]

private theorem finite_linear_c {ι : Type} (J : Finset ι) (c : ι → ℂ) (v : ι → ℕ → ℂ) (F : ℕ → ℂ)
    (he : ∀ d, F d = ∑ j ∈ J, c j * v j d) (S : Finset ℕ) (b : ℕ → ℂ) :
    (∑ d ∈ S, F d * b d) = ∑ j ∈ J, c j * ∑ d ∈ S, v j d * b d := by
  simp only [he, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl (fun d _ => mul_assoc ..)

private theorem level_linear_c {ι : Type} (T : Finset ι) (c : ι → ℂ) (g : ι → ℕ → ℂ) (F : ℕ → ℂ)
    (hf : ∀ d, F d = ∑ j ∈ T, c j * g j d) (v : ℕ → ℂ) (H D d : ℕ) :
    levelConvolution H D v F d = ∑ j ∈ T, c j * levelConvolution H D v (g j) d := by
  simp only [levelConvolution, mul_sum]
  rw [sum_comm (s := T) (t := Icc 1 H)]
  apply sum_congr rfl
  intro r _
  rw [sum_comm (s := T) (t := Icc 1 D)]
  apply sum_congr rfl
  intro s _
  by_cases h : r * s = d
  · simp only [if_pos h, hf, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  · simp [h]

private theorem level_norm_c (R S : ℕ) (f g : ℕ → ℂ) (k : ℕ) (hk : 0 < k) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Icc 1 R, ‖f r‖ ≤ B) (hg : ∀ s ∈ Icc 1 S, ‖g s‖ ≤ 1) :
    ‖levelConvolution R S f g k‖ ≤ (k.divisors.card : ℝ) * B := by
  unfold levelConvolution
  have hinner (r : ℕ) (hr : r ∈ Icc 1 R) :
      ‖∑ s ∈ Icc 1 S, if r * s = k then f r * g s else 0‖ ≤ if r ∣ k then B else 0 := by
    by_cases hdiv : r ∣ k
    · rw [if_pos hdiv]
      obtain ⟨q, rfl⟩ := hdiv
      have hr0 : 0 < r := (mem_Icc.mp hr).1
      have huniq : ∀ s ∈ Icc 1 S, (if r * s = r * q then f r * g s else 0) =
          if s = q then f r * g q else 0 := fun s _ => by
        by_cases hsq : s = q
        · subst hsq; simp
        · have hne : r * s ≠ r * q := fun h => hsq (Nat.eq_of_mul_eq_mul_left hr0 h)
          simp [hsq, hne]
      rw [sum_congr rfl huniq, sum_ite_eq' (Icc 1 S) q]
      split_ifs with hq
      · rw [norm_mul]
        exact (mul_le_mul (hf r hr) (hg q hq) (norm_nonneg _) hB).trans_eq (mul_one B)
      · simpa using hB
    · rw [if_neg hdiv]
      have h0 : ∑ s ∈ Icc 1 S, (if r * s = k then f r * g s else 0) = 0 :=
        sum_eq_zero (fun s _ => if_neg (fun h => hdiv ⟨s, h.symm⟩))
      rw [h0, norm_zero]
  calc
    ‖∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 S, if r * s = k then f r * g s else 0‖ ≤
        ∑ r ∈ Icc 1 R, ‖∑ s ∈ Icc 1 S, if r * s = k then f r * g s else 0‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Icc 1 R, (if r ∣ k then B else 0) := sum_le_sum hinner
    _ = (((Icc 1 R).filter (fun r => r ∣ k)).card : ℝ) * B := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (k.divisors.card : ℝ) * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast card_le_card (fun r hr => Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2, hk.ne'⟩)

private theorem factorable_weight_norm_c {D : ℕ} {w : ℕ → ℂ} (hw : FactorableWeight D w)
    (hD : 0 < D) {d : ℕ} (hd : d ∈ Icc 1 D) : ‖w d‖ ≤ 1 := by
  obtain ⟨γ, δ, hγ, hδ, heq⟩ := hw.2 1 D (by decide) hD hD (by omega) (by omega)
  rw [heq d, levelConvolution]
  have h1 : Icc 1 1 = {1} := by decide
  rw [h1, sum_singleton]
  have h2 : ∀ s ∈ Icc 1 D, (if 1 * s = d then γ 1 * δ s else 0) = if s = d then γ 1 * δ d else 0 :=
    fun s _ => by by_cases h : s = d <;> simp [h]
  rw [sum_congr rfl h2, sum_ite_eq' (Icc 1 D) d, if_pos hd, norm_mul]
  exact mul_le_one₀ (hγ 1 (by decide)) (norm_nonneg _) (hδ d hd)

private def unitSieveC (d : ℕ) : ℂ := if d = 1 then 1 else 0

private theorem unit_factorable_c : FactorableWeight 1 unitSieveC := by
  constructor
  · intro d hd; simp [unitSieveC, ne_of_gt hd]
  · intro R S hR hS hR₁ _ _
    have hr : R = 1 := by omega
    subst hr
    refine ⟨unitSieveC, unitSieveC, fun r _ => by by_cases h : r = 1 <;> simp [unitSieveC, h],
      fun s _ => by by_cases h : s = 1 <;> simp [unitSieveC, h], fun d => ?_⟩
    unfold levelConvolution
    have h1 : Icc 1 1 = {1} := by decide
    rw [h1, sum_singleton]
    by_cases hd : d = 1
    · subst hd
      have hmem : 1 ∈ Icc 1 S := mem_Icc.mpr ⟨le_rfl, hS⟩
      have h2 : ∀ s ∈ Icc 1 S, (if 1 * s = 1 then unitSieveC 1 * unitSieveC s else 0) =
          if s = 1 then 1 else 0 := fun s _ => by by_cases h : s = 1 <;> simp [unitSieveC, h]
      rw [sum_congr rfl h2, sum_ite_eq' (Icc 1 S) 1, if_pos hmem]
      simp [unitSieveC]
    · rw [show unitSieveC d = 0 from if_neg hd]
      symm
      apply sum_eq_zero
      intro s _
      by_cases hs : s = 1
      · subst hs; simp [Ne.symm hd]
      · simp [unitSieveC, hs]

private theorem unit_factorable_sum_c : FactorableSum 1 unitSieveC 1 :=
  ⟨Unit, {()}, fun _ => 1, fun _ => unitSieveC, by simp, fun _ _ => unit_factorable_c, by simp⟩

private theorem interval_energy_le_c (l u M : ℕ) (v : ℕ → ℂ) (B : ℝ)
    (hl : u - l < M) (hv : ∀ m ∈ Icc l u, ‖v m‖ ≤ B) :
    (∑ m ∈ Icc l u, ‖v m‖ ^ 2) ≤ (M : ℝ) * B ^ 2 := by
  calc
    (∑ m ∈ Icc l u, ‖v m‖ ^ 2) ≤ ∑ _m ∈ Icc l u, B ^ 2 :=
      sum_le_sum (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hv m hm) 2)
    _ = ((Icc l u).card : ℝ) * B ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * B ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc l u).card ≤ M)

private theorem rectangle_of_ordered_c (X Y : ℕ) (W : ℕ → ℂ) (L K : ℝ) (hK : 0 ≤ K)
    (hsum : ∀ (M N l u s t : ℕ) (v z : ℕ → ℂ), L ≤ N → N ≤ M → M * N ≤ X → u - l < M → t - s < N → 0 < s →
      ‖∑ m ∈ Icc l u, ∑ n ∈ Icc s t, if m * n ≤ Y then (v m * z n) * W (m * n) else 0‖ ^ 2 ≤
        ((∑ m ∈ Icc l u, ‖v m‖ ^ 2) * (∑ n ∈ Icc s t, ‖z n‖ ^ 2)) * K)
    (M N l u s t : ℕ) (v z : ℕ → ℂ) (B E : ℝ)
    (hN : L ≤ N) (hM : L ≤ M) (hMN : M * N ≤ X) (hl : u - l < M) (hs : t - s < N) (hl₀ : 0 < l) (hs₀ : 0 < s)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hv : ∀ m ∈ Icc l u, ‖v m‖ ≤ B) (hz : ∀ n ∈ Icc s t, ‖z n‖ ≤ E) :
    ‖∑ m ∈ Icc l u, ∑ n ∈ Icc s t, if m * n ≤ Y then (v m * z n) * W (m * n) else 0‖ ≤
      (B * E) * Real.sqrt ((X : ℝ) * K) := by
  let slab (l u s t : ℕ) (v z : ℕ → ℂ) := ∑ m ∈ Icc l u, ∑ n ∈ Icc s t,
    if m * n ≤ Y then (v m * z n) * W (m * n) else 0
  have horder (M N l u s t : ℕ) (v z : ℕ → ℂ) (B E : ℝ)
      (hsmall : L ≤ N) (hNM : N ≤ M) (hMN : M * N ≤ X) (hl : u - l < M) (hs : t - s < N)
      (hs₀ : 0 < s) (hv : ∀ m ∈ Icc l u, ‖v m‖ ≤ B) (hz : ∀ n ∈ Icc s t, ‖z n‖ ≤ E) :
      ‖slab l u s t v z‖ ^ 2 ≤ (B * E) ^ 2 * ((X : ℝ) * K) := by
    apply (hsum M N l u s t v z hsmall hNM hMN hl hs hs₀).trans
    calc
      _ ≤ ((M : ℝ) * B ^ 2 * ((N : ℝ) * E ^ 2)) * K := by
        apply mul_le_mul_of_nonneg_right _ hK
        exact mul_le_mul (interval_energy_le_c l u M v B hl hv) (interval_energy_le_c s t N z E hs hz)
          (sum_nonneg (fun _ _ => sq_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg B))
      _ = (B * E) ^ 2 * (((M * N : ℕ) : ℝ) * K) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hMN) hK) (sq_nonneg _)
  have hsq : ‖slab l u s t v z‖ ^ 2 ≤ (B * E) ^ 2 * ((X : ℝ) * K) := by
    rcases le_total N M with h | h
    · exact horder M N l u s t v z B E hN h hMN hl hs hs₀ hv hz
    · have hs' := horder N M s t l u z v E B hM h (Nat.mul_comm M N ▸ hMN) hs hl hl₀ hz hv
      have hswap : slab l u s t v z = slab s t l u z v := by
        unfold slab
        rw [sum_comm]
        apply sum_congr rfl
        intro n _
        apply sum_congr rfl
        intro m _
        rw [Nat.mul_comm m n, mul_comm (v m) (z n)]
      rw [hswap, mul_comm B E]
      exact hs'
  change ‖slab l u s t v z‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hB hE) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hK)]
  exact hsq

private theorem long_of_rectangles_c (X Y U V : ℕ) (W v z : ℕ → ℂ) (L₀ cost B E : ℝ)
    (hU : 2 * L₀ ≤ U) (hV : L₀ ≤ V) (hY : Y ≤ X) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hv : ∀ m ∈ Ioc U Y, ‖v m‖ ≤ B) (hz : ∀ n ∈ Ioc V Y, ‖z n‖ ≤ E)
    (hrect : ∀ M N l u s t : ℕ, L₀ ≤ N → L₀ ≤ M → M * N ≤ X → u - l < M → t - s < N → 0 < l → 0 < s →
       (∀ m ∈ Icc l u, ‖v m‖ ≤ B) → (∀ n ∈ Icc s t, ‖z n‖ ≤ E) →
       ‖∑ m ∈ Icc l u, ∑ n ∈ Icc s t, if m * n ≤ Y then (v m * z n) * W (m * n) else 0‖ ≤
         (B * E) * Real.sqrt ((X : ℝ) * cost)) :
    ‖∑ m ∈ Ioc U Y, ∑ n ∈ Ioc V (Y / m), (v m * z n) * W (m * n)‖ ≤
      ((Nat.log 2 Y + 1 : ℕ) : ℝ) * ((B * E) * Real.sqrt ((X : ℝ) * cost)) := by
  apply VaughanDyadic.norm_hyperbola_le_block_count
  intro j _
  let L := 2 ^ j
  let K := Y / L
  let S := VaughanDyadic.shell U Y j
  have hK0 : 0 ≤ (B * E) * Real.sqrt ((X : ℝ) * cost) :=
    mul_nonneg (mul_nonneg hB hE) (Real.sqrt_nonneg _)
  by_cases hS : S.Nonempty
  · by_cases hVK : V < K
    · obtain ⟨m, hm⟩ := hS
      have hm₁ := VaughanDyadic.mem_shell.mp hm
      have hLpos : 0 < L := by dsimp [L]; positivity
      have hm₂ : m < 2 * L := by simpa [L, pow_succ, Nat.mul_comm] using hm₁.2.2.2
      have hUL : (U : ℝ) < 2 * (L : ℝ) := by exact_mod_cast hm₁.1.trans hm₂
      have hLK : L * K ≤ X := (Nat.mul_div_le Y L).trans hY
      let l := max (U + 1) L
      let u := min Y (2 * L - 1)
      have hLo : 0 < l := hLpos.trans_le (le_max_right _ _)
      have hl : u - l < L := by
        have := min_le_right Y (2 * L - 1)
        have := le_max_right (U + 1) L
        dsimp only [u, l]; omega
      have he : S = Icc l u := by
        rw [show S = VaughanDyadic.shell U Y j from rfl, VaughanDyadic.shell_eq_Icc]
        simp [l, u, L, pow_succ, Nat.mul_comm]
      have hT : Ioc V K = Icc (V + 1) K := by ext n; simp only [mem_Ioc, mem_Icc]; omega
      change ‖∑ m ∈ S, ∑ n ∈ Ioc V K, if m * n ≤ Y then _ else 0‖ ≤ _
      rw [he, hT]
      apply hrect L K l u (V + 1) K (hV.trans (by exact_mod_cast hVK.le))
        (by linarith only [hU, hUL]) hLK hl (by omega) hLo (by omega)
      · intro m hm
        apply hv m
        rw [← he] at hm
        have h := VaughanDyadic.mem_shell.mp hm
        exact mem_Ioc.mpr ⟨h.1, h.2.1⟩
      · intro n hn
        rw [← hT] at hn
        have h := mem_Ioc.mp hn
        exact hz n (mem_Ioc.mpr ⟨h.1, h.2.trans (Nat.div_le_self _ _)⟩)
    · have hT : Ioc V K = ∅ := Ioc_eq_empty_of_le (le_of_not_gt hVK)
      change ‖∑ m ∈ S, ∑ n ∈ Ioc V K, _‖ ≤ _
      simpa [hT] using hK0
  · have he := not_nonempty_iff_eq_empty.mp hS
    change ‖∑ m ∈ S, _‖ ≤ _
    simpa [he] using hK0

private theorem medium_long_bilinear_c {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (α : ℝ) (a : ℤ) (q H D c Y U V : ℕ)
      (f g v z : ℕ → ℂ) (B G E F : ℝ),
      let Z := ((4 * X : ℕ) : ℝ)
      let P := Z ^ ε
      let A := P ^ 1024
      0 < q → 0 < H → 0 < D → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      A ≤ (q : ℝ) → (q : ℝ) * A ≤ X → 64 * A * H ≤ U → 32 * A * H ≤ V → 2048 * ((H * D : ℕ) : ℝ) ^ 2 * A ^ 2 ≤ X →
      Y ≤ X → 0 ≤ B → 0 < G → (∀ i ∈ Icc 1 H, ‖f i‖ ≤ B) → (∀ i ∈ Icc 1 (H * D), (i.divisors.card : ℝ) * B ≤ G) →
      0 ≤ E → 0 ≤ F → (∀ i ∈ Ioc U Y, ‖v i‖ ≤ E) → (∀ j ∈ Ioc V Y, ‖z j‖ ≤ F) → FactorableWeight D g →
      ‖∑ m ∈ Ioc U Y, ∑ n ∈ Ioc V (Y / m), (v m * z n) * residuePhase α c (H * D) (levelConvolution H D f g) (m * n)‖ ≤
        ((Nat.log 2 Y + 1 : ℕ) : ℝ) * ((E * F) * Real.sqrt ((X : ℝ) * (G ^ 2 * (Z / P)))) := by
  filter_upwards [medium_typeII hε, eventually_ge_atTop (1 : ℕ)] with X hsum _
  intro α a q H D c Y U V f g v z B G E F Z P A hq hH hD hcop happ hqL hqU hU hV hDq hY hB hG hf hτ hE hF hv hz hg
  let w := levelConvolution H D f g
  let cost := G ^ 2 * (Z / P)
  have hcost : 0 ≤ cost := mul_nonneg (sq_nonneg G) (div_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  apply long_of_rectangles_c X Y U V (residuePhase α c (H * D) w) v z (32 * A * H) cost E F
    (by linarith only [hU]) hV hY hE hF hv hz
  intro M N l u s t hN hM hMN hl hs hl₀ hs₀ hv' hz'
  apply rectangle_of_ordered_c X Y (residuePhase α c (H * D) w) (32 * A * H) cost hcost _
    M N l u s t v z E F hN hM hMN hl hs hl₀ hs₀ hE hF hv' hz'
  intro M N l u s t v z hsmall hNM hMN hl hs hs₀
  rw [res_bilinear_identity]
  exact hsum α a q M N H D l u c Y (Icc s t) f g v z B G
    hq hH hD hcop happ hqL hqU hsmall hDq hNM hMN hl.le
    (fun n hn => hs₀.trans_le (mem_Icc.mp hn).1)
    (fun n hn k hk => by have := mem_Icc.mp hn; have := mem_Icc.mp hk; omega) hB hG hf hτ hg

private theorem sum_Ioc_consecutive_c (f : ℕ → ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ n ∈ Ioc a b, f n) + (∑ n ∈ Ioc b c, f n) = ∑ n ∈ Ioc a c, f n := by
  have hd : Disjoint (Ioc a b) (Ioc b c) :=
    Finset.disjoint_left.mpr (fun x hx hy => (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2)
  have hu : Ioc a b ∪ Ioc b c = Ioc a c := by
    ext x; simp only [mem_union, mem_Ioc]; omega
  rw [← sum_union hd, hu]

private theorem weighted_band_c (N Y : ℕ) (h : N ≤ Y) (W : ℕ → ℂ) (f : ArithmeticFunction ℝ) :
    Vaughan.weightedSum (Ioc N Y) W f =
      Vaughan.weightedSum (Ioc 0 Y) W f - Vaughan.weightedSum (Ioc 0 N) W f := by
  have he := sum_Ioc_consecutive_c (fun n => (f n : ℂ) * W n) (Nat.zero_le N) h
  unfold Vaughan.weightedSum
  linear_combination he

private theorem second_long_split_c (J U : ℕ) (hJ : U ^ 3 ≤ J) (W : ℕ → ℂ) :
    let c := fun m => (Vaughan.typeICoefficient U U m : ℂ)
    Vaughan.weightedSum (Ioc 0 J) W (Vaughan.typeICoefficient U U * ζ) =
      (∑ m ∈ Ioc 0 U, c m * ∑ n ∈ Ioc 0 (J / m), W (m * n)) +
      (∑ m ∈ Ioc U (U * U), c m * ∑ n ∈ Ioc 0 U, W (m * n)) +
      ∑ m ∈ Ioc U J, ∑ n ∈ Ioc U (J / m), c m * W (m * n) := by
  intro c
  have hcube : U * U ≤ U ^ 3 := by
    rcases Nat.eq_zero_or_pos U with rfl | hU
    · simp
    · calc U * U ≤ U * U * U := Nat.le_mul_of_pos_right _ hU
        _ = U ^ 3 := by ring
  have hU₂ := hcube.trans hJ
  have hUU := Nat.le_mul_self U
  have extend : (∑ m ∈ Ioc U (U * U), ∑ n ∈ Ioc U (J / m), c m * W (m * n)) =
      ∑ m ∈ Ioc U J, ∑ n ∈ Ioc U (J / m), c m * W (m * n) := by
    apply sum_subset (Ioc_subset_Ioc le_rfl hU₂)
    intro m hm hnot
    have h : U * U < m := by by_contra! hh; exact hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, hh⟩)
    simp [c, Vaughan.typeICoefficient_eq_zero U U m h]
  rw [← extend, Vaughan.second_typeI_eq_sum, min_eq_left hU₂]
  change (∑ m ∈ Ioc 0 (U * U), c m * ∑ n ∈ Ioc 0 (J / m), W (m * n)) = _
  rw [← sum_Ioc_consecutive_c (fun m => c m * ∑ n ∈ Ioc 0 (J / m), W (m * n)) (Nat.zero_le U) hUU, add_assoc]
  apply congrArg (_ + ·)
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  obtain ⟨hm₀, hmU⟩ := mem_Ioc.mp hm
  have hn : U ≤ J / m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by
    calc U * m ≤ U * (U * U) := Nat.mul_le_mul_left U hmU
      _ = U ^ 3 := by ring
      _ ≤ _ := hJ)
  rw [← sum_Ioc_consecutive_c (fun n => W (m * n)) (Nat.zero_le U) hn, mul_add]
  simp only [mul_sum]

private theorem medium_vaughan_band_c {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (α : ℝ) (a : ℤ) (q H D c N Y U : ℕ)
      (f g : ℕ → ℂ) (B G F : ℝ),
      let Z := ((4 * X : ℕ) : ℝ)
      let P := Z ^ ε
      let A := P ^ 1024
      let K := U * (H * D)
      let L := Real.log X
      0 < q → 0 < H → 0 < D → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      A ≤ (q : ℝ) → (q : ℝ) * A ≤ X → 64 * A * H ≤ U → 2048 * ((H * D : ℕ) : ℝ) ^ 2 * A ^ 2 ≤ X →
      U ^ 3 ≤ N → N ≤ Y → Y ≤ X → K ≤ X → 0 ≤ B → 0 < G → 0 ≤ F →
      (∀ i ∈ Icc 1 H, ‖f i‖ ≤ B) → (∀ i ∈ Icc 1 (H * D), (i.divisors.card : ℝ) * B ≤ G) →
      (∀ i ∈ Icc 1 X, (i.divisors.card : ℝ) ≤ F) → FactorableWeight D g →
      ‖Vaughan.weightedSum (Ioc N Y) (residuePhase α c (H * D) (levelConvolution H D f g)) ArithmeticFunction.vonMangoldt‖ ≤
        2 * (C * G * L * ((K : ℝ) ^ η * RealTypeI.hyperbolicCost (2 * X : ℕ) K q) +
          (1 + F) * L * (((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.sqrt ((X : ℝ) * (G ^ 2 * (Z / P))))) := by
  obtain ⟨Ci, hCi, hi⟩ := typeI_product_minor hη
  obtain ⟨Cl, hCl, hl⟩ := typeI_log_product_minor hη
  refine ⟨2 * Cl + Ci, by positivity, ?_⟩
  filter_upwards [medium_long_bilinear_c hε] with X hlong
  intro α a q H D c N Y U f g B G F Z P A K L hq hH hD hcop happ hqL hqU hU hDq hcube hNY hY hK hB hG hF hf hτ hDiv hg
  let w := levelConvolution H D f g
  let W := residuePhase α c (H * D) w
  let S := (Icc 1 (H * D)).filter (fun d => c.Coprime d)
  let R := (K : ℝ) ^ η * RealTypeI.hyperbolicCost (2 * X : ℕ) K q
  let cost := ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.sqrt ((X : ℝ) * (G ^ 2 * (Z / P)))
  let b (m : ℕ) := (Vaughan.typeICoefficient U U m : ℂ)
  let small (j : ℕ) := ∑ m ∈ Ioc 0 U, b m * ∑ n ∈ Ioc 0 (j / m), W (m * n)
  let large (j : ℕ) := ∑ m ∈ Ioc U j, ∑ n ∈ Ioc U (j / m), b m * W (m * n)
  have hL : 0 ≤ L := Real.log_natCast_nonneg X
  have hU3 : U * U ≤ U ^ 3 := by
    rcases Nat.eq_zero_or_pos U with rfl | hUp
    · simp
    · calc U * U ≤ U * U * U := Nat.le_mul_of_pos_right _ hUp
        _ = U ^ 3 := by ring
  have hUN : U ≤ N := (Nat.le_mul_self U).trans (hU3.trans hcube)
  have hws (d : ℕ) (hd : d ∈ S) : c.Coprime d ∧ ‖w d‖ ≤ G := by
    obtain ⟨hI, hc⟩ := mem_filter.mp hd
    exact ⟨hc, (level_norm_c H D f g d (mem_Icc.mp hI).1 B hB hf
      (fun e he => factorable_weight_norm_c hg hD he)).trans (hτ d hI)⟩
  have hlog (n : ℕ) (hn : 0 < n) (hnX : n ≤ X) : Real.log n ≤ L :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnX)
  have hb (m : ℕ) (hm : 0 < m) (hmX : m ≤ X) : ‖b m‖ ≤ L := by
    rw [show b m = (Vaughan.typeICoefficient U U m : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact (Vaughan.abs_typeICoefficient_le_log U U m).trans (hlog m hm hmX)
  have first (j : ℕ) (hNj : N ≤ j) (hjX : j ≤ X) : ‖Vaughan.weightedSum (Ioc 0 j) W
      (Vaughan.shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤ (2 * Cl) * G * L * R := by
    rw [Vaughan.first_typeI_eq_sum, min_eq_left (hUN.trans hNj)]
    simp only [← Vaughan.positive_interval, W]
    rw [res_typeI_identity]
    have h := hl α a q X j U (H * D) c S (Icc 1 U) w (fun m => ((μ m : ℝ) : ℂ)) G 1
      hq hcop happ hjX hK (filter_subset _ _) (fun _ hh => hh) hG.le zero_le_one hws
      (fun m _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m))
    apply h.trans_eq
    dsimp only [L, R, K]
    ring
  have second (j : ℕ) (hNj : N ≤ j) (hjX : j ≤ X) : ‖small j‖ ≤ Ci * G * L * R := by
    unfold small
    simp only [← Vaughan.positive_interval, W]
    have he := res_typeI_identity α c (H * D) j w b (fun _ => 1) (Icc 1 U)
    simp only [one_mul] at he
    rw [he]
    have h := hi α a q X U (H * D) c S (Icc 1 U) w b (fun _ => 1) (fun m => j / m) G L hq hcop happ
      hK (filter_subset _ _) (fun _ hh => hh) hG.le hL hws (by
        intro m hm
        obtain ⟨hm₁, hmU⟩ := mem_Icc.mp hm
        exact ⟨(Nat.mul_le_mul_left m (Nat.sub_le _ _)).trans ((Nat.mul_div_le j m).trans hjX),
          hb m hm₁ (hmU.trans (hUN.trans (hNj.trans hjX)))⟩)
    apply h.trans_eq
    dsimp only [R, K]
    ring
  have hAH : 0 ≤ A * (H : ℝ) := mul_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) (Nat.cast_nonneg _)
  have bilinear (j : ℕ) (hjX : j ≤ X) (v z : ℕ → ℂ) (E F' : ℝ) (hE : 0 ≤ E) (hF' : 0 ≤ F')
      (hv : ∀ m ∈ Ioc U j, ‖v m‖ ≤ E) (hz : ∀ n ∈ Ioc U j, ‖z n‖ ≤ F') :
      ‖∑ m ∈ Ioc U j, ∑ n ∈ Ioc U (j / m), (v m * z n) * W (m * n)‖ ≤ E * F' * cost := by
    have h := hlong α a q H D c j U U f g v z B G E F' hq hH hD hcop happ hqL hqU hU
      (by linarith only [hAH, hU]) hDq hjX hB hG hf hτ hE hF' hv hz hg
    apply h.trans
    have hc : ((Nat.log 2 j + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hjX) 1
    calc
      _ ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * ((E * F') * Real.sqrt ((X : ℝ) * (G ^ 2 * (Z / P)))) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hE hF') (Real.sqrt_nonneg _))
      _ = _ := by dsimp only [cost]; ring
  have big (j : ℕ) (hjX : j ≤ X) : ‖large j‖ ≤ L * cost := by
    have h := bilinear j hjX b (fun _ => 1) L 1 hL zero_le_one
      (fun m hm => hb m ((Nat.zero_le U).trans_lt (mem_Ioc.mp hm).1) ((mem_Ioc.mp hm).2.trans hjX)) (by simp)
    simpa only [large, mul_one] using h
  have tail (j : ℕ) (hjX : j ≤ X) : ‖Vaughan.weightedSum (Ioc 0 j) W
      (Vaughan.typeIICoefficient U * Vaughan.longPart U ArithmeticFunction.vonMangoldt)‖ ≤ F * L * cost := by
    have ht : Vaughan.weightedSum (Ioc 0 j) W (Vaughan.typeIICoefficient U * Vaughan.longPart U ArithmeticFunction.vonMangoldt) =
        ∑ m ∈ Ioc U j, ∑ n ∈ Ioc U (j / m), (Vaughan.typeIICoefficient U m : ℂ) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * W (m * n) := by
      rw [Vaughan.typeII_eq_sum_dyadic_blocks, VaughanDyadic.sum_hyperbola_eq_sum_blocks]
      rfl
    rw [ht]
    apply bilinear j hjX _ _ F L hF hL
    · intro m hm
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Vaughan.abs_typeIICoefficient_le_divisors_card U m).trans (hDiv m (mem_Icc.mpr
        ⟨(Nat.zero_le U).trans_lt (mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans hjX⟩))
    · intro n hn
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (hlog n ((Nat.zero_le U).trans_lt (mem_Ioc.mp hn).1) ((mem_Ioc.mp hn).2.trans hjX))
  have hNX := hNY.trans hY
  have hs : Vaughan.weightedSum (Ioc N Y) W (Vaughan.typeICoefficient U U * ζ) =
      (small Y - small N) + (large Y - large N) := by
    rw [weighted_band_c N Y hNY, second_long_split_c Y U (hcube.trans hNY), second_long_split_c N U hcube]
    change (small Y + _ + large Y) - (small N + _ + large N) = _
    abel
  have hshort : Vaughan.weightedSum (Ioc N Y) W (Vaughan.shortPart U ArithmeticFunction.vonMangoldt) = 0 := by
    apply sum_eq_zero
    intro n hn
    have h : ¬n ≤ U := by have := (mem_Ioc.mp hn).1; omega
    simp [h]
  have splitnorm {x y : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖x - y‖ ≤ 2 * M :=
    (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
  rw [Vaughan.weighted_identity (Ioc N Y) W U U, hshort, zero_add, hs]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [weighted_band_c N Y hNY, weighted_band_c N Y hNY]
  apply (add_le_add (add_le_add (splitnorm (first Y hNY hY) (first N le_rfl hNX))
    ((norm_add_le _ _).trans (add_le_add (splitnorm (second Y hNY hY) (second N le_rfl hNX))
      (splitnorm (big Y hY) (big N hNX))))) (splitnorm (tail Y hY) (tail N hNX))).trans_eq
  dsimp only [R, cost]
  ring

private theorem log_absorption_c (k : ℕ) {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ k ≤ c * (N : ℝ) ^ e := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) he).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).bound hc
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with N hN _
  change ‖(Real.log (N : ℝ)) ^ (k : ℝ)‖ ≤ c * ‖(N : ℝ) ^ e‖ at hN
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) k),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) e)] at hN
  exact hN

private theorem divisor_sup_power_c {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, ∀ q ∈ Icc 1 X, (q.divisors.card : ℝ) ≤ (X : ℝ) ^ e := by
  obtain ⟨B, hB, hdiv⟩ := GoldbachPolynomialDivisors.divisor_bound (half_pos he)
  have ht := (tendsto_rpow_atTop (half_pos he)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop B, eventually_ge_atTop (1 : ℕ)] with X hbig hX q hq
  obtain ⟨hq1, hqX⟩ := mem_Icc.mp hq
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  calc
    (q.divisors.card : ℝ) ≤ B * (q : ℝ) ^ (e / 2) := hdiv q hq1
    _ ≤ (X : ℝ) ^ (e / 2) * (X : ℝ) ^ (e / 2) :=
      mul_le_mul hbig (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hqX) (half_pos he).le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hx.le _)
    _ = (X : ℝ) ^ e := by rw [← Real.rpow_add hx]; congr 1; ring

private theorem log2_width_c {J : ℕ} (hJ : 0 < J) : (Nat.log 2 J : ℝ) + 1 ≤ 2 * Real.log (J : ℝ) + 1 := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 J) ≤ (J : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hJ.ne'
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith only [h]
  nlinarith only [h2, hlog2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 J)]

private theorem hyperbolic_minor_cost_c (X K q : ℕ) (T A : ℝ) (hX : 1 ≤ X) (hq : 0 < q)
    (hA : 1 ≤ A) (hqL : A ≤ (q : ℝ)) (hqU : (q : ℝ) * A ≤ X) (hKA : (K : ℝ) * A ≤ X)
    (hLT : 1 + Real.log (4 * (X : ℝ)) ≤ T) :
    RealTypeI.hyperbolicCost (2 * X : ℕ) K q ≤ 32 * ((X : ℝ) / A) * T := by
  have ha₀ := zero_lt_one.trans_le hA
  have hK : K ≤ X := Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg K) hA).trans hKA)
  have hqq : q ≤ X := Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg q) hA).trans hqU)
  have h := VaughanHyperbolic.hyperbolicCost_min_le (2 * X) K q (by omega) hq (by omega)
  rw [min_eq_left (by omega : K ≤ 2 * X)] at h
  have hq' := div_le_div_of_nonneg_left (Nat.cast_nonneg X) ha₀ hqL
  have hk' := (le_div_iff₀ ha₀).mpr hKA
  have hqr := (le_div_iff₀ ha₀).mpr hqU
  have hsum : ((2 * X : ℕ) : ℝ) / q + K + q ≤ 4 * ((X : ℝ) / A) := by
    push_cast
    linarith only [hq', hk', hqr, show 2 * (X : ℝ) / (q : ℝ) = 2 * ((X : ℝ) / q) by ring]
  have he : 2 * ((2 * X : ℕ) : ℝ) = 4 * (X : ℝ) := by push_cast; ring
  rw [he] at h
  have hlog : Real.log (4 * (X : ℝ)) ≤ T := by linarith only [hLT]
  have hpos : 0 ≤ Real.log (4 * (X : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    linarith only [this])
  apply h.trans
  have h1 : Real.log (2 * (q : ℝ)) ≤ Real.log (4 * (X : ℝ)) :=
    Real.log_le_log (by positivity) (by have hqX : (q : ℝ) ≤ X := Nat.cast_le.mpr hqq; linarith)
  have h2 : Real.log ((K : ℝ) + 1) ≤ Real.log (4 * (X : ℝ)) :=
    Real.log_le_log (by positivity) (by have hKX : (K : ℝ) ≤ X := Nat.cast_le.mpr hK; have h1X : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX; linarith)
  have hnn : 0 ≤ (X : ℝ) / A := div_nonneg (Nat.cast_nonneg _) ha₀.le
  nlinarith only [hsum, hlog, hpos, h1, h2, hLT, hnn]

private theorem medium_prime_minor_c {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ X : ℕ in atTop, ∀ (α : ℝ) (a : ℤ) (q H D c N Y : ℕ) (f g : ℕ → ℂ),
      let Z := ((4 * X : ℕ) : ℝ)
      let T := Z ^ σ
      let A := T ^ 32768
      0 < q → 0 < H → 0 < D → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      A ≤ (q : ℝ) → (q : ℝ) * A ≤ X → ((H * D : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X → (H : ℝ) ^ 3 * A ^ 8 ≤ N →
      N ≤ Y → Y ≤ X → (∀ i ∈ Icc 1 H, ‖f i‖ ≤ T) → FactorableWeight D g →
      ‖Vaughan.weightedSum (Ioc N Y) (residuePhase α c (H * D) (levelConvolution H D f g)) ArithmeticFunction.vonMangoldt‖ ≤ Z / T := by
  obtain ⟨C, hC, hV⟩ := medium_vaughan_band_c (show 0 < 32 * σ by positivity) hσ
  obtain ⟨B, hB, hDiv⟩ := GoldbachPolynomialDivisors.divisor_bound hσ
  have ht : Tendsto (fun x : ℕ => (x : ℝ) ^ σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (log_absorption_c 1 hσ (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hV, ht.eventually_ge_atTop (max 2048 (max B C)), eventually_ge_atTop (max 2 N₀)] with X hv hbig hX
  intro α a q H D c N Y f g Z T A hq hH hD hcop happ hqL hqU hDq hHN hNY hY hf hg
  have hApow : A = T ^ 32768 := rfl
  clear_value A
  have hx : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hzEq : Z = 4 * (X : ℝ) := by dsimp only [Z]; push_cast; ring
  have hz : 0 < Z := by rw [hzEq]; positivity
  have hxZ : (X : ℝ) ≤ Z := by rw [hzEq]; linarith
  have hbig := hbig.trans (Real.rpow_le_rpow hx.le hxZ hσ.le)
  have ht₂ : 2048 ≤ T := (le_max_left _ _).trans hbig
  have hBT : B ≤ T := (le_max_left B C).trans ((le_max_right _ _).trans hbig)
  have hCT : C ≤ T := (le_max_right B C).trans ((le_max_right _ _).trans hbig)
  have hT : 1 ≤ T := by linarith only [ht₂]
  have ht₀ := zero_lt_one.trans_le hT
  have hpow (k : ℕ) (hk : k ≤ 32768) : T ^ k ≤ A := by rw [hApow]; exact pow_le_pow_right₀ hT hk
  have hTA : T ≤ A := by simpa only [pow_one] using hpow 1 (by decide)
  have hA : 1 ≤ A := hT.trans hTA
  have ha₀ := zero_lt_one.trans_le hA
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHD : (H : ℝ) ≤ ((H * D : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right H hD
  let U := ⌈64 * A * (H : ℝ)⌉₊
  let K := U * (H * D)
  let L := Real.log X
  let V := RealTypeI.hyperbolicCost (2 * X : ℕ) K q
  have hU₁ : 64 * A * H ≤ (U : ℝ) := Nat.le_ceil _
  have hU₂ : (U : ℝ) ≤ A ^ 2 * H := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 64 * A * (H : ℝ) by positivity)
    have hAH : 1 ≤ A * (H : ℝ) := one_le_mul_of_one_le_of_one_le hA hH₁
    change (⌈64 * A * (H : ℝ)⌉₊ : ℝ) ≤ _
    calc
      _ ≤ (65 * A) * H := by linarith only [hh, hAH]
      _ ≤ A ^ 2 * H := by rw [sq]; gcongr; linarith only [ht₂, hTA]
  have hcube' : (U : ℝ) ^ 3 ≤ N := by
    calc
      _ ≤ (A ^ 2 * (H : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg U) hU₂ 3
      _ = (H : ℝ) ^ 3 * A ^ 6 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by decide : 6 ≤ 8)) (by positivity)).trans hHN
  have hcube : U ^ 3 ≤ N := by exact_mod_cast hcube'
  have hlevel : 2048 * ((H * D : ℕ) : ℝ) ^ 2 * A ^ 2 ≤ X := by
    calc
      _ ≤ A * ((H * D : ℕ) : ℝ) ^ 2 * A ^ 2 := by gcongr; linarith only [ht₂, hTA]
      _ = ((H * D : ℕ) : ℝ) ^ 2 * A ^ 3 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by decide : 3 ≤ 8)) (sq_nonneg _)).trans hDq
  have hKA : (K : ℝ) * A ≤ X := by
    calc
      _ = (U : ℝ) * ((H * D : ℕ) : ℝ) * A := by dsimp only [K]; rw [Nat.cast_mul U]
      _ ≤ (A ^ 2 * (H : ℝ)) * ((H * D : ℕ) : ℝ) * A := by gcongr
      _ ≤ (A ^ 2 * ((H * D : ℕ) : ℝ)) * ((H * D : ℕ) : ℝ) * A := by gcongr
      _ = ((H * D : ℕ) : ℝ) ^ 2 * A ^ 3 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by decide : 3 ≤ 8)) (sq_nonneg _)).trans hDq
  have hK : K ≤ X := Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg K) hA).trans hKA)
  have hDS : H * D ≤ X := by
    apply (Nat.cast_le (α := ℝ)).mp
    have h₁ : (1 : ℝ) ≤ ((H * D : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hH hD
    exact (le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans
      ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hA)).trans hDq)
  have hτ (k : ℕ) (hk : k ∈ Icc 1 X) : (k.divisors.card : ℝ) ≤ T ^ 2 := by
    obtain ⟨hk₁, hkX⟩ := mem_Icc.mp hk
    calc
      _ ≤ B * (k : ℝ) ^ σ := hDiv k hk₁
      _ ≤ T * T := mul_le_mul hBT (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.mpr hkX).trans hxZ) hσ.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) ht₀.le
      _ = _ := by ring
  have hΓ (k : ℕ) (hk : k ∈ Icc 1 (H * D)) : (k.divisors.card : ℝ) * T ≤ T ^ 3 :=
    (mul_le_mul_of_nonneg_right (hτ k (Icc_subset_Icc le_rfl hDS hk)) ht₀.le).trans_eq (by ring)
  have h32 : Z ^ (32 * σ) = T ^ 32 := by
    rw [show 32 * σ = σ * (32 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hz.le]
  have ha : (Z ^ (32 * σ)) ^ 1024 = A := by rw [h32, hApow, ← pow_mul]
  have hh := hv α a q H D c N Y U f g T (T ^ 3) (T ^ 2) hq hH hD hcop happ
    (by change (Z ^ (32 * σ)) ^ 1024 ≤ _; rwa [ha]) (by change (q : ℝ) * (Z ^ (32 * σ)) ^ 1024 ≤ _; rwa [ha])
    (by change 64 * (Z ^ (32 * σ)) ^ 1024 * (H : ℝ) ≤ _; rwa [ha])
    (by change 2048 * ((H * D : ℕ) : ℝ) ^ 2 * ((Z ^ (32 * σ)) ^ 1024) ^ 2 ≤ _; rwa [ha])
    hcube hNY hY hK ht₀.le (pow_pos ht₀ _) (sq_nonneg T) hf hΓ hτ hg
  change _ ≤ 2 * (C * T ^ 3 * L * ((K : ℝ) ^ σ * V) + (1 + T ^ 2) * L * (((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.sqrt ((X : ℝ) * ((T ^ 3) ^ 2 * (Z / Z ^ (32 * σ)))))) at hh
  rw [h32] at hh
  have hlog : Real.log Z ≤ 1 / 2 * T := by simpa only [pow_one] using hN₀ (4 * X) (by omega)
  have hL : 1 + Real.log Z ≤ T := by linarith only [ht₂, hlog]
  have hL₀ : 0 ≤ L := Real.log_natCast_nonneg _
  have hL₁ : L ≤ T := (Real.log_le_log hx hxZ).trans (by linarith only [hL])
  have hKσ : (K : ℝ) ^ σ ≤ T := Real.rpow_le_rpow (Nat.cast_nonneg K) ((Nat.cast_le.mpr hK).trans hxZ) hσ.le
  have hv₀ : 0 ≤ V := by
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h₁ := Real.log_nonneg (show 1 ≤ 2 * (q : ℝ) by linarith only [hq₁])
    have h₂ := Real.log_nonneg (show 1 ≤ (K : ℝ) + 1 by linarith only [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    dsimp only [V, RealTypeI.hyperbolicCost]; positivity
  have hV₁ := hyperbolic_minor_cost_c X K q T A (by omega) hq hA hqL hqU hKA (by rwa [← hzEq])
  have hdy : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * T := by
    push_cast
    exact (log2_width_c (by omega : 0 < X)).trans (by linarith only [hL₁, ht₂])
  have hroot : Real.sqrt ((X : ℝ) * ((T ^ 3) ^ 2 * (Z / T ^ 32))) = 2 * (X : ℝ) * T ^ 3 / T ^ 16 := by
    rw [show (X : ℝ) * ((T ^ 3) ^ 2 * (Z / T ^ 32)) = (2 * (X : ℝ) * T ^ 3 / T ^ 16) ^ 2 by rw [hzEq]; field_simp [ht₀.ne'] <;> ring,
      Real.sqrt_sq (by positivity)]
  have first : C * T ^ 3 * L * ((K : ℝ) ^ σ * V) * T ≤ X := by
    change V ≤ 32 * ((X : ℝ) / A) * T at hV₁
    calc
      _ ≤ T * T ^ 3 * T * (T * (32 * ((X : ℝ) / A) * T)) * T := by gcongr
      _ = (32 * T ^ 8) * ((X : ℝ) / A) := by ring
      _ ≤ A * ((X : ℝ) / A) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hx.le ha₀.le)
        calc _ ≤ T * T ^ 8 := by gcongr; linarith only [ht₂]
             _ = T ^ 9 := by ring
             _ ≤ A := hpow _ (by decide)
      _ = _ := by field_simp
  have tail : (1 + T ^ 2) * L * (((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.sqrt ((X : ℝ) * ((T ^ 3) ^ 2 * (Z / T ^ 32)))) * T ≤ X := by
    rw [hroot]
    have hsum : 1 + T ^ 2 ≤ 2 * T ^ 2 := by linarith only [one_le_pow₀ hT (n := 2)]
    calc
      _ ≤ (2 * T ^ 2) * T * ((3 * T) * (2 * (X : ℝ) * T ^ 3 / T ^ 16)) * T := by gcongr
      _ = (12 * T ^ 8 / T ^ 16) * (X : ℝ) := by ring
      _ ≤ 1 * (X : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hx.le
        apply (div_le_one (by positivity)).mpr
        calc _ ≤ T * T ^ 8 := by gcongr; linarith only [ht₂]
             _ = T ^ 9 := by ring
             _ ≤ T ^ 16 := pow_le_pow_right₀ hT (by decide)
      _ = _ := one_mul _
  apply hh.trans
  apply (le_div_iff₀ ht₀).mpr
  linarith only [first, tail, hzEq]

private theorem res_sum_linear {ι : Type} (T : Finset ι) (c_coeff : ι → ℂ) (g : ι → ℕ → ℂ) (F : ℕ → ℂ)
    (hf : ∀ d, F d = ∑ j ∈ T, c_coeff j * g j d) (c D : ℕ) (S : Finset ℕ) (α : ℝ) :
    Vaughan.weightedSum S (residuePhase α c D F) ArithmeticFunction.vonMangoldt =
      ∑ j ∈ T, c_coeff j * Vaughan.weightedSum S (residuePhase α c D (g j)) ArithmeticFunction.vonMangoldt := by
  have hmult (n : ℕ) : resMult c D F n = ∑ j ∈ T, c_coeff j * resMult c D (g j) n := by
    have h1 (f : ℕ → ℂ) : resMult c D f n =
        ∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d), f d * (if Nat.ModEq d n c then 1 else 0) := by
      unfold resMult; apply sum_congr rfl; intro d _; split_ifs <;> simp
    simp_rw [h1]
    exact finite_linear_c T c_coeff g F hf _ _
  simp only [Vaughan.weightedSum, residuePhase_eq, hmult, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl (fun _ _ => by ring)

private theorem res_packed_minor_c {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ X : ℕ in atTop, ∀ (α : ℝ) (a : ℤ) (q H D c N Y : ℕ) (v F : ℕ → ℂ) (B : ℝ),
      let Z := ((4 * X : ℕ) : ℝ)
      let T := Z ^ σ
      let A := T ^ 32768
      0 < q → 0 < H → 0 < D → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      A ≤ (q : ℝ) → (q : ℝ) * A ≤ X → ((H * D : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X → (H : ℝ) ^ 3 * A ^ 8 ≤ N →
      N ≤ Y → Y ≤ X → (∀ i ∈ Icc 1 H, ‖v i‖ ≤ T) → FactorableSum D F B →
      (∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D F, e.Coprime d) →
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (α * n) * (ArithmeticFunction.vonMangoldt n : ℂ) *
        resMult c H v n * resMult c D F n‖ ≤ B * (Z / T) := by
  filter_upwards [medium_prime_minor_c hσ] with X h
  intro α a q H D c N Y v F B Z T A hq hH hD ha hap hlo hup hlev hsmall hNY hY hv hfac hc
  obtain ⟨J, C, c_coeff, g, hcst, hg, he⟩ := hfac
  have conv (d : ℕ) := level_linear_c C c_coeff g F he v H D d
  have idsum : (∑ n ∈ Ioc N Y, RealPhase.phase (α * n) * (ArithmeticFunction.vonMangoldt n : ℂ) *
      resMult c H v n * resMult c D F n) =
      Vaughan.weightedSum (Ioc N Y) (residuePhase α c (H * D) (levelConvolution H D v F)) ArithmeticFunction.vonMangoldt := by
    apply sum_congr rfl
    intro n _
    rw [residuePhase_eq, ← disjoint_res_product c H D v F n hc]
    ring
  rw [idsum, res_sum_linear C c_coeff _ _ conv]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ C, ‖c_coeff j‖ * (Z / T) := sum_le_sum (fun j hj => (norm_mul ..).le.trans
      (mul_le_mul_of_nonneg_left (h α a q H D c N Y v (g j) hq hH hD ha hap hlo hup hlev hsmall hNY hY hv (hg j hj)) (norm_nonneg _)))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hcst (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private theorem res_presieve_minor_c {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ X : ℕ in atTop, ∀ (α : ℝ) (a : ℤ) (q H D c N Y : ℕ) (v F : ℕ → ℂ) (B : ℝ),
      let Z := ((4 * X : ℕ) : ℝ)
      let T := Z ^ σ
      let A := T ^ 32768
      0 < q → 0 < H → 0 < D → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      A ≤ (q : ℝ) → (q : ℝ) * A ≤ X → ((H * D : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X → (H : ℝ) ^ 3 * A ^ 8 ≤ N →
      N ≤ Y → Y ≤ X → (∀ i ∈ Icc 1 H, ‖v i‖ ≤ T) → FactorableSum D F B →
      (∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D F, e.Coprime d) →
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (α * n) * (ArithmeticFunction.vonMangoldt n : ℂ) * resMult c H v n *
        (resMult c D F n - resMean c D F)‖ ≤ (B + ‖resMean c D F‖) * (Z / T) := by
  filter_upwards [res_packed_minor_c hσ] with X h
  intro α a q H D c N Y v F B Z T A hq hH hD ha hap hlo hup hlev hsmall hNY hY hv hfac hc
  have hbig := h α a q H D c N Y v F B hq hH hD ha hap hlo hup hlev hsmall hNY hY hv hfac hc
  have hlev' : ((H * 1 : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X := by
    apply le_trans _ hlev
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) _)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hD)) _
  have hu := h α a q H 1 c N Y v unitSieveC 1 hq hH (by decide) ha hap hlo hup hlev' hsmall hNY hY hv unit_factorable_sum_c (by
    intro e _ d hd
    have hd₁ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1
    have : d = 1 := by omega
    simp [this])
  have one (n : ℕ) : resMult c 1 unitSieveC n = 1 := by
    unfold resMult
    have h1 : (Icc 1 1).filter (fun d => c.Coprime d) = {1} := by
      ext d; simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_right c⟩
    rw [h1, sum_singleton, if_pos (Nat.modEq_one : Nat.ModEq 1 n c)]
    simp [unitSieveC]
  simp only [one, mul_one, one_mul] at hu
  let f (n : ℕ) := RealPhase.phase (α * n) * (ArithmeticFunction.vonMangoldt n : ℂ) * resMult c H v n
  have he : (∑ n ∈ Ioc N Y, f n * (resMult c D F n - resMean c D F)) =
      (∑ n ∈ Ioc N Y, f n * resMult c D F n) - resMean c D F * ∑ n ∈ Ioc N Y, f n := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  change ‖∑ n ∈ Ioc N Y, f n * (resMult c D F n - resMean c D F)‖ ≤ _
  rw [he, add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add hbig (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

private theorem joint_mono_c {X Q : ℕ} {R R' K K' : ℝ} {F : ArithmeticFunction ℝ}
    (h : jointError X Q R K F) (hR : R ≤ R') (hK : K ≤ K') : jointError X Q R' K' F := by
  intro S a b hs
  apply le_trans _ hK
  apply h
  intro v hv
  obtain ⟨hr, hd, hq, hc, ha, hu, hb, he, hbu, hp⟩ := hs v hv
  exact ⟨hr, hd, hq, hc, ha, hu, hb, he, hbu, fun p hpr hpd => hR.trans_lt (hp p hpr hpd)⟩

private theorem res_classes_data {R : ℝ} {H D c r Q N : ℕ} (v w : ℕ → ℂ) (hr : 0 < r)
    (hrH : r * H ≤ N) (hcap : r * H * D ≤ Q) (hrsmall : (r : ℝ) ≤ R)
    (hv : ∀ e ∈ Icc 1 H, ‖v e‖ ≤ 1) (hw : ∀ d ∈ Icc 1 D, ‖w d‖ ≤ 1)
    (hc : ∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D w, e.Coprime d)
    (hrough : ∀ d ∈ resModuli c D w, ∀ p : ℕ, p.Prime → p ∣ d → R < (p : ℝ)) :
    (∀ e ∈ resModuli c H v, 0 < e ∧ r.lcm e ≤ N ∧ c.Coprime e ∧ ‖v e‖ ≤ 1) ∧
    (∀ d ∈ resModuli c D w, 0 < d ∧ c.Coprime d ∧ ‖w d‖ ≤ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ d → R < (p : ℝ)) ∧
    (∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D w, (r.lcm e).Coprime d ∧ (r.lcm e) * d ≤ Q) := by
  have memOf {B : ℕ} {f : ℕ → ℂ} {d : ℕ} (hd : d ∈ resModuli c B f) :
      d ∈ Icc 1 B ∧ c.Coprime d := mem_filter.mp (mem_filter.mp hd).1
  have pre (e : ℕ) (he : e ∈ resModuli c H v) : 0 < e ∧ r.lcm e ≤ N ∧ c.Coprime e ∧ ‖v e‖ ≤ 1 := by
    obtain ⟨heI, hce⟩ := memOf he
    obtain ⟨he₀, heH⟩ := mem_Icc.mp heI
    refine ⟨he₀, ?_, hce, hv e heI⟩
    exact (Nat.le_of_dvd (Nat.mul_pos hr he₀) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans
      ((Nat.mul_le_mul_left _ heH).trans hrH)
  have main (d : ℕ) (hd : d ∈ resModuli c D w) : 0 < d ∧ c.Coprime d ∧ ‖w d‖ ≤ 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ d → R < (p : ℝ) :=
    ⟨(mem_Icc.mp (memOf hd).1).1, (memOf hd).2, hw d (memOf hd).1, hrough d hd⟩
  have cap (e : ℕ) (he : e ∈ resModuli c H v) (d : ℕ) (hd : d ∈ resModuli c D w) :
      (r.lcm e).Coprime d ∧ (r.lcm e) * d ≤ Q := by
    have hrd : r.Coprime d := by
      by_contra h
      obtain ⟨p, hp, hpr, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have h₁ := (Nat.cast_le.mpr (Nat.le_of_dvd hr hpr) : (p : ℝ) ≤ r).trans hrsmall
      exact (not_lt_of_ge h₁) (hrough d hd p hp hpd)
    have hmul : r.lcm e ∣ r * e := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    refine ⟨(hrd.mul_left (hc e he d hd)).coprime_dvd_left hmul, ?_⟩
    exact (Nat.mul_le_mul ((Nat.le_of_dvd (Nat.mul_pos hr (pre e he).1) hmul).trans
      (Nat.mul_le_mul_left _ (mem_Icc.mp (memOf he).1).2)) (mem_Icc.mp (memOf hd).1).2).trans hcap
  exact ⟨pre, main, cap⟩

private theorem mangoldt_res_major_c {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∀ᶠ N : ℕ in atTop, ∀ (H D c Y r Q : ℕ) (v w : ℕ → ℂ) (a : ℤ) (θ : ℝ),
      0 < H → 0 < D → N ≤ Y → Y ≤ 2 * N → 0 < r → (r : ℝ) ≤ (N : ℝ) ^ (ρ / 64) →
      (N : ℝ) * (2 * Real.pi * |θ - (a : ℝ) / r|) ≤ (N : ℝ) ^ (ρ / 64) → r * H * D ≤ Q → (Q : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ρ) →
      (∀ e ∈ Icc 1 H, ‖v e‖ ≤ 1) → (∀ d ∈ Icc 1 D, ‖w d‖ ≤ 1) →
      (∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D w, e.Coprime d) →
      (∀ d ∈ resModuli c D w, ∀ p : ℕ, p.Prime → p ∣ d → 2 * ((2 * N : ℕ) : ℝ) ^ ρ < (p : ℝ)) →
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * ((if n.Coprime r then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) *
        resMult c H v n * (resMult c D w n - resMean c D w))‖ ≤ (N : ℝ) ^ (1 - ρ / 32) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (prime_joint_error hρ hρ')
  filter_upwards [dyadic_presieve_major hρ hρ', eventually_ge_atTop (max 1 T)] with N hh hN
  intro H D c Y r Q v w a θ hH hD hNY hY hr hR hθ hcap hQ hv hw hc hrough
  let R := 2 * ((2 * N : ℕ) : ℝ) ^ ρ
  have hN₁ : 1 ≤ N := (le_max_left _ _).trans hN
  have hx₁ : (1 : ℝ) ≤ N := Nat.cast_le.mpr hN₁
  have hQN : Q ≤ N := Nat.cast_le.mp ((hQ.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1 / 2 - ρ ≤ 1 by linarith only [hρ]))).trans_eq (Real.rpow_one _))
  have hrH : r * H ≤ N := (Nat.le_mul_of_pos_right _ hD).trans (hcap.trans hQN)
  have hrsmall : (r : ℝ) ≤ R := by
    calc
      _ ≤ (N : ℝ) ^ (ρ / 64) := hR
      _ ≤ (N : ℝ) ^ ρ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ])
      _ ≤ ((2 * N : ℕ) : ℝ) ^ ρ := Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr (by omega)) hρ.le
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  obtain ⟨pre, main, cap⟩ := res_classes_data (R := R) (c := c) v w hr hrH hcap hrsmall hv hw hc hrough
  have hj (j : ℕ) (hj : j ∈ Icc N Y) : jointError j Q R ((j : ℝ) ^ (1 - ρ / 8)) ArithmeticFunction.vonMangoldt := by
    obtain ⟨hNj, hjY⟩ := mem_Icc.mp hj
    exact joint_mono_c (hT j ((le_max_right _ _).trans (hN.trans hNj)) Q (hQ.trans
      (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hNj) (by linarith only [hρ']))))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr (hjY.trans hY)) hρ.le) (by norm_num)) le_rfl
  have hmajor := hh Y r Q (resModuli c H v) (resModuli c D w) (fun _ => c) (fun _ => c)
    v w ArithmeticFunction.vonMangoldt a θ R hNY hY hr hR hθ hj pre main cap
  simpa only [resMult_eq_presieveAt, centeredSieve_res_eq] using hmajor

private theorem totient_ratio_divisors_c {q : ℕ} (hq : 0 < q) : (q : ℝ) / (q.totient : ℝ) ≤ q.divisors.card := by
  have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr hq
  have hprod : (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hrat : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
      have hq' := Nat.totient_eq_mul_prod_factors q
      have hcast := congrArg (fun x : ℚ => (x : ℝ)) hq'
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
        Rat.cast_div, Rat.cast_inv, one_div] using hcast
    rw [hrat, div_mul_eq_div_div, div_self hq0, one_div, Finset.prod_inv_distrib]
  rw [hprod]
  have hle : (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ≤ ∏ _p ∈ q.primeFactors, (2 : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith only [this]
      exact inv_nonneg.mpr this.le
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      have h2 : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by linarith only [h1]
      exact (inv_le_inv₀ (by linarith only [h2]) (by norm_num)).mpr h2 |>.trans_eq (by norm_num)
  apply hle.trans
  rw [prod_const]
  have hpow : 2 ^ q.primeFactors.card ≤ q.divisors.card := by
    have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (q.primeFactors.powerset : Finset (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      have hp1 : ∀ p ∈ S₁, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₁ hp)
      have hp2 : ∀ p ∈ S₂, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₂ hp)
      rw [← Nat.primeFactors_prod hp1, ← Nat.primeFactors_prod hp2, heq]
    have hsub : (q.primeFactors.powerset).image (fun S : Finset ℕ => ∏ p ∈ S, p) ⊆ q.divisors := by
      intro d hd
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
      refine Nat.mem_divisors.mpr ⟨?_, hq.ne'⟩
      apply Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp)).prime)
      intro p hp; exact Nat.dvd_of_mem_primeFactors (mem_powerset.mp hS hp)
    calc 2 ^ q.primeFactors.card = q.primeFactors.powerset.card := (Finset.card_powerset _).symm
      _ = _ := (card_image_of_injOn hinj).symm
      _ ≤ q.divisors.card := card_le_card hsub
  exact_mod_cast hpow

private theorem res_small_s {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (H D : ℕ) (s : ℤ) (v : ℕ → ℂ),
      H ≤ D → D ≤ N → s.natAbs < N → (∀ e ∈ Icc 1 H, ‖v e‖ ≤ 1) →
      (∀ n ∈ Ioc N (2 * N), ‖resMult (shiftClass D s) H v n‖ ≤ (N : ℝ) ^ ε) ∧
        ‖resMean (shiftClass D s) H v‖ ≤ (N : ℝ) ^ ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (divisor_sup_power_c (half_pos hε))
  filter_upwards [eventually_ge_atTop (max 4 T), divisor_sup_power_c (half_pos hε),
    log_absorption_c 1 (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 4),
    ((tendsto_rpow_atTop (half_pos hε)).comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop 4] with N hN hdiv hlog h4
  intro H D s v hHD hDN hsN hv
  have hN4 : 4 ≤ N := (le_max_left 4 T).trans hN
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hNsq : 3 * N ≤ N ^ 2 := by nlinarith only [hN4]
  constructor
  · intro n hn
    have hgt : s.natAbs < n := hsN.trans (mem_Ioc.mp hn).1
    have hsh_pos : 0 < shiftNat n s := shiftNat_pos hgt
    have hsh_le : shiftNat n s ≤ N ^ 2 := shiftNat_le_add.trans (by have := (mem_Ioc.mp hn).2; omega)
    have hnorm : ‖resMult (shiftClass D s) H v n‖ ≤ ((shiftNat n s).divisors.card : ℝ) := by
      unfold resMult
      apply (norm_sum_le _ _).trans
      have hle : ∑ d ∈ (Icc 1 H).filter (fun d => (shiftClass D s).Coprime d),
          ‖if Nat.ModEq d n (shiftClass D s) then v d else 0‖ ≤
          ∑ d ∈ (Icc 1 H).filter (fun d => d ∣ shiftNat n s), (1 : ℝ) := by
        rw [sum_filter, sum_filter]
        apply sum_le_sum
        intro d hd
        have hdI := mem_Icc.mp hd
        have hdD : d ≤ D := hdI.2.trans hHD
        have hiff := dvd_shiftNat_iff hdI.1 hdD hgt
        by_cases h1 : (shiftClass D s).Coprime d <;> by_cases h2 : Nat.ModEq d n (shiftClass D s) <;> by_cases h3 : d ∣ shiftNat n s
        · simpa only [if_pos h1, if_pos h2, if_pos h3] using hv d hd
        · exact absurd (hiff.mpr h2) h3
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
      apply hle.trans
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_card (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hsh_pos.ne'⟩)
    have ht := hT (N ^ 2) (by nlinarith only [hN, le_max_right 4 T, hN4]) (shiftNat n s) (mem_Icc.mpr ⟨hsh_pos, hsh_le⟩)
    calc
      ‖resMult (shiftClass D s) H v n‖ ≤ ((shiftNat n s).divisors.card : ℝ) := hnorm
      _ ≤ ((N ^ 2 : ℕ) : ℝ) ^ (ε / 2) := ht
      _ = (N : ℝ) ^ ε := by rw [Nat.cast_pow, ← Real.rpow_natCast_mul hx.le]; congr 1; push_cast; ring
  · unfold resMean
    apply (norm_sum_le _ _).trans
    have hterm (d : ℕ) (hd : d ∈ resModuli (shiftClass D s) H v) :
        ‖v d * (1 / (d.totient : ℂ))‖ ≤ (N : ℝ) ^ (ε / 2) * (1 / (d : ℝ)) := by
      have hdI : d ∈ Icc 1 H := (mem_filter.mp (mem_filter.mp hd).1).1
      have hd1 : 1 ≤ d := (mem_Icc.mp hdI).1
      have hdN : d ≤ N := (mem_Icc.mp hdI).2.trans (hHD.trans hDN)
      have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hphi0 : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have h1 : ‖v d‖ * (1 / (d.totient : ℝ)) ≤ 1 / (d.totient : ℝ) :=
        (mul_le_mul_of_nonneg_right (hv d hdI) (by positivity)).trans_eq (one_mul _)
      apply h1.trans
      have htr : (d : ℝ) / (d.totient : ℝ) ≤ (N : ℝ) ^ (ε / 2) :=
        (totient_ratio_divisors_c hd1).trans (hdiv d (mem_Icc.mpr ⟨hd1, hdN⟩))
      rw [mul_one_div, div_le_div_iff₀ hphi0 hd0]
      have htr' := (div_le_iff₀ hphi0).mp htr
      linarith only [htr']
    calc
      ∑ d ∈ resModuli (shiftClass D s) H v, ‖v d * (1 / (d.totient : ℂ))‖ ≤
          ∑ d ∈ resModuli (shiftClass D s) H v, (N : ℝ) ^ (ε / 2) * (1 / (d : ℝ)) := sum_le_sum hterm
      _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ) ^ (ε / 2) * (1 / (d : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          have hdI := (mem_filter.mp (mem_filter.mp hd).1).1
          exact mem_Icc.mpr ⟨(mem_Icc.mp hdI).1, (mem_Icc.mp hdI).2.trans (hHD.trans hDN)⟩
        · intro d _ _; positivity
      _ = (N : ℝ) ^ (ε / 2) * ∑ d ∈ Icc 1 N, (1 / (d : ℝ)) := by rw [← mul_sum]
      _ ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
        have hharm : (∑ d ∈ Icc 1 N, (1 / (d : ℝ))) ≤ 1 + Real.log (N : ℝ) := by
          have heq : (∑ d ∈ Icc 1 N, (1 / (d : ℝ))) = (harmonic N : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            push_cast
            simp only [one_div]
          rw [heq]
          exact harmonic_le_one_add_log N
        rw [pow_one] at hlog
        have h4' : (4 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := h4
        linarith only [hharm, hlog, h4']
      _ = (N : ℝ) ^ ε := by rw [← Real.rpow_add hx]; congr 1; ring

private theorem res_proper_powers_s :
    ∀ᶠ N : ℕ in atTop, ∀ (H D Y r : ℕ) (s : ℤ) (v w : ℕ → ℂ) (θ : ℝ),
      0 < r → r ≤ N → 0 < H → 0 < D → H * D ≤ N → Y ≤ 2 * N → s.natAbs < N →
      (∀ e ∈ Icc 1 H, ‖v e‖ ≤ 1) → (∀ d ∈ Icc 1 D, ‖w d‖ ≤ 1) →
      let c := shiftClass (H * D) s
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) *
        ((if n.Coprime r then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) - (logPrime n : ℂ)) *
        resMult c H v n * (resMult c D w n - resMean c D w)‖ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
  have grow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop 2
  have grow16 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop 8
  filter_upwards [res_small_s (show (0 : ℝ) < 1 / 32 by norm_num),
    log_absorption_c 1 (show (0 : ℝ) < 1 / 16 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num),
    grow, grow16, eventually_ge_atTop (2 : ℕ)] with N hsmall hlog hbig h8 hN
  intro H D Y r s v w θ hr hrN hH hD hHDN hY hsN hv hw c
  have hH_le : H ≤ H * D := Nat.le_mul_of_pos_right H hD
  have hD_le : D ≤ H * D := Nat.le_mul_of_pos_left D hH
  obtain ⟨hpre, _⟩ := hsmall H (H * D) s v hH_le hHDN hsN hv
  obtain ⟨hmain, hmean⟩ := hsmall D (H * D) s w hD_le hHDN hsN hw
  let M := (N : ℝ) ^ (1 / 32 : ℝ)
  let f (n : ℕ) := (if n.Coprime r then RealPhase.phase (θ * n) else 0) * resMult c H v n *
    (resMult c D w n - resMean c D w)
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hfb (n : ℕ) (hn : n ∈ Ioc N Y) : ‖f n‖ ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have hn2 : n ∈ Ioc N (2 * N) := mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hY⟩
    have hphase : ‖if n.Coprime r then RealPhase.phase (θ * n) else 0‖ ≤ 1 := by
      split_ifs <;> simp [RealPhase.norm_phase]
    have hM : 0 ≤ M := Real.rpow_nonneg hx.le _
    calc
      ‖f n‖ ≤ 1 * M * (M + M) := by
        simp only [f, norm_mul]
        exact mul_le_mul (mul_le_mul hphase (hpre n hn2) (norm_nonneg _) zero_le_one)
          ((norm_sub_le _ _).trans (add_le_add (hmain n hn2) hmean)) (norm_nonneg _) (mul_nonneg zero_le_one hM)
      _ ≤ M * (M * M) := by nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ M from hbig) (mul_nonneg hM hM)]
      _ = (N : ℝ) ^ (3 / 32 : ℝ) := by dsimp only [M]; rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hsub : Ioc N Y ⊆ range (2 * N + 1) := fun n hn => mem_range.mpr (by have := (mem_Ioc.mp hn).2; omega)
  have hprop := proper_prime_power_sum (2 * N) (by omega) (Ioc N Y) hsub f ((N : ℝ) ^ (1 / 8 : ℝ)) (by positivity) hfb
  have hsum_eq : (∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) *
      ((if n.Coprime r then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) - (logPrime n : ℂ)) *
      resMult c H v n * (resMult c D w n - resMean c D w)) =
      ∑ n ∈ Ioc N Y, ((ArithmeticFunction.vonMangoldt n - logPrime n : ℝ) : ℂ) * f n := by
    apply sum_congr rfl
    intro n hn
    by_cases h : n.Coprime r
    · simp only [f, if_pos h, Complex.ofReal_sub]; ring
    · have hp : ¬n.Prime := by
        intro hp
        have hdiv := hp.dvd_iff_not_coprime.mpr h
        have hle := Nat.le_of_dvd hr hdiv
        have hn' := (mem_Ioc.mp hn).1
        omega
      simp [f, h, logPrime, hp]
  rw [hsum_eq]
  apply hprop.trans
  have h2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
  have hsqrt : Real.sqrt ((2 * N : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [h2N, Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) (Real.sqrt_nonneg _)
  have hlg : Real.log ((2 * N : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 := Real.log_le_log (show 0 < 2 * (N : ℝ) by positivity) (mul_le_mul_of_nonneg_right h2 hx.le)
    rw [← pow_two, Real.log_pow, ← h2N] at h1
    rw [pow_one] at hlog
    push_cast at h1
    rw [h2N]
    linarith only [h1, hlog]
  calc
    (N : ℝ) ^ (1 / 8 : ℝ) * (2 * Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ)) ≤
        (N : ℝ) ^ (1 / 8 : ℝ) * (2 * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 16 : ℝ)) := by
      gcongr
    _ = 4 * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ)) := by ring
    _ ≤ (N : ℝ) ^ (1 / 16 : ℝ) * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h8' : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := h8
      linarith only [h8']
    _ = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1; norm_num

private theorem rational_arc_split_c (θ : ℝ) (X : ℕ) (A : ℝ) (hA : 0 < A) (hAX : A ≤ X) :
    ∃ (a : ℤ) (r : ℕ), 0 < r ∧ IsCoprime a (r : ℤ) ∧ |θ - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 ∧
      (r : ℝ) * A ≤ X ∧ (A ≤ r ∨ ((r : ℝ) ≤ A ∧ (X : ℝ) * (2 * Real.pi * |θ - (a : ℝ) / r|) ≤ (2 * Real.pi) * A)) := by
  let H := ⌊(X : ℝ) / A⌋₊
  have hH : 0 < H := Nat.floor_pos.mpr ((one_le_div hA).mpr hAX)
  obtain ⟨s, hs, hsH⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hH
  rw [Rat.cast_def] at hs
  have hr : 0 < (s.den : ℝ) := Nat.cast_pos.mpr s.pos
  have hr₁ : 1 ≤ (s.den : ℝ) := by exact_mod_cast s.pos
  have hHi : (s.den : ℝ) ≤ H := by exact_mod_cast hsH
  have hcap := (le_div_iff₀ hA).mp (hHi.trans (Nat.floor_le (by positivity)))
  have hH₁ : 0 < (H : ℝ) + 1 := by positivity
  have hscale : (X : ℝ) ≤ A * ((H : ℝ) + 1) := by
    have h : (X : ℝ) / A < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hh := (div_lt_iff₀ hA).mp h
    linarith only [hh]
  refine ⟨s.num, s.den, s.pos, s.isCoprime_num_den, hs.trans ?_, hcap, ?_⟩
  · apply one_div_le_one_div_of_le (sq_pos_of_pos hr)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hHi]) hr.le
  · rcases le_total A (s.den : ℝ) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have hd : (H : ℝ) + 1 ≤ ((H : ℝ) + 1) * s.den := le_mul_of_one_le_right hH₁.le hr₁
      have hdist := hs.trans (one_div_le_one_div_of_le hH₁ hd)
      have hh := mul_le_mul hscale hdist (abs_nonneg _) (mul_nonneg hA.le hH₁.le)
      have he : A * ((H : ℝ) + 1) * (1 / ((H : ℝ) + 1)) = A := by field_simp
      rw [he] at hh
      have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * Real.pi by positivity)
      linarith only [this]

private theorem prime_transfer_triangle_c (S : Finset ℕ) (a m p v w : ℕ → ℂ) (K E : ℝ)
    (hm : ‖∑ n ∈ S, a n * (m n * v n * w n)‖ ≤ K)
    (he : ‖∑ n ∈ S, a n * (m n - p n) * v n * w n‖ ≤ E) :
    ‖∑ n ∈ S, a n * p n * v n * w n‖ ≤ K + E := by
  have h : (∑ n ∈ S, a n * p n * v n * w n) =
      (∑ n ∈ S, a n * (m n * v n * w n)) - ∑ n ∈ S, a n * (m n - p n) * v n * w n := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun n _ => by ring)
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add hm he)

private theorem absorb_power_sum_c {x k t : ℝ} (hx : 1 ≤ x) (hbig : 2 ≤ x ^ k) (ht : t ≤ 1 - 2 * k) :
    x ^ (1 - 2 * k) + x ^ t ≤ x ^ (1 - k) := by
  have hpos := zero_lt_one.trans_le hx
  calc
    _ ≤ x ^ (1 - 2 * k) + x ^ (1 - 2 * k) := add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hx ht)
    _ = 2 * x ^ (1 - 2 * k) := (two_mul _).symm
    _ ≤ x ^ k * x ^ (1 - 2 * k) := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos]; apply congrArg (fun e : ℝ => x ^ e); ring

private theorem remove_presieved_logprime_s {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ (H D Y : ℕ) (s : ℤ) (v w : ℕ → ℂ) (θ : ℝ),
      let c := shiftClass (H * D) s
      0 < H → 0 < D → N ≤ Y → Y ≤ 2 * N → s.natAbs < N →
      ((H * D : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) → (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 - 2 * ρ) →
      (∀ e ∈ Icc 1 H, ‖v e‖ ≤ 1) → (∀ d ∈ Icc 1 D, ‖w d‖ ≤ 1) → FactorableSum D w ((N : ℝ) ^ κ) →
      (∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D w, e.Coprime d) →
      (∀ d ∈ resModuli c D w, ∀ p : ℕ, p.Prime → p ∣ d → 2 * ((2 * N : ℕ) : ℝ) ^ ρ < (p : ℝ)) →
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (logPrime n : ℂ) * resMult c H v n *
        (resMult c D w n - resMean c D w)‖ ≤ (N : ℝ) ^ (1 - κ) := by
  let σ := ρ / 8388608
  have hσ : 0 < σ := div_pos hρ (by norm_num)
  refine ⟨σ / 4, by positivity, by dsimp only [σ]; linarith only [hρ'], ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (res_presieve_minor_c hσ)
  have grow (e : ℝ) (he : 0 < e) := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [mangoldt_res_major_c hρ hρ', res_proper_powers_s, res_small_s (show 0 < σ / 4 by positivity),
    eventually_ge_atTop (max 8 J), (grow (ρ / 128) (by positivity)).eventually_ge_atTop (2 * Real.pi),
    (grow (σ / 4) (by positivity)).eventually_ge_atTop 16,
    (grow (ρ / 64) (by positivity)).eventually_ge_atTop 2] with N hmajor hpp hsmall hN hpi hbig h2rho
  intro H D Y s v w θ c hH hD hNY hY hsN hDD hHH hv hw hfac hc hrough
  let X := 2 * N
  let x : ℝ := N
  let Z : ℝ := ((4 * X : ℕ) : ℝ)
  let T := Z ^ σ
  let A := Z ^ (ρ / 256)
  change 2 * Real.pi ≤ x ^ (ρ / 128) at hpi
  change 16 ≤ x ^ (σ / 4) at hbig
  have hx₈ : 8 ≤ x := by dsimp only [x]; exact_mod_cast (show 8 ≤ N by omega)
  have hx₁ : 1 ≤ x := by linarith only [hx₈]
  have hx := zero_lt_one.trans_le hx₁
  have hNZ : N ≤ X := by dsimp [X]; omega
  have hxX : x ≤ (X : ℝ) := Nat.cast_le.mpr hNZ
  have hZ : Z = 8 * x := by dsimp [Z, X, x]; push_cast; ring
  have hz : 0 < Z := by rw [hZ]; positivity
  have hxZ : x ≤ Z := by rw [hZ]; linarith only [hx]
  have hz₂ : Z ≤ x ^ 2 := by rw [hZ]; nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx₈)]
  have ht : 0 < T := Real.rpow_pos_of_pos hz _
  have hT₁ : 1 ≤ T := Real.one_le_rpow (hx₁.trans hxZ) hσ.le
  have hA : 0 < A := Real.rpow_pos_of_pos hz _
  have heA : T ^ 32768 = A := by
    dsimp only [T, A]; rw [← Real.rpow_mul_natCast hz.le]; apply congrArg (fun e : ℝ => Z ^ e)
    dsimp only [σ]; push_cast; ring
  have ha : A ≤ x ^ (ρ / 128) := by
    apply (Real.rpow_le_rpow hz.le hz₂ (by positivity : 0 ≤ ρ / 256)).trans_eq
    rw [← Real.rpow_natCast_mul hx.le]; apply congrArg (fun e : ℝ => x ^ e); push_cast; ring
  have hAX : A ≤ X := ha.trans (((Real.rpow_le_rpow_of_exponent_le hx₁
    (show ρ / 128 ≤ 1 by linarith only [hρ'])).trans_eq (Real.rpow_one x)).trans hxX)
  have hθ : (2 * Real.pi) * A ≤ x ^ (ρ / 64) := by
    apply (mul_le_mul hpi ha hA.le (Real.rpow_nonneg hx.le _)).trans_eq
    rw [← Real.rpow_add hx]; apply congrArg (fun e : ℝ => x ^ e); ring
  have hAD : A * ((H * D : ℕ) : ℝ) ≤ x ^ (1 / 2 - ρ) := by
    apply (mul_le_mul ha hDD (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)).trans
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ])
  have hDA : ((H * D : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X := by
    apply le_trans _ hxX
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hDD 2)
      (pow_le_pow_left₀ hA.le ha 8) (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hρ])).trans_eq (Real.rpow_one x)
  have hHA : (H : ℝ) ^ 3 * A ^ 8 ≤ N := by
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hHH 3)
      (pow_le_pow_left₀ hA.le ha 8) (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hρ])).trans_eq (Real.rpow_one x)
  have hHDN : H * D ≤ N := Nat.cast_le.mp ((hDD.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1 / 2 - 2 * ρ ≤ 1 by linarith only [hρ]))).trans_eq (Real.rpow_one _))
  have hmean := (hsmall D (H * D) s w (Nat.le_mul_of_pos_left D hH) hHDN hsN hw).2
  obtain ⟨a, r, hr, hcop, happ, hRU, hm | hm⟩ := rational_arc_split_c θ X A hA hAX
  · have hminor := hJ X ((le_max_right _ _).trans (hN.trans hNZ)) θ a r H D c N Y v w (x ^ (σ / 4)) hr hH hD hcop happ
      (by change T ^ 32768 ≤ _; rwa [heA]) (by change (r : ℝ) * T ^ 32768 ≤ _; rwa [heA])
      (by change ((H * D : ℕ) : ℝ) ^ 2 * (T ^ 32768) ^ 8 ≤ _; rwa [heA]) (by change (H : ℝ) ^ 3 * (T ^ 32768) ^ 8 ≤ _; rwa [heA])
      hNY hY (fun i hi => (hv i hi).trans hT₁) hfac hc
    have hxt : x ^ σ ≤ T := Real.rpow_le_rpow hx.le hxZ hσ.le
    have hcost : (x ^ (σ / 4) + ‖resMean c D w‖) * (Z / T) ≤ x ^ (1 - σ / 2) := by
      calc
        _ ≤ (2 * x ^ (σ / 4)) * (Z / T) := mul_le_mul_of_nonneg_right (by linarith only [hmean]) (div_nonneg hz.le ht.le)
        _ = 16 * x ^ (σ / 4) * x / T := by rw [hZ]; ring
        _ ≤ x ^ (σ / 4) * x ^ (σ / 4) * x / T := by gcongr
        _ ≤ x ^ (σ / 4) * x ^ (σ / 4) * x / x ^ σ := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hxt
        _ = (x ^ (σ / 4 + σ / 4) * x ^ (1 : ℝ)) / x ^ σ := by rw [Real.rpow_add hx, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_sub hx]; apply congrArg (fun e : ℝ => x ^ e); ring
    have pm := hpp H D Y 1 s v w θ (by decide) (by omega) hH hD hHDN hY hsN hv hw
    have one (n : ℕ) : (if n.Coprime 1 then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) =
        (ArithmeticFunction.vonMangoldt n : ℂ) := if_pos (Nat.coprime_one_right n)
    have hm' := hminor.trans hcost
    have ht' := prime_transfer_triangle_c (Ioc N Y) (fun n => RealPhase.phase (θ * n))
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (fun n => (logPrime n : ℂ)) (resMult c H v)
      (fun n => resMult c D w n - resMean c D w) (x ^ (1 - σ / 2)) (x ^ (3 / 4 : ℝ))
      (by simpa only [mul_assoc] using hm') (by simpa only [one] using pm)
    apply ht'.trans
    have he : 2 * (σ / 4) = σ / 2 := by ring
    have ht₀ : (3 / 4 : ℝ) ≤ 1 - 2 * (σ / 4) := by dsimp only [σ]; linarith only [hρ']
    simpa only [he] using absorb_power_sum_c (x := x) (k := σ / 4) hx₁ ((by norm_num : (2 : ℝ) ≤ 16).trans hbig) ht₀
  · have hq : ((r * H * D : ℕ) : ℝ) ≤ x ^ (1 / 2 - ρ) := by
      rw [Nat.mul_assoc, Nat.cast_mul r]
      exact (mul_le_mul_of_nonneg_right hm.1 (Nat.cast_nonneg _)).trans hAD
    have hr_le : (r : ℝ) ≤ x ^ (ρ / 64) :=
      hm.1.trans (ha.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ] : ρ / 128 ≤ ρ / 64)))
    have hrN : r ≤ N := Nat.cast_le.mp ((hr_le.trans (Real.rpow_le_rpow_of_exponent_le hx₁
      (by linarith only [hρ'] : ρ / 64 ≤ 1))).trans_eq (Real.rpow_one _))
    have hmaj := hmajor H D c Y r (r * H * D) v w a θ hH hD hNY hY hr hr_le
      ((mul_le_mul_of_nonneg_right hxX (by positivity)).trans (hm.2.trans hθ)) le_rfl hq hv hw hc hrough
    have hpm := hpp H D Y r s v w θ hr hrN hH hD hHDN hY hsN hv hw
    have htr := prime_transfer_triangle_c (Ioc N Y) (fun n => RealPhase.phase (θ * n))
      (fun n => if n.Coprime r then (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
      (fun n => (logPrime n : ℂ)) (resMult c H v) (fun n => resMult c D w n - resMean c D w)
      (x ^ (1 - ρ / 32)) (x ^ (3 / 4 : ℝ)) hmaj hpm
    have habs : x ^ (1 - ρ / 32) + x ^ (3 / 4 : ℝ) ≤ x ^ (1 - ρ / 64) := by
      have he : 2 * (ρ / 64) = ρ / 32 := by ring
      have ht₀ : (3 / 4 : ℝ) ≤ 1 - 2 * (ρ / 64) := by linarith only [hρ']
      simpa only [he] using absorb_power_sum_c (x := x) (k := ρ / 64) hx₁ h2rho ht₀
    exact (htr.trans habs).trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by dsimp only [σ]; linarith only [hρ]))

private theorem rosser_support_c (upper : Bool) {P D d : ℕ} (h : rosser upper P D d ≠ 0) :
    d ∈ P.divisors ∧ d < D := by
  cases upper
  · change MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight P D d ≠ 0 at h
    unfold MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight at h
    split_ifs at h <;> simp_all
  · change MathlibNt.SieveTheory.LinearSieve.upperRosserWeight P D d ≠ 0 at h
    unfold MathlibNt.SieveTheory.LinearSieve.upperRosserWeight at h
    split_ifs at h <;> simp_all

private theorem rosser_norm_c (upper : Bool) (P D d : ℕ) : ‖(rosser upper P D d : ℂ)‖ ≤ 1 := by
  cases upper <;>
    simp only [rosser, Bool.false_eq_true, if_false, if_true,
      MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight,
      MathlibNt.SieveTheory.LinearSieve.upperRosserWeight] <;>
    split_ifs <;> norm_num

private theorem prime_sum_two_res (S : Finset ℕ) (c H D : ℕ) (v w : ℕ → ℝ) (x : ℝ) :
    primeSum S (fun n => logPrime n * (realResMult c D w n - realResMean c D w) * realResMult c H v n) x =
      ∑ n ∈ S, RealPhase.phase ((-x) * n) * (logPrime n : ℂ) * resMult c H (fun d => (v d : ℂ)) n *
        (resMult c D (fun d => (w d : ℂ)) n - resMean c D (fun d => (w d : ℂ))) := by
  have hm : (realResMean c D w : ℂ) = resMean c D (fun d => (w d : ℂ)) := by
    rw [resMean, res_support]
    unfold realResMean
    push_cast
    rfl
  have sh (L : ℕ) (f : ℕ → ℝ) (n : ℕ) : (realResMult c L f n : ℂ) = resMult c L (fun d => (f d : ℂ)) n := by
    unfold realResMult resMult
    rw [Complex.ofReal_sum, ← sum_filter, Finset.filter_filter]
  have he (n : ℕ) : GoldbachTripleMomentCharacter.E (((-(n : ℤ) : ℤ) : ℝ) * x) = RealPhase.phase ((-x) * n) := by
    unfold GoldbachTripleMomentCharacter.E RealPhase.phase
    congr 1; push_cast; ring
  rw [primeSum_eq_sum]
  apply sum_congr rfl
  intro n _
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, sh, sh, hm, he]
  ring

private theorem realResMean_eq_divisorMean {P c D : ℕ} (hcP : c.Coprime P) (w : ℕ → ℝ)
    (hs : ∀ d, w d ≠ 0 → d ∈ P.divisors ∧ d < D) : realResMean c D w = divisorMean P w := by
  unfold realResMean divisorMean
  have hsub1 : ((Icc 1 D).filter (fun d => c.Coprime d)).filter (fun d => w d ≠ 0) =
      P.divisors.filter (fun d => w d ≠ 0) := by
    ext d
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨_, _⟩, hw⟩
      exact ⟨(hs d hw).1, hw⟩
    · rintro ⟨hd, hw⟩
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_dvd : d ∣ P := (Nat.mem_divisors.mp hd).1
      exact ⟨⟨⟨hd_pos, (hs d hw).2.le⟩, hcP.coprime_dvd_right hd_dvd⟩, hw⟩
  have h1 : (∑ d ∈ (Icc 1 D).filter (fun d => c.Coprime d), w d * (1 / (d.totient : ℝ))) =
      ∑ d ∈ ((Icc 1 D).filter (fun d => c.Coprime d)).filter (fun d => w d ≠ 0), w d * (1 / (d.totient : ℝ)) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    by_cases hw : w d = 0
    · simp [hw]
    · exact absurd (mem_filter.mpr ⟨hd, hw⟩) hnot
  have h2 : (∑ d ∈ P.divisors, w d / (d.totient : ℝ)) =
      ∑ d ∈ P.divisors.filter (fun d => w d ≠ 0), w d * (1 / (d.totient : ℝ)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hw : w d = 0
    · simp [hw]
    · rw [if_pos hw, mul_one_div]
  rw [h1, h2, hsub1]

set_option maxHeartbeats 600000 in
private theorem remove_presieved_rosser_s (L : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ (H P D Y : ℕ) (s : ℤ) (upper : Bool) (v : ℕ → ℝ) (x : ℝ),
      let c := shiftClass (H * (D * 2 ^ (L + 2))) s
      Squarefree P → s.natAbs.Coprime P → 0 < H → 2 ≤ D → N ≤ Y → Y ≤ 2 * N → s.natAbs < N →
      ((H * D : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 3 * ρ) → (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 - 2 * ρ) →
      (∀ p ∈ P.primeFactors, p < D ∧ 2 * ((2 * N : ℕ) : ℝ) ^ ρ < (p : ℝ)) →
      (upper = false → ∀ p ∈ P.primeFactors, p ^ 2 ≤ D) →
      (∀ d ∈ P.divisors, d < D → d.primeFactors.card ≤ L) →
      (∀ e ∈ Icc 1 H, |v e| ≤ 1) → (∀ e ∈ Icc 1 H, v e ≠ 0 → e.Coprime P) →
      ‖primeSum (Ioc N Y) (fun n => logPrime n *
        (realResMult c D (rosser upper P D) n - divisorMean P (rosser upper P D)) *
        realResMult c H v n) x‖ ≤ (N : ℝ) ^ (1 - κ) := by
  obtain ⟨κ, hκ, hκ₁, hh⟩ := remove_presieved_logprime_s hρ hρ'
  have hpower := ((tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop ((2 ^ (L + 2) : ℕ) : ℝ)
  refine ⟨κ, hκ, hκ₁, ?_⟩
  filter_upwards [hh, factorable_rosser L hκ, hpower, eventually_ge_atTop (1 : ℕ)] with N hrem hfac hpower hN
  intro H P D Y s upper v x c hP hsP hH hD hNY hY hsN hlev hHlev hp hf hlen hv hc
  let E := D * 2 ^ (L + 2)
  let w := rosser upper P D
  have hDE : D ≤ E := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  have hx₁ : (1 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hDN : D ≤ N := (Nat.le_mul_of_pos_left D hH).trans (Nat.cast_le.mp ((hlev.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1 / 2 - 3 * ρ ≤ 1 by linarith only [hρ]))).trans_eq (Real.rpow_one _)))
  have hs (d : ℕ) (hd : w d ≠ 0) : d ∈ P.divisors ∧ d < D := rosser_support_c upper hd
  have hs' (d : ℕ) (hd : w d ≠ 0) : d ∈ P.divisors ∧ d < E := ⟨(hs d hd).1, (hs d hd).2.trans_le hDE⟩
  have hEL : ((H * E : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) := by
    calc
      _ = ((H * D : ℕ) : ℝ) * ((2 ^ (L + 2) : ℕ) : ℝ) := by dsimp only [E]; rw [← Nat.cast_mul, Nat.mul_assoc]
      _ ≤ (N : ℝ) ^ (1 / 2 - 3 * ρ) * (N : ℝ) ^ ρ := mul_le_mul hlev hpower (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx]; apply congrArg (fun e : ℝ => (N : ℝ) ^ e); ring
  have nd {B : ℕ} {f : ℕ → ℝ} {d : ℕ} (hd : d ∈ resModuli c B (fun d => (f d : ℂ))) :
      d ∈ Icc 1 B ∧ f d ≠ 0 := ⟨(mem_filter.mp (mem_filter.mp hd).1).1, fun he => (mem_filter.mp hd).2 (by simp [he])⟩
  have h := hrem H E Y s (fun d => (v d : ℂ)) (fun d => (w d : ℂ)) (-x) hH ((show 0 < D by omega).trans_le hDE)
    hNY hY hsN hEL hHlev
    (fun e he => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hv e he)
    (fun d _ => rosser_norm_c upper P D d)
    (hfac P D upper hP hD hDN (fun p h => (hp p h).1.le.trans hDN) hf hlen)
    (fun e he d hd => (hc e (nd he).1 (nd he).2).coprime_dvd_right (Nat.mem_divisors.mp (hs d (nd hd).2).1).1)
    (fun d hd p hpr hpd => (hp p (Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans
      (Nat.mem_divisors.mp (hs d (nd hd).2).1).1, hP.ne_zero⟩)).2)
  change ‖∑ n ∈ Ioc N Y, RealPhase.phase ((-x) * n) * (logPrime n : ℂ) * resMult c H (fun d => (v d : ℂ)) n *
      (resMult c E (fun d => (w d : ℂ)) n - resMean c E (fun d => (w d : ℂ)))‖ ≤ (N : ℝ) ^ (1 - κ) at h
  rw [← prime_sum_two_res] at h
  have hcP : c.Coprime P := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpc : p ∣ c := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpP : p ∣ P := hpg.trans (Nat.gcd_dvd_right _ _)
    have hpD : p ≤ H * (D * 2 ^ (L + 2)) := ((hp p (Nat.mem_primeFactors.mpr ⟨hpr, hpP, hP.ne_zero⟩)).1.le.trans hDE).trans
      (Nat.le_mul_of_pos_left E hH)
    have hcs : c.Coprime p := (shiftClass_coprime hpr.pos hpD (s := s)).mpr (hsP.coprime_dvd_right hpP)
    have h1 : p ∣ 1 := by rw [← Nat.coprime_iff_gcd_eq_one.mp hcs]; exact Nat.dvd_gcd hpc (dvd_refl p)
    exact hpr.not_dvd_one h1
  have hmean := realResMean_eq_divisorMean hcP w hs'
  have hshift (n : ℕ) : realResMult c E w n = realResMult c D w n := by
    unfold realResMult
    symm
    apply sum_subset (filter_subset_filter _ (Icc_subset_Icc le_rfl hDE))
    intro d hd hnot
    by_contra hw0
    have hlt : d < D := (hs d hw0).2
    have hmem := mem_filter.mp hd
    exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hmem.1).1, hlt.le⟩, hmem.2⟩)
  simpa only [hshift, hmean, w] using h

private theorem long_convolution_sum_c (Y U V : ℕ) (W : ℕ → ℂ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ m ≤ U, f m = 0) (hg : ∀ n ≤ V, g n = 0) :
    Vaughan.weightedSum (Ioc 0 Y) W (f * g) =
      ∑ m ∈ Ioc U Y, ∑ n ∈ Ioc V (Y / m), ((f m : ℂ) * (g n : ℂ)) * W (m * n) := by
  rw [Vaughan.weightedSum_mul]
  have outer : (∑ m ∈ Ioc 0 Y, (f m : ℂ) * ∑ n ∈ Ioc 0 (Y / m), (g n : ℂ) * W (m * n)) =
      ∑ m ∈ Ioc U Y, (f m : ℂ) * ∑ n ∈ Ioc 0 (Y / m), (g n : ℂ) * W (m * n) := by
    symm
    apply sum_subset (Ioc_subset_Ioc (Nat.zero_le U) le_rfl)
    intro m hm hnot
    have h : m ≤ U := by by_contra! hh; exact hnot (mem_Ioc.mpr ⟨hh, (mem_Ioc.mp hm).2⟩)
    simp [hf m h]
  rw [outer]
  apply sum_congr rfl
  intro m _
  simp only [mul_sum, ← mul_assoc]
  symm
  apply sum_subset (Ioc_subset_Ioc (Nat.zero_le V) le_rfl)
  intro n hn hnot
  have h : n ≤ V := by by_contra! hh; exact hnot (mem_Ioc.mpr ⟨hh, (mem_Ioc.mp hn).2⟩)
  simp [hg n h]

private theorem long_indicator_short_c (z : ℕ) (P : ℕ → Prop) {n : ℕ} (hn : n ≤ z) :
    longIndicator z P n = 0 := by
  unfold longIndicator
  simp only [ArithmeticFunction.coe_mk]
  exact if_neg (fun h => h.1.not_ge hn)

private theorem long_indicator_norm_c (z : ℕ) (P : ℕ → Prop) (n : ℕ) :
    ‖(longIndicator z P n : ℂ)‖ ≤ 1 := by
  unfold longIndicator
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> norm_num

private theorem switched_unit_support_c (B z y n r : ℕ) (first : ℕ → Prop)
    (hr : 0 < r) (hz : r ≤ z) (hbad : ¬n.Coprime r) : switchCount B z y n first = 0 := by
  by_contra hne
  obtain ⟨p, q, t, hp, hq, ht, hzp, _, hpq, _, _, hzt, rfl⟩ :=
    (switch_count_pos_iff B z y n first).mp (Nat.pos_of_ne_zero hne)
  obtain ⟨u, hu, hun, hur⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hule : u ≤ z := (Nat.le_of_dvd hr hur).trans hz
  rcases hu.dvd_mul.mp hun with h1 | h2
  · rcases hu.dvd_mul.mp h1 with h3 | h4
    · have := (Nat.prime_dvd_prime_iff_eq hu hp).mp h3; omega
    · have := (Nat.prime_dvd_prime_iff_eq hu hq).mp h4; omega
  · have := (Nat.prime_dvd_prime_iff_eq hu ht).mp h2; omega

private theorem switch_presieve_major_c {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∀ᶠ N : ℕ in atTop, ∀ (H D c Y r Q B z y : ℕ) (first : ℕ → Prop) (v w : ℕ → ℂ) (a : ℤ) (θ : ℝ),
      0 < D → N ≤ Y → Y ≤ 2 * N → 0 < r → r ≤ z → ((2 * N : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤ z → (r : ℝ) ≤ (N : ℝ) ^ (ρ / 64) →
      (N : ℝ) * (2 * Real.pi * |θ - (a : ℝ) / r|) ≤ (N : ℝ) ^ (ρ / 64) → r * H * D ≤ Q → (Q : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ρ) →
      (∀ e ∈ Icc 1 H, ‖v e‖ ≤ 1) → (∀ d ∈ Icc 1 D, ‖w d‖ ≤ 1) →
      (∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D w, e.Coprime d) →
      (∀ d ∈ resModuli c D w, ∀ p : ℕ, p.Prime → p ∣ d → 2 * ((2 * N : ℕ) : ℝ) ^ ρ < (p : ℝ)) →
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (switchCount B z y n first : ℂ) * resMult c H v n *
        (resMult c D w n - resMean c D w)‖ ≤ (N : ℝ) ^ (1 - ρ / 32) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (bilinear_joint_error hρ hρ')
  filter_upwards [dyadic_presieve_major hρ hρ', eventually_ge_atTop (max 1 T)] with N hh hN
  intro H D c Y r Q B z y first v w a θ hD hNY hY hr hrz hz hR hθ hcap hQ hv hw hc hrough
  let R := 2 * ((2 * N : ℕ) : ℝ) ^ ρ
  let f := longIndicator z (fun m => switchPair B z y m first)
  let g := longIndicator z Nat.Prime
  let F := f * g
  have hN₁ : 1 ≤ N := (le_max_left _ _).trans hN
  have hx₁ : (1 : ℝ) ≤ N := Nat.cast_le.mpr hN₁
  have hQN : Q ≤ N := Nat.cast_le.mp ((hQ.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1 / 2 - ρ ≤ 1 by linarith only [hρ]))).trans_eq (Real.rpow_one _))
  have hrH : r * H ≤ N := (Nat.le_mul_of_pos_right _ hD).trans (hcap.trans hQN)
  have hrsmall : (r : ℝ) ≤ R := by
    calc
      _ ≤ (N : ℝ) ^ (ρ / 64) := hR
      _ ≤ (N : ℝ) ^ ρ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ])
      _ ≤ ((2 * N : ℕ) : ℝ) ^ ρ := Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr (by omega)) hρ.le
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  obtain ⟨pre, main, cap⟩ := res_classes_data (R := R) (c := c) v w hr hrH hcap hrsmall hv hw hc hrough
  have hj (j : ℕ) (hj : j ∈ Icc N Y) : jointError j Q R ((j : ℝ) ^ (1 - ρ / 8)) F := by
    obtain ⟨hNj, hjY⟩ := mem_Icc.mp hj
    have hj₁ := hx₁.trans (Nat.cast_le.mpr hNj)
    have hju := hjY.trans hY
    have hs (P : ℕ → Prop) (m : ℕ) (hm : (m : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ)) : longIndicator z P m = 0 :=
      long_indicator_short_c _ _ (Nat.cast_le.mp (hm.trans ((Real.rpow_le_rpow (Nat.cast_nonneg j)
        (Nat.cast_le.mpr hju) (by norm_num : (0 : ℝ) ≤ 1 / 16)).trans hz)))
    apply joint_mono_c (hT j ((le_max_right _ _).trans (hN.trans hNj)) Q f g (hQ.trans
      (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hNj) (by linarith only [hρ'])))
      (hs _) (hs _) (long_indicator_norm_c _ _) (long_indicator_norm_c _ _))
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr hju) hρ.le) (by norm_num)
    · exact Real.rpow_le_rpow_of_exponent_le hj₁ (by linarith only [hρ])
  have hmajor := hh Y r Q (resModuli c H v) (resModuli c D w) (fun _ => c) (fun _ => c) v w F a θ R
    hNY hY hr hR hθ hj pre main cap
  have hunit (n : ℕ) : (if n.Coprime r then (F n : ℂ) else 0) = (switchCount B z y n first : ℂ) := by
    have he : (switchCount B z y n first : ℂ) = (F n : ℂ) := congrArg Complex.ofReal (switch_count_convolution _ _ _ _ _)
    by_cases hn : n.Coprime r
    · simpa only [if_pos hn] using he.symm
    · simp only [if_neg hn, switched_unit_support_c _ _ _ _ _ _ hr hrz hn, Nat.cast_zero]
  simpa only [hunit, resMult_eq_presieveAt, centeredSieve_res_eq, mul_assoc] using hmajor

private theorem switch_medium_band_c {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ X : ℕ in atTop, ∀ (α : ℝ) (a : ℤ) (q H D c N Y B z y : ℕ) (first : ℕ → Prop) (v w : ℕ → ℂ),
      let Z := ((4 * X : ℕ) : ℝ)
      let T := Z ^ σ
      let A := T ^ 32768
      0 < q → 0 < H → 0 < D → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      A ≤ (q : ℝ) → (q : ℝ) * A ≤ X → 64 * A * H ≤ z → ((H * D : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X →
      N ≤ Y → Y ≤ X → (∀ i ∈ Icc 1 H, ‖v i‖ ≤ 1) → FactorableWeight D w →
      ‖∑ n ∈ Ioc N Y, (switchCount B z y n first : ℂ) * residuePhase α c (H * D) (levelConvolution H D v w) n‖ ≤ Z / T := by
  have ht := (tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [medium_typeII (show 0 < 32 * σ by positivity), divisor_sup_power_c hσ, ht.eventually_ge_atTop 2048,
    log_absorption_c 1 hσ (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (1 : ℕ)]
    with X htype hdiv hbig hlog hX
  intro α a q H D c N Y B z y first v w Z T A hq hH hD ha hap hlo hup hsz hlev hNY hY hv hw
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hzEq : Z = 4 * (X : ℝ) := by dsimp only [Z]; push_cast; ring
  have hZ : 0 < Z := by rw [hzEq]; positivity
  have hxZ : (X : ℝ) ≤ Z := by rw [hzEq]; linarith only [hx]
  have hxt : (X : ℝ) ^ σ ≤ T := Real.rpow_le_rpow hx.le hxZ hσ.le
  have ht₂ : 2048 ≤ T := hbig.trans hxt
  have ht₁ : 1 ≤ T := by linarith only [ht₂]
  have ht₀ := zero_lt_one.trans_le ht₁
  have hTA : T ≤ A := le_self_pow₀ ht₁ (by decide : 32768 ≠ 0)
  have hA := ht₁.trans hTA
  have h32 : Z ^ (32 * σ) = T ^ 32 := by
    rw [show 32 * σ = σ * (32 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hZ.le]
  have heA : (Z ^ (32 * σ)) ^ 1024 = A := by rw [h32, ← pow_mul]
  clear_value A
  have hd₁ : (1 : ℝ) ≤ ((H * D : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hH hD
  have hHD : H * D ≤ X := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (le_self_pow₀ hd₁ (by decide : 2 ≠ 0)).trans
      ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hA)).trans hlev)
  have hDQ : 2048 * ((H * D : ℕ) : ℝ) ^ 2 * A ^ 2 ≤ X := by
    calc
      _ ≤ A * ((H * D : ℕ) : ℝ) ^ 2 * A ^ 2 := by gcongr; exact ht₂.trans hTA
      _ = ((H * D : ℕ) : ℝ) ^ 2 * A ^ 3 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by decide : 3 ≤ 8)) (sq_nonneg _)).trans hlev
  have hτ (i : ℕ) (hi : i ∈ Icc 1 (H * D)) : (i.divisors.card : ℝ) * 1 ≤ T := by
    simpa only [mul_one] using (hdiv i (Icc_subset_Icc le_rfl hHD hi)).trans hxt
  have root : Real.sqrt ((X : ℝ) * (T ^ 2 * (Z / T ^ 32))) = 2 * (X : ℝ) * T / T ^ 16 := by
    rw [show (X : ℝ) * (T ^ 2 * (Z / T ^ 32)) = (2 * (X : ℝ) * T / T ^ 16) ^ 2 by rw [hzEq]; field_simp [ht₀.ne'] <;> ring,
      Real.sqrt_sq (by positivity)]
  have hL : Real.log (X : ℝ) ≤ T := by
    rw [pow_one] at hlog
    exact hlog.trans ((mul_le_mul_of_nonneg_left hxt (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith only [ht₀]))
  let W := residuePhase α c (H * D) (levelConvolution H D v w)
  let K := T ^ 2 * (Z / Z ^ (32 * σ))
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (div_nonneg hZ.le (Real.rpow_nonneg hZ.le _))
  have start (J : ℕ) (hJ : J ≤ X) : ‖∑ n ∈ Ioc 0 J, (switchCount B z y n first : ℂ) * W n‖ ≤ 3 * T * (2 * (X : ℝ) * T / T ^ 16) := by
    let f := longIndicator z (fun m => switchPair B z y m first)
    let g := longIndicator z Nat.Prime
    have he : (∑ k ∈ Ioc 0 J, (switchCount B z y k first : ℂ) * W k) = Vaughan.weightedSum (Ioc 0 J) W (f * g) := by
      apply sum_congr rfl
      intro k _
      exact congrArg (fun t : ℝ => (t : ℂ) * W k) (switch_count_convolution B z y k first)
    rw [he, long_convolution_sum_c J z z W f g (fun _ h => long_indicator_short_c _ _ h) (fun _ h => long_indicator_short_c _ _ h)]
    have hr := long_of_rectangles_c X J z z W (fun m => (f m : ℂ)) (fun n => (g n : ℂ)) (32 * A * H) K 1 1
      (by linarith only [hsz]) (by linarith only [hsz, (Nat.cast_nonneg z : (0 : ℝ) ≤ z)]) hJ zero_le_one zero_le_one
      (fun m _ => long_indicator_norm_c _ _ m) (fun n _ => long_indicator_norm_c _ _ n)
    have hrect : ‖∑ m ∈ Ioc z J, ∑ n ∈ Ioc z (J / m), ((f m : ℂ) * (g n : ℂ)) * W (m * n)‖ ≤
        ((Nat.log 2 J + 1 : ℕ) : ℝ) * Real.sqrt ((X : ℝ) * K) := by
      apply (show _ ≤ _ from hr ?_).trans_eq (by simp [K])
      intro M N l u s t hN hM hMN hl hs hl₀ hs₀ hv' hz'
      apply rectangle_of_ordered_c X J W (32 * A * H) K hK _ M N l u s t _ _ 1 1 hN hM hMN hl hs hl₀ hs₀ zero_le_one zero_le_one hv' hz'
      intro M N l u s t v' z' hsmall hNM hMN hl hs hs₀
      rw [show W = residuePhase α c (H * D) (levelConvolution H D v w) from rfl, res_bilinear_identity]
      exact htype α a q M N H D l u c J (Icc s t) v w v' z' 1 T hq hH hD ha hap
        (by change (Z ^ (32 * σ)) ^ 1024 ≤ _; rwa [heA])
        (by change (q : ℝ) * (Z ^ (32 * σ)) ^ 1024 ≤ _; rwa [heA])
        (by change 32 * (Z ^ (32 * σ)) ^ 1024 * (H : ℝ) ≤ _; rwa [heA])
        (by change 2048 * ((H * D : ℕ) : ℝ) ^ 2 * ((Z ^ (32 * σ)) ^ 1024) ^ 2 ≤ _; rwa [heA])
        hNM hMN hl.le (fun _ hn => hs₀.trans_le (mem_Icc.mp hn).1)
        (fun _ hn _ hk => by have := mem_Icc.mp hn; have := mem_Icc.mp hk; omega)
        zero_le_one ht₀ hv hτ hw
    rw [show K = T ^ 2 * (Z / T ^ 32) by dsimp only [K]; rw [h32], root] at hrect
    apply hrect.trans (mul_le_mul_of_nonneg_right _ (by positivity))
    have hj := Nat.log_mono_right (b := 2) hJ
    push_cast
    calc
      (Nat.log 2 J : ℝ) + 1 ≤ (Nat.log 2 X : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hj 1
      _ ≤ 2 * Real.log X + 1 := log2_width_c hX
      _ ≤ 3 * T := by linarith only [hL, ht₁]
  have eqsum := sum_Ioc_consecutive_c (fun n => (switchCount B z y n first : ℂ) * W n) (Nat.zero_le N) hNY
  change ‖∑ n ∈ Ioc N Y, (switchCount B z y n first : ℂ) * W n‖ ≤ _
  rw [show (∑ n ∈ Ioc N Y, (switchCount B z y n first : ℂ) * W n) =
      (∑ n ∈ Ioc 0 Y, (switchCount B z y n first : ℂ) * W n) -
        ∑ n ∈ Ioc 0 N, (switchCount B z y n first : ℂ) * W n by linear_combination eqsum]
  apply (norm_sub_le _ _).trans ((add_le_add (start Y hY) (start N (hNY.trans hY))).trans _)
  rw [hzEq]
  have hp : 3 ≤ T ^ 13 := (show 3 ≤ T by linarith only [ht₂]).trans (le_self_pow₀ ht₁ (by decide : 13 ≠ 0))
  field_simp [ht₀.ne']
  nlinarith only [hp]

private theorem switch_presieve_minor_c {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ X : ℕ in atTop, ∀ (α : ℝ) (a : ℤ) (q H D c N Y B z y : ℕ) (first : ℕ → Prop) (v w : ℕ → ℂ) (C : ℝ),
      let Z := ((4 * X : ℕ) : ℝ)
      let T := Z ^ σ
      let A := T ^ 32768
      0 < q → 0 < H → 0 < D → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      A ≤ (q : ℝ) → (q : ℝ) * A ≤ X → 64 * A * H ≤ z → ((H * D : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X →
      N ≤ Y → Y ≤ X → (∀ i ∈ Icc 1 H, ‖v i‖ ≤ 1) → FactorableSum D w C →
      (∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D w, e.Coprime d) →
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (α * n) * (switchCount B z y n first : ℂ) * resMult c H v n *
        (resMult c D w n - resMean c D w)‖ ≤ (C + ‖resMean c D w‖) * (Z / T) := by
  filter_upwards [switch_medium_band_c hσ] with X h
  intro α a q H D c N Y B z y first v w C Z T A hq hH hD ha hap hlo hup hsz hlev hNY hY hv hfac hc
  have packed (D' : ℕ) (w' : ℕ → ℂ) (C' : ℝ) (hD' : 0 < D') (hlev' : ((H * D' : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X)
      (hfac' : FactorableSum D' w' C') (hc' : ∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D' w', e.Coprime d) :
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (α * n) * (switchCount B z y n first : ℂ) * resMult c H v n *
        resMult c D' w' n‖ ≤ C' * (Z / T) := by
    obtain ⟨J, U, c_coeff, g, hcost, hg, he⟩ := hfac'
    let t (n : ℕ) := RealPhase.phase (α * n) * (switchCount B z y n first : ℂ)
    have prod (n : ℕ) : t n * resMult c H v n * resMult c D' w' n =
        t n * resMult c (H * D') (levelConvolution H D' v w') n := by
      rw [mul_assoc, disjoint_res_product c H D' v w' n hc']
    change ‖∑ n ∈ Ioc N Y, t n * resMult c H v n * resMult c D' w' n‖ ≤ _
    simp_rw [prod]
    have hlin : (∑ n ∈ Ioc N Y, t n * resMult c (H * D') (levelConvolution H D' v w') n) =
        ∑ j ∈ U, c_coeff j * ∑ n ∈ Ioc N Y, t n * resMult c (H * D') (levelConvolution H D' v (g j)) n := by
      have h1 (n : ℕ) : resMult c (H * D') (levelConvolution H D' v w') n =
          ∑ j ∈ U, c_coeff j * resMult c (H * D') (levelConvolution H D' v (g j)) n := by
        have hx (f : ℕ → ℂ) : resMult c (H * D') f n =
            ∑ d ∈ (Icc 1 (H * D')).filter (fun d => c.Coprime d), f d * (if Nat.ModEq d n c then 1 else 0) := by
          unfold resMult; apply sum_congr rfl; intro d _; split_ifs <;> simp
        simp_rw [hx]
        exact finite_linear_c U c_coeff (fun j => levelConvolution H D' v (g j)) _
          (level_linear_c U c_coeff g w' he v H D') _ _
      simp only [h1, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun j _ => sum_congr rfl (fun n _ => by ring))
    rw [hlin]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ U, ‖c_coeff j‖ * (Z / T) := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hh := h α a q H D' c N Y B z y first v (g j) hq hH hD' ha hap hlo hup hsz hlev' hNY hY hv (hg j hj)
        change _ ≤ Z / T at hh
        simpa only [t, residuePhase_eq, mul_assoc, mul_left_comm, mul_comm] using hh
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hcost (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hbig := packed D w C hD hlev hfac hc
  have hlev' : ((H * 1 : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X := by
    apply le_trans _ hlev
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) _)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hD)) _
  have hu := packed 1 unitSieveC 1 (by decide) hlev' unit_factorable_sum_c (by
    intro e _ d hd
    have hd₁ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1
    have : d = 1 := by omega
    simp [this])
  have one (n : ℕ) : resMult c 1 unitSieveC n = 1 := by
    unfold resMult
    have h1 : (Icc 1 1).filter (fun d => c.Coprime d) = {1} := by
      ext d; simp only [mem_filter, mem_Icc, mem_singleton]
      exact ⟨fun h => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_right c⟩⟩
    rw [h1, sum_singleton, if_pos (Nat.modEq_one : Nat.ModEq 1 n c)]
    simp [unitSieveC]
  simp only [one, mul_one, one_mul] at hu
  let f (n : ℕ) := RealPhase.phase (α * n) * (switchCount B z y n first : ℂ) * resMult c H v n
  have he : (∑ n ∈ Ioc N Y, f n * (resMult c D w n - resMean c D w)) =
      (∑ n ∈ Ioc N Y, f n * resMult c D w n) - resMean c D w * ∑ n ∈ Ioc N Y, f n := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  change ‖∑ n ∈ Ioc N Y, f n * (resMult c D w n - resMean c D w)‖ ≤ _
  rw [he, add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add hbig (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

private theorem remove_presieved_switch_s {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ (H D Y B z y : ℕ) (s : ℤ) (first : ℕ → Prop) (v w : ℕ → ℂ) (θ : ℝ),
      let c := shiftClass (H * D) (-s)
      0 < H → 0 < D → N ≤ Y → Y ≤ 2 * N → s.natAbs < N →
      ((H * D : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) → (H : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → ((2 * N : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤ z →
      (∀ e ∈ Icc 1 H, ‖v e‖ ≤ 1) → (∀ d ∈ Icc 1 D, ‖w d‖ ≤ 1) → FactorableSum D w ((N : ℝ) ^ κ) →
      (∀ e ∈ resModuli c H v, ∀ d ∈ resModuli c D w, e.Coprime d) →
      (∀ d ∈ resModuli c D w, ∀ p : ℕ, p.Prime → p ∣ d → 2 * ((2 * N : ℕ) : ℝ) ^ ρ < (p : ℝ)) →
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (switchCount B z y n first : ℂ) * resMult c H v n *
        (resMult c D w n - resMean c D w)‖ ≤ (N : ℝ) ^ (1 - κ) := by
  let σ := ρ / 8388608
  have hσ : 0 < σ := div_pos hρ (by norm_num)
  refine ⟨σ / 4, by positivity, by dsimp only [σ]; linarith only [hρ'], ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (switch_presieve_minor_c hσ)
  have grow (e : ℝ) (he : 0 < e) := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [switch_presieve_major_c hρ hρ', res_small_s (show 0 < σ / 4 by positivity),
    eventually_ge_atTop (max 8 J), (grow (ρ / 128) (by positivity)).eventually_ge_atTop (2 * Real.pi),
    (grow (σ / 4) (by positivity)).eventually_ge_atTop 16, (grow (1 / 64) (by norm_num)).eventually_ge_atTop 64]
    with N hmajor hsmall hN hpi hbig h64
  intro H D Y B z y s first v w θ c hH hD hNY hY hsN hDD hHH hzcut hv hw hfac hc hrough
  let X := 2 * N
  let x : ℝ := N
  let Z : ℝ := ((4 * X : ℕ) : ℝ)
  let T := Z ^ σ
  let A := Z ^ (ρ / 256)
  change 2 * Real.pi ≤ x ^ (ρ / 128) at hpi
  change 16 ≤ x ^ (σ / 4) at hbig
  have hx₈ : 8 ≤ x := by dsimp only [x]; exact_mod_cast (show 8 ≤ N by omega)
  have hx₁ : 1 ≤ x := by linarith only [hx₈]
  have hx := zero_lt_one.trans_le hx₁
  have hNZ : N ≤ X := by dsimp [X]; omega
  have hxX : x ≤ (X : ℝ) := Nat.cast_le.mpr hNZ
  have hZ : Z = 8 * x := by dsimp [Z, X, x]; push_cast; ring
  have hz : 0 < Z := by rw [hZ]; positivity
  have hxZ : x ≤ Z := by rw [hZ]; linarith only [hx]
  have hz₂ : Z ≤ x ^ 2 := by rw [hZ]; nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx₈)]
  have ht : 0 < T := Real.rpow_pos_of_pos hz _
  have hA : 0 < A := Real.rpow_pos_of_pos hz _
  have heA : T ^ 32768 = A := by
    dsimp only [T, A]; rw [← Real.rpow_mul_natCast hz.le]; apply congrArg (fun e : ℝ => Z ^ e)
    dsimp only [σ]; push_cast; ring
  have ha : A ≤ x ^ (ρ / 128) := by
    apply (Real.rpow_le_rpow hz.le hz₂ (by positivity : 0 ≤ ρ / 256)).trans_eq
    rw [← Real.rpow_natCast_mul hx.le]; apply congrArg (fun e : ℝ => x ^ e); push_cast; ring
  have hAX : A ≤ X := ha.trans (((Real.rpow_le_rpow_of_exponent_le hx₁
    (show ρ / 128 ≤ 1 by linarith only [hρ'])).trans_eq (Real.rpow_one x)).trans hxX)
  have hθ : (2 * Real.pi) * A ≤ x ^ (ρ / 64) := by
    apply (mul_le_mul hpi ha hA.le (Real.rpow_nonneg hx.le _)).trans_eq
    rw [← Real.rpow_add hx]; apply congrArg (fun e : ℝ => x ^ e); ring
  have hAD : A * ((H * D : ℕ) : ℝ) ≤ x ^ (1 / 2 - ρ) := by
    apply (mul_le_mul ha hDD (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)).trans
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ])
  have hDA : ((H * D : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X := by
    apply le_trans _ hxX
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hDD 2)
      (pow_le_pow_left₀ hA.le ha 8) (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hρ])).trans_eq (Real.rpow_one x)
  have hlz : x ^ (1 / 16 : ℝ) ≤ z :=
    (Real.rpow_le_rpow hx.le hxX (by norm_num : (0 : ℝ) ≤ 1 / 16)).trans hzcut
  have hAH : 64 * A * (H : ℝ) ≤ z := by
    change 64 ≤ x ^ (1 / 64 : ℝ) at h64
    calc
      _ ≤ (x ^ (1 / 64 : ℝ) * x ^ (ρ / 128)) * x ^ (1 / 32 : ℝ) :=
        mul_le_mul (mul_le_mul h64 ha hA.le (Real.rpow_nonneg hx.le _)) hHH (Nat.cast_nonneg _) (by positivity)
      _ = x ^ (1 / 64 + ρ / 128 + 1 / 32) := by rw [Real.rpow_add hx, Real.rpow_add hx]
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ'] : 1 / 64 + ρ / 128 + 1 / 32 ≤ 1 / 16)).trans hlz
  have hHDN : H * D ≤ N := Nat.cast_le.mp ((hDD.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1 / 2 - 2 * ρ ≤ 1 by linarith only [hρ]))).trans_eq (Real.rpow_one _))
  have hsN' : (-s).natAbs < N := by simpa only [Int.natAbs_neg] using hsN
  have hmean := (hsmall D (H * D) (-s) w (Nat.le_mul_of_pos_left D hH) hHDN hsN' hw).2
  obtain ⟨a, r, hr, hcop, happ, hRU, hm | hm⟩ := rational_arc_split_c θ X A hA hAX
  · have hminor := hJ X ((le_max_right _ _).trans (hN.trans hNZ)) θ a r H D c N Y B z y first v w (x ^ (σ / 4)) hr hH hD hcop happ
      (by change T ^ 32768 ≤ _; rwa [heA]) (by change (r : ℝ) * T ^ 32768 ≤ _; rwa [heA])
      (by change 64 * (T ^ 32768) * (H : ℝ) ≤ _; rwa [heA]) (by change ((H * D : ℕ) : ℝ) ^ 2 * (T ^ 32768) ^ 8 ≤ _; rwa [heA])
      hNY hY hv hfac hc
    have hxt : x ^ σ ≤ T := Real.rpow_le_rpow hx.le hxZ hσ.le
    have hcost : (x ^ (σ / 4) + ‖resMean c D w‖) * (Z / T) ≤ x ^ (1 - σ / 2) := by
      calc
        _ ≤ (2 * x ^ (σ / 4)) * (Z / T) := mul_le_mul_of_nonneg_right (by linarith only [hmean]) (div_nonneg hz.le ht.le)
        _ = 16 * x ^ (σ / 4) * x / T := by rw [hZ]; ring
        _ ≤ x ^ (σ / 4) * x ^ (σ / 4) * x / T := by gcongr
        _ ≤ x ^ (σ / 4) * x ^ (σ / 4) * x / x ^ σ := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hxt
        _ = (x ^ (σ / 4 + σ / 4) * x ^ (1 : ℝ)) / x ^ σ := by rw [Real.rpow_add hx, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_sub hx]; apply congrArg (fun e : ℝ => x ^ e); ring
    exact (hminor.trans hcost).trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hσ]))
  · have hq : ((r * H * D : ℕ) : ℝ) ≤ x ^ (1 / 2 - ρ) := by
      rw [Nat.mul_assoc, Nat.cast_mul r]
      exact (mul_le_mul_of_nonneg_right hm.1 (Nat.cast_nonneg _)).trans hAD
    have hrz : r ≤ z := Nat.cast_le.mp (hm.1.trans (ha.trans ((Real.rpow_le_rpow_of_exponent_le hx₁
      (by linarith only [hρ'] : ρ / 128 ≤ 1 / 16)).trans hlz)))
    apply (hmajor H D c Y r (r * H * D) B z y first v w a θ hD hNY hY hr hrz hzcut
      (hm.1.trans (ha.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ] : ρ / 128 ≤ ρ / 64))))
      ((mul_le_mul_of_nonneg_right hxX (by positivity)).trans (hm.2.trans hθ)) le_rfl hq hv hw hc hrough).trans
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by dsimp only [σ]; linarith only [hρ])

set_option maxHeartbeats 600000 in
private theorem remove_switched_rosser_s (L : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ (H P D Y B z y : ℕ) (s : ℤ) (first : ℕ → Prop)
      (upper : Bool) (v : ℕ → ℝ) (x : ℝ),
      let c := shiftClass (H * (D * 2 ^ (L + 2))) (-s)
      Squarefree P → s.natAbs.Coprime P → 0 < H → 2 ≤ D → N ≤ Y → Y ≤ 2 * N → s.natAbs < N →
      ((H * D : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 3 * ρ) → (H : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → ((2 * N : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤ z →
      (∀ p ∈ P.primeFactors, p < D ∧ 2 * ((2 * N : ℕ) : ℝ) ^ ρ < (p : ℝ)) →
      (upper = false → ∀ p ∈ P.primeFactors, p ^ 2 ≤ D) →
      (∀ d ∈ P.divisors, d < D → d.primeFactors.card ≤ L) →
      (∀ e ∈ Icc 1 H, |v e| ≤ 1) → (∀ e ∈ Icc 1 H, v e ≠ 0 → e.Coprime P) →
      ‖primeSum (Ioc N Y) (fun n => (switchCount B z y n first : ℝ) *
        (realResMult c D (rosser upper P D) n - divisorMean P (rosser upper P D)) *
        realResMult c H v n) x‖ ≤ (N : ℝ) ^ (1 - κ) := by
  obtain ⟨κ, hκ, hκ₁, hh⟩ := remove_presieved_switch_s hρ hρ'
  have hpower := ((tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop ((2 ^ (L + 2) : ℕ) : ℝ)
  refine ⟨κ, hκ, hκ₁, ?_⟩
  filter_upwards [hh, factorable_rosser L hκ, hpower, eventually_ge_atTop (1 : ℕ)] with N hrem hfac hpower hN
  intro H P D Y B z y s first upper v x c hP hsP hH hD hNY hY hsN hlev hHlev hzcut hp hf hlen hv hc
  let E := D * 2 ^ (L + 2)
  let w := rosser upper P D
  have hDE : D ≤ E := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  have hx₁ : (1 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hDN : D ≤ N := (Nat.le_mul_of_pos_left D hH).trans (Nat.cast_le.mp ((hlev.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1 / 2 - 3 * ρ ≤ 1 by linarith only [hρ]))).trans_eq (Real.rpow_one _)))
  have hs (d : ℕ) (hd : w d ≠ 0) : d ∈ P.divisors ∧ d < D := rosser_support_c upper hd
  have hs' (d : ℕ) (hd : w d ≠ 0) : d ∈ P.divisors ∧ d < E := ⟨(hs d hd).1, (hs d hd).2.trans_le hDE⟩
  have hEL : ((H * E : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) := by
    calc
      _ = ((H * D : ℕ) : ℝ) * ((2 ^ (L + 2) : ℕ) : ℝ) := by dsimp only [E]; rw [← Nat.cast_mul, Nat.mul_assoc]
      _ ≤ (N : ℝ) ^ (1 / 2 - 3 * ρ) * (N : ℝ) ^ ρ := mul_le_mul hlev hpower (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [← Real.rpow_add hx]; apply congrArg (fun e : ℝ => (N : ℝ) ^ e); ring
  have nd {B' : ℕ} {f : ℕ → ℝ} {d : ℕ} (hd : d ∈ resModuli c B' (fun d => (f d : ℂ))) :
      d ∈ Icc 1 B' ∧ f d ≠ 0 := ⟨(mem_filter.mp (mem_filter.mp hd).1).1, fun he => (mem_filter.mp hd).2 (by simp [he])⟩
  have h := hrem H E Y B z y s first (fun d => (v d : ℂ)) (fun d => (w d : ℂ)) (-x) hH ((show 0 < D by omega).trans_le hDE)
    hNY hY hsN hEL hHlev hzcut
    (fun e he => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hv e he)
    (fun d _ => rosser_norm_c upper P D d)
    (hfac P D upper hP hD hDN (fun p h => (hp p h).1.le.trans hDN) hf hlen)
    (fun e he d hd => (hc e (nd he).1 (nd he).2).coprime_dvd_right (Nat.mem_divisors.mp (hs d (nd hd).2).1).1)
    (fun d hd p hpr hpd => (hp p (Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans
      (Nat.mem_divisors.mp (hs d (nd hd).2).1).1, hP.ne_zero⟩)).2)
  have hsum_eq : primeSum (Ioc N Y) (fun n => (switchCount B z y n first : ℝ) *
      (realResMult c E w n - realResMean c E w) * realResMult c H v n) x =
      ∑ n ∈ Ioc N Y, RealPhase.phase ((-x) * n) * (switchCount B z y n first : ℂ) * resMult c H (fun d => (v d : ℂ)) n *
        (resMult c E (fun d => (w d : ℂ)) n - resMean c E (fun d => (w d : ℂ))) := by
    have hm : (realResMean c E w : ℂ) = resMean c E (fun d => (w d : ℂ)) := by
      rw [resMean, res_support]; unfold realResMean; push_cast; rfl
    have sh (L' : ℕ) (f : ℕ → ℝ) (n : ℕ) : (realResMult c L' f n : ℂ) = resMult c L' (fun d => (f d : ℂ)) n := by
      unfold realResMult resMult; rw [Complex.ofReal_sum, ← sum_filter, Finset.filter_filter]
    have he (n : ℕ) : GoldbachTripleMomentCharacter.E (((-(n : ℤ) : ℤ) : ℝ) * x) = RealPhase.phase ((-x) * n) := by
      unfold GoldbachTripleMomentCharacter.E RealPhase.phase; congr 1; push_cast; ring
    rw [primeSum_eq_sum]
    apply sum_congr rfl
    intro n _
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, sh, sh, hm, he]
    ring
  change ‖∑ n ∈ Ioc N Y, RealPhase.phase ((-x) * n) * (switchCount B z y n first : ℂ) * resMult c H (fun d => (v d : ℂ)) n *
      (resMult c E (fun d => (w d : ℂ)) n - resMean c E (fun d => (w d : ℂ)))‖ ≤ (N : ℝ) ^ (1 - κ) at h
  rw [← hsum_eq] at h
  have hcP : c.Coprime P := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpc : p ∣ c := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpP : p ∣ P := hpg.trans (Nat.gcd_dvd_right _ _)
    have hpD : p ≤ H * (D * 2 ^ (L + 2)) := ((hp p (Nat.mem_primeFactors.mpr ⟨hpr, hpP, hP.ne_zero⟩)).1.le.trans hDE).trans
      (Nat.le_mul_of_pos_left E hH)
    have hcs : c.Coprime p := (shiftClass_coprime hpr.pos hpD (s := -s)).mpr (by simpa only [Int.natAbs_neg] using hsP.coprime_dvd_right hpP)
    have h1 : p ∣ 1 := by rw [← Nat.coprime_iff_gcd_eq_one.mp hcs]; exact Nat.dvd_gcd hpc (dvd_refl p)
    exact hpr.not_dvd_one h1
  have hmean := realResMean_eq_divisorMean hcP w hs'
  have hshift (n : ℕ) : realResMult c E w n = realResMult c D w n := by
    unfold realResMult
    symm
    apply sum_subset (filter_subset_filter _ (Icc_subset_Icc le_rfl hDE))
    intro d hd hnot
    by_contra hw0
    have hlt : d < D := (hs d hw0).2
    have hmem := mem_filter.mp hd
    exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hmem.1).1, hlt.le⟩, hmem.2⟩)
  simpa only [hshift, hmean, w] using h

private theorem remove_medium_logprime_s {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ (D Y : ℕ) (s : ℤ) (w : ℕ → ℂ) (θ : ℝ),
      let c := shiftClass D s
      0 < D → N ≤ Y → Y ≤ 2 * N → s.natAbs < N →
      (D : ℝ) ≤ (N : ℝ) ^ (1 / 3 - 2 * ρ) →
      (∀ d ∈ Icc 1 D, ‖w d‖ ≤ 1) →
      (∀ d ∈ resModuli c D w, ∀ p : ℕ, p.Prime → p ∣ d → 2 * ((2 * N : ℕ) : ℝ) ^ ρ < (p : ℝ)) →
      ‖∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (logPrime n : ℂ) * (resMult c D w n - resMean c D w)‖ ≤ (N : ℝ) ^ (1 - κ) := by
  let σ := ρ / 8388608
  have hσ : 0 < σ := div_pos hρ (by norm_num)
  refine ⟨σ / 4, by positivity, by dsimp only [σ]; linarith only [hρ'], ?_⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (medium_prime_minor_c hσ)
  have grow (e : ℝ) (he : 0 < e) := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [mangoldt_res_major_c hρ hρ', res_proper_powers_s, res_small_s (show 0 < σ / 4 by positivity),
    eventually_ge_atTop (max 8 J), (grow (ρ / 128) (by positivity)).eventually_ge_atTop (2 * Real.pi),
    (grow (σ / 4) (by positivity)).eventually_ge_atTop 16,
    (grow (ρ / 64) (by positivity)).eventually_ge_atTop 2] with N hmajor hpp hsmall hN hpi hbig h2rho
  intro D Y s w θ c hD hNY hY hsN hDD hw hrough
  let X := 2 * N
  let x : ℝ := N
  let Z : ℝ := ((4 * X : ℕ) : ℝ)
  let T := Z ^ σ
  let A := Z ^ (ρ / 256)
  change 2 * Real.pi ≤ x ^ (ρ / 128) at hpi
  change 16 ≤ x ^ (σ / 4) at hbig
  have hx₈ : 8 ≤ x := by dsimp only [x]; exact_mod_cast (show 8 ≤ N by omega)
  have hx₁ : 1 ≤ x := by linarith only [hx₈]
  have hx := zero_lt_one.trans_le hx₁
  have hNZ : N ≤ X := by dsimp [X]; omega
  have hxX : x ≤ (X : ℝ) := Nat.cast_le.mpr hNZ
  have hZ : Z = 8 * x := by dsimp [Z, X, x]; push_cast; ring
  have hz : 0 < Z := by rw [hZ]; positivity
  have hxZ : x ≤ Z := by rw [hZ]; linarith only [hx]
  have hz₂ : Z ≤ x ^ 2 := by rw [hZ]; nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx₈)]
  have ht : 0 < T := Real.rpow_pos_of_pos hz _
  have hT₁ : 1 ≤ T := Real.one_le_rpow (hx₁.trans hxZ) hσ.le
  have hA : 0 < A := Real.rpow_pos_of_pos hz _
  have heA : T ^ 32768 = A := by
    dsimp only [T, A]; rw [← Real.rpow_mul_natCast hz.le]; apply congrArg (fun e : ℝ => Z ^ e)
    dsimp only [σ]; push_cast; ring
  have ha : A ≤ x ^ (ρ / 128) := by
    apply (Real.rpow_le_rpow hz.le hz₂ (by positivity : 0 ≤ ρ / 256)).trans_eq
    rw [← Real.rpow_natCast_mul hx.le]; apply congrArg (fun e : ℝ => x ^ e); push_cast; ring
  have hAX : A ≤ X := ha.trans (((Real.rpow_le_rpow_of_exponent_le hx₁
    (show ρ / 128 ≤ 1 by linarith only [hρ'])).trans_eq (Real.rpow_one x)).trans hxX)
  have hθ : (2 * Real.pi) * A ≤ x ^ (ρ / 64) := by
    apply (mul_le_mul hpi ha hA.le (Real.rpow_nonneg hx.le _)).trans_eq
    rw [← Real.rpow_add hx]; apply congrArg (fun e : ℝ => x ^ e); ring
  have hD_half : (D : ℝ) ≤ x ^ (1 / 2 - 2 * ρ) :=
    hDD.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ]))
  have hAD : A * (D : ℝ) ≤ x ^ (1 / 2 - ρ) := by
    apply (mul_le_mul ha hD_half (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)).trans
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ])
  have hDA : ((D * 1 : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X := by
    simp only [Nat.mul_one]
    apply le_trans _ hxX
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hD_half 2)
      (pow_le_pow_left₀ hA.le ha 8) (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hρ])).trans_eq (Real.rpow_one x)
  have hHA : (D : ℝ) ^ 3 * A ^ 8 ≤ N := by
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hDD 3)
      (pow_le_pow_left₀ hA.le ha 8) (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hρ])).trans_eq (Real.rpow_one x)
  have hDN : D ≤ N := Nat.cast_le.mp ((hD_half.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1 / 2 - 2 * ρ ≤ 1 by linarith only [hρ]))).trans_eq (Real.rpow_one _))
  have hmean := (hsmall D D s w le_rfl hDN hsN hw).2
  have one_mult (n : ℕ) : resMult c 1 unitSieveC n = 1 := by
    unfold resMult
    have h1 : (Icc 1 1).filter (fun d => c.Coprime d) = {1} := by
      ext d; simp only [mem_filter, mem_Icc, mem_singleton]
      exact ⟨fun h => by omega, fun h => by subst h; exact ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_right c⟩⟩
    rw [h1, sum_singleton, if_pos (Nat.modEq_one : Nat.ModEq 1 n c)]
    simp [unitSieveC]
  have hconv_id : ∀ d ∈ Icc 1 D, levelConvolution D 1 w unitSieveC d = w d := by
    intro d hd
    unfold levelConvolution
    have h1 : Icc 1 1 = {1} := by decide
    simp only [h1, sum_singleton, Nat.mul_one, unitSieveC, if_true, mul_one]
    have h2 : ∀ r ∈ Icc 1 D, (if r = d then w r else 0) = if r = d then w d else 0 :=
      fun r _ => by by_cases h : r = d <;> simp [h]
    rw [sum_congr rfl h2, sum_ite_eq' (Icc 1 D) d, if_pos hd]
  have hunit_norm : ∀ e ∈ Icc 1 1, ‖unitSieveC e‖ ≤ 1 := fun e _ => by
    unfold unitSieveC; split_ifs <;> norm_num
  have hunit_cop : ∀ e ∈ resModuli c 1 unitSieveC, ∀ d ∈ resModuli c D w, e.Coprime d := by
    intro e he d _
    have := mem_Icc.mp (mem_filter.mp (mem_filter.mp he).1).1
    have : e = 1 := by omega
    simp [this]
  obtain ⟨a, r, hr, hcop, happ, hRU, hm | hm⟩ := rational_arc_split_c θ X A hA hAX
  · have hm1 := hJ X ((le_max_right _ _).trans (hN.trans hNZ)) θ a r D 1 c N Y w unitSieveC hr hD (by decide) hcop happ
      (by change T ^ 32768 ≤ _; rwa [heA]) (by change (r : ℝ) * T ^ 32768 ≤ _; rwa [heA])
      (by change ((D * 1 : ℕ) : ℝ) ^ 2 * (T ^ 32768) ^ 8 ≤ _; rwa [heA])
      (by change (D : ℝ) ^ 3 * (T ^ 32768) ^ 8 ≤ _; rwa [heA])
      hNY hY (fun i hi => (hw i hi).trans hT₁) unit_factorable_c
    have hDA1 : ((1 * 1 : ℕ) : ℝ) ^ 2 * A ^ 8 ≤ X := by
      apply le_trans _ hDA
      gcongr; exact_mod_cast hD
    have hHA1 : (1 : ℝ) ^ 3 * A ^ 8 ≤ N := by
      apply le_trans _ hHA
      gcongr; exact_mod_cast hD
    have hm2 := hJ X ((le_max_right _ _).trans (hN.trans hNZ)) θ a r 1 1 c N Y unitSieveC unitSieveC hr (by decide) (by decide) hcop happ
      (by change T ^ 32768 ≤ _; rwa [heA]) (by change (r : ℝ) * T ^ 32768 ≤ _; rwa [heA])
      (by change ((1 * 1 : ℕ) : ℝ) ^ 2 * (T ^ 32768) ^ 8 ≤ _; rwa [heA])
      (by change (1 : ℝ) ^ 3 * (T ^ 32768) ^ 8 ≤ _; rwa [heA])
      hNY hY (fun i hi => (hunit_norm i hi).trans hT₁) unit_factorable_c
    have hconv1 : ∀ d ∈ Icc 1 1, levelConvolution 1 1 unitSieveC unitSieveC d = unitSieveC d := by
      intro d hd
      have : d = 1 := by have := mem_Icc.mp hd; omega
      subst this
      simp [levelConvolution, unitSieveC]
    have hm1' : ‖∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (ArithmeticFunction.vonMangoldt n : ℂ) * resMult c D w n‖ ≤ Z / T := by
      apply le_trans (le_of_eq (congrArg norm ?_)) hm1
      unfold Vaughan.weightedSum
      apply sum_congr rfl
      intro n _
      rw [residuePhase_eq, Nat.mul_one]
      have hrm : resMult c D w n = resMult c D (levelConvolution D 1 w unitSieveC) n := by
        unfold resMult
        apply sum_congr rfl
        intro d hd
        rw [hconv_id d (mem_filter.mp hd).1]
      rw [hrm]; ring
    have hm2' : ‖∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ Z / T := by
      apply le_trans (le_of_eq (congrArg norm ?_)) hm2
      unfold Vaughan.weightedSum
      apply sum_congr rfl
      intro n _
      rw [residuePhase_eq, Nat.mul_one]
      have hrm : resMult c 1 (levelConvolution 1 1 unitSieveC unitSieveC) n = 1 := by
        have hEq : resMult c 1 (levelConvolution 1 1 unitSieveC unitSieveC) n = resMult c 1 unitSieveC n := by
          unfold resMult; apply sum_congr rfl; intro d hd; rw [hconv1 d (mem_filter.mp hd).1]
        rw [hEq, one_mult]
      rw [hrm]; ring
    have hdiff : ‖∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (ArithmeticFunction.vonMangoldt n : ℂ) *
        (resMult c D w n - resMean c D w)‖ ≤ (1 + ‖resMean c D w‖) * (Z / T) := by
      have he : (∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (ArithmeticFunction.vonMangoldt n : ℂ) *
          (resMult c D w n - resMean c D w)) =
          (∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (ArithmeticFunction.vonMangoldt n : ℂ) * resMult c D w n) -
            resMean c D w * ∑ n ∈ Ioc N Y, RealPhase.phase (θ * n) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl (fun _ _ => by ring)
      rw [he, add_mul, one_mul]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add hm1' (mul_le_mul_of_nonneg_left hm2' (norm_nonneg _))
    have hxt : x ^ σ ≤ T := Real.rpow_le_rpow hx.le hxZ hσ.le
    have hcost : (1 + ‖resMean c D w‖) * (Z / T) ≤ x ^ (1 - σ / 2) := by
      have h1x : 1 ≤ x ^ (σ / 4) := Real.one_le_rpow hx₁ (by positivity)
      calc
        _ ≤ (2 * x ^ (σ / 4)) * (Z / T) := mul_le_mul_of_nonneg_right (by linarith only [hmean, h1x]) (div_nonneg hz.le ht.le)
        _ = 16 * x ^ (σ / 4) * x / T := by rw [hZ]; ring
        _ ≤ x ^ (σ / 4) * x ^ (σ / 4) * x / T := by gcongr
        _ ≤ x ^ (σ / 4) * x ^ (σ / 4) * x / x ^ σ := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hxt
        _ = (x ^ (σ / 4 + σ / 4) * x ^ (1 : ℝ)) / x ^ σ := by rw [Real.rpow_add hx, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_sub hx]; apply congrArg (fun e : ℝ => x ^ e); ring
    have pm := hpp 1 D Y 1 s unitSieveC w θ (by decide) (by omega) (by decide) hD (by omega) hY hsN hunit_norm hw
    rw [Nat.one_mul] at pm
    simp_rw [show ∀ n, resMult (shiftClass D s) 1 unitSieveC n = 1 from one_mult, mul_one] at pm
    have one' (n : ℕ) : (if n.Coprime 1 then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) =
        (ArithmeticFunction.vonMangoldt n : ℂ) := if_pos (Nat.coprime_one_right n)
    have ht' := prime_transfer_triangle_c (Ioc N Y) (fun n => RealPhase.phase (θ * n))
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (fun n => (logPrime n : ℂ)) (fun _ => 1)
      (fun n => resMult c D w n - resMean c D w) (x ^ (1 - σ / 2)) (x ^ (3 / 4 : ℝ))
      (by simpa only [mul_one, mul_assoc] using hdiff.trans hcost)
      (by simpa only [one', mul_one] using pm)
    simp only [mul_one] at ht'
    apply ht'.trans
    have he : 2 * (σ / 4) = σ / 2 := by ring
    have ht₀ : (3 / 4 : ℝ) ≤ 1 - 2 * (σ / 4) := by dsimp only [σ]; linarith only [hρ']
    simpa only [he] using absorb_power_sum_c (x := x) (k := σ / 4) hx₁ ((by norm_num : (2 : ℝ) ≤ 16).trans hbig) ht₀
  · have hq : ((r * 1 * D : ℕ) : ℝ) ≤ x ^ (1 / 2 - ρ) := by
      simp only [Nat.mul_one, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right hm.1 (Nat.cast_nonneg _)).trans hAD
    have hr_le : (r : ℝ) ≤ x ^ (ρ / 64) :=
      hm.1.trans (ha.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ] : ρ / 128 ≤ ρ / 64)))
    have hrN : r ≤ N := Nat.cast_le.mp ((hr_le.trans (Real.rpow_le_rpow_of_exponent_le hx₁
      (by linarith only [hρ'] : ρ / 64 ≤ 1))).trans_eq (Real.rpow_one _))
    have hmaj := hmajor 1 D c Y r (r * 1 * D) unitSieveC w a θ (by decide) hD hNY hY hr hr_le
      ((mul_le_mul_of_nonneg_right hxX (by positivity)).trans (hm.2.trans hθ)) le_rfl hq hunit_norm hw hunit_cop hrough
    have hpm := hpp 1 D Y r s unitSieveC w θ hr hrN (by decide) hD (by omega) hY hsN hunit_norm hw
    rw [Nat.one_mul] at hpm
    simp_rw [show ∀ n, resMult (shiftClass D s) 1 unitSieveC n = 1 from one_mult, mul_one] at hpm
    simp only [one_mult, mul_one] at hmaj
    have htr := prime_transfer_triangle_c (Ioc N Y) (fun n => RealPhase.phase (θ * n))
      (fun n => if n.Coprime r then (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
      (fun n => (logPrime n : ℂ)) (fun _ => 1) (fun n => resMult c D w n - resMean c D w)
      (x ^ (1 - ρ / 32)) (x ^ (3 / 4 : ℝ)) (by simpa only [mul_one] using hmaj) (by simpa only [mul_one] using hpm)
    simp only [mul_one] at htr
    have habs : x ^ (1 - ρ / 32) + x ^ (3 / 4 : ℝ) ≤ x ^ (1 - ρ / 64) := by
      have he : 2 * (ρ / 64) = ρ / 32 := by ring
      have ht₀ : (3 / 4 : ℝ) ≤ 1 - 2 * (ρ / 64) := by linarith only [hρ']
      simpa only [he] using absorb_power_sum_c (x := x) (k := ρ / 64) hx₁ h2rho ht₀
    exact (htr.trans habs).trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by dsimp only [σ]; linarith only [hρ]))

private theorem medium_fourier_shift {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ (D Y : ℕ) (s : ℤ) (T U : Finset ℕ) (c v : ℕ → ℝ) (G : ℝ),
      0 < D → N ≤ Y → Y ≤ 2 * N → s.natAbs < N → (D : ℝ) ≤ (N : ℝ) ^ (1 / 3 - 2 * ρ) → 0 < G →
      (∀ p ∈ T, p.Prime ∧ p ≤ D ∧ s.natAbs.Coprime p ∧ 2 * (2 * (N : ℝ)) ^ ρ < (p : ℝ) ∧ |c p| ≤ G) →
      (∀ d ∈ U, 0 < d) → (∑ d ∈ U, |v d|) ≤ (N : ℝ) ^ κ →
      FourierBound (Ioc N Y) (fun n => logPrime n * ((∑ p ∈ T, ind (p ∣ shiftNat n s) * c p) -
        (∑ p ∈ T, c p / ((p : ℝ) - 1))) * polySum U v (shiftNat n s)) (G * (N : ℝ) ^ (1 - κ)) := by
  obtain ⟨k, hk, hk₁, hh⟩ := remove_medium_logprime_s hρ hρ'
  refine ⟨k / 2, by positivity, by linarith only [hk₁], ?_⟩
  filter_upwards [hh, eventually_ge_atTop (1 : ℕ)] with N hrem hN
  intro D Y s T U c v G hD hNY hY hsN hscale hG hp hU hv
  let cl := shiftClass D s
  let c' (p : ℕ) : ℝ := c p / G
  let w (p : ℕ) : ℂ := if p ∈ T then (c' p : ℂ) else 0
  have hc' (p : ℕ) (h : p ∈ T) : |c' p| ≤ 1 := by
    simpa only [c', abs_div, abs_of_pos hG] using (div_le_one hG).mpr (hp p h).2.2.2.2
  have hsub : T ⊆ (Icc 1 D).filter (fun d => cl.Coprime d) := fun p h =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(hp p h).1.pos, (hp p h).2.1⟩,
      (shiftClass_coprime (hp p h).1.pos (hp p h).2.1).mpr (hp p h).2.2.1⟩
  have hmean : resMean cl D w = ((∑ p ∈ T, c' p / ((p : ℝ) - 1) : ℝ) : ℂ) := by
    rw [resMean, res_support]
    have h1 := sum_subset hsub (f := fun p => w p * (1 / (p.totient : ℂ))) (fun p _ hp => by simp [w, hp])
    rw [← h1, Complex.ofReal_sum]
    apply sum_congr rfl
    intro p h
    rw [show w p = (c' p : ℂ) from if_pos h, Nat.totient_prime (hp p h).1,
      Nat.cast_sub (hp p h).1.pos]
    push_cast; ring
  have hmult (n : ℕ) (hn : n ∈ Ioc N Y) :
      resMult cl D w n = ((∑ p ∈ T, ind (p ∣ shiftNat n s) * c' p : ℝ) : ℂ) := by
    have hgt : s.natAbs < n := hsN.trans (mem_Ioc.mp hn).1
    unfold resMult
    have h1 := sum_subset hsub (f := fun p => if Nat.ModEq p n cl then w p else 0) (fun p _ hp => by simp [w, hp])
    rw [← h1, Complex.ofReal_sum]
    apply sum_congr rfl
    intro p h
    rw [show w p = (c' p : ℂ) from if_pos h]
    have hiff := dvd_shiftNat_iff (hp p h).1.pos (hp p h).2.1 hgt
    by_cases hpd : p ∣ shiftNat n s
    · rw [if_pos (hiff.mp hpd)]; simp [ind, hpd]
    · rw [if_neg (mt hiff.mpr hpd)]; simp [ind, hpd]
  have hnorm (d : ℕ) (_ : d ∈ Icc 1 D) : ‖w d‖ ≤ 1 := by
    by_cases h : d ∈ T
    · simpa only [w, if_pos h, Complex.norm_real, Real.norm_eq_abs] using hc' d h
    · simp [w, h]
  have hrough (d : ℕ) (hd : d ∈ resModuli cl D w) (p : ℕ) (hpr : p.Prime) (hpd : p ∣ d) :
      2 * ((2 * N : ℕ) : ℝ) ^ ρ < (p : ℝ) := by
    have hdT : d ∈ T := by by_contra hnot; exact (mem_filter.mp hd).2 (by simp [w, hnot])
    have heq : p = d := (Nat.prime_dvd_prime_iff_eq hpr (hp d hdT).1).mp hpd
    subst heq
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hp p hdT).2.2.2.1
  have hraw (θ : ℝ) := hrem D Y s w θ hD hNY hY hsN hscale hnorm hrough
  have hN₁ : (1 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN₀ := zero_lt_one.trans_le hN₁
  let base (n : ℕ) : ℝ := logPrime n * ((∑ p ∈ T, ind (p ∣ shiftNat n s) * c' p) - ∑ p ∈ T, c' p / ((p : ℝ) - 1))
  have hbase (θ : ℝ) : ‖primeSum (Ioc N Y) base θ‖ ≤ (N : ℝ) ^ (1 - k) := by
    apply le_trans (le_of_eq (congrArg norm ?_)) (hraw (-θ))
    rw [primeSum_eq_sum]
    apply sum_congr rfl
    intro n hn
    have hph : GoldbachTripleMomentCharacter.E (((-(n : ℤ) : ℤ) : ℝ) * θ) = RealPhase.phase ((-θ) * n) := by
      unfold GoldbachTripleMomentCharacter.E RealPhase.phase; congr 1; push_cast; ring
    rw [hph, hmult n hn, hmean]
    dsimp only [base]
    rw [Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have hpoly (n : ℕ) (hn : n ∈ Ioc N Y) :
      polySum U v (shiftNat n s) = ∑ d ∈ U, if (n : ZMod d) = (-s : ZMod d) then v d else 0 := by
    rw [polySum, sum_filter]
    apply sum_congr rfl
    intro d _
    have hiff := zmod_shiftNat_iff (d := d) (hsN.trans (mem_Ioc.mp hn).1)
    by_cases hd : d ∣ shiftNat n s
    · rw [if_pos hd, if_pos (hiff.mp hd)]
    · rw [if_neg hd, if_neg (mt hiff.mpr hd)]
  have hfb : FourierBound (Ioc N Y) (fun n => base n * ∑ d ∈ U, if (n : ZMod d) = (-s : ZMod d) then v d else 0) ((N : ℝ) ^ (1 - k / 2)) := by
    intro x
    have hs' := sieve_multiplier (Ioc N Y) U base v (fun d => (-s : ZMod d)) hU x ((N : ℝ) ^ (1 - k)) (fun d _ j => hbase _)
    apply hs'.trans
    apply (mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hN₀.le _)).trans_eq
    rw [← Real.rpow_add hN₀]
    congr 1; ring
  apply ((hfb.smul G).mono (by rw [abs_of_pos hG])).congr
  intro n hn
  rw [hpoly n hn]
  have he (p : ℕ) : G * c' p = c p := by dsimp only [c']; field_simp
  have hmul : G * (∑ p ∈ T, ind (p ∣ shiftNat n s) * c' p) = ∑ p ∈ T, ind (p ∣ shiftNat n s) * c p := by
    rw [mul_sum]; apply sum_congr rfl; intro p _; rw [← mul_assoc, mul_comm G, mul_assoc, he]
  have hmn : G * (∑ p ∈ T, c' p / ((p : ℝ) - 1)) = ∑ p ∈ T, c p / ((p : ℝ) - 1) := by
    rw [mul_sum]; apply sum_congr rfl; intro p _; rw [← mul_div_assoc, he]
  dsimp only [base]
  linear_combination (∑ d ∈ U, if (n : ZMod d) = (-s : ZMod d) then v d else 0) * logPrime n * (hmul - hmn)

end SieveFourierShift


/-! ### Part 4: Shift-general Chen minorant, Fourier removal, and block saving -/

section ChenMinorShift
open ChenSquareSample.SieveFourier ChenSquareSample.ChenSieve ChenSquareSample.RosserPacking
open GoldbachPintzScales

private theorem ind_nonneg_s (P : Prop) : 0 ≤ ind P := by
  unfold ind; split_ifs <;> norm_num

private theorem ind_le_one_s (P : Prop) : ind P ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

private theorem ind_abs_s (P : Prop) : |ind P| ≤ 1 :=
  (abs_of_nonneg (ind_nonneg_s P)).le.trans (ind_le_one_s P)

private theorem logprime_clean_s {w n : ℕ} (hw : w < n) (hf : logPrime n ≠ 0) : Clean w n := by
  by_cases h : n.Prime
  · exact clean_prime h hw
  · exact False.elim (hf (if_neg h))

private theorem switch_clean_s {B z y n w : ℕ} {first : ℕ → Prop} (hw : w ≤ z)
    (hf : switchCount B z y n first ≠ 0) : Clean w n := by
  obtain ⟨p, q, r, hp, hq, hr, hzp, _, hpq, _, _, hzr, rfl⟩ :=
    (switch_count_pos_iff B z y n first).mp (Nat.pos_of_ne_zero hf)
  intro t ht hd
  have ht' := Nat.prime_of_mem_primesLE ht
  rcases ht'.dvd_mul.mp hd with h | h
  · rcases ht'.dvd_mul.mp h with h | h
    · exact clean_prime hp (hw.trans_lt hzp) t ht h
    · exact clean_prime hq ((hw.trans_lt hzp).trans_le hpq) t ht h
  · exact clean_prime hr (hw.trans_lt hzr) t ht h

private theorem coprime_row_modulus_s (r : Row) {w a : ℕ} (ha : 0 < a) (haw : a ≤ w) :
    a.Coprime (r.modulus w) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpM : p ∣ r.modulus w := hpg.trans (Nat.gcd_dvd_right _ _)
  have hgt : w < p := ((r.factors w p).mp (Nat.mem_primeFactors.mpr ⟨hpr, hpM, (r.squarefree w).ne_zero⟩)).1
  have hle : p ≤ a := Nat.le_of_dvd ha hpa
  omega

private theorem coprime_shiftNat_of_prime_s {p : ℕ} {s : ℤ} (hs : s ≠ 0) (hp : p.Prime)
    (hsp : s.natAbs < p) : s.natAbs.Coprime (shiftNat p s) := by
  have ha0 : 0 < s.natAbs := Int.natAbs_pos.mpr hs
  have hcp : s.natAbs.Coprime p := coprime_of_prime_gt ha0 hp hsp
  exact coprime_shiftNat_of_coprime hsp (dvd_refl _) hcp

private theorem coprime_unshift_of_switch_s {B z y n : ℕ} {s : ℤ} {first : ℕ → Prop}
    (hs : s ≠ 0) (hsz : s.natAbs < z) (hsn : s.natAbs < n)
    (hf : switchCount B z y (shiftNat n s) first ≠ 0) : s.natAbs.Coprime n := by
  have ha0 : 0 < s.natAbs := Int.natAbs_pos.mpr hs
  have hcl : Clean z (shiftNat n s) := switch_clean_s le_rfl hf
  have hcm : s.natAbs.Coprime (shiftNat n s) := coprime_of_clean_gt ha0 hsz.le hcl
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ s.natAbs := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_right _ _)
  have hps : (p : ℤ) ∣ s := Int.natCast_dvd.mpr hpa
  have hpmz : (p : ℤ) ∣ (n : ℤ) + s := dvd_add (Int.natCast_dvd_natCast.mpr hpn) hps
  rw [← shiftNat_cast hsn] at hpmz
  have hpm : p ∣ shiftNat n s := Int.natCast_dvd_natCast.mp hpmz
  have h1 : p ∣ 1 := by simpa only [Nat.coprime_iff_gcd_eq_one.mp hcm] using Nat.dvd_gcd hpa hpm
  exact hp.not_dvd_one h1

private theorem FourierBound_translate_shift {a b : ℕ} {s : ℤ} {f : ℕ → ℝ} {M : ℝ}
    (hsa : s.natAbs < a) (hab : a ≤ b)
    (hf : FourierBound (Ioc (shiftNat a s) (shiftNat b s)) f M) :
    FourierBound (Ioc a b) (fun n => f (shiftNat n s)) M := by
  intro x
  have hs_img : (Ioc a b).image (fun n => shiftNat n s) = Ioc (shiftNat a s) (shiftNat b s) := by
    ext m
    simp only [mem_image, mem_Ioc]
    constructor
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      by_cases hs0 : 0 ≤ s
      · rw [shiftNat_eq_add hs0, shiftNat_eq_add hs0, shiftNat_eq_add hs0]; omega
      · push Not at hs0
        rw [shiftNat_eq_sub hs0, shiftNat_eq_sub hs0, shiftNat_eq_sub hs0]; omega
    · rintro ⟨h1, h2⟩
      by_cases hs0 : 0 ≤ s
      · rw [shiftNat_eq_add hs0] at h1
        rw [shiftNat_eq_add hs0] at h2
        refine ⟨m - s.natAbs, ⟨by omega, by omega⟩, ?_⟩
        rw [shiftNat_eq_add hs0]; omega
      · push Not at hs0
        rw [shiftNat_eq_sub hs0] at h1
        rw [shiftNat_eq_sub hs0] at h2
        refine ⟨m + s.natAbs, ⟨by omega, by omega⟩, ?_⟩
        rw [shiftNat_eq_sub hs0]; omega
  have hinj : Set.InjOn (fun n => shiftNat n s) (Ioc a b : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    exact shiftNat_inj (hsa.trans (mem_Ioc.mp hn₁).1) (hsa.trans (mem_Ioc.mp hn₂).1) heq
  have he : primeSum (Ioc (shiftNat a s) (shiftNat b s)) f x =
      primeSum (Ioc a b) (fun n => f (shiftNat n s)) x * GoldbachTripleMomentCharacter.E (((-s : ℤ) : ℝ) * x) := by
    simp only [primeSum_eq_sum, sum_mul]
    rw [← hs_img, sum_image hinj]
    apply sum_congr rfl
    intro n hn
    have hgt : s.natAbs < n := hsa.trans (mem_Ioc.mp hn).1
    have hph : GoldbachTripleMomentCharacter.E (((-((shiftNat n s : ℕ) : ℤ) : ℤ) : ℝ) * x) =
        GoldbachTripleMomentCharacter.E (((-(n : ℤ) : ℤ) : ℝ) * x) * GoldbachTripleMomentCharacter.E (((-s : ℤ) : ℝ) * x) := by
      rw [← GoldbachTripleMomentCharacter.phase_add, shiftNat_cast hgt]
      congr 1; push_cast; ring
    rw [hph]; ring
  have h := hf x
  have hu : ‖GoldbachTripleMomentCharacter.E (((-s : ℤ) : ℝ) * x)‖ = 1 := by
    simp [GoldbachTripleMomentCharacter.E, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [he, norm_mul, hu, mul_one] at h
  exact h

private theorem FourierBound_split_Ioc {a m b : ℕ} {f : ℕ → ℝ} {M₁ M₂ : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (h1 : FourierBound (Ioc a m) f M₁) (h2 : FourierBound (Ioc m b) f M₂) :
    FourierBound (Ioc a b) f (M₁ + M₂) := by
  intro x
  have hun : Ioc a b = Ioc a m ∪ Ioc m b := by
    ext n; simp only [mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Ioc a m) (Ioc m b) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have := (mem_Ioc.mp hn1).2
    have := (mem_Ioc.mp hn2).1
    omega
  have he : primeSum (Ioc a b) f x = primeSum (Ioc a m) f x + primeSum (Ioc m b) f x := by
    simp only [primeSum_eq_sum]
    rw [hun, sum_union hdisj]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (h1 x) (h2 x))

private def genuineS (B w : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  Real.log B * ind (3 < n ∧ n.Prime ∧ 1 < (n : ℤ) + s ∧
    (shiftNat n s).primeFactorsList.length ≤ 2 ∧ Clean w n ∧ Clean w (shiftNat n s))

private def squaresS (B z : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  Real.log B * ind (Rough z (shiftNat n s) ∧ ¬Squarefree (shiftNat n s))

private theorem count_indicator_s (B z y k : ℕ) (first : ℕ → Prop) :
    ind (switchedTriple B z y k first) ≤ (switchCount B z y k first : ℝ) := by
  by_cases h : switchedTriple B z y k first
  · exact (if_pos h).le.trans (Nat.one_le_cast.mpr ((switch_count_pos_iff B z y k first).mpr h))
  · exact (if_neg h).le.trans (Nat.cast_nonneg _)

private theorem finite_minorant_s' {B z w y n : ℕ} {s : ℤ} (hw : w ≤ z) (hy : 0 < y)
    (hn : 3 < n) (hpw : w < n) (hsn : s.natAbs + 1 < n) (hnB : n ≤ B) (hB : shiftNat n s ≤ B) (hscale : B < z * y ^ 3) :
    logPrime n * ind (Clean z (shiftNat n s)) -
      logPrime n * ind (Clean z (shiftNat n s)) * ((∑ p ∈ medium z y, ind (p ∣ shiftNat n s)) / 2) -
      Real.log B * ind n.Prime * ((switchCount B z y (shiftNat n s) (· < y) : ℝ) / 2 +
        (switchCount B z y (shiftNat n s) (y ≤ ·) : ℝ)) -
      squaresS B z s n ≤ genuineS B w s n := by
  let m := shiftNat n s
  let L := Real.log B
  let l := Real.log n
  let c₁ := (switchCount B z y m (· < y) : ℝ)
  let c₂ := (switchCount B z y m (y ≤ ·) : ℝ)
  have hm_pos : 0 < m := shiftNat_pos (by omega)
  have hm_gt1 : 1 < (n : ℤ) + s := shiftNat_gt_one hsn
  have hl : 0 ≤ l := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hL : 0 ≤ L := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hlL : l ≤ L := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hnB)
  have hc : 0 ≤ c₁ / 2 + c₂ := by dsimp only [c₁, c₂]; positivity
  have hsq : 0 ≤ squaresS B z s n := mul_nonneg hL (ind_nonneg_s _)
  have hg : 0 ≤ genuineS B w s n := mul_nonneg hL (ind_nonneg_s _)
  by_cases hpr : n.Prime
  · have ha := clean_prime hpr hpw
    by_cases hh : Clean z (shiftNat n s)
    · have hr := (clean_rough hm_pos).mp hh
      rw [← medium_count hy hm_pos hh]
      simp only [logPrime, if_pos hpr, ind, if_pos hh, mul_one]
      change l - l * (((mediumFactors y m).card : ℝ) / 2) - L * (c₁ / 2 + c₂) - squaresS B z s n ≤ genuineS B w s n
      have hmed : 0 ≤ l * (((mediumFactors y m).card : ℝ) / 2) := by positivity
      by_cases hchen : m.primeFactorsList.length ≤ 2
      · have he : genuineS B w s n = L := by
          simp [genuineS, ind, hn, hpr, hm_gt1, hchen, ha, clean_mono hw hh, L, m]
        rw [he]
        linarith only [hmed, mul_nonneg hL hc, hsq, hlL]
      · by_cases hs : Squarefree m
        · have hbad : 2 < m.primeFactorsList.length := lt_of_not_ge hchen
          have hh' := switching_loss_of_three_factors hB hscale hr hbad
          simp only [switchingLoss, switchingCost, if_pos hs, Nat.add_zero] at hh'
          have hmf : (2 : ℝ) ≤ ((mediumFactors y m).card : ℝ) + ind (switchedTriple B z y m (· < y)) +
              2 * ind (switchedTriple B z y m (y ≤ ·)) := by
            unfold ind
            split_ifs at hh' ⊢ <;> push_cast <;> exact_mod_cast hh'
          have h₁ := count_indicator_s B z y m (· < y)
          have h₂ := count_indicator_s B z y m (y ≤ ·)
          have hcount : 1 ≤ ((mediumFactors y m).card : ℝ) / 2 + (c₁ / 2 + c₂) := by
            dsimp only [c₁, c₂]; linarith only [hmf, h₁, h₂]
          have hleft := mul_le_mul_of_nonneg_left hcount hl
          have hright := mul_le_mul_of_nonneg_right hlL hc
          linarith only [hleft, hright, hsq, hg]
        · have he : squaresS B z s n = L := by simp [squaresS, ind, hr, hs, L, m]
          rw [he]
          linarith only [hlL, hmed, mul_nonneg hL hc, hg]
    · simp only [logPrime, if_pos hpr, ind, if_neg hh, mul_zero, zero_mul, sub_zero, mul_one]
      change 0 - L * (c₁ / 2 + c₂) - squaresS B z s n ≤ _
      linarith only [mul_nonneg hL hc, hsq, hg]
  · simp only [logPrime, if_neg hpr, ind, zero_mul, mul_zero, sub_zero]
    linarith only [hsq, hg]

private def rowShiftS (r : Row) (u : Bool) (w : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  r.shift u w (shiftNat n s - 2)

private theorem rowShiftS_bounds (r : Row) {w n : ℕ} {s : ℤ} (hw : 2 ≤ w) (hD : 2 ≤ r.D)
    (hs : r.stop ≤ r.D) (hsn : s.natAbs + 1 < n) :
    rowShiftS r false w s n ≤ ind ((r.modulus w).Coprime (shiftNat n s)) ∧
      ind ((r.modulus w).Coprime (shiftNat n s)) ≤ rowShiftS r true w s n := by
  have hm2 : 2 ≤ shiftNat n s := by
    have h1 := shiftNat_gt_one hsn
    unfold shiftNat; omega
  have h := r.shift_bounds hw hD hs (shiftNat n s - 2)
  simpa only [rowShiftS, Nat.sub_add_cancel hm2] using h

private theorem rowShiftS_eq_realResMult (r : Row) {w K n : ℕ} {s : ℤ} (u : Bool)
    (hw : 2 ≤ w) (hs0 : s ≠ 0) (hsw : s.natAbs ≤ w) (hDK : r.D ≤ K) (hsn : s.natAbs + 1 < n) :
    rowShiftS r u w s n = realResMult (shiftClass K s) r.D (rosser u (r.modulus w) r.D) n := by
  have hm2 : 2 ≤ shiftNat n s := by
    have h1 := shiftNat_gt_one hsn
    unfold shiftNat; omega
  have hgt : s.natAbs < n := by omega
  have hcopM : s.natAbs.Coprime (r.modulus w) := coprime_row_modulus_s r (Int.natAbs_pos.mpr hs0) hsw
  have hoddM : (2 : ℕ).Coprime (r.modulus w) := r.odd hw
  have hc_eq : rowShiftS r u w s n =
      ∑ d ∈ (Icc 1 r.D).filter (fun d => (2 : ℕ).Coprime d ∧ d ∣ shiftNat n s), rosser u (r.modulus w) r.D d := by
    unfold rowShiftS Row.shift realShift
    rw [Nat.sub_add_cancel hm2]
  rw [hc_eq, realResMult, sum_filter, sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hrz : rosser u (r.modulus w) r.D d = 0
  · simp [hrz]
  · have hsup := rosser_support_c u hrz
    have hd_dvd : d ∣ r.modulus w := (Nat.mem_divisors.mp hsup.1).1
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdK : d ≤ K := hsup.2.le.trans hDK
    have h2d : (2 : ℕ).Coprime d := hoddM.coprime_dvd_right hd_dvd
    have hcd : (shiftClass K s).Coprime d := (shiftClass_coprime hd1 hdK).mpr (hcopM.coprime_dvd_right hd_dvd)
    have hiff := dvd_shiftNat_iff hd1 hdK hgt
    by_cases hdn : d ∣ shiftNat n s
    · rw [if_pos ⟨h2d, hdn⟩, if_pos ⟨hcd, hiff.mp hdn⟩]
    · rw [if_neg (fun h => hdn h.2), if_neg (fun h => hdn (hiff.mpr h.2))]

private theorem rowSw_eq_realResMult (r : Row) {w K n : ℕ} {s : ℤ} (u : Bool)
    (hw : 2 ≤ w) (hs0 : s ≠ 0) (hsw : s.natAbs ≤ w) (hDK : r.D ≤ K)
    (hsn : s.natAbs < n) (hsm : s.natAbs < shiftNat n s) :
    r.sw u w n = realResMult (shiftClass K (-s)) r.D (rosser u (r.modulus w) r.D) (shiftNat n s) := by
  have hcopM : s.natAbs.Coprime (r.modulus w) := coprime_row_modulus_s r (Int.natAbs_pos.mpr hs0) hsw
  have hoddM : (2 : ℕ).Coprime (r.modulus w) := r.odd hw
  rw [Row.sw, real_switch_add_two, realResMult, sum_filter, sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hrz : rosser u (r.modulus w) r.D d = 0
  · simp [hrz]
  · have hsup := rosser_support_c u hrz
    have hd_dvd : d ∣ r.modulus w := (Nat.mem_divisors.mp hsup.1).1
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdK : d ≤ K := hsup.2.le.trans hDK
    have h2d : (2 : ℕ).Coprime d := hoddM.coprime_dvd_right hd_dvd
    have hcd : (shiftClass K (-s)).Coprime d :=
      (shiftClass_coprime hd1 hdK).mpr (by simpa only [Int.natAbs_neg] using hcopM.coprime_dvd_right hd_dvd)
    have hgt' : (-s).natAbs < shiftNat n s := by simpa only [Int.natAbs_neg] using hsm
    have hiff : d ∣ n ↔ Nat.ModEq d (shiftNat n s) (shiftClass K (-s)) := by
      have h1 := dvd_shiftNat_iff hd1 hdK hgt'
      rwa [shiftNat_neg_cancel hsn] at h1
    by_cases hdn : d ∣ n
    · rw [if_pos ⟨h2d, hdn⟩, if_pos ⟨hcd, hiff.mp hdn⟩]
    · rw [if_neg (fun h => hdn h.2), if_neg (fun h => hdn (hiff.mpr h.2))]

private theorem box_bounds_s {w : ℕ} (hw : 2 ≤ w) (b K n : ℕ) :
    lower w b K n ≤ ind (Clean w n) ∧ ind (Clean w n) ≤ upper w b K n := by
  have h := lower_upper hw b K n
  unfold ind Clean
  split_ifs with hc
  · simpa only [if_pos hc] using h
  · simpa only [if_neg hc] using h

private def mainRowS (r : Row) (w b K : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  upper w b K (shiftNat n s) * rowShiftS r false w s n +
    (lower w b K (shiftNat n s) - upper w b K (shiftNat n s)) * rowShiftS r true w s n

private def forcedRowS (r : Row) (w b K : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  upper w b K (shiftNat n s) * rowShiftS r true w s n

private theorem mainRowS_le (r : Row) {w z n : ℕ} {s : ℤ} (hw : 2 ≤ w) (hwz : w ≤ z)
    (hr : r.stop = z + 1) (hD : 2 ≤ r.D) (hs : r.stop ≤ r.D) (hsn : s.natAbs + 1 < n) (b K : ℕ) :
    mainRowS r w b K s n ≤ ind (Clean z (shiftNat n s)) := by
  have hb := box_bounds_s hw b K (shiftNat n s)
  have ha := rowShiftS_bounds r hw hD hs hsn
  have hi : ind (Clean w (shiftNat n s)) * ind ((r.modulus w).Coprime (shiftNat n s)) =
      ind (Clean z (shiftNat n s)) := by
    simp only [ind, clean_band w z (shiftNat n s) hwz, Row.modulus, hr]
    split_ifs <;> simp_all
  rw [← hi]
  exact vector_lower hb.1 hb.2 ha.1 ha.2 (ind_nonneg_s _) (ind_nonneg_s _)

private theorem forcedRowS_ge (r : Row) {w z n : ℕ} {s : ℤ} (hw : 2 ≤ w) (hwz : w ≤ z)
    (hr : r.stop ≤ z + 1) (hD : 2 ≤ r.D) (hs : r.stop ≤ r.D) (hsn : s.natAbs + 1 < n) (b K : ℕ) :
    ind (Clean z (shiftNat n s)) ≤ forcedRowS r w b K s n := by
  have h := rowShiftS_bounds r hw hD hs hsn
  have hu : 0 ≤ upper w b K (shiftNat n s) := (ind_nonneg_s _).trans (box_bounds_s hw b K (shiftNat n s)).2
  by_cases hh : Clean z (shiftNat n s)
  · have hh' : (r.modulus w).Coprime (shiftNat n s) := r.coprime_if_clean hr hh
    have h₁ : (1 : ℝ) ≤ rowShiftS r true w s n := (if_pos hh').ge.trans h.2
    simpa only [forcedRowS, upper, weight_clean hw (clean_mono hwz hh), one_mul, ind, if_pos hh] using h₁
  · exact (if_neg hh).le.trans (mul_nonneg hu ((ind_nonneg_s _).trans h.2))

private def rawS (B z w y b K : ℕ) (main sw : Row) (forced : ℕ → Row) (s : ℤ) (n : ℕ) : ℝ :=
  logPrime n * (mainRowS main w b K s n - (∑ p ∈ medium z y, ind (p ∣ shiftNat n s) * forcedRowS (forced p) w b K s n) / 2) -
  Real.log B * ((switchCount B z y (shiftNat n s) (· < y) : ℝ) / 2 +
    (switchCount B z y (shiftNat n s) (y ≤ ·) : ℝ)) * switchRow sw w b K n

private theorem raw_lower_s {B z w y n : ℕ} {s : ℤ} (b K : ℕ) (main sw : Row) (forced : ℕ → Row)
    (hw : 2 ≤ w) (hwz : w ≤ z) (hy : 0 < y) (hn : 3 < n) (hwn : w < n) (hsn : s.natAbs + 1 < n)
    (hnB : n ≤ B) (hB : shiftNat n s ≤ B) (hscale : B < z * y ^ 3)
    (hmain : main.stop = z + 1 ∧ 2 ≤ main.D ∧ main.stop ≤ main.D)
    (hsw : sw.stop ≤ n ∧ 2 ≤ sw.D ∧ sw.stop ≤ sw.D)
    (hf : ∀ p ∈ medium z y, (forced p).stop ≤ z + 1 ∧ 2 ≤ (forced p).D ∧ (forced p).stop ≤ (forced p).D) :
    rawS B z w y b K main sw forced s n - squaresS B z s n ≤ genuineS B w s n := by
  have hm := mainRowS_le main hw hwz hmain.1 hmain.2.1 hmain.2.2 hsn b K
  have hss := switchRow_ge sw hw hwn hsw.1 hsw.2.1 hsw.2.2 b K
  have hb := finite_minorant_s' hwz hy hn hwn hsn hnB hB hscale
  have hprime : 0 ≤ logPrime n := by
    unfold logPrime
    split_ifs
    · exact Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    · exact le_rfl
  have hL : 0 ≤ Real.log B := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  let c := (switchCount B z y (shiftNat n s) (· < y) : ℝ) / 2 + (switchCount B z y (shiftNat n s) (y ≤ ·) : ℝ)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hh := sum_le_sum (s := medium z y) (fun p hp => mul_le_mul_of_nonneg_left
    (forcedRowS_ge (forced p) hw hwz (hf p hp).1 (hf p hp).2.1 (hf p hp).2.2 hsn b K) (ind_nonneg_s (p ∣ shiftNat n s)))
  rw [← sum_mul] at hh
  change _ - Real.log B * ind n.Prime * c - squaresS B z s n ≤ _ at hb
  apply le_trans _ hb
  unfold rawS
  change _ - Real.log B * c * switchRow sw w b K n - squaresS B z s n ≤ _
  have h₁ := mul_le_mul_of_nonneg_left hm hprime
  have h₂ := mul_le_mul_of_nonneg_left hh hprime
  have h₃ := mul_le_mul_of_nonneg_left hss (mul_nonneg hL hc)
  linarith only [h₁, h₂, h₃]

private def primeMultiplierS (w b K : ℕ) (A U : ℝ) (s : ℤ) (n : ℕ) : ℝ :=
  upper w b K n * (A * upper w b K (shiftNat n s) + U * (lower w b K (shiftNat n s) - upper w b K (shiftNat n s)))

private def switchMultiplierS (w b K : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  upper w b K n * upper w b K (shiftNat n s)

private theorem multipliers_clean_s {w n : ℕ} {s : ℤ} (hw : 2 ≤ w)
    (h₁ : Clean w n) (h₂ : Clean w (shiftNat n s)) (b K : ℕ) (A U : ℝ) :
    primeMultiplierS w b K A U s n = A ∧ switchMultiplierS w b K s n = 1 := by
  simp only [primeMultiplierS, switchMultiplierS, upper, weight_clean hw h₁, weight_clean hw h₂,
    (envelope_clean hw h₂ b K).2, sub_self, mul_zero, mul_one, one_mul, add_zero, and_self]

private theorem multiplier_caps_s (w b K : ℕ) (s : ℤ) (n : ℕ) (A U : ℝ) :
    |primeMultiplierS w b K A U s n| ≤ (|A| + 2 * |U|) * pairEnvelopeS w b K s n ∧
      |switchMultiplierS w b K s n| ≤ pairEnvelopeS w b K s n := by
  have h₁ := (envelope_bounds w b K n).1
  have h₂ := (envelope_bounds w b K (shiftNat n s)).1
  have h₃ := (envelope_bounds w b K (shiftNat n s)).2
  have h := (abs_sub (lower w b K (shiftNat n s)) (upper w b K (shiftNat n s))).trans
    ((add_le_add h₃ h₂).trans_eq (by ring :
      envelope w b K (shiftNat n s) + envelope w b K (shiftNat n s) = 2 * envelope w b K (shiftNat n s)))
  have hterm : |A * upper w b K (shiftNat n s) + U * (lower w b K (shiftNat n s) - upper w b K (shiftNat n s))| ≤
      |A| * envelope w b K (shiftNat n s) + |U| * (2 * envelope w b K (shiftNat n s)) :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₂ (abs_nonneg A)) (mul_le_mul_of_nonneg_left h (abs_nonneg U)))
  constructor
  · rw [primeMultiplierS, abs_mul]
    exact (mul_le_mul h₁ hterm (abs_nonneg _) (envelope_nonneg_local ..)).trans_eq (by unfold pairEnvelopeS; ring)
  · rw [switchMultiplierS, abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (envelope_nonneg_local ..)

private def coreS (w b K : ℕ) (s : ℤ) (n : ℕ) (A U V f l h : ℝ) : ℝ :=
  primeMultiplierS w b K A U s n * f - V * switchMultiplierS w b K s n * (l / 2 + h)

private def modelS (w : ℕ) (s : ℤ) (n : ℕ) (P A V μ₁ μ₂ : ℝ) : ℝ :=
  P * mainCoefficient A V μ₁ μ₂ * ind (Clean w n ∧ Clean w (shiftNat n s))

private theorem linear_discrepancy_s (a b x y l h l₀ h₀ : ℝ) :
    |(a * x - b * (l / 2 + h)) - (a * y - b * (l₀ / 2 + h₀))| ≤
      |a| * |x - y| + |b| * (|l - l₀| / 2 + |h - h₀|) := by
  rw [show (a * x - b * (l / 2 + h)) - (a * y - b * (l₀ / 2 + h₀)) =
    a * (x - y) - b * ((l - l₀) / 2 + (h - h₀)) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul]
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (abs_nonneg _))
  exact (abs_add_le ..).trans_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])

private theorem divisor_dom_s {n : ℕ} {s : ℤ} (hsn : s.natAbs < n) :
    1 ≤ divisorMomentS 2 s n ∧ (n.divisors.card : ℝ) ^ 2 ≤ divisorMomentS 2 s n ∧
      ((shiftNat n s).divisors.card : ℝ) ^ 2 ≤ divisorMomentS 2 s n := by
  have ha : (1 : ℝ) ≤ (n.divisors.card : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr (tau_pos (by omega)))
  have hd : (1 : ℝ) ≤ ((shiftNat n s).divisors.card : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (tau_pos (shiftNat_pos hsn)))
  exact ⟨one_le_mul_of_one_le_of_one_le ha hd, le_mul_of_one_le_right (zero_le_one.trans ha) hd,
    le_mul_of_one_le_left (zero_le_one.trans hd) ha⟩

private theorem core_estimate_s {w n : ℕ} {s : ℤ} (hw : 2 ≤ w) (hsn : s.natAbs < n) (b K : ℕ)
    (A U V μ₁ μ₂ P L C δ f l h : ℝ)
    (hC : 1 ≤ C) (hL : 0 ≤ L) (hP : 0 ≤ P) (hPL : P ≤ C * L) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (ha : |A| ≤ C) (hu : |U| ≤ C) (hv : |V| ≤ C) (h₁ : |μ₁| ≤ C) (h₂ : |μ₂| ≤ C)
    (hf : |f - P * ind (Clean w n)| ≤ δ * L * (n.divisors.card : ℝ) ^ 2)
    (hl : |l - μ₁ * P * ind (Clean w (shiftNat n s))| ≤ δ * L * ((shiftNat n s).divisors.card : ℝ) ^ 2)
    (hh : |h - μ₂ * P * ind (Clean w (shiftNat n s))| ≤ δ * L * ((shiftNat n s).divisors.card : ℝ) ^ 2) :
    |coreS w b K s n A U V f l h - modelS w s n P A V μ₁ μ₂| ≤
      (16 * C ^ 3) * L * (toleranceS w s n δ * pairEnvelopeS w b K s n * divisorMomentS 2 s n) := by
  let E := pairEnvelopeS w b K s n
  let M := divisorMomentS 2 s n
  have hE : 0 ≤ E := mul_nonneg (envelope_nonneg_local ..) (envelope_nonneg_local ..)
  obtain ⟨hM, hm₁, hm₂⟩ := divisor_dom_s hsn
  have hM' : 0 ≤ M := zero_le_one.trans hM
  have hCL : 0 ≤ C := zero_le_one.trans hC
  have hC₂ : C ≤ C ^ 2 := by nlinarith only [mul_nonneg hCL (sub_nonneg.mpr hC)]
  have hC₃ : C ^ 2 ≤ C ^ 3 := by nlinarith only [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC)]
  have hF := hf.trans (mul_le_mul_of_nonneg_left hm₁ (mul_nonneg hd hL))
  have hLo := hl.trans (mul_le_mul_of_nonneg_left hm₂ (mul_nonneg hd hL))
  have hHi := hh.trans (mul_le_mul_of_nonneg_left hm₂ (mul_nonneg hd hL))
  change _ ≤ δ * L * M at hF hLo hHi
  by_cases clean : Clean w n ∧ Clean w (shiftNat n s)
  · obtain ⟨hp, hs⟩ := multipliers_clean_s hw clean.1 clean.2 b K A U
    have hE' : pairEnvelopeS w b K s n = 1 := by
      rw [pairEnvelopeS, (envelope_clean hw clean.1 b K).1, (envelope_clean hw clean.2 b K).1, mul_one]
    simp only [coreS, modelS, mainCoefficient, hp, hs, ind, if_pos clean, mul_one, toleranceS, hE'] at ⊢
    simp only [ind, if_pos clean.1, if_pos clean.2, mul_one] at hF hLo hHi
    rw [show P * (A - V * (μ₁ / 2 + μ₂)) = A * P - V * ((μ₁ * P) / 2 + μ₂ * P) by ring]
    have hLR : |l - μ₁ * P| / 2 + |h - μ₂ * P| ≤ δ * L * M / 2 + δ * L * M := by linarith only [hLo, hHi]
    have h' := linear_discrepancy_s A V f P l h (μ₁ * P) (μ₂ * P)
    apply h'.trans (add_le_add (mul_le_mul ha hF (abs_nonneg _) hCL) (mul_le_mul hv hLR (by positivity) hCL) |>.trans _)
    have hcoef : C * (1 + 1 / 2 + 1) ≤ 16 * C ^ 3 := by linarith only [hC₂, hC₃, hC]
    linarith only [mul_le_mul_of_nonneg_right hcoef (mul_nonneg (mul_nonneg hd hL) hM')]
  · simp only [modelS, ind, if_neg clean, mul_zero, sub_zero, toleranceS, one_mul]
    have hdLM : δ * L * M ≤ L * M := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hd' hL).trans_eq (one_mul _)) hM'
    have hbase : P ≤ C * (L * M) := hPL.trans ((le_mul_of_one_le_right (mul_nonneg hCL hL) hM).trans_eq (by ring))
    have happrox (x y t : ℝ) (ht : |t| ≤ C) (hy : |y| ≤ 1) (hx : |x - t * P * y| ≤ δ * L * M) :
        |x| ≤ (1 + C ^ 2) * (L * M) := by
      have h₁' := mul_le_mul ht hbase (abs_of_nonneg hP ▸ abs_nonneg P) hCL
      have hh' := mul_le_mul_of_nonneg_left hy (mul_nonneg (abs_nonneg t) hP)
      have h' := abs_add_le (x - t * P * y) (t * P * y)
      rw [sub_add_cancel, abs_mul, abs_mul, abs_of_nonneg hP] at h'
      linarith only [h', hx, hdLM, hh', h₁']
    have hfp := happrox f (ind (Clean w n)) 1 (by simpa using hC) (ind_abs_s _) (by simpa using hF)
    have hlo := happrox l (ind (Clean w (shiftNat n s))) μ₁ h₁ (ind_abs_s _) hLo
    have hhi := happrox h (ind (Clean w (shiftNat n s))) μ₂ h₂ (ind_abs_s _) hHi
    have hbnd := multiplier_caps_s w b K s n A U
    have hpa := hbnd.1.trans (mul_le_mul_of_nonneg_right (show |A| + 2 * |U| ≤ 3 * C by linarith only [ha, hu]) hE)
    have hsw : |V * switchMultiplierS w b K s n| ≤ C * E := by
      rw [abs_mul]; exact mul_le_mul hv hbnd.2 (abs_nonneg _) hCL
    have hhalf := (abs_add_le (l / 2) h).trans_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
    have hhalfc : |l / 2 + h| ≤ (1 + C ^ 2) * (L * M) / 2 + (1 + C ^ 2) * (L * M) := by linarith only [hhalf, hlo, hhi]
    unfold coreS
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul (V * _)]
    apply (add_le_add (mul_le_mul hpa hfp (abs_nonneg _) (by positivity))
      (mul_le_mul hsw hhalfc (abs_nonneg _) (mul_nonneg hCL hE))).trans
    have hcoef : (3 * C + C * (1 / 2 + 1)) * (1 + C ^ 2) ≤ 16 * C ^ 3 := by nlinarith only [hC₂, hC₃, hC]
    change _ ≤ 16 * C ^ 3 * L * (E * M)
    linarith only [mul_le_mul_of_nonneg_right hcoef (mul_nonneg (mul_nonneg hL hE) hM')]

private theorem prime_row_fourier_s (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ (Y H w : ℕ) (s : ℤ) (r : Row) (u : Bool)
      (U : Finset ℕ) (v : ℕ → ℝ) (G : ℝ),
      s ≠ 0 → s.natAbs < w → s.natAbs + 1 < N →
      2 ≤ w → 0 < H → N ≤ Y → Y ≤ 2 * N → (H : ℝ) ≤ (N : ℝ) ^ (1 / 3 - 2 * ρ) → r.Ready w N H k ρ u →
      U ⊆ Icc 1 H → (∀ d ∈ U, d.Coprime (r.modulus w)) → 0 < G → (∀ d ∈ U, |v d| ≤ G) →
      FourierBound (Ioc N Y) (fun n => logPrime n * (rowShiftS r u w s n - r.mean u w) * polySum U v (shiftNat n s))
        (G * (N : ℝ) ^ (1 - κ)) := by
  obtain ⟨κ, hκ, hκ₁, hrem⟩ := remove_presieved_rosser_s k hρ hρ'
  refine ⟨κ, hκ, hκ₁, ?_⟩
  filter_upwards [hrem] with N hh Y H w s r u U v G hs0 hsw hsn hw hH hY hY' hscale hr hU hc hG hv
  let K := H * (r.D * 2 ^ (k + 2))
  let c := shiftClass K s
  let V (d : ℕ) : ℝ := if d ∈ U then v d / G else 0
  have hV_norm (d : ℕ) (_ : d ∈ Icc 1 H) : |V d| ≤ 1 := by
    by_cases hd : d ∈ U
    · simpa only [V, if_pos hd, abs_div, abs_of_pos hG] using (div_le_one hG).mpr (hv d hd)
    · simp [V, hd]
  have hV_cop (d : ℕ) (_ : d ∈ Icc 1 H) (hne : V d ≠ 0) : d.Coprime (r.modulus w) := by
    have hd : d ∈ U := by by_contra hnot; exact hne (if_neg hnot)
    exact hc d hd
  have hsP : s.natAbs.Coprime (r.modulus w) := coprime_row_modulus_s r (Int.natAbs_pos.mpr hs0) hsw.le
  have hg : FourierBound (Ioc N Y) (fun n => logPrime n *
      (realResMult c r.D (rosser u (r.modulus w) r.D) n - r.mean u w) * realResMult c H V n) ((N : ℝ) ^ (1 - κ)) :=
    fun x => hh H (r.modulus w) r.D Y s u V x (r.squarefree w) hsP hH hr.positive hY hY' (by omega)
      hr.extent hscale hr.primes hr.lower_level hr.depth hV_norm hV_cop
  have hDK : r.D ≤ K :=
    (Nat.le_mul_of_pos_right r.D (pow_pos (by decide) _)).trans (Nat.le_mul_of_pos_left _ hH)
  have hHK : H ≤ K := Nat.le_mul_of_pos_right H (Nat.mul_pos (by have := hr.positive; omega) (pow_pos (by decide) _))
  apply ((hg.smul G).mono (by rw [abs_of_pos hG])).congr
  intro n hn
  have hgt1 : s.natAbs + 1 < n := hsn.trans (mem_Ioc.mp hn).1
  have hgt : s.natAbs < n := by omega
  by_cases hf : logPrime n = 0
  · simp [hf]
  have hpr : n.Prime := by by_contra hnp; exact hf (if_neg hnp)
  have hcs_m : s.natAbs.Coprime (shiftNat n s) := coprime_shiftNat_of_prime_s hs0 hpr hgt
  have hrow : rowShiftS r u w s n = realResMult c r.D (rosser u (r.modulus w) r.D) n :=
    rowShiftS_eq_realResMult r u hw hs0 hsw.le hDK hgt1
  have hpoly : polySum U v (shiftNat n s) = G * realResMult c H V n := by
    rw [polySum, realResMult, mul_sum, sum_filter, sum_filter]
    symm
    apply (sum_subset hU (fun d _ hd => by simp [V, hd])).symm.trans
    apply sum_congr rfl
    intro d hd
    have hdI := mem_Icc.mp (hU hd)
    have hdK : d ≤ K := hdI.2.trans hHK
    have hiff := dvd_shiftNat_iff hdI.1 hdK hgt
    by_cases hdn : d ∣ shiftNat n s
    · have hcd : c.Coprime d := (shiftClass_coprime hdI.1 hdK).mpr (hcs_m.coprime_dvd_right hdn)
      rw [if_pos hdn, if_pos ⟨hcd, hiff.mp hdn⟩, show V d = v d / G from if_pos hd]
      field_simp
    · have hnot : ¬(c.Coprime d ∧ Nat.ModEq d n c) := fun h => hdn (hiff.mpr h.2)
      simp [hdn, hnot]
  rw [hrow, hpoly]; ring

private theorem switch_row_fourier_one (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ a : ℕ in atTop, ∀ (b H B z y w : ℕ) (s : ℤ) (r : Row) (u : Bool)
      (U : Finset ℕ) (v : ℕ → ℝ) (first : ℕ → Prop) (G : ℝ),
      s ≠ 0 → s.natAbs < w → s.natAbs < a → w ≤ z → 2 ≤ w → 0 < H → a ≤ b → b ≤ 2 * a →
      (H : ℝ) ≤ (a : ℝ) ^ (1 / 32 : ℝ) → ((2 * a : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤ z → r.Ready w a H k ρ u →
      U ⊆ Icc 1 H → (∀ d ∈ U, d.Coprime (r.modulus w)) → 0 < G → (∀ d ∈ U, |v d| ≤ G) →
      FourierBound (Ioc a b) (fun m => (switchCount B z y m first : ℝ) *
        (r.sw u w (shiftNat m (-s)) - r.mean u w) * polySum U v (shiftNat m (-s))) (G * (a : ℝ) ^ (1 - κ)) := by
  obtain ⟨κ, hκ, hκ₁, hrem⟩ := remove_switched_rosser_s k hρ hρ'
  refine ⟨κ, hκ, hκ₁, ?_⟩
  filter_upwards [hrem] with a hh b H B z y w s r u U v first G hs0 hsw hsa hwz hw hH hab hb hscale hz hr hU hc hG hv
  let K := H * (r.D * 2 ^ (k + 2))
  let c := shiftClass K (-s)
  let V (d : ℕ) : ℝ := if d ∈ U then v d / G else 0
  have hV_norm (d : ℕ) (_ : d ∈ Icc 1 H) : |V d| ≤ 1 := by
    by_cases hd : d ∈ U
    · simpa only [V, if_pos hd, abs_div, abs_of_pos hG] using (div_le_one hG).mpr (hv d hd)
    · simp [V, hd]
  have hV_cop (d : ℕ) (_ : d ∈ Icc 1 H) (hne : V d ≠ 0) : d.Coprime (r.modulus w) := by
    have hd : d ∈ U := by by_contra hnot; exact hne (if_neg hnot)
    exact hc d hd
  have hsP : s.natAbs.Coprime (r.modulus w) := coprime_row_modulus_s r (Int.natAbs_pos.mpr hs0) hsw.le
  have hg : FourierBound (Ioc a b) (fun m => (switchCount B z y m first : ℝ) *
      (realResMult c r.D (rosser u (r.modulus w) r.D) m - r.mean u w) * realResMult c H V m) ((a : ℝ) ^ (1 - κ)) :=
    fun x => hh H (r.modulus w) r.D b B z y s first u V x (r.squarefree w) hsP hH hr.positive hab hb hsa
      hr.extent hscale hz hr.primes hr.lower_level hr.depth hV_norm hV_cop
  have hDK : r.D ≤ K :=
    (Nat.le_mul_of_pos_right r.D (pow_pos (by decide) _)).trans (Nat.le_mul_of_pos_left _ hH)
  have hHK : H ≤ K := Nat.le_mul_of_pos_right H (Nat.mul_pos (by have := hr.positive; omega) (pow_pos (by decide) _))
  apply ((hg.smul G).mono (by rw [abs_of_pos hG])).congr
  intro m hm
  have hsm : s.natAbs < m := hsa.trans (mem_Ioc.mp hm).1
  by_cases hf : switchCount B z y m first = 0
  · simp [hf]
  have hcl : Clean z m := switch_clean_s le_rfl hf
  have hcm : s.natAbs.Coprime m := coprime_of_clean_gt (Int.natAbs_pos.mpr hs0) (hsw.le.trans hwz) hcl
  have hgt' : (-s).natAbs < m := by simpa only [Int.natAbs_neg] using hsm
  have hcn : s.natAbs.Coprime (shiftNat m (-s)) :=
    coprime_shiftNat_of_coprime hgt' (by rw [Int.natAbs_neg]) hcm
  have hrow : r.sw u w (shiftNat m (-s)) = realResMult c r.D (rosser u (r.modulus w) r.D) m := by
    have hoddM := r.odd hw
    rw [Row.sw, real_switch_add_two, realResMult, sum_filter, sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases hrz : rosser u (r.modulus w) r.D d = 0
    · simp [hrz]
    · have hsup := rosser_support_c u hrz
      have hd_dvd : d ∣ r.modulus w := (Nat.mem_divisors.mp hsup.1).1
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hdK : d ≤ K := hsup.2.le.trans hDK
      have h2d : (2 : ℕ).Coprime d := hoddM.coprime_dvd_right hd_dvd
      have hcd : c.Coprime d :=
        (shiftClass_coprime hd1 hdK).mpr (by simpa only [Int.natAbs_neg] using hsP.coprime_dvd_right hd_dvd)
      have hiff := dvd_shiftNat_iff hd1 hdK hgt'
      by_cases hdn : d ∣ shiftNat m (-s)
      · rw [if_pos ⟨h2d, hdn⟩, if_pos ⟨hcd, hiff.mp hdn⟩]
      · rw [if_neg (fun h => hdn h.2), if_neg (fun h => hdn (hiff.mpr h.2))]
  have hpoly : polySum U v (shiftNat m (-s)) = G * realResMult c H V m := by
    rw [polySum, realResMult, mul_sum, sum_filter, sum_filter]
    symm
    apply (sum_subset hU (fun d _ hd => by simp [V, hd])).symm.trans
    apply sum_congr rfl
    intro d hd
    have hdI := mem_Icc.mp (hU hd)
    have hdK : d ≤ K := hdI.2.trans hHK
    have hiff := dvd_shiftNat_iff hdI.1 hdK hgt'
    by_cases hdn : d ∣ shiftNat m (-s)
    · have hcd : c.Coprime d :=
        (shiftClass_coprime hdI.1 hdK).mpr (by simpa only [Int.natAbs_neg] using hcn.coprime_dvd_right hdn)
      rw [if_pos hdn, if_pos ⟨hcd, hiff.mp hdn⟩, show V d = v d / G from if_pos hd]
      field_simp
    · have hnot : ¬(c.Coprime d ∧ Nat.ModEq d m c) := fun h => hdn (hiff.mpr h.2)
      simp [hdn, hnot]
  rw [hrow, hpoly]; ring

private def primeDiffS (r : Row) (u t : Bool) (w b K : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  logPrime n * (rowShiftS r u w s n - r.mean u w) * boxValue t w b K (shiftNat n s)

private def forcedDiffS (r : Row) (T : Finset ℕ) (w b K : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  logPrime n * (rowShiftS r true w s n - r.mean true w) * (upper w b K (shiftNat n s) * ∑ p ∈ T, ind (p ∣ shiftNat n s))

private def mediumDiffS (T : Finset ℕ) (forced : ℕ → Row) (w b K : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  logPrime n * ((∑ p ∈ T, ind (p ∣ shiftNat n s) * (forced p).mean true w) -
    (∑ p ∈ T, (forced p).mean true w / ((p : ℝ) - 1))) * upper w b K (shiftNat n s)

private def switchDiffS (r : Row) (B z w y b K : ℕ) (s : ℤ) (n : ℕ) (first : ℕ → Prop) : ℝ :=
  (switchCount B z y (shiftNat n s) first : ℝ) * (r.sw true w n - r.mean true w) * upper w b K n

private def averagedS (B z w y b K : ℕ) (main sw : Row) (forced : ℕ → Row) (s : ℤ) (n : ℕ) : ℝ :=
  let L := Real.log B
  coreS w b K s n (primaryMean z w y main forced) (main.mean true w) (sw.mean true w) (logPrime n)
    (L * (switchCount B z y (shiftNat n s) (· < y) : ℝ)) (L * (switchCount B z y (shiftNat n s) (y ≤ ·) : ℝ))

private theorem prime_neutral_s {w n : ℕ} (hw : 2 ≤ w) (hn : w < n) (b K : ℕ) :
    logPrime n * upper w b K n = logPrime n := by
  by_cases h : logPrime n = 0
  · simp [h]
  · rw [upper, weight_clean hw (logprime_clean_s hn h), mul_one]

private theorem switch_neutral_s {w z : ℕ} (hw : 2 ≤ w) (hwz : w ≤ z) (B y n b K : ℕ) (first : ℕ → Prop) :
    (switchCount B z y n first : ℝ) * upper w b K n = switchCount B z y n first := by
  by_cases h : switchCount B z y n first = 0
  · simp [h]
  · rw [upper, weight_clean hw (switch_clean_s hwz h), mul_one]

private theorem forced_bins_s {ι : Type*} [DecidableEq ι] (J : Finset ι) (T : Finset ℕ) (tag : ℕ → ι)
    (r : ι → Row) (w b K : ℕ) (s : ℤ) (n : ℕ) (hJ : ∀ p ∈ T, tag p ∈ J) :
    (∑ j ∈ J, forcedDiffS (r j) (T.filter (fun p => tag p = j)) w b K s n) =
      logPrime n * upper w b K (shiftNat n s) *
        ((∑ p ∈ T, ind (p ∣ shiftNat n s) * rowShiftS (r (tag p)) true w s n) -
          (∑ p ∈ T, ind (p ∣ shiftNat n s) * (r (tag p)).mean true w)) := by
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_fiberwise_of_maps_to hJ]
  apply sum_congr rfl
  intro j _
  unfold forcedDiffS
  rw [show logPrime n * (rowShiftS (r j) true w s n - (r j).mean true w) *
      (upper w b K (shiftNat n s) * ∑ p ∈ T.filter (fun p => tag p = j), ind (p ∣ shiftNat n s)) =
      ∑ p ∈ T.filter (fun p => tag p = j),
        logPrime n * (rowShiftS (r j) true w s n - (r j).mean true w) * upper w b K (shiftNat n s) *
          ind (p ∣ shiftNat n s) by rw [← mul_sum]; ring]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]
  ring

private theorem raw_decomposition_s {ι : Type*} [DecidableEq ι] (J : Finset ι) (tag : ℕ → ι) (r : ι → Row)
    (main sw : Row) (B z w y b K : ℕ) (s : ℤ) (n : ℕ) (hw : 2 ≤ w) (hwz : w ≤ z) (hn : w < n)
    (hJ : ∀ p ∈ medium z y, tag p ∈ J) :
    rawS B z w y b K main sw (fun p => r (tag p)) s n - averagedS B z w y b K main sw (fun p => r (tag p)) s n =
      primeDiffS main false true w b K s n + primeDiffS main true false w b K s n - primeDiffS main true true w b K s n -
      ((∑ j ∈ J, forcedDiffS (r j) ((medium z y).filter (fun p => tag p = j)) w b K s n) +
        mediumDiffS (medium z y) (fun p => r (tag p)) w b K s n) / 2 -
      Real.log B * (switchDiffS sw B z w y b K s n (· < y) / 2 + switchDiffS sw B z w y b K s n (y ≤ ·)) := by
  rw [forced_bins_s J _ tag r w b K s n hJ]
  have hprim := prime_neutral_s hw hn b K
  have hlo := switch_neutral_s hw hwz B y (shiftNat n s) b K (· < y)
  have hhi := switch_neutral_s hw hwz B y (shiftNat n s) b K (y ≤ ·)
  have hforced : (∑ p ∈ medium z y, ind (p ∣ shiftNat n s) * forcedRowS (r (tag p)) w b K s n) =
      (∑ p ∈ medium z y, ind (p ∣ shiftNat n s) * rowShiftS (r (tag p)) true w s n) * upper w b K (shiftNat n s) := by
    rw [sum_mul]; exact sum_congr rfl (fun p _ => by unfold forcedRowS; ring)
  simp only [rawS, hforced, averagedS, coreS, primeMultiplierS, switchMultiplierS, primaryMean, mainRowS,
    primeDiffS, boxValue, Bool.false_eq_true, if_false, if_true, mediumDiffS, switchDiffS, switchRow]
  linear_combination (norm := (simp only [primaryMean]; ring))
    -(primaryMean z w y main (fun p => r (tag p)) * upper w b K (shiftNat n s) +
      main.mean true w * (lower w b K (shiftNat n s) - upper w b K (shiftNat n s))) * hprim +
    (Real.log B * sw.mean true w * upper w b K n / 2) * hlo +
    (Real.log B * sw.mean true w * upper w b K n) * hhi

private theorem raw_to_averaged_s {ι : Type*} [DecidableEq ι] (J : Finset ι) (tag : ℕ → ι) (r : ι → Row)
    (main sw : Row) (B z w y b K N Y : ℕ) (s : ℤ) {M : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ Real.log B)
    (hw : 2 ≤ w) (hwz : w ≤ z) (hN : w ≤ N) (hJ : ∀ p ∈ medium z y, tag p ∈ J)
    (hp : ∀ u t : Bool, FourierBound (Ioc N Y) (primeDiffS main u t w b K s) M)
    (hf : ∀ j ∈ J, FourierBound (Ioc N Y) (forcedDiffS (r j) ((medium z y).filter (fun p => tag p = j)) w b K s) M)
    (hm : FourierBound (Ioc N Y) (mediumDiffS (medium z y) (fun p => r (tag p)) w b K s) M)
    (hs : ∀ first : ℕ → Prop, FourierBound (Ioc N Y) (fun n => switchDiffS sw B z w y b K s n first) M) :
    FourierBound (Ioc N Y)
      (fun n => rawS B z w y b K main sw (fun p => r (tag p)) s n - averagedS B z w y b K main sw (fun p => r (tag p)) s n)
      ((8 + (J.card : ℝ) + 2 * Real.log B) * M) := by
  let A := (hp false true |>.add (hp true false)).sub (hp true true)
  have F := (FourierBound.sum J _ _ _ hf).add hm
  have T := ((hs (· < y)).smul (1 / 2)).add (hs (y ≤ ·))
  apply (((A.sub (F.smul (1 / 2))).sub (T.smul (Real.log B))).mono _).congr
  · intro n hn
    rw [raw_decomposition_s J tag r main sw B z w y b K s n hw hwz (hN.trans_lt (mem_Ioc.mp hn).1) hJ]
    ring
  · simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hL, sum_const, nsmul_eq_mul]
    nlinarith only [hM, mul_nonneg (Nat.cast_nonneg (α := ℝ) J.card) hM, mul_nonneg hL hM]

private def extractedS (Q H B z w y b K : ℕ) (main sw : Row) (forced : ℕ → Row) (s : ℤ) (n : ℕ) : ℝ :=
  let f := fun first : ℕ → Prop => fun m : ℕ => (switchCount B z y m first : ℝ)
  let swres := fun first : ℕ → Prop => Real.log B * (f first (shiftNat n s) -
    modelResidual Q H w (ChenIntegral.switchMean B z y first) (f first) (shiftNat n s))
  coreS w b K s n (primaryMean z w y main forced) (main.mean true w) (sw.mean true w)
    (logPrime n - modelResidual Q H w 1 logPrime n) (swres (· < y)) (swres (y ≤ ·))

private theorem averaged_to_extracted_s (Q H B z w y b K N Y : ℕ) (main sw : Row) (forced : ℕ → Row) (s : ℤ)
    {M C : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ Real.log B) (hC : 0 ≤ C)
    (hA : |primaryMean z w y main forced| ≤ C) (hU : |main.mean true w| ≤ C) (hV : |sw.mean true w| ≤ C)
    (hp : ∀ t : Bool, FourierBound (Ioc N Y) (fun n => modelResidual Q H w 1 logPrime n * upper w b K n * boxValue t w b K (shiftNat n s)) M)
    (hs : ∀ first : ℕ → Prop, FourierBound (Ioc N Y) (fun n =>
      modelResidual Q H w (ChenIntegral.switchMean B z y first) (fun m => (switchCount B z y m first : ℝ)) (shiftNat n s) *
        upper w b K n * upper w b K (shiftNat n s)) M) :
    FourierBound (Ioc N Y)
      (fun n => averagedS B z w y b K main sw forced s n - extractedS Q H B z w y b K main sw forced s n)
      (C * (4 + 2 * Real.log B) * M) := by
  let A := primaryMean z w y main forced
  let U := main.mean true w
  let V := sw.mean true w
  have p := ((hp true).smul A).add (((hp false).sub (hp true)).smul U)
  have s' := (((hs (· < y)).smul (1 / 2)).add (hs (y ≤ ·))).smul (V * Real.log B)
  apply ((p.sub s').mono _).congr
  · intro n _
    simp only [averagedS, extractedS, coreS, primeMultiplierS, switchMultiplierS, boxValue,
      Bool.false_eq_true, if_false, if_true, A, U, V]
    ring
  · rw [abs_mul, abs_of_nonneg hL, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith only [mul_le_mul_of_nonneg_right hA hM, mul_le_mul_of_nonneg_right hU hM,
      mul_le_mul_of_nonneg_right hV (mul_nonneg hL hM), mul_nonneg hC hM, mul_nonneg (mul_nonneg hC hL) hM]

private def residueShift (s : ℤ) (d : ℕ) : ℕ :=
  if 0 ≤ s then residueMinus s.natAbs d else s.natAbs

private theorem box_residue_shift {z : ℕ} (hz : 2 ≤ z) (b K n : ℕ) (s : ℤ) (u : Bool)
    (hn : s.natAbs ≤ n) :
    boxValue u z b K (shiftNat n s) = realClass (moduli z b K) (coefficients u z b K) (residueShift s) n := by
  by_cases hs : 0 ≤ s
  · rw [shiftNat_eq_add hs, box_residue_add hz b K n s.natAbs u]
    unfold realClass residueShift
    simp only [if_pos hs]
  · push Not at hs
    rw [shiftNat_eq_sub hs, box_residue_sub hz b K n s.natAbs u hn]
    unfold realClass residueShift
    simp only [if_neg (not_le.mpr hs)]

private theorem residual_boxes_shift' {η α : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 128) (hα : 0 < α) (hα' : α ≤ 1 / 32) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ B : ℕ in atTop,
      let Q := powerFloor B η
      let H := powerFloor B (1 - 6 * η)
      ∀ (N Y z y w b K : ℕ) (s : ℤ), N ≤ Y → 2 * s.natAbs < N → shiftNat Y s ≤ B → Y ≤ B →
        2 ≤ w → (B : ℝ) ^ (1 / 16 : ℝ) ≤ z → (B : ℝ) ^ α ≤ w →
        ((level w b K : ℕ) : ℝ) ≤ (B : ℝ) ^ (η / 2097152) → ((Q * level w b K * level w b K : ℕ) : ℝ) ≤ (B : ℝ) ^ (1 / 16 : ℝ) →
        let M := (width w) ^ 2 * (B : ℝ) ^ (1 - κ)
        (∀ v : Bool, FourierBound (Ioc N Y) (fun n => modelResidual Q H w 1 logPrime n * upper w b K n * boxValue v w b K (shiftNat n s)) M) ∧
        (∀ (first : ℕ → Prop) (μ : ℝ), |μ| ≤ 1 → FourierBound (Ioc N Y) (fun n =>
          modelResidual Q H w μ (fun m => (switchCount B z y m first : ℝ)) (shiftNat n s) *
            upper w b K n * upper w b K (shiftNat n s)) M) := by
  obtain ⟨κ, hκ, hκ₁, hh⟩ := two_box_residual hη hη' hα hα'
  refine ⟨κ, hκ, hκ₁, ?_⟩
  filter_upwards [hh] with B hB Q H N Y z y w b K s hNY hsN hYsB hYB hw hz hw' hl hlev M
  let T := moduli w b K
  let G := width w
  let c := fun v : Bool => coefficients v w b K
  have hG : 0 < G := by dsimp only [G, width]; positivity
  have hT : T ⊆ Icc 1 (level w b K) := filter_subset ..
  have hnorm (u : Bool) (d : ℕ) : |c u d / G| ≤ 1 := by
    rw [abs_div, abs_of_pos hG]; exact (div_le_one hG).mpr (coef_size w b K d u)
  have spec (u : Bool) (d : ℕ) (hd : d ∈ T) : d.primeFactors ⊆ w.primesLE ∧ |c u d / G| ≤ 1 :=
    ⟨(mem_filter.mp hd).2, hnorm u d⟩
  have both (a t : ℕ) (ha : a ≤ t) (ht : t ≤ B) (u v : Bool) (sr tr : ℕ → ℕ) (first : ℕ → Prop) (μ : ℝ) (hμ : |μ| ≤ 1) :
      let mask := fun f n => modelResidual Q H w μ f n * realClass T (c u) sr n * realClass T (c v) tr n
      FourierBound (Ioc a t) (mask logPrime) M ∧ FourierBound (Ioc a t) (mask (fun m => (switchCount B z y m first : ℝ))) M := by
    intro mask
    have h (x : ℝ) := hB a t B z y w (level w b K) first T T (fun d => c u d / G) (fun d => c v d / G) sr tr μ x
      ha ht hz hw' hl hlev hT hT (spec u) (spec v) hμ
    exact ⟨normalized_classes (Ioc a t) T (c u) (c v) sr tr _ hG (fun x => (h x).1),
      normalized_classes (Ioc a t) T (c u) (c v) sr tr _ hG (fun x => (h x).2)⟩
  constructor
  · intro v
    have h := (both N Y hNY hYB true v (fun _ => 0) (residueShift s) (fun _ => True) 1 (by norm_num)).1
    apply h.congr
    intro n hn
    have h₀ := box_residue_sub hw b K n 0 true (Nat.zero_le _)
    simp only [Nat.sub_zero] at h₀
    have hgt : s.natAbs ≤ n := by have := (mem_Ioc.mp hn).1; omega
    rw [show upper w b K n = realClass T (c true) (fun _ => 0) n from h₀, box_residue_shift hw b K n s v hgt]
  · intro first μ hμ
    have hab : shiftNat N s ≤ shiftNat Y s := by
      by_cases hs0 : 0 ≤ s
      · rw [shiftNat_eq_add hs0, shiftNat_eq_add hs0]; omega
      · push Not at hs0
        rw [shiftNat_eq_sub hs0, shiftNat_eq_sub hs0]; omega
    have h := (both (shiftNat N s) (shiftNat Y s) hab hYsB true true (residueShift (-s)) (fun _ => 0) first μ hμ).2
    apply (FourierBound_translate_shift (by omega) hNY h).congr
    intro n hn
    have hgt : s.natAbs < n := by have := (mem_Ioc.mp hn).1; omega
    have hgt_m : (-s).natAbs ≤ shiftNat n s := by
      rw [Int.natAbs_neg]
      have h1 : n - s.natAbs ≤ shiftNat n s := shiftNat_ge_sub hgt.le
      have := (mem_Ioc.mp hn).1; omega
    have h₂ := box_residue_shift hw b K (shiftNat n s) (-s) true hgt_m
    rw [shiftNat_neg_cancel hgt] at h₂
    have h₀ := box_residue_sub hw b K (shiftNat n s) 0 true (Nat.zero_le _)
    simp only [Nat.sub_zero] at h₀
    rw [show upper w b K n = realClass T (c true) (residueShift (-s)) (shiftNat n s) from h₂,
      show upper w b K (shiftNat n s) = realClass T (c true) (fun _ => 0) (shiftNat n s) from h₀]

private theorem log2_width_s {J : ℕ} (hJ : 0 < J) : (Nat.log 2 J : ℝ) ≤ 2 * Real.log J := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 J) ≤ (J : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hJ.ne'
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith only [h]
  nlinarith only [h2, hlog2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 J)]

private theorem bin_bracket_s {p : ℕ} (hp : 0 < p) : p < binTop (bin p) ∧ binTop (bin p) ≤ 2 * p := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _, ?_⟩
  dsimp only [binTop, bin]
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne')

private theorem tendsto_triple_nat_s : Tendsto (fun N : ℕ => 3 * N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun a ha => show n ≤ 3 * a by omega))

private theorem power_slack_s {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ B : ℕ in atTop, C * (B : ℝ) ^ a ≤ (B : ℝ) ^ b := by
  have hh := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  filter_upwards [hh.eventually_ge_atTop C, eventually_ge_atTop (1 : ℕ)] with B hb hB
  change C ≤ (B : ℝ) ^ (b - a) at hb
  apply (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
  rw [← Real.rpow_add (Nat.cast_pos.mpr hB), sub_add_cancel]

private theorem scaled_power_slack_s {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℕ, B ≤ 4 * N → c * (B : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  filter_upwards [power_slack_s hab (c * (4 : ℝ) ^ a)] with N hn B hB
  have hh : (B : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hB
  have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hh ha
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg _)] at h
  exact (mul_le_mul_of_nonneg_left h hc).trans ((mul_assoc ..).ge.trans hn)

private theorem small_heights_s {e : ℝ} (he : 0 < e) :
    ∀ᶠ B : ℕ in atTop, let R := (B : ℝ) ^ e
      1 ≤ R ∧ Real.log B ≤ R ∧ (∀ w : ℕ, 1 ≤ w → w ≤ B → width w ≤ R) ∧
      (∀ n ∈ Icc 1 B, (n.divisors.card : ℝ) ≤ R) := by
  obtain ⟨C, hC, hw⟩ := width_log
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  filter_upwards [log_absorption_c 1 he (show 0 < 1 / (2 * (1 + C)) by positivity),
    ht.eventually_ge_atTop (2 * (1 + C)), divisor_sup_power_c he, eventually_ge_atTop (1 : ℕ)]
    with B hL hR hd hB R
  rw [pow_one] at hL
  change 2 * (1 + C) ≤ R at hR
  change Real.log B ≤ 1 / (2 * (1 + C)) * R at hL
  have hpos : 0 < 2 * (1 + C) := by positivity
  have hx : Real.log B * (2 * (1 + C)) ≤ R :=
    (le_div_iff₀ hpos).mp (by simpa only [one_div, div_eq_inv_mul, mul_one] using hL)
  have hl := Real.log_natCast_nonneg B
  refine ⟨by linarith only [hR, hC], by nlinarith only [hx, mul_nonneg hl hC.le, hl], ?_, hd⟩
  intro w hw₁ hwB
  exact (hw B w hw₁ hwB).trans (by nlinarith only [hx, hR, hl])

private theorem mask_mass_s {e : ℝ} (he : 0 < e) {q b : ℕ} (hℓ : 0 ≤ rankExtent b q) (hℓe : rankExtent b q < e / 4) :
    ∀ᶠ N : ℕ in atTop, let B := 3 * N; let w := smallCut B q
      ∀ W : ℕ, SmallBounds N B q b W → ∀ t : Bool,
        (∑ d ∈ moduli w b q, |coefficients t w b q d|) ≤ (N : ℝ) ^ e := by
  let ℓ := rankExtent b q
  filter_upwards [tendsto_triple_nat_s.eventually (small_heights_s (show 0 < e / 4 by positivity)),
    scaled_power_slack_s (a := ℓ + e / 4) (by linarith only [hℓ, he]) (by linarith only [hℓe, he] : ℓ + e / 4 < e) 1 zero_le_one,
    eventually_ge_atTop (2 : ℕ)] with N hh hl hN B w W sm t
  have hw : 1 ≤ w := by have := le_max_right W 3; have := sm.lower; change 1 ≤ smallCut B q; omega
  have hBN : B ≤ 4 * N := by dsimp only [B]; omega
  have hB : N ≤ B := by dsimp only [B]; omega
  have hB₀ : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  let U := moduli w b q
  have hU : U.card ≤ level w b q := (card_le_card (show U ⊆ Icc 1 (level w b q) from filter_subset ..)).trans (by simp)
  have hht := hh.2.2.1 w hw (sm.before.trans hB)
  have hsum := sum_le_sum (s := U) (fun d _ => coef_size w b q d t)
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hh' := mul_le_mul ((Nat.cast_le.mpr hU).trans sm.level_hi) hht
    (by dsimp only [width]; positivity) (Real.rpow_nonneg hB₀.le _)
  rw [← Real.rpow_add hB₀] at hh'
  exact hsum.trans (hh'.trans (by simpa only [one_mul] using hl B hBN))

private theorem band_square_s (D : ℕ) {s : ℝ} (hs : 2 ≤ s) (hD : 1 ≤ D) {p : ℕ} (hp : p < bandEnd D s) :
    p ^ 2 ≤ D := by
  have hh : (p : ℝ) < (D : ℝ) ^ (1 / s) := Nat.lt_ceil.mp hp
  have hd₁ : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have h' := hh.le.trans (Real.rpow_le_rpow_of_exponent_le hd₁ (one_div_le_one_div_of_le (by norm_num) hs))
  have h := pow_le_pow_left₀ (Nat.cast_nonneg p) h' 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg D)] at h
  norm_num at h
  exact_mod_cast h

private theorem fourier_rows_shift {q b : ℕ} {η τ ρ σ κ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 1024)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) (hρα : ρ < rankAlpha q) (hρη : ρ ≤ η / 32)
    (hℓ : 0 ≤ rankExtent b q) (hℓη : rankExtent b q < η / 16) (hℓκ : rankExtent b q < κ / 4)
    (hκ : 0 < κ) (hκ' : κ < 1)
    (hmed : ∀ᶠ N : ℕ in atTop, ∀ (D Y : ℕ) (s : ℤ) (T U : Finset ℕ) (c v : ℕ → ℝ) (G : ℝ),
      0 < D → N ≤ Y → Y ≤ 2 * N → s.natAbs < N → (D : ℝ) ≤ (N : ℝ) ^ (1 / 3 - 2 * σ) → 0 < G →
      (∀ p ∈ T, p.Prime ∧ p ≤ D ∧ s.natAbs.Coprime p ∧ 2 * (2 * (N : ℝ)) ^ σ < (p : ℝ) ∧ |c p| ≤ G) →
      (∀ d ∈ U, 0 < d) → (∑ d ∈ U, |v d|) ≤ (N : ℝ) ^ κ →
      FourierBound (Ioc N Y) (fun n => logPrime n * ((∑ p ∈ T, ind (p ∣ shiftNat n s) * c p) -
        (∑ p ∈ T, c p / ((p : ℝ) - 1))) * polySum U v (shiftNat n s)) (G * (N : ℝ) ^ (1 - κ))) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ᶠ N : ℕ in atTop, let B := 3 * N; let w := smallCut B q
      let z := roughCut B η; let y := middleCut B τ; let a := mainSieve B η; let sw := switchSieve B η
      let r := fun p => forcedSieve B η (bin p)
      ∀ (W K : ℕ) (C : ℝ) (s : ℤ),
        s ≠ 0 → s.natAbs < w → 4 * s.natAbs ≤ N →
        SmallBounds N B q b W → LevelBounds B η τ → SieveBounds N B q K η τ →
        FourierScales N B q b η τ ρ σ → 1 ≤ C → (∀ p ∈ medium z y, |(r p).mean true w| ≤ C) →
        FourierBound (Ioc N (2 * N)) (fun n => rawS B z w y b q a sw r s n - averagedS B z w y b q a sw r s n)
          ((9 + 4 * Real.log B) * (2 * width w + C) * (B : ℝ) ^ (1 - k)) := by
  obtain ⟨p₀, hp₀, hp₁, hprime⟩ := prime_row_fourier_s (q ^ 3) hρ hρ'
  obtain ⟨s₀, hs₀, hs₁, hswitch⟩ := switch_row_fourier_one (q ^ 3) hρ hρ'
  let k := min κ (min p₀ s₀)
  have hk : 0 < k := lt_min hκ (lt_min hp₀ hs₀)
  have hkκ : k ≤ κ := min_le_left ..
  have hkp : k ≤ p₀ := (min_le_right ..).trans (min_le_left ..)
  have hks : k ≤ s₀ := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hswitch
  let ℓ := rankExtent b q
  have hell : ℓ < 1 / 32 := by linarith only [hℓη, hη']
  have hhalf_tendsto : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
    tendsto_atTop.mpr (fun m => (eventually_ge_atTop (2 * m)).mono (fun n hn => by omega))
  refine ⟨k, hk, hkκ.trans_lt hκ', ?_⟩
  filter_upwards [hprime, hmed, mask_mass_s hκ hℓ hℓκ, hhalf_tendsto.eventually (eventually_ge_atTop S₀),
    scaled_power_slack_s (a := ℓ + (1 / 2 - η / 2)) (by linarith only [hℓ, hη'])
      (by linarith only [hℓη, hρη, hη] : ℓ + (1 / 2 - η / 2) < 1 / 2 - 3 * ρ)
      ((2 : ℝ) ^ (1 / 2 - 3 * ρ)) (by positivity),
    scaled_power_slack_s (a := ℓ) hℓ hell ((2 : ℝ) ^ (1 / 32 : ℝ)) (by positivity),
    tendsto_triple_nat_s.eventually (power_slack_s hρα (2 * (2 : ℝ) ^ ρ)),
    tendsto_triple_nat_s.eventually (power_slack_s (show (1 : ℝ) / 16 < 1 / 8 by norm_num) ((2 : ℝ) ^ (1 / 16 : ℝ))),
    eventually_ge_atTop (32 : ℕ)]
    with N hp hm hmass hsN hsw_ext hsw_h hsw_pr hsw_z hN B w z y a sw r W K C s hs0 hsw_lt h4s sm sc sb fs hC hforced
  let H := level w b q
  let U := moduli w b q
  let G := width w
  let T := medium z y
  let J := T.image bin
  let R := (B : ℝ) ^ (1 - k)
  let M := (2 * G + C) * R
  have hB₁ : 1 ≤ (B : ℝ) := Nat.one_le_cast.mpr (by dsimp only [B]; omega)
  have hBN : B ≤ 4 * N := by dsimp only [B]; omega
  have hw : 2 ≤ w := by have := sm.lower; have := le_max_right W 3; change 2 ≤ smallCut B q; omega
  have hG : 0 < G := by dsimp only [G, width]; positivity
  have hC₀ := zero_lt_one.trans_le hC
  have hM : 0 ≤ M := by dsimp only [M, R]; positivity
  have hU : U ⊆ Icc 1 H := filter_subset ..
  have hU' (d : ℕ) (hd : d ∈ U) : 0 < d ∧ d.primeFactors ⊆ w.primesLE :=
    ⟨(mem_Icc.mp (hU hd)).1, (mem_filter.mp hd).2⟩
  have hcop (t : Row) (d : ℕ) (hd : d ∈ U) :=
    t.coprime_of_factors (hU' d hd).1 (fun p h => Or.inl (Nat.mem_primesLE.mp ((hU' d hd).2 h)).1)
  have hcap (t : Bool) (d : ℕ) (_ : d ∈ U) : |coefficients t w b q d| ≤ G := coef_size w b q d t
  have Fbound {t V : ℝ} (ht : t < 1) (hkt : k ≤ t) {X : ℕ} (hX : X ≤ B) (hV : 0 ≤ V) (hv : V ≤ 2 * G + C) :
      V * (X : ℝ) ^ (1 - t) ≤ M := mul_le_mul hv
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hX) (sub_nonneg.mpr ht.le)).trans
      (Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith only [hkt])))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hV.trans hv)
  have hY : N ≤ 2 * N := by omega
  have hNB : N ≤ B := by dsimp only [B]; omega
  have hGp := Fbound hp₁ hkp hNB hG.le (by linarith only [hG, hC₀])
  have hCm := Fbound hκ' hkκ hNB hC₀.le (by linarith only [hG, hC₀])
  have hT (p : ℕ) (ht : p ∈ T) : p.Prime ∧ z < p ∧ p ≤ y := by
    obtain ⟨hi, hpr⟩ := mem_filter.mp ht
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hi
    exact ⟨hpr, h₁, by omega⟩
  have hsn1 : s.natAbs + 1 < N := by omega
  have hh := raw_to_averaged_s J bin (forcedSieve B η) a sw B z w y b q N (2 * N) s hM (Real.log_natCast_nonneg _)
    hw sb.w_z sm.before (fun p ht => mem_image_of_mem _ ht) (M := M)
  refine (hh ?_ ?_ ?_ ?_).mono ?_
  · intro u t
    have h := hp (2 * N) H w s a u U (coefficients t w b q) G hs0 hsw_lt hsn1
      hw fs.mask_pos hY le_rfl fs.smooth_prime (fs.main u) hU (hcop a) hG (hcap t)
    apply (h.mono hGp).congr
    intro n _
    rw [primeDiffS, poly_value hw]
  · intro j hj
    obtain ⟨p, hpT, hpj⟩ := mem_image.mp hj
    let V := T.filter (fun p => bin p = j)
    let row := forcedSieve B η j
    have hspec (v : ℕ) (hv : v ∈ V) : v.Prime ∧ w < v :=
      ⟨(hT v (mem_filter.mp hv).1).1, sb.w_z.trans_lt (hT v (mem_filter.mp hv).1).2.1⟩
    have hbin (v : ℕ) (hv : v ∈ V) : v ∈ Icc 1 (binTop j) := by
      have hb := bin_bracket_s (hspec v hv).1.pos
      rw [(mem_filter.mp hv).2] at hb
      exact mem_Icc.mpr ⟨(hspec v hv).1.pos, hb.1.le⟩
    have hrow (v : ℕ) (hv : v ∈ V) : v.Prime ∧ row.stop ≤ v := by
      have hz := (sb.forced p hpT).2.2.2.1
      rw [hpj] at hz
      exact ⟨(hspec v hv).1, hz.trans (hT v (mem_filter.mp hv).1).2.1⟩
    have hb := fs.bins p hpT
    rw [hpj] at hb
    have h := hp (2 * N) (H * binTop j) w s row true (productSet U V) (productCoeff U V (coefficients true w b q)) G
      hs0 hsw_lt hsn1 hw (Nat.mul_pos fs.mask_pos (pow_pos (by decide) _)) hY le_rfl hb.1 hb.2
      (product_level hU (fun _ hv => hbin _ hv)) (fun _ hd => product_coprime row hU' hrow hd)
      hG (fun d _ => product_size _ G hG.le (hcap true) d)
    apply (h.mono hGp).congr
    intro n _
    rw [product_value _ _ hU' hspec]
    change _ = logPrime n * (rowShiftS row true w s n - row.mean true w) * (boxValue true w b q (shiftNat n s) * _)
    rw [poly_value hw]
  · have hm' := hm y (2 * N) s T U (fun p => (r p).mean true w) (coefficients true w b q) C
      sb.y_pos hY le_rfl (by omega) fs.middle hC₀
      (fun p hp => ⟨(hT p hp).1, (hT p hp).2.2,
        coprime_of_prime_gt (Int.natAbs_pos.mpr hs0) (hT p hp).1 (hsw_lt.trans_le (sb.w_z.trans (hT p hp).2.1.le)),
        fs.large_primes p hp, hforced p hp⟩)
      (fun d hd => (hU' d hd).1) (hmass W sm true)
    apply (hm'.mono hCm).congr
    intro n _
    change _ = logPrime n * _ * boxValue true w b q (shiftNat n s)
    rw [poly_value hw]
  · intro first
    let sa := shiftNat N s
    let sb_hi := shiftNat (2 * N) s
    have hsa_lo : 3 * N / 4 ≤ sa := by
      have h1 := shiftNat_ge_sub (n := N) (s := s) (by omega)
      omega
    have hsa_lo2 : N / 2 ≤ sa := by omega
    have hsa_hi : sa ≤ 2 * N := shiftNat_le_add.trans (by omega)
    have hsb_le : sb_hi ≤ 2 * N + s.natAbs := shiftNat_le_add
    have hsb_hi : sb_hi ≤ B := hsb_le.trans (by dsimp only [B]; omega)
    have hab : sa ≤ sb_hi := by
      by_cases hs' : 0 ≤ s
      · rw [show sa = N + s.natAbs from shiftNat_eq_add hs', show sb_hi = 2 * N + s.natAbs from shiftNat_eq_add hs']; omega
      · push Not at hs'
        rw [show sa = N - s.natAbs from shiftNat_eq_sub hs', show sb_hi = 2 * N - s.natAbs from shiftNat_eq_sub hs']; omega
    have hsw_ready (X : ℕ) (hXlo : 3 * N / 4 ≤ X) (hXhi : X ≤ 2 * N) :
        (H : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ) ∧ ((2 * X : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤ z ∧
          sw.Ready w X H (q ^ 3) ρ true := by
      have hN2 : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * X)
      have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hBpos : 0 < (B : ℝ) := Nat.cast_pos.mpr (by dsimp only [B]; omega)
      have h2X : ((2 * X : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast (by dsimp only [B]; omega : 2 * X ≤ 2 * B)
      have hH_le : (H : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ) := by
        have h1 := hsw_h B hBN
        have h2 : (N : ℝ) ^ (1 / 32 : ℝ) ≤ (2 : ℝ) ^ (1 / 32 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) hXpos.le]
          exact Real.rpow_le_rpow hNpos.le hN2 (by norm_num)
        have h3 := (mul_le_mul_of_nonneg_left sm.level_hi (by positivity : 0 ≤ (2 : ℝ) ^ (1 / 32 : ℝ))).trans (h1.trans h2)
        exact le_of_mul_le_mul_left h3 (by positivity : 0 < (2 : ℝ) ^ (1 / 32 : ℝ))
      have hz_le : ((2 * X : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤ z := by
        have h1 : ((2 * X : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 / 16 : ℝ) * (B : ℝ) ^ (1 / 16 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) hBpos.le]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) h2X (by norm_num)
        exact h1.trans (hsw_z.trans sc.rough_lo)
      have hD2 : 2 ≤ sw.D := by have := sb.level; have := le_max_right K 3; change 2 ≤ mainLevel B η; omega
      have hDB : sw.D ≤ B := Nat.cast_le.mp ((sc.level_hi.trans
        (Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith only [hη] : 1 / 2 - η ≤ 1))).trans_eq (Real.rpow_one _))
      have hext : ((H * sw.D : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 - 3 * ρ) := by
        have h1 := hsw_ext B hBN
        have h2 : (N : ℝ) ^ (1 / 2 - 3 * ρ) ≤ (2 : ℝ) ^ (1 / 2 - 3 * ρ) * (X : ℝ) ^ (1 / 2 - 3 * ρ) := by
          rw [← Real.mul_rpow (by norm_num) hXpos.le]
          exact Real.rpow_le_rpow hNpos.le hN2 (by linarith only [hρη, hη'])
        have hHD : ((H * sw.D : ℕ) : ℝ) ≤ (B : ℝ) ^ (ℓ + (1 / 2 - η / 2)) := by
          rw [Nat.cast_mul, Real.rpow_add hBpos]
          exact mul_le_mul sm.level_hi
            (sc.level_hi.trans (Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith only [hη])))
            (Nat.cast_nonneg _) (Real.rpow_nonneg hBpos.le _)
        have h3 := (mul_le_mul_of_nonneg_left hHD (by positivity : 0 ≤ (2 : ℝ) ^ (1 / 2 - 3 * ρ))).trans (h1.trans h2)
        exact le_of_mul_le_mul_left h3 (by positivity : 0 < (2 : ℝ) ^ (1 / 2 - 3 * ρ))
      have hpr : ∀ p ∈ (sw.modulus w).primeFactors, p < sw.D ∧ 2 * ((2 * X : ℕ) : ℝ) ^ ρ < (p : ℝ) := by
        intro p hp
        have hf := (sw.factors w p).mp hp
        refine ⟨hf.2.1.trans_le sb.switch_stop, ?_⟩
        have h1 : 2 * ((2 * X : ℕ) : ℝ) ^ ρ ≤ 2 * (2 : ℝ) ^ ρ * (B : ℝ) ^ ρ := by
          rw [mul_assoc, ← Real.mul_rpow (by norm_num) hBpos.le]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h2X hρ.le) (by norm_num)
        exact (h1.trans (hsw_pr.trans sm.lower_power)).trans_lt (Nat.cast_lt.mpr hf.1)
      exact ⟨hH_le, hz_le, ⟨hD2, hext, hpr, fun hf => Bool.noConfusion hf, sw.depth_bound w (q ^ 3) hw (hDB.trans sm.depth)⟩⟩
    have hfb_m : FourierBound (Ioc sa sb_hi) (fun m => (switchCount B z y m first : ℝ) *
        (sw.sw true w (shiftNat m (-s)) - sw.mean true w) * polySum U (coefficients true w b q) (shiftNat m (-s))) M := by
      by_cases h2 : sb_hi ≤ 2 * sa
      · have hr1 := hsw_ready sa hsa_lo hsa_hi
        have h1 := hS₀ sa (hsN.trans hsa_lo2) sb_hi H B z y w s sw true U (coefficients true w b q) first G
          hs0 hsw_lt (by omega) sb.w_z hw fs.mask_pos hab h2 hr1.1 hr1.2.1 hr1.2.2 hU (hcop sw) hG (hcap true)
        exact h1.mono (Fbound hs₁ hks (hsa_hi.trans (by dsimp only [B]; omega)) hG.le (by linarith only [hG, hC₀]))
      · push Not at h2
        have h2a_le : 2 * sa ≤ 2 * N := by
          have hs_neg : s < 0 := by
            by_contra hnn; push Not at hnn
            have h1 : sa = N + s.natAbs := shiftNat_eq_add hnn
            have h2' : sb_hi = 2 * N + s.natAbs := shiftNat_eq_add hnn
            omega
          have h1 : sa = N - s.natAbs := shiftNat_eq_sub hs_neg
          omega
        have hsb_4a : sb_hi ≤ 2 * (2 * sa) := by omega
        have hr1 := hsw_ready sa hsa_lo hsa_hi
        have hr2 := hsw_ready (2 * sa) (by omega) h2a_le
        have h1 := hS₀ sa (hsN.trans hsa_lo2) (2 * sa) H B z y w s sw true U (coefficients true w b q) first G
          hs0 hsw_lt (by omega) sb.w_z hw fs.mask_pos (by omega) le_rfl hr1.1 hr1.2.1 hr1.2.2 hU (hcop sw) hG (hcap true)
        have h2' := hS₀ (2 * sa) (hsN.trans (by omega)) sb_hi H B z y w s sw true U (coefficients true w b q) first G
          hs0 hsw_lt (by omega) sb.w_z hw fs.mask_pos h2.le hsb_4a hr2.1 hr2.2.1 hr2.2.2 hU (hcop sw) hG (hcap true)
        have htot := FourierBound_split_Ioc (by omega : sa ≤ 2 * sa) h2.le h1 h2'
        apply htot.mono
        have hB1 : (sa : ℝ) ^ (1 - s₀) ≤ (B : ℝ) ^ (1 - k) :=
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hsa_hi.trans (by dsimp only [B]; omega))) (sub_nonneg.mpr hs₁.le)).trans
            (Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith only [hks]))
        have hB2 : ((2 * sa : ℕ) : ℝ) ^ (1 - s₀) ≤ (B : ℝ) ^ (1 - k) :=
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (h2a_le.trans (by dsimp only [B]; omega))) (sub_nonneg.mpr hs₁.le)).trans
            (Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith only [hks]))
        have hR0 : 0 ≤ R := by dsimp only [R]; positivity
        dsimp only [M]
        nlinarith only [mul_le_mul_of_nonneg_left hB1 hG.le, mul_le_mul_of_nonneg_left hB2 hG.le, mul_nonneg hC₀.le hR0]
    apply (FourierBound_translate_shift (by omega) hY hfb_m).congr
    intro n hn
    have hgt : s.natAbs < n := by have := (mem_Ioc.mp hn).1; omega
    rw [shiftNat_neg_cancel hgt]
    change _ = (switchCount B z y (shiftNat n s) first : ℝ) * (sw.sw true w n - sw.mean true w) * boxValue true w b q n
    rw [poly_value hw]
  · have hsub : J ⊆ range (bin B + 1) := by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone ((hT p hp).2.2.trans sb.y_B)))
    have hcard : (J.card : ℝ) ≤ (bin B : ℝ) + 1 := by exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
    have hlg := log2_width_s (J := B) (by dsimp only [B]; omega)
    change (bin B : ℝ) ≤ 2 * Real.log B at hlg
    change _ ≤ (9 + 4 * Real.log B) * (2 * G + C) * R
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hcard, hlg]) hM

private def debitS (B z w b K : ℕ) (C δ : ℝ) (s : ℤ) (n : ℕ) : ℝ :=
  (16 * C ^ 3) * Real.log B * errorWeightS w b K s δ n + squaresS B z s n

private def blockRawS (B q b : ℕ) (η τ : ℝ) (s : ℤ) :=
  rawS B (roughCut B η) (smallCut B q) (middleCut B τ) b q
    (mainSieve B η) (switchSieve B η) (fun p => forcedSieve B η (bin p)) s

private def blockCoreS (B q b : ℕ) (η τ : ℝ) (s : ℤ) :=
  extractedS (arcLimit B q) (averagingLength B q) B
    (roughCut B η) (smallCut B q) (middleCut B τ) b q
    (mainSieve B η) (switchSieve B η) (fun p => forcedSieve B η (bin p)) s

private structure CoreBoundsS (N B q b : ℕ) (η τ C δ : ℝ) (s : ℤ) : Prop where
  scalar : Real.log B + modelScalar B q η τ ≤ (5 * C ^ 3) * Real.log B
  switch : ∀ f : ℕ → Prop, |ChenIntegral.switchMean B (roughCut B η) (middleCut B τ) f| ≤ 1
  lower : ∀ n ∈ Ioc N (2 * N), blockRawS B q b η τ s n - squaresS B (roughCut B η) s n ≤ genuineS B (smallCut B q) s n
  approx : ∀ n ∈ Ioc N (2 * N),
    |blockCoreS B q b η τ s n - modelScalar B q η τ * ind (Clean (smallCut B q) n ∧ Clean (smallCut B q) (shiftNat n s))| ≤
      16 * C ^ 3 * Real.log B * errorWeightS (smallCut B q) b q s δ n

private theorem physical_block_shift :
    ∃ Cw c : ℝ, 1 ≤ Cw ∧ 0 < c ∧ ∀ {q : ℕ}, 1 ≤ q → rankTheta q ≤ loss / 32 → rankTheta q ≤ 1 →
      ∃ W₀ : ℕ, ∀ᶠ N : ℕ in atTop, let B := 3 * N; let w := smallCut B q
        ∀ (b W K : ℕ) (η τ C : ℝ) (s : ℤ), W₀ ≤ W → 8 * s.natAbs ≤ N →
          SmallBounds N B q b W → LevelBounds B η τ → SieveBounds N B q K η τ →
          Cw ≤ C → rankError Cw c q ≤ 1 → |canonicalMean B q η τ| ≤ C →
          |(mainSieve B η).mean true w| ≤ C → |(switchSieve B η).mean true w| ≤ C →
          CoreBoundsS N B q b η τ C (rankError Cw c q) s := by
  obtain ⟨Cw, c, hCw, hc, hphys⟩ := physical_windows
  refine ⟨Cw, c, hCw, hc, ?_⟩
  intro q hq hθ hθ₁
  have ht : 0 < rankTheta q := one_div_pos.mpr (Nat.cast_pos.mpr hq)
  obtain ⟨W₀, hh⟩ := hphys ht hθ hθ₁
  have hln := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  have ht7 : Tendsto (fun N : ℕ => 7 * N / 8) atTop atTop :=
    tendsto_atTop.mpr (fun m => (eventually_ge_atTop (2 * m)).mono (fun n hn => by omega))
  have ht9 : Tendsto (fun N : ℕ => 9 * N / 8) atTop atTop :=
    tendsto_atTop.mpr (fun m => (eventually_ge_atTop (2 * m)).mono (fun n hn => by omega))
  let θ := rankTheta q
  let γ := arcExponent q
  have hg : 0 < γ := by dsimp only [γ, arcExponent]; positivity
  have hg_lt : γ < θ / 4 := by dsimp only [γ, arcExponent, θ]; linarith only [ht]
  refine ⟨W₀, ?_⟩
  filter_upwards [ht7.eventually hh, ht9.eventually hh,
    tendsto_triple_nat_s.eventually (hln.eventually_ge_atTop Cw),
    scaled_power_slack_s (a := γ) hg.le hg_lt ((2 : ℝ) ^ (θ / 4)) (by positivity),
    scaled_power_slack_s (a := (1 : ℝ) / 6) (by norm_num) (by norm_num : (1 : ℝ) / 6 < 1 / 4) ((2 : ℝ) ^ (1 / 4 : ℝ)) (by positivity),
    scaled_power_slack_s (a := 1 - 6 * γ) (by dsimp only [γ, arcExponent]; change rankTheta q ≤ 1 at hθ₁; linarith)
      (by linarith only [hg] : 1 - 6 * γ < 1) 8 (by norm_num),
    eventually_ge_atTop (64 : ℕ)]
    with N h7 h9 hhL hQ7 hz7 hH7 hN B w b W K η τ C s hW h8s sm sc sb hCC hδ hA hU hV
  let z := roughCut B η
  let y := middleCut B τ
  let Q := arcLimit B q
  let H := averagingLength B q
  let L := Real.log B
  let P := primeProduct w.primesLE
  let δ := rankError Cw c q
  let A := canonicalMean B q η τ
  let V := (switchSieve B η).mean true w
  let lo := switchedMass B η τ (· < y)
  let hi := switchedMass B η τ (y ≤ ·)
  let f := fun (g : ℕ → Prop) (n : ℕ) => (switchCount B z y n g : ℝ)
  have hB : B = 3 * N := rfl
  have hBN : B ≤ 4 * N := by omega
  have hLw : Cw ≤ L := hhL
  have hw : 2 ≤ w := by have := sm.lower; have := le_max_right W 3; change 2 ≤ smallCut B q; omega
  have hWw : W₀ ≤ w := hW.trans ((le_max_left W 3).trans sm.lower)
  have hC := hCw.trans hCC
  have hC₀ := zero_le_one.trans hC
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hδ₀ : 0 ≤ δ := by dsimp only [δ, rankError]; have := zero_le_one.trans hCw; positivity
  have hrate := rank_error_bound (c := c) hq (zero_le_one.trans hCw) sm.log_ratio
  have hP : 0 ≤ P := zero_le_one.trans (product_one_le _ (fun _ hp => Nat.prime_of_mem_primesLE hp))
  let N₁ := 7 * N / 8
  let N₂ := 9 * N / 8
  have hN1_ge : N / 2 ≤ N₁ := by dsimp only [N₁]; omega
  have hN1_le_N2 : N₁ ≤ N₂ := by dsimp only [N₁, N₂]; omega
  have hN_2N1 : (N : ℝ) ≤ 2 * (N₁ : ℝ) := by exact_mod_cast (by dsimp only [N₁]; omega : N ≤ 2 * N₁)
  have hQ_N1 : (Q : ℝ) ≤ (N₁ : ℝ) ^ (θ / 4) := by
    have h1 : (Q : ℝ) ≤ (B : ℝ) ^ γ := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 := hQ7 B hBN
    have h3 : (N : ℝ) ^ (θ / 4) ≤ (2 : ℝ) ^ (θ / 4) * (N₁ : ℝ) ^ (θ / 4) := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN_2N1 (by positivity)
    have h4 := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ (θ / 4))).trans (h2.trans h3)
    exact le_of_mul_le_mul_left h4 (by positivity : 0 < (2 : ℝ) ^ (θ / 4))
  have hz_N1 : (z : ℝ) ≤ (N₁ : ℝ) ^ (1 / 4 : ℝ) := by
    have h2 := hz7 B hBN
    have h3 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (N₁ : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN_2N1 (by norm_num)
    have h4 := (mul_le_mul_of_nonneg_left sc.rough_hi (by positivity : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ))).trans (h2.trans h3)
    exact le_of_mul_le_mul_left h4 (by positivity : 0 < (2 : ℝ) ^ (1 / 4 : ℝ))
  have hH_N1 : 8 * H ≤ N := by
    have h1 : (H : ℝ) ≤ (B : ℝ) ^ (1 - 6 * γ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 := (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)).trans (hH7 B hBN)
    rw [Real.rpow_one] at h2
    exact_mod_cast h2
  have hwin (m : ℕ) (hm1 : N₁ ≤ m) (hm2 : m ≤ 17 * N / 8 + 1) (g : ℕ → Prop) := by
    by_cases hle : m ≤ 2 * N₁
    · exact h7 B Q H z w y m g hWw (sb.w_z.trans sb.z_B) sm.arc_pos
        (Nat.cast_le.mp (sm.arcB.trans sb.z_min)) sb.z_B hm1 (by omega)
        (by omega) (by omega) (by omega)
        hQ_N1 sb.z_min hz_N1 sm.length_lo
    · exact h9 B Q H z w y m g hWw (sb.w_z.trans sb.z_B) sm.arc_pos
        (Nat.cast_le.mp (sm.arcB.trans sb.z_min)) sb.z_B
        (by dsimp only [N₁] at hle; omega) (by omega)
        (by omega) (by omega) (by omega)
        (hQ_N1.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hN1_le_N2) (by positivity)))
        sb.z_min (hz_N1.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hN1_le_N2) (by norm_num)))
        sm.length_lo
  have hCL : P ≤ C * L := (hwin N (by dsimp only [N₁]; omega) (by omega) (fun _ => True)).2.2.1.trans
    (mul_le_mul_of_nonneg_right hCC hL)
  have hμ (g : ℕ → Prop) : 0 ≤ ChenIntegral.switchMean B z y g ∧ |switchedMass B η τ g| ≤ C := by
    have hh := hwin N (by dsimp only [N₁]; omega) (by omega) g
    exact ⟨hh.1, (abs_of_nonneg (mul_nonneg hL hh.1)).le.trans (hh.2.1.trans hCC)⟩
  have hlo : |lo| ≤ C := (hμ (· < y)).2
  have hhi : |hi| ≤ C := (hμ (y ≤ ·)).2
  have hcoeff : |mainCoefficient A V lo hi| ≤ 3 * C ^ 2 := by
    have h₁ : |lo / 2 + hi| ≤ C / 2 + C :=
      (abs_add_le ..).trans (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact add_le_add (div_le_div_of_nonneg_right hlo (by norm_num)) hhi)
    have h₂ := mul_le_mul hV h₁ (abs_nonneg _) hC₀
    apply (abs_sub ..).trans
    rw [abs_mul]
    nlinarith only [hA, h₂, mul_nonneg hC₀ (sub_nonneg.mpr hC)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh := mul_le_mul hCL hcoeff (abs_nonneg _) (mul_nonneg hC₀ hL)
    have hm : P * mainCoefficient A V lo hi ≤ P * |mainCoefficient A V lo hi| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hP
    change L + P * mainCoefficient A V lo hi ≤ 5 * C ^ 3 * L
    nlinarith only [hm, hh, mul_le_mul_of_nonneg_right (one_le_pow₀ hC (n := 3)) hL, hL]
  · intro g
    have hh := hwin N (by dsimp only [N₁]; omega) (by omega) g
    rw [abs_of_nonneg hh.1]
    have hL₀ : 0 < L := zero_lt_one.trans_le (hCw.trans hLw)
    apply le_of_mul_le_mul_left (a := L) _ hL₀
    rw [mul_one]
    exact hh.2.1.trans hLw
  · intro n hn
    obtain ⟨hn₀, hn'⟩ := mem_Ioc.mp hn
    have hD : 2 ≤ mainLevel B η := by have := sb.level; have := le_max_right K 3; omega
    have hshB : shiftNat n s ≤ B := shiftNat_le_add.trans (by omega)
    exact raw_lower_s b q _ _ _ hw sb.w_z sb.y_pos (by omega) (sm.before.trans_lt hn₀) (by omega)
      (by omega) hshB sc.switches ⟨sc.stop_eq, hD, sb.main_stop⟩ ⟨sb.switchN.trans hn₀.le, hD, sb.switch_stop⟩
      (fun p hp => ⟨(sb.forced p hp).2.2.2.1, (show 2 ≤ max K 3 by have := le_max_right K 3; omega).trans (sb.forced p hp).1,
        (sb.forced p hp).2.2.2.2.1⟩)
  · intro n hn
    obtain ⟨hn₀, hn'⟩ := mem_Ioc.mp hn
    have hp := (hwin n (by dsimp only [N₁]; omega) (by omega) (fun _ => True)).2.2.2.1
    have hsh_lo : N₁ ≤ shiftNat n s := by
      have h1 := shiftNat_ge_sub (n := n) (s := s) (by omega)
      dsimp only [N₁]; omega
    have hsh_hi : shiftNat n s ≤ 17 * N / 8 + 1 := shiftNat_le_add.trans (by omega)
    have hsw (g : ℕ → Prop) := (hwin (shiftNat n s) hsh_lo hsh_hi g).2.2.2.2
    have htol (m : ℕ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hL) (sq_nonneg (m.divisors.card : ℝ))
    exact core_estimate_s hw (by omega) b q A ((mainSieve B η).mean true w) V lo hi P L C δ
      (logPrime n - modelResidual Q H w 1 logPrime n)
      (L * (f (· < y) (shiftNat n s) - modelResidual Q H w (ChenIntegral.switchMean B z y (· < y)) (f (· < y)) (shiftNat n s)))
      (L * (f (y ≤ ·) (shiftNat n s) - modelResidual Q H w (ChenIntegral.switchMean B z y (y ≤ ·)) (f (y ≤ ·)) (shiftNat n s)))
      hC hL hP hCL hδ₀ hδ hA hU hV hlo hhi (hp.trans (htol n))
      ((hsw (· < y)).trans (htol (shiftNat n s))) ((hsw (y ≤ ·)).trans (htol (shiftNat n s)))

private theorem block_fourier_shift {q b : ℕ} {η τ k C : ℝ} (hk : 0 < k) (hk' : k < 1) (hC : 1 ≤ C)
    (hg : 0 < arcExponent q) (hg' : arcExponent q ≤ 1 / 128) (hα : 0 < rankAlpha q) (ha : rankAlpha q ≤ 1 / 32) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 4 ∧ ∀ᶠ N : ℕ in atTop, let B := 3 * N; let w := smallCut B q
      let z := roughCut B η; let y := middleCut B τ; let a := mainSieve B η; let sw := switchSieve B η
      let r := fun p => forcedSieve B η (bin p)
      ∀ (W K : ℕ) (δ : ℝ) (s : ℤ), 4 * s.natAbs ≤ N →
        SmallBounds N B q b W → SieveBounds N B q K η τ → CoreBoundsS N B q b η τ C δ s →
        |canonicalMean B q η τ| ≤ C → |a.mean true w| ≤ C → |sw.mean true w| ≤ C →
        FourierBound (Ioc N (2 * N)) (fun n => rawS B z w y b q a sw r s n - averagedS B z w y b q a sw r s n)
          ((9 + 4 * Real.log B) * (2 * width w + C) * (B : ℝ) ^ (1 - k)) →
        FourierBound (Ioc N (2 * N)) (fun n => blockRawS B q b η τ s n - blockCoreS B q b η τ s n) ((N : ℝ) ^ (1 - h)) := by
  obtain ⟨v, hv, hv', hh⟩ := residual_boxes_shift' hg hg' hα ha
  let k₀ := min k v
  have h₀ : 0 < k₀ := lt_min hk hv
  have h₁ : k₀ < 1 := (min_le_left ..).trans_lt hk'
  let e := k₀ / 16
  have he : 0 < e := by dsimp only [e]; positivity
  have hlim := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  refine ⟨k₀ / 4, by positivity, by linarith only [h₁], ?_⟩
  filter_upwards [tendsto_triple_nat_s.eventually hh, tendsto_triple_nat_s.eventually (small_heights_s he),
    tendsto_triple_nat_s.eventually (hlim.eventually_ge_atTop C),
    scaled_power_slack_s (a := 4 * e + (1 - k₀)) (by linarith only [he, h₁])
      (by dsimp only [e]; linarith only [h₀] : 4 * e + (1 - k₀) < 1 - k₀ / 4) 64 (by norm_num),
    eventually_ge_atTop (16 : ℕ)] with N hres hsize hcR hsave hN B w z y a sw r W K δ s h4s sm sb core hA hU hV hrow
  let R := (B : ℝ) ^ e
  let Z := (B : ℝ) ^ (1 - k₀)
  let L := Real.log B
  let G := width w
  have hB : B = 3 * N := rfl
  have hBN : B ≤ 4 * N := by omega
  have hx : 1 ≤ (B : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hR : 1 ≤ R := hsize.1
  have hR₀ := zero_le_one.trans hR
  have hC₀ := zero_le_one.trans hC
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hLR : L ≤ R := hsize.2.1
  have hCR : C ≤ R := hcR
  have hw : 2 ≤ w := by have := sm.lower; have := le_max_right W 3; change 2 ≤ smallCut B q; omega
  have hG : 0 ≤ G := by dsimp [G, width]; positivity
  have hGR : G ≤ R := hsize.2.2.1 w (by omega) (sb.w_z.trans sb.z_B)
  have hYsB : shiftNat (2 * N) s ≤ B := shiftNat_le_add.trans (by omega)
  have hp := hres N (2 * N) z y w b q s (by omega) (by omega) hYsB (by omega) hw sb.z_min sm.lower_power
    sm.residual_level sm.joint_level
  have hav := averaged_to_extracted_s (arcLimit B q) (averagingLength B q) B z w y b q N (2 * N) a sw r s
    (M := G ^ 2 * (B : ℝ) ^ (1 - v)) (by positivity) hL hC₀ hA hU hV hp.1 (fun g => hp.2 g _ (core.switch g))
  have hZ : 0 ≤ Z := Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hpwr : (B : ℝ) ^ (1 - k) ≤ Z := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left ..) 1)
  have hpws : (B : ℝ) ^ (1 - v) ≤ Z := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_right ..) 1)
  have hr : (9 + 4 * L) * (2 * G + C) ≤ 39 * R ^ 2 := by
    have h := mul_le_mul (show 9 + 4 * L ≤ 13 * R by linarith only [hLR, hR])
      (show 2 * G + C ≤ 3 * R by linarith only [hGR, hCR]) (by positivity) (by positivity)
    linarith only [h]
  have hs : C * (4 + 2 * L) * G ^ 2 ≤ 6 * R ^ 4 := by
    have h := mul_le_mul (mul_le_mul hCR (show 4 + 2 * L ≤ 6 * R by linarith only [hLR, hR]) (by positivity) hR₀)
      (pow_le_pow_left₀ hG hGR 2) (sq_nonneg G) (by positivity)
    linarith only [h]
  apply ((hrow.add hav).mono _).congr
  · intro n _
    dsimp only [blockRawS, blockCoreS, a, sw, r, z, y, w]
    ring
  · have h₂ := mul_le_mul hr hpwr (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    have h₃ := mul_le_mul hs hpws (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    change (9 + 4 * L) * (2 * G + C) * (B : ℝ) ^ (1 - k) + C * (4 + 2 * L) * (G ^ 2 * (B : ℝ) ^ (1 - v)) ≤ _
    have h₄ : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
    have hstep : (9 + 4 * L) * (2 * G + C) * (B : ℝ) ^ (1 - k) + C * (4 + 2 * L) * (G ^ 2 * (B : ℝ) ^ (1 - v)) ≤ 64 * R ^ 4 * Z := by
      linarith only [h₂, h₃, mul_le_mul_of_nonneg_right h₄ hZ, mul_nonneg (pow_nonneg hR₀ 4) hZ]
    apply hstep.trans
    have heq : R ^ 4 * Z = (B : ℝ) ^ (4 * e + (1 - k₀)) := by
      dsimp only [R, Z]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg B), ← Real.rpow_add (zero_lt_one.trans_le hx)]
      congr 1; push_cast; ring
    rw [mul_assoc, heq]
    exact hsave B hBN

private theorem envelope_cap_s {w n : ℕ} (hw : 2 ≤ w) (hn : 0 < n) (b K : ℕ) :
    envelope w b K n ≤ width w * (n.divisors.card : ℝ) := by
  have hh := weight_cap hw (deg (z := w) b K) hn
  have he (j : Index w) : |upper w b K n - weight (raised b K j) n| ≤ 2 * (n.divisors.card : ℝ) :=
    (abs_sub _ _).trans ((add_le_add hh (weight_cap hw (raised b K j) hn)).trans_eq (by ring))
  apply (add_le_add hh (sum_le_sum (fun j _ => he j))).trans_eq
  simp [width, Index]; ring

private theorem medium_card_s (z y n : ℕ) (hn : 0 < n) : (∑ p ∈ medium z y, ind (p ∣ n)) ≤ n.divisors.card := by
  let T := (medium z y).filter (fun p => p ∣ n)
  have he : (∑ p ∈ medium z y, ind (p ∣ n)) = (T.card : ℝ) := by
    rw [← show (∑ _p ∈ T, (1 : ℝ)) = (T.card : ℝ) by simp]
    rw [show T = (medium z y).filter (fun p => p ∣ n) from rfl, sum_filter]
    apply sum_congr rfl; intro p _
    by_cases h : p ∣ n <;> simp [ind, h]
  have hs : T ⊆ n.divisors := fun p hp => Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2, hn.ne'⟩
  exact he.le.trans (Nat.cast_le.mpr (card_le_card hs))

private theorem logprime_cap_s {n B : ℕ} (hn : 0 < n) (hB : n ≤ B) : |logPrime n| ≤ Real.log B := by
  have h := Real.log_nonneg (Nat.one_le_cast.mpr hn : 1 ≤ (n : ℝ))
  have h' := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hB)
  by_cases hh : n.Prime <;> simp [logPrime, hh, abs_of_nonneg h, h', h.trans h']

private theorem rawS_cap {B z w y n : ℕ} {s : ℤ} (hw : 2 ≤ w) (hn : 0 < n) (hnB : n ≤ B)
    (hsn : s.natAbs + 1 < n) (b K : ℕ) (a sw : Row) (t : ℕ → Row)
    {R : ℝ} (hR : 1 ≤ R) (hL : Real.log B ≤ R) (hW : width w ≤ R)
    (h₁ : (n.divisors.card : ℝ) ≤ R) (h₂ : ((shiftNat n s).divisors.card : ℝ) ≤ R) :
    |rawS B z w y b K a sw t s n| ≤ 8 * R ^ 5 := by
  have hR₀ := zero_le_one.trans hR
  have hm2 : 2 ≤ shiftNat n s := by have := shiftNat_gt_one hsn; unfold shiftNat; omega
  have hm0 : 0 < shiftNat n s := by omega
  have hp := (logprime_cap_s hn hnB).trans hL
  have ue : |upper w b K (shiftNat n s)| ≤ R := (weight_cap hw (deg (z := w) b K) hm0).trans h₂
  have un : |upper w b K n| ≤ R := (weight_cap hw (deg (z := w) b K) hn).trans h₁
  have le' := ((envelope_bounds w b K (shiftNat n s)).2.trans (envelope_cap_s hw hm0 b K)).trans
    (mul_le_mul hW h₂ (Nat.cast_nonneg _) hR₀)
  have hrow_cap (r : Row) (u : Bool) : |rowShiftS r u w s n| ≤ ((shiftNat n s).divisors.card : ℝ) := by
    have hm' : 0 < shiftNat n s - 2 ∨ shiftNat n s = 2 := by omega
    rcases hm' with hpos | heq2
    · simpa only [rowShiftS, Nat.sub_add_cancel hm2] using (r.cap u w (shiftNat n s - 2) hpos).1
    · unfold rowShiftS Row.shift realShift
      rw [Nat.sub_add_cancel hm2]
      let S := (Icc 1 r.D).filter (fun d => (2 : ℕ).Coprime d ∧ d ∣ shiftNat n s)
      have hsub : S ⊆ (shiftNat n s).divisors := fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2.2, hm0.ne'⟩
      have hsum : (∑ d ∈ S, |rosser u (r.modulus w) r.D d|) ≤ (S.card : ℝ) := by
        calc _ ≤ ∑ _d ∈ S, (1 : ℝ) := sum_le_sum (fun d _ => by
              have := rosser_norm_c u (r.modulus w) r.D d
              simpa only [Complex.norm_real, Real.norm_eq_abs] using this)
          _ = _ := by simp
      exact (abs_sum_le_sum_abs ..).trans (hsum.trans (Nat.cast_le.mpr (card_le_card hsub)))
  have hmain : |mainRowS a w b K s n| ≤ R * R + (R * R + R) * R := by
    unfold mainRowS
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ue ((hrow_cap a false).trans h₂) (abs_nonneg _) hR₀)
      (mul_le_mul ((abs_sub ..).trans (add_le_add le' ue)) ((hrow_cap a true).trans h₂) (abs_nonneg _) (by positivity))
  have hforced (p : ℕ) : |forcedRowS (t p) w b K s n| ≤ R * R := by
    rw [forcedRowS, abs_mul]; exact mul_le_mul ue ((hrow_cap (t p) true).trans h₂) (abs_nonneg _) hR₀
  have hf : |∑ p ∈ medium z y, ind (p ∣ shiftNat n s) * forcedRowS (t p) w b K s n| ≤ R ^ 3 := by
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ p ∈ medium z y, ind (p ∣ shiftNat n s) * (R * R) :=
          sum_le_sum (fun p _ => by rw [abs_mul, abs_of_nonneg (ind_nonneg_s _)]; exact mul_le_mul_of_nonneg_left (hforced p) (ind_nonneg_s _))
      _ ≤ R ^ 3 := by
          rw [← sum_mul]
          exact (mul_le_mul_of_nonneg_right ((medium_card_s z y (shiftNat n s) hm0).trans h₂) (mul_nonneg hR₀ hR₀)).trans_eq (by ring)
  have hs : |switchRow sw w b K n| ≤ R * R := by
    rw [switchRow, abs_mul]; exact mul_le_mul un ((sw.cap true w n hn).2.trans h₁) (abs_nonneg _) hR₀
  have hc1 : (switchCount B z y (shiftNat n s) (· < y) : ℝ) ≤ R :=
    (Nat.cast_le.mpr (card_filter_le ..)).trans h₂
  have hc2 : (switchCount B z y (shiftNat n s) (y ≤ ·) : ℝ) ≤ R :=
    (Nat.cast_le.mpr (card_filter_le ..)).trans h₂
  have hc : |(switchCount B z y (shiftNat n s) (· < y) : ℝ) / 2 + (switchCount B z y (shiftNat n s) (y ≤ ·) : ℝ)| ≤ 2 * R := by
    have hnn : 0 ≤ (switchCount B z y (shiftNat n s) (· < y) : ℝ) / 2 + (switchCount B z y (shiftNat n s) (y ≤ ·) : ℝ) := by positivity
    rw [abs_of_nonneg hnn]; linarith only [hc1, hc2, hR₀]
  unfold rawS
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul, abs_mul]
  have hdiff : |mainRowS a w b K s n - (∑ p ∈ medium z y, ind (p ∣ shiftNat n s) * forcedRowS (t p) w b K s n) / 2| ≤
      (R * R + (R * R + R) * R) + R ^ 3 / 2 :=
    (abs_sub ..).trans (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact add_le_add hmain (div_le_div_of_nonneg_right hf (by norm_num)))
  have hL_abs : |Real.log B| ≤ R := (abs_of_nonneg (Real.log_natCast_nonneg B)).le.trans hL
  apply (add_le_add (mul_le_mul hp hdiff (abs_nonneg _) hR₀)
    (mul_le_mul (mul_le_mul hL_abs hc (abs_nonneg _) hR₀) hs (abs_nonneg _) (by positivity))).trans
  have hpow (k : ℕ) (hk : k ≤ 5) := pow_le_pow_right₀ hR hk
  nlinarith only [hpow 3 (by decide), hpow 4 (by decide), pow_nonneg hR₀ 5]

private theorem error_cap_s {w n : ℕ} {s : ℤ} (hw : 2 ≤ w) (hn : 0 < n) (hsn : s.natAbs < n) (b q : ℕ)
    {δ R : ℝ} (_hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 1 ≤ R) (hW : width w ≤ R)
    (h₁ : (n.divisors.card : ℝ) ≤ R) (h₂ : ((shiftNat n s).divisors.card : ℝ) ≤ R) :
    errorWeightS w b q s δ n ≤ R ^ 8 := by
  have hR₀ := zero_le_one.trans hR
  have ht : toleranceS w s n δ ≤ 1 := by unfold toleranceS; split_ifs <;> first | exact hδ' | exact le_rfl
  have e₁ := (envelope_cap_s hw hn b q).trans (mul_le_mul hW h₁ (Nat.cast_nonneg _) hR₀)
  have e₂ := (envelope_cap_s hw (shiftNat_pos hsn) b q).trans (mul_le_mul hW h₂ (Nat.cast_nonneg _) hR₀)
  have hE := mul_le_mul e₁ e₂ (envelope_nonneg_local ..) (mul_nonneg hR₀ hR₀)
  have hD := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2) (sq_nonneg _) (sq_nonneg R)
  have hEE : 0 ≤ pairEnvelopeS w b q s n := mul_nonneg (envelope_nonneg_local ..) (envelope_nonneg_local ..)
  have hD₀ : 0 ≤ (n.divisors.card : ℝ) ^ 2 * ((shiftNat n s).divisors.card : ℝ) ^ 2 := by positivity
  have hh := mul_le_mul ((mul_le_mul_of_nonneg_right ht hEE).trans ((one_mul _).le.trans hE)) hD hD₀ (by positivity)
  change toleranceS w s n δ * pairEnvelopeS w b q s n * divisorMomentS 2 s n ≤ R ^ 8
  exact hh.trans_eq (by ring)

private theorem genuineS_bounds {B : ℕ} (hL : 0 ≤ Real.log B) (w : ℕ) (s : ℤ) (n : ℕ) :
    0 ≤ genuineS B w s n ∧ genuineS B w s n ≤ Real.log B :=
  ⟨mul_nonneg hL (ind_nonneg_s _), (mul_le_mul_of_nonneg_left (ind_le_one_s _) hL).trans_eq (mul_one _)⟩

private theorem genuineS_support {B w : ℕ} {s : ℤ} {n : ℕ} (h : genuineS B w s n ≠ 0) :
    3 < n ∧ n.Prime ∧ 1 < (n : ℤ) + s ∧ (shiftNat n s).primeFactorsList.length ≤ 2 ∧
      Clean w n ∧ Clean w (shiftNat n s) := by
  by_contra hh
  exact h (by simp [genuineS, ind, hh])

private theorem block_energy_shift {η τ e C δ : ℝ} {b q : ℕ} (he : 0 < e) (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, let B := 3 * N; let w := smallCut B q; let m := modelScalar B q η τ
      ∀ (W : ℕ) (s : ℤ), 4 * s.natAbs ≤ N → SmallBounds N B q b W → 0 ≤ m → CoreBoundsS N B q b η τ C δ s →
        ∀ n ∈ Ioc N (2 * N),
          |blockRawS B q b η τ s n - blockCoreS B q b η τ s n| ≤ (N : ℝ) ^ e ∧
            |onBlock N (genuineS B w s) n| ≤ (N : ℝ) ^ e ∧
            |m * roughWeightS N w s n| ≤ (N : ℝ) ^ e := by
  let d := e / 32
  have hd : 0 < d := by dsimp only [d]; positivity
  let G := 5 * C ^ 3
  let F := 8 + G + 16 * C ^ 3
  have hC₀ := zero_le_one.trans hC
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  filter_upwards [tendsto_triple_nat_s.eventually (small_heights_s hd),
    scaled_power_slack_s (a := d * 9) (by positivity) (by dsimp only [d]; linarith only [he] : d * 9 < e) F hF,
    eventually_ge_atTop (16 : ℕ)] with N hh hsave hN B w m W s h4s sm hm hc n hn
  let R := (B : ℝ) ^ d
  let L := Real.log B
  have hB : B = 3 * N := rfl
  have hBN : B ≤ 4 * N := by omega
  obtain ⟨hn₀, hn'⟩ := mem_Ioc.mp hn
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hLR : L ≤ R := hh.2.1
  have hR : 1 ≤ R := hh.1
  have hR₀ := zero_le_one.trans hR
  have hw : 2 ≤ w := by have := sm.lower; have := le_max_right W 3; change 2 ≤ smallCut B q; omega
  have hW := hh.2.2.1 w (by omega) (sm.before.trans (by omega : N ≤ B))
  have hsn1 : s.natAbs + 1 < n := by omega
  have hsh_pos : 1 ≤ shiftNat n s := shiftNat_pos (by omega)
  have hsh_le : shiftNat n s ≤ B := shiftNat_le_add.trans (by omega)
  have hn₁ := hh.2.2.2 n (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hn₂ := hh.2.2.2 (shiftNat n s) (mem_Icc.mpr ⟨hsh_pos, hsh_le⟩)
  have hraw : |blockRawS B q b η τ s n| ≤ 8 * R ^ 5 := rawS_cap hw (by omega) (by omega) hsn1 b q _ _ _ hR hLR hW hn₁ hn₂
  have hmR : m ≤ G * R := (show m ≤ G * L by linarith only [hc.scalar, hL]).trans (mul_le_mul_of_nonneg_left hLR hG)
  have hmod : |m * ind (Clean w n ∧ Clean w (shiftNat n s))| ≤ G * R := by
    rw [abs_mul, abs_of_nonneg hm]
    exact ((mul_le_mul_of_nonneg_left (ind_abs_s _) hm).trans_eq (mul_one _)).trans hmR
  have haux := (hc.approx n hn).trans (mul_le_mul (mul_le_mul_of_nonneg_left hLR (by positivity : 0 ≤ 16 * C ^ 3))
    (error_cap_s hw (by omega) (by omega) b q hδ hδ' hR hW hn₁ hn₂) (errorWeightS_nonneg hδ ..) (by positivity))
  have hcore : |blockCoreS B q b η τ s n| ≤ 16 * C ^ 3 * R * R ^ 8 + G * R := by
    have h := abs_add_le (blockCoreS B q b η τ s n - m * ind (Clean w n ∧ Clean w (shiftNat n s)))
      (m * ind (Clean w n ∧ Clean w (shiftNat n s)))
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add haux hmod)
  have hs : F * R ^ 9 ≤ (N : ℝ) ^ e := by
    have h := hsave B hBN
    dsimp only [R]; rw [← Real.rpow_mul_natCast (Nat.cast_nonneg B)]
    exact h
  have hr₁ : R ≤ R ^ 9 := (pow_one R).ge.trans (pow_le_pow_right₀ hR (by decide))
  have hr₅ := pow_le_pow_right₀ hR (show 5 ≤ 9 by decide)
  have hs₁ := mul_le_mul_of_nonneg_left hr₁ hG
  have hgen := genuineS_bounds hL w s n
  have hrw := roughWeightS_bounds N w s n
  refine ⟨?_, ?_, ?_⟩
  · apply (abs_sub ..).trans ((add_le_add hraw hcore).trans (le_trans _ hs))
    dsimp only [F]; nlinarith only [hr₅, hs₁]
  · rw [onBlock, if_pos hn, abs_of_nonneg hgen.1]
    apply (hgen.2.trans hLR).trans (le_trans _ hs)
    dsimp only [F]; nlinarith only [hr₁, hs₁, pow_nonneg hR₀ 9, mul_nonneg (pow_nonneg hC₀ 3) (pow_nonneg hR₀ 9)]
  · rw [abs_mul, abs_of_nonneg hm, abs_of_nonneg hrw.1]
    apply ((mul_le_mul_of_nonneg_left hrw.2 hm).trans_eq (mul_one _)).trans (hmR.trans (le_trans _ hs))
    dsimp only [F]; nlinarith only [hs₁, pow_nonneg hR₀ 9, mul_nonneg (pow_nonneg hC₀ 3) (pow_nonneg hR₀ 9)]

private theorem lower_on_block_s (N B z w b K : ℕ) (C δ A V μ₁ μ₂ P : ℝ) (s : ℤ) (f g : ℕ → ℝ)
    (hraw : ∀ n ∈ Ioc N (2 * N), f n - squaresS B z s n ≤ genuineS B w s n)
    (hcore : ∀ n ∈ Ioc N (2 * N), |g n - modelS w s n P A V μ₁ μ₂| ≤ 16 * C ^ 3 * Real.log B * errorWeightS w b K s δ n)
    (n : ℕ) :
    (P * mainCoefficient A V μ₁ μ₂) * roughWeightS N w s n + onBlock N (fun a => f a - g a) n -
      onBlock N (debitS B z w b K C δ s) n ≤ onBlock N (genuineS B w s) n := by
  by_cases hn : n ∈ Ioc N (2 * N)
  · simp only [roughWeightS, onBlock, if_pos hn, debitS]
    have hh := (abs_le.mp (hcore n hn)).1
    unfold modelS at hh
    linarith only [hh, hraw n hn]
  · simp [roughWeightS, onBlock, hn]

private theorem squares_total_s {A : Finset ℕ} {B z : ℕ} {s : ℤ} (hz : 0 < z)
    (hsA : ∀ n ∈ A, s.natAbs < n) (hB : ∀ n ∈ A, shiftNat n s ≤ B) (hL : 0 ≤ Real.log B) :
    (∑ n ∈ A, squaresS B z s n) ≤ Real.log B * ((B / z : ℕ) : ℝ) := by
  let T := A.filter (fun n => Rough z (shiftNat n s) ∧ ¬Squarefree (shiftNat n s))
  let U := (Icc 1 B).filter (fun m => Rough z m ∧ ¬Squarefree m)
  have hs_sub : T.image (fun n => shiftNat n s) ⊆ U := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hnA, hh⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨shiftNat_pos (hsA n hnA), hB n hnA⟩, hh⟩
  have hinj : Set.InjOn (fun n => shiftNat n s) (T : Set ℕ) := fun n₁ h₁ n₂ h₂ heq =>
    shiftNat_inj (hsA n₁ (mem_filter.mp h₁).1) (hsA n₂ (mem_filter.mp h₂).1) heq
  have hcard : T.card ≤ B / z := by
    have h := card_le_card hs_sub
    rw [card_image_of_injOn hinj] at h
    exact h.trans (rough_square_loss B z hz)
  have he : (∑ n ∈ A, squaresS B z s n) = Real.log B * T.card := by
    calc _ = ∑ n ∈ A, Real.log B * ind (Rough z (shiftNat n s) ∧ ¬Squarefree (shiftNat n s)) := rfl
      _ = _ := by
        rw [← mul_sum]; congr 1
        trans ∑ _n ∈ T, (1 : ℝ)
        · rw [show T = A.filter (fun n => Rough z (shiftNat n s) ∧ ¬Squarefree (shiftNat n s)) from rfl, sum_filter]
          apply sum_congr rfl; intro n _
          by_cases hh : Rough z (shiftNat n s) ∧ ¬Squarefree (shiftNat n s) <;> simp [ind, hh]
        · simp
  exact he.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hL)

private theorem debit_pair_shift (N B T z w b K : ℕ) (C δ G : ℝ) (h k : ℤ) (g : ℕ → ℝ)
    (hhN : h.natAbs < N) (hkN : k.natAbs < N) (hB : 2 * N + h.natAbs ≤ B)
    (hz : 0 < z) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hL : 0 ≤ Real.log B)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ G)
    (hs : ∀ n, g n ≠ 0 → n ∈ Ioc N (2 * N) ∧ Clean w n ∧ Clean w (shiftNat n k)) :
    pairValue T (onBlock N (debitS B z w b K C δ h)) g ≤
      G * ((16 * C ^ 3) * Real.log B * (∑ n ∈ partnersS B T w h k, errorWeightS w b K h δ n) +
        Real.log B * ((B / z : ℕ) : ℝ)) := by
  let S := range (T + 1)
  let A := S.filter (fun n => n ∈ Ioc N (2 * N) ∧ g (T - n) ≠ 0)
  let V := 16 * C ^ 3 * Real.log B
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hG : 0 ≤ G := (hg 0).1.trans (hg 0).2
  have he : pairValue T (onBlock N (debitS B z w b K C δ h)) g = ∑ n ∈ A, debitS B z w b K C δ h n * g (T - n) := by
    unfold pairValue
    rw [show A = S.filter (fun n => n ∈ Ioc N (2 * N) ∧ g (T - n) ≠ 0) from rfl, sum_filter]
    apply sum_congr rfl; intro n _
    by_cases hn : n ∈ Ioc N (2 * N) <;> by_cases h0 : g (T - n) = 0 <;> simp [onBlock, hn, h0]
  rw [he]
  have hA : A ⊆ partnersS B T w h k := by
    intro n hn
    obtain ⟨hnS, hi, hg'⟩ := mem_filter.mp hn
    have h₁ := mem_range.mp hnS
    have h₂ := mem_Ioc.mp hi
    obtain ⟨hTnI, hcl1, hcl2⟩ := hs (T - n) hg'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩,
      hhN.trans h₂.1, hkN.trans (mem_Ioc.mp hTnI).1, hcl1, hcl2⟩
  have h₁ (n : ℕ) : 0 ≤ debitS B z w b K C δ h n := by
    exact add_nonneg (mul_nonneg hV (errorWeightS_nonneg hδ ..)) (mul_nonneg hL (ind_nonneg_s _))
  apply (sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hg (T - n)).2 (h₁ n))).trans
  rw [← sum_mul, mul_comm _ G]
  apply mul_le_mul_of_nonneg_left _ hG
  simp only [debitS, sum_add_distrib, ← mul_sum]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hA (fun n _ _ => errorWeightS_nonneg hδ ..)) hV
  · exact squares_total_s hz (fun n hn => hhN.trans (mem_Ioc.mp (mem_filter.mp hn).2.1).1)
      (fun n hn => shiftNat_le_add.trans (by have := (mem_Ioc.mp (mem_filter.mp hn).2.1).2; omega)) hL

private theorem square_density_shift {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ (T z w : ℕ) (h k : ℤ), okShift T h k → w ≤ B → (B : ℝ) ^ (1 / 16 : ℝ) ≤ z →
      ((B / z : ℕ) : ℝ) ≤ ε * (B : ℝ) * density (forbiddenPair T h k) w := by
  obtain ⟨c, hc, hV⟩ := euler_subpower (by norm_num : (0 : ℝ) < 1 / 32)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (1 / (ε * c)), eventually_ge_atTop (2 : ℕ)] with B hbig hB T z w h k hok hw hz
  have hx : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdens := hV (forbiddenPair T h k) B w hB hw (admissible_pair hok)
  rw [primes_eq] at hdens
  change c * (B : ℝ) ^ (-(1 / 32 : ℝ)) ≤ density (forbiddenPair T h k) w at hdens
  change 1 / (ε * c) ≤ (B : ℝ) ^ (1 / 32 : ℝ) at hbig
  have h₁ := (div_le_iff₀ (mul_pos hε hc)).mp hbig
  have hmass : 1 ≤ (ε * c) * ((B : ℝ) ^ (1 / 16 : ℝ) * (B : ℝ) ^ (-(1 / 32 : ℝ))) := by
    rw [← Real.rpow_add hx]; norm_num at h₁ ⊢; linarith only [h₁]
  have hcost := (Nat.cast_div_le (α := ℝ) (m := B) (n := z)).trans
    (div_le_div_of_nonneg_left hx.le (Real.rpow_pos_of_pos hx _) hz)
  apply hcost.trans
  have hpos := Real.rpow_pos_of_pos hx (1 / 16 : ℝ)
  apply le_trans _ (mul_le_mul_of_nonneg_left hdens (mul_nonneg hε.le hx.le))
  rw [div_le_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left hmass hx.le]

private theorem gain_power_shift {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ (T w : ℕ) (h k : ℤ), okShift T h k → w ≤ B →
      (B : ℝ) ^ (1 - ε) ≤ a ^ 2 / 128 * (Real.log B) ^ 2 * B * density (forbiddenPair T h k) w := by
  obtain ⟨c, hc, hV⟩ := euler_subpower (half_pos he)
  have ht := (tendsto_rpow_atTop (half_pos he)).comp (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (128 / (a ^ 2 * c)), hlog.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)]
    with B hbig hL hB T w h k hok hw
  have hx : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdens := hV (forbiddenPair T h k) B w hB hw (admissible_pair hok)
  rw [primes_eq] at hdens
  change c * (B : ℝ) ^ (-(ε / 2)) ≤ density (forbiddenPair T h k) w at hdens
  change 128 / (a ^ 2 * c) ≤ (B : ℝ) ^ (ε / 2) at hbig
  change 1 ≤ Real.log (B : ℝ) at hL
  have h₁ := (div_le_iff₀ (mul_pos (sq_pos_of_pos ha) hc)).mp hbig
  have h₂ : 1 ≤ a ^ 2 / 128 * c * (B : ℝ) ^ (ε / 2) := by linarith only [h₁]
  have h₃ := one_le_pow₀ hL (n := 2)
  apply le_trans _ (mul_le_mul_of_nonneg_left hdens (by positivity))
  calc
    _ ≤ (B : ℝ) ^ (1 - ε) * (a ^ 2 / 128 * c * (B : ℝ) ^ (ε / 2)) := le_mul_of_one_le_right (Real.rpow_nonneg hx.le _) h₂
    _ = a ^ 2 / 128 * (B : ℝ) * (c * (B : ℝ) ^ (-(ε / 2))) := by
      have h₄ : (B : ℝ) ^ (1 - ε) * (B : ℝ) ^ (ε / 2) = (B : ℝ) * (B : ℝ) ^ (-(ε / 2)) := by
        calc _ = (B : ℝ) ^ ((1 : ℝ) + (-(ε / 2))) := by rw [← Real.rpow_add hx]; congr 1; ring
          _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
      linear_combination (a ^ 2 / 128 * c) * h₄
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ a ^ 2 / 128 * (B : ℝ) * (c * (B : ℝ) ^ (-(ε / 2))) by positivity)]

private theorem pair_margin_two {N B T w z b K D : ℕ} (C C₀ G a δ α m : ℝ) (h k : ℤ)
    (hhN : h.natAbs < N) (hkN : k.natAbs < N)
    (hBh : 2 * N + h.natAbs ≤ B) (hBk : 2 * N + k.natAbs ≤ B) (hBN : B ≤ 4 * N)
    (hz : 0 < z) (hL : 0 ≤ Real.log B) (hC : 0 ≤ C) (_hC₀ : 0 ≤ C₀) (hG : 0 ≤ G)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (_hα : 0 < α)
    (hM : a * Real.log B ≤ m) (hpartner : Real.log B + m ≤ G * Real.log B)
    (hV : 0 ≤ density (forbiddenPair T h k) w)
    (hmain : m ^ 2 * ((2 * N : ℕ) : ℝ) * density (forbiddenPair T h k) w / 32 ≤
      pairValue T (fun n => m * roughWeightS N w h n) (fun n => m * roughWeightS N w k n))
    (hSh : (∑ n ∈ partnersS B T w h k, errorWeightS w b K h δ n) ≤
      C₀ * (B : ℝ) * density (forbiddenPair T h k) w * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D))
    (hSk : (∑ n ∈ partnersS B T w k h, errorWeightS w b K k δ n) ≤
      C₀ * (B : ℝ) * density (forbiddenPair T h k) w * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D))
    (hQ : ((B / z : ℕ) : ℝ) ≤ a ^ 2 / (512 * (G + 1)) * (B : ℝ) * density (forbiddenPair T h k) w)
    (hsmall : G * (16 * C ^ 3) * (2 * C₀) * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D) ≤ a ^ 2 / 256) :
    a ^ 2 / 128 * (Real.log B) ^ 2 * B * density (forbiddenPair T h k) w +
      pairValue T (onBlock N (debitS B z w b K C δ h)) (onBlock N (genuineS B w k)) +
      pairValue T (onBlock N (debitS B z w b K C δ k)) (fun n => m * roughWeightS N w h n) ≤
      pairValue T (fun n => m * roughWeightS N w h n) (fun n => m * roughWeightS N w k n) := by
  let L := Real.log B
  let V := density (forbiddenPair T h k) w
  let E := (δ + 18 / (2 : ℝ) ^ K) / α ^ D
  have hm₀ := (mul_nonneg ha hL).trans hM
  have hGL_ge_L : L ≤ G * L := by linarith only [hpartner, hm₀]
  have hGL_ge_m : m ≤ G * L := by linarith only [hpartner, hL]
  have hνk_cap (n : ℕ) : 0 ≤ onBlock N (genuineS B w k) n ∧ onBlock N (genuineS B w k) n ≤ G * L := by
    by_cases hn : n ∈ Ioc N (2 * N)
    · rw [onBlock, if_pos hn]
      exact ⟨(genuineS_bounds hL w k n).1, (genuineS_bounds hL w k n).2.trans hGL_ge_L⟩
    · rw [onBlock, if_neg hn]; exact ⟨le_rfl, mul_nonneg hG hL⟩
  have hνk_supp (n : ℕ) (hne : onBlock N (genuineS B w k) n ≠ 0) :
      n ∈ Ioc N (2 * N) ∧ Clean w n ∧ Clean w (shiftNat n k) := by
    have hnI : n ∈ Ioc N (2 * N) := by by_contra hnot; exact hne (by simp [onBlock, hnot])
    have hg0 : genuineS B w k n ≠ 0 := by intro h0; apply hne; simp [onBlock, hnI, h0]
    have hs := genuineS_support hg0
    exact ⟨hnI, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  have hmh_cap (n : ℕ) : 0 ≤ m * roughWeightS N w h n ∧ m * roughWeightS N w h n ≤ G * L :=
    ⟨mul_nonneg hm₀ (roughWeightS_bounds N w h n).1,
      ((mul_le_mul_of_nonneg_left (roughWeightS_bounds N w h n).2 hm₀).trans_eq (mul_one _)).trans hGL_ge_m⟩
  have hmh_supp (n : ℕ) (hne : m * roughWeightS N w h n ≠ 0) :
      n ∈ Ioc N (2 * N) ∧ Clean w n ∧ Clean w (shiftNat n h) := by
    by_contra hnot
    apply hne
    by_cases hnI : n ∈ Ioc N (2 * N)
    · have hnc : ¬(Clean w n ∧ Clean w (shiftNat n h)) := fun hc => hnot ⟨hnI, hc.1, hc.2⟩
      simp [roughWeightS, onBlock, hnI, ind, hnc]
    · simp [roughWeightS, onBlock, hnI]
  have hd1 := debit_pair_shift N B T z w b K C δ (G * L) h k (onBlock N (genuineS B w k))
    hhN hkN hBh hz hC hδ hL hνk_cap hνk_supp
  have hd2 := debit_pair_shift N B T z w b K C δ (G * L) k h (fun n => m * roughWeightS N w h n)
    hkN hhN hBk hz hC hδ hL hmh_cap hmh_supp
  have hbase : 0 ≤ L ^ 2 * (B : ℝ) * V := mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hV
  have hsmall' : G * (16 * C ^ 3) * C₀ * E ≤ a ^ 2 / 512 := by linarith only [hsmall]
  have hser1 : G * L * (16 * C ^ 3 * L * (∑ n ∈ partnersS B T w h k, errorWeightS w b K h δ n)) ≤ (a ^ 2 / 512) * (L ^ 2 * (B : ℝ) * V) := by
    calc _ ≤ G * L * (16 * C ^ 3 * L * (C₀ * (B : ℝ) * V * E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSh (by positivity)) (mul_nonneg hG hL)
      _ = (G * (16 * C ^ 3) * C₀ * E) * (L ^ 2 * (B : ℝ) * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall' hbase
  have hser2 : G * L * (16 * C ^ 3 * L * (∑ n ∈ partnersS B T w k h, errorWeightS w b K k δ n)) ≤ (a ^ 2 / 512) * (L ^ 2 * (B : ℝ) * V) := by
    calc _ ≤ G * L * (16 * C ^ 3 * L * (C₀ * (B : ℝ) * V * E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSk (by positivity)) (mul_nonneg hG hL)
      _ = (G * (16 * C ^ 3) * C₀ * E) * (L ^ 2 * (B : ℝ) * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall' hbase
  have hfrac : G * (a ^ 2 / (512 * (G + 1))) ≤ a ^ 2 / 512 := by
    have hpos : 0 < G + 1 := by linarith only [hG]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg a]
  have hsq : G * L * (L * ((B / z : ℕ) : ℝ)) ≤ (a ^ 2 / 512) * (L ^ 2 * (B : ℝ) * V) := by
    calc _ ≤ G * L * (L * (a ^ 2 / (512 * (G + 1)) * (B : ℝ) * V)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hL) (mul_nonneg hG hL)
      _ = (G * (a ^ 2 / (512 * (G + 1)))) * (L ^ 2 * (B : ℝ) * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hbase
  change _ ≤ G * L * (16 * C ^ 3 * L * _ + L * ((B / z : ℕ) : ℝ)) at hd1 hd2
  rw [mul_add] at hd1 hd2
  have hN : (B : ℝ) ≤ 2 * ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ 2 * (2 * N))
  have hm := pow_le_pow_left₀ (mul_nonneg ha hL) hM 2
  have hmain' := mul_le_mul_of_nonneg_right (mul_le_mul hm hN (Nat.cast_nonneg _) (sq_nonneg m)) hV
  change m ^ 2 * ((2 * N : ℕ) : ℝ) * V / 32 ≤ _ at hmain
  change a ^ 2 / 128 * L ^ 2 * (B : ℝ) * V + _ + _ ≤ _
  linarith only [hmain, hmain', hd1, hd2, hser1, hser2, hsq]

private def BlockSavingShift (H₁ : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
    ∀ h k : ℤ, h ≠ 0 → k ≠ 0 →
      (h.natAbs : ℝ) ≤ (Real.log ((3 * N : ℕ) : ℝ)) ^ H₁ →
      (k.natAbs : ℝ) ≤ (Real.log ((3 * N : ℕ) : ℝ)) ^ H₁ →
      ∃ νh mh uh vh νk mk uk vk : ℕ → ℝ,
        (∀ n, 0 ≤ νh n ∧ 0 ≤ mh n ∧ 0 ≤ νk n ∧ 0 ≤ mk n) ∧
        (∀ n, νh n ≠ 0 → 3 < n ∧ n.Prime ∧ 1 < (n : ℤ) + h ∧ (shiftNat n h).primeFactorsList.length ≤ 2) ∧
        (∀ n, νk n ≠ 0 → 3 < n ∧ n.Prime ∧ 1 < (n : ℤ) + k ∧ (shiftNat n k).primeFactorsList.length ≤ 2) ∧
        (∀ n, mh n + uh n - vh n ≤ νh n) ∧
        (∀ n, mk n + uk n - vk n ≤ νk n) ∧
        (∀ n, n ∉ Ioc N (2 * N) → uh n = 0 ∧ uk n = 0 ∧ νk n = 0 ∧ mh n = 0) ∧
        (∀ n ∈ Ioc N (2 * N), |νk n| ≤ (N : ℝ) ^ e ∧ |mh n| ≤ (N : ℝ) ^ e) ∧
        FourierBound (Ioc N (2 * N)) uh ((N : ℝ) ^ (1 - κ)) ∧
        FourierBound (Ioc N (2 * N)) uk ((N : ℝ) ^ (1 - κ)) ∧
        ∀ T : ℕ, 5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) → okShift T h k →
          (N : ℝ) ^ (1 - e) + pairValue T vh νk + pairValue T vk mh ≤ pairValue T mh mk

set_option maxHeartbeats 600000 in
private theorem block_saving_shift (H₁ : ℕ) : BlockSavingShift H₁ := by
  obtain ⟨c₀, η, τ, K, hc₀, hη, hη', hτ, hτ', hpositive⟩ := positive_parameters
  obtain ⟨Cw, c, hCw, hc, hwindows⟩ := physical_block_shift
  obtain ⟨C₀, D, hC₀, hphys⟩ := physical_presieve_shift 2
  obtain ⟨U, s_exp, hU, hmeans⟩ := mean_parameters
  let σ := τ / 32
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ' : σ ≤ 1 / 32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ, hκ, hκ', hmedium⟩ := medium_fourier_shift hσ hσ'
  let b := D + 3 + H₁
  let A := U + Cw
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCw, hU]
  let j := min (κ / 4) (min (η / 16) (τ / 16))
  have hj : 0 < j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h2C₀ : 0 < 2 * C₀ := by positivity
  obtain ⟨q, rank⟩ := (choose_rank hc hCw hc₀ h2C₀ hA hj b s_exp D).exists
  obtain ⟨hq, hθ, hθloss, hθ₁, hα, hα', hℓ, hℓγ, hℓj, hC, hδ, hδ', hbudget⟩ := rank
  let θ := rankTheta q
  let α := rankAlpha q
  let ℓ := rankExtent b q
  let C := A * (q : ℝ) ^ s_exp
  let G := 5 * C ^ 3
  let a := c₀ * α ^ 2
  let δ := rankError Cw c q
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hG : 0 < G := by dsimp only [G]; positivity
  have ha : 0 < a := mul_pos hc₀ (sq_pos_of_pos hα)
  have hα₁ : α ≤ 1 := by change 2 * α < 1 / 262144 at hα'; linarith only [hα']
  have hℓκ : ℓ < κ / 4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ < η / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ < τ / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  let ρ := min (α / 2) (min (η / 32) (τ / 32))
  have hρ : 0 < ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ < α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ ≤ η / 32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ ≤ τ / 32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ ≤ 1 / 32 := by linarith only [hρη, hη']
  obtain ⟨W₀, hcore⟩ := hwindows hq hθloss hθ₁
  let W := max W₀ K
  have hW : W₀ ≤ W := le_max_left ..
  have hWK : K ≤ W := le_max_right ..
  have hinc : U * (q : ℝ) ^ s_exp ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw ≤ C :=
    (le_add_of_nonneg_left (zero_le_one.trans hU)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q := q) (b := b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k_row, hk_row, hk_row', hrows⟩ :=
    fourier_rows_shift (q := q) (b := b) (η := η) (τ := τ) hη hη' hρ hρ' hρα hρη hℓ.le hℓη hℓκ hκ hκ' hmedium
  have hγ : 0 < arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q ≤ 1 / 128 := by unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q ≤ 1 / 32 := by linarith only [hα']
  obtain ⟨v, hv, hv', hfour⟩ := block_fourier_shift (q := q) (b := b) (η := η) (τ := τ) hk_row hk_row' hC hγ hγ' hα hα₂
  refine ⟨v, hv, hv', ?_⟩
  intro e he
  let e' := min e (1 / 2)
  have he' : 0 < e' := lt_min he (by norm_num)
  let ε := a ^ 2 / (512 * (G + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W,
    tendsto_triple_nat_s.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q := q) hη hη' hτ hτ' hα' K,
    hnum, hcore, hrows, hfour,
    block_energy_shift (η := η) (τ := τ) (b := b) (q := q) he hC hδ hδ',
    tendsto_triple_nat_s.eventually (hphys H₁ hα hα₁),
    model_pair_lower_shift,
    tendsto_triple_nat_s.eventually (square_density_shift hε),
    tendsto_triple_nat_s.eventually (gain_power_shift ha he'),
    tendsto_triple_nat_s.eventually (log_absorption_c H₁ hα (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_triple_nat_s.eventually (log_absorption_c H₁ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 32)),
    power_slack_s (show (1 : ℝ) / 2 < 1 by norm_num) 1,
    eventually_ge_atTop (64 : ℕ)]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hg₀ hlog_w hlog_N hhalf_N hN
  intro h k hh0 hk0 hha hka
  let B := 3 * N
  let w := smallCut B q
  let z := roughCut B η
  let y := middleCut B τ
  let m := modelScalar B q η τ
  let L := Real.log B
  have hB : 1 < B := by dsimp only [B]; omega
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hBN : B ≤ 4 * N := by dsimp only [B]; omega
  have hNB : N ≤ B := by dsimp only [B]; omega
  have sb : SieveBounds N B q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hq hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have h_lt_w (s : ℤ) (hsa : (s.natAbs : ℝ) ≤ (Real.log (B : ℝ)) ^ H₁) : s.natAbs < w ∧ 8 * s.natAbs ≤ N := by
    have h1 : (s.natAbs : ℝ) < (w : ℝ) := by
      have hwpos : (0 : ℝ) < (B : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
      have hlw : (s.natAbs : ℝ) ≤ 1 / 2 * (B : ℝ) ^ α := hsa.trans hlog_w
      have hsm : (B : ℝ) ^ α ≤ w := sm.lower_power
      linarith only [hwpos, hlw, hsm]
    have h2 : (8 * s.natAbs : ℝ) ≤ (N : ℝ) := by
      have hln : (s.natAbs : ℝ) ≤ 1 / 32 * (B : ℝ) ^ (1 / 2 : ℝ) := hsa.trans hlog_N
      have hB4 : (B : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        have h3 : (B : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hBN
        calc (B : ℝ) ^ (1 / 2 : ℝ) ≤ (4 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by norm_num)
          _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
          _ = 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]; norm_num
      have hN1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by simpa only [one_mul, Real.rpow_one] using hhalf_N
      linarith only [hln, hB4, hN1]
    exact ⟨Nat.cast_lt.mp h1, by exact_mod_cast h2⟩
  obtain ⟨hhw, h8h⟩ := h_lt_w h hha
  obtain ⟨hkw, h8k⟩ := h_lt_w k hka
  have co_h : CoreBoundsS N B q b η τ C δ h := physical b W K η τ C h hW h8h sm sc sb hCW hδ' hA' hU' hV'
  have co_k : CoreBoundsS N B q b η τ C δ k := physical b W K η τ C k hW h8k sm sc sb hCW hδ' hA' hU' hV'
  have hf_h := fft W K δ h (by omega) sm sb co_h hA' hU' hV'
    (rows W K C h hh0 hhw (by omega) sm sc sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hf_k := fft W K δ k (by omega) sm sb co_k hA' hU' hV'
    (rows W K C k hk0 hkw (by omega) sm sc sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hm : a * L ≤ m := hpositive hB hα sm sc sb
  have hm' := (mul_nonneg ha.le hL).trans hm
  have hegy_h := energy W h (by omega) sm hm' co_h
  have hegy_k := energy W k (by omega) sm hm' co_k
  let νh := onBlock N (genuineS B w h)
  let mh := fun n => m * roughWeightS N w h n
  let uh := onBlock N (fun n => blockRawS B q b η τ h n - blockCoreS B q b η τ h n)
  let vh := onBlock N (debitS B z w b q C δ h)
  let νk := onBlock N (genuineS B w k)
  let mk := fun n => m * roughWeightS N w k n
  let uk := onBlock N (fun n => blockRawS B q b η τ k n - blockCoreS B q b η τ k n)
  let vk := onBlock N (debitS B z w b q C δ k)
  have hw : 2 ≤ w := (show 2 ≤ max W 3 from (by decide : 2 ≤ 3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0 < z := (show 0 < w by omega).trans_le sb.w_z
  refine ⟨νh, mh, uh, vh, νk, mk, uk, vk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, mul_nonneg hm' (roughWeightS_bounds ..).1, ?_, mul_nonneg hm' (roughWeightS_bounds ..).1⟩
    · by_cases hn : n ∈ Ioc N (2 * N)
      · exact (genuineS_bounds hL w h n).1.trans_eq (show νh n = genuineS B w h n from if_pos hn).symm
      · change 0 ≤ onBlock N (genuineS B w h) n; rw [onBlock, if_neg hn]
    · by_cases hn : n ∈ Ioc N (2 * N)
      · exact (genuineS_bounds hL w k n).1.trans_eq (show νk n = genuineS B w k n from if_pos hn).symm
      · change 0 ≤ onBlock N (genuineS B w k) n; rw [onBlock, if_neg hn]
  · intro n hn
    have hg : genuineS B w h n ≠ 0 := by intro h0; apply hn; by_cases h' : n ∈ Ioc N (2 * N) <;> simp [νh, onBlock, h', h0]
    have hs := genuineS_support hg
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · intro n hn
    have hg : genuineS B w k n ≠ 0 := by intro h0; apply hn; by_cases h' : n ∈ Ioc N (2 * N) <;> simp [νk, onBlock, h', h0]
    have hs := genuineS_support hg
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · intro n
    exact lower_on_block_s N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) h _ _ co_h.lower co_h.approx n
  · intro n
    exact lower_on_block_s N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) k _ _ co_k.lower co_k.approx n
  · intro n hn
    refine ⟨if_neg hn, if_neg hn, if_neg hn, ?_⟩
    change m * roughWeightS N w h n = 0
    simp [roughWeightS, onBlock, hn]
  · intro n hn
    exact ⟨(hegy_k n hn).2.1, (hegy_h n hn).2.2⟩
  · exact hf_h.congr (fun n hn => (if_pos hn).symm)
  · exact hf_k.congr (fun n hn => (if_pos hn).symm)
  · intro T hl hu hok
    let V := density (forbiddenPair T h k) w
    have hV : 0 ≤ V := density_nonneg _ _ (fun p hp => (admissible_pair hok p hp).2)
    have hmodel : m ^ 2 * ((2 * N : ℕ) : ℝ) * V / 32 ≤ pairValue T mh mk :=
      hm₀ T w h k m sm.cutoff (by omega) (by omega) hl hu hok
    have hdeb_h := hb₀ T w b q h k (partnersS B T w h k) δ hok hh0 hk0 hha hhw (by omega) hw sm.cutoffB (le_refl b)
      Subset.rfl sm.small_log hδ
    have hdeb_k := hb₀ T w b q k h (partnersS B T w k h) δ (okShift_symm hok) hk0 hh0 hka hkw (by omega) hw sm.cutoffB
      (le_refl b) Subset.rfl sm.small_log hδ
    rw [density_forbiddenPair_symm T k h w] at hdeb_k
    have hsquare := hs₀ T z w h k hok (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := pair_margin_two (N := N) (B := B) (T := T) (w := w) (z := z) (b := b) (K := q) (D := D)
      C C₀ G a δ α m h k (by omega) (by omega) (by omega) (by omega) hBN hz hL hCp.le hC₀.le hG.le ha.le hδ hα
      hm co_h.scalar hV hmodel hdeb_h hdeb_k hsquare hbudget
    have hg : (B : ℝ) ^ (1 - e') ≤ a ^ 2 / 128 * L ^ 2 * (B : ℝ) * V := hg₀ T w h k hok (sb.w_z.trans sb.z_B)
    have hNp : (N : ℝ) ^ (1 - e) ≤ (B : ℝ) ^ (1 - e') :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ N))
        (sub_le_sub_left (min_le_left ..) 1)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNB)
        (show 0 ≤ 1 - e' by have ht : e' ≤ 1 / 2 := min_le_right ..; linarith only [ht]))
    have hadd : (N : ℝ) ^ (1 - e) + pairValue T vh νk + pairValue T vk mh ≤
        a ^ 2 / 128 * L ^ 2 * (B : ℝ) * V + pairValue T vh νk + pairValue T vk mh := by
      linarith only [hNp.trans hg]
    exact hadd.trans hmargin

end ChenMinorShift


/-! ### Part 5: L2 Parseval slice bound, geometric dyadic cover, and main theorem -/

section DyadicCover

def goodShift (T : ℕ) (h k : ℤ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = T ∧ 1 < (p : ℤ) + h ∧ 1 < (q : ℤ) + k ∧
    ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧ ((q : ℤ) + k).toNat.primeFactorsList.length ≤ 2

private theorem pairValue_zero_of_not_good {T : ℕ} {h k : ℤ} (hng : ¬goodShift T h k)
    (νh νk : ℕ → ℝ)
    (hsh : ∀ n, νh n ≠ 0 → 3 < n ∧ n.Prime ∧ 1 < (n : ℤ) + h ∧ (shiftNat n h).primeFactorsList.length ≤ 2)
    (hsk : ∀ n, νk n ≠ 0 → 3 < n ∧ n.Prime ∧ 1 < (n : ℤ) + k ∧ (shiftNat n k).primeFactorsList.length ≤ 2) :
    pairValue T νh νk = 0 := by
  unfold pairValue
  apply sum_eq_zero
  intro a ha
  by_cases h1 : νh a = 0
  · simp [h1]
  by_cases h2 : νk (T - a) = 0
  · simp [h2]
  exfalso
  apply hng
  have hha := hsh a h1
  have hka := hsk (T - a) h2
  have haT : a ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ha)
  exact ⟨a, T - a, hha.2.1, hka.2.1, by omega, hha.2.2.1, hka.2.2.1, hha.2.2.2, hka.2.2.2⟩

private theorem slice_bound_shift (H₁ : ℕ) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 / 4 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ h k : ℤ, h ≠ 0 → k ≠ 0 →
        (h.natAbs : ℝ) ≤ (Real.log ((3 * N : ℕ) : ℝ)) ^ H₁ →
        (k.natAbs : ℝ) ≤ (Real.log ((3 * N : ℕ) : ℝ)) ^ H₁ →
        ∀ A : Finset ℕ,
          (∀ T ∈ A, 5 * (2 * N) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * N) ∧ okShift T h k ∧ ¬goodShift T h k) →
          (A.card : ℝ) ≤ 4 * (N : ℝ) ^ (1 - v) := by
  obtain ⟨v, hv, hv', hblock⟩ := block_saving_shift H₁
  let e := v / 4
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hblock e he)
  refine ⟨v, hv, hv', max N₀ 2, ?_⟩
  intro N hN h k hh0 hk0 hha hka A hA
  obtain ⟨νh, mh, uh, vh, νk, mk, uk, vk, hpos, hsh, hsk, hlowh, hlowk, hout, hin, hFh, hFk, hmain⟩ :=
    hN₀ N ((le_max_left N₀ 2).trans hN) h k hh0 hk0 hha hka
  have hN2 : 2 ≤ N := (le_max_right N₀ 2).trans hN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_sub : A ⊆ range (4 * N + 1) := by
    intro T hT
    have hu := (hA T hT).2.1
    exact mem_range.mpr (by omega)
  have hpt (T : ℕ) (hT : T ∈ A) :
      ((N : ℝ) ^ (1 - e)) ^ 2 ≤ 2 * ((pairValue T uh νk) ^ 2 + (pairValue T uk mh) ^ 2) := by
    obtain ⟨hlo, hhi, hok, hng⟩ := hA T hT
    have hzero : pairValue T νh νk = 0 := pairValue_zero_of_not_good hng νh νk hsh hsk
    have hsieve := lower_sieve_pair_two T νh mh uh vh νk mk uk vk
      (fun n => (hpos n).2.2.1) (fun n => (hpos n).2.1) hlowh hlowk
    have hmarg := hmain T hlo hhi hok
    have hlin : (N : ℝ) ^ (1 - e) ≤ |pairValue T uh νk| + |pairValue T uk mh| := by
      have h1 : (N : ℝ) ^ (1 - e) ≤ -pairValue T uh νk - pairValue T uk mh := by linarith only [hzero, hsieve, hmarg]
      linarith only [h1, neg_le_abs (pairValue T uh νk), neg_le_abs (pairValue T uk mh)]
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hlin 2
    have hcs : (|pairValue T uh νk| + |pairValue T uk mh|) ^ 2 ≤
        2 * ((pairValue T uh νk) ^ 2 + (pairValue T uk mh) ^ 2) := by
      have hnon : 0 ≤ (|pairValue T uh νk| - |pairValue T uk mh|) ^ 2 := sq_nonneg _
      have ha2 : |pairValue T uh νk| ^ 2 = (pairValue T uh νk) ^ 2 := sq_abs _
      have hb2 : |pairValue T uk mh| ^ 2 = (pairValue T uk mh) ^ 2 := sq_abs _
      nlinarith only [hnon, ha2, hb2]
    exact hsq.trans hcs
  have hsum_A : (A.card : ℝ) * ((N : ℝ) ^ (1 - e)) ^ 2 ≤
      2 * ((∑ T ∈ range (4 * N + 1), (pairValue T uh νk) ^ 2) +
        (∑ T ∈ range (4 * N + 1), (pairValue T uk mh) ^ 2)) := by
    calc (A.card : ℝ) * ((N : ℝ) ^ (1 - e)) ^ 2 = ∑ _T ∈ A, ((N : ℝ) ^ (1 - e)) ^ 2 := by simp
      _ ≤ ∑ T ∈ A, 2 * ((pairValue T uh νk) ^ 2 + (pairValue T uk mh) ^ 2) := sum_le_sum hpt
      _ = 2 * ((∑ T ∈ A, (pairValue T uh νk) ^ 2) + (∑ T ∈ A, (pairValue T uk mh) ^ 2)) := by
        rw [← mul_sum, sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => sq_nonneg _))
        (sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => sq_nonneg _))) (by norm_num)
  have hegy (g : ℕ → ℝ) (hg : ∀ n ∈ Ioc N (2 * N), |g n| ≤ (N : ℝ) ^ e) :
      (∑ n ∈ Ioc N (2 * N), (g n) ^ 2) ≤ (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by
    calc (∑ n ∈ Ioc N (2 * N), (g n) ^ 2) ≤ ∑ _n ∈ Ioc N (2 * N), ((N : ℝ) ^ e) ^ 2 :=
          sum_le_sum (fun n hn => (sq_abs (g n)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hg n hn) 2))
      _ = ((Ioc N (2 * N)).card : ℝ) * ((N : ℝ) ^ e) ^ 2 := by simp
      _ = (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by rw [Nat.card_Ioc, show 2 * N - N = N by omega]
  have hl1 := (l2_conv_bound N uh νk (Real.rpow_nonneg hNpos.le _)
    (fun n hn => (hout n hn).1) (fun n hn => (hout n hn).2.2.1) hFh).trans
    (mul_le_mul_of_nonneg_left (hegy νk (fun n hn => (hin n hn).1)) (sq_nonneg _))
  have hl2 := (l2_conv_bound N uk mh (Real.rpow_nonneg hNpos.le _)
    (fun n hn => (hout n hn).2.1) (fun n hn => (hout n hn).2.2.2) hFk).trans
    (mul_le_mul_of_nonneg_left (hegy mh (fun n hn => (hin n hn).2)) (sq_nonneg _))
  have htot : (A.card : ℝ) * ((N : ℝ) ^ (1 - e)) ^ 2 ≤ 4 * (((N : ℝ) ^ (1 - v)) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ e) ^ 2)) := by
    linarith only [hsum_A, hl1, hl2]
  have hden : 0 < ((N : ℝ) ^ (1 - e)) ^ 2 := by positivity
  apply le_of_mul_le_mul_right _ hden
  apply htot.trans_eq
  rw [← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_mul_natCast hNpos.le]
  have h1 : (N : ℝ) ^ ((1 - v) * (2 : ℕ)) * ((N : ℝ) * (N : ℝ) ^ (e * (2 : ℕ))) =
      (N : ℝ) ^ ((1 - v) * 2 + 1 + e * 2) := by
    have hN1 : (N : ℝ) * (N : ℝ) ^ (e * (2 : ℕ)) = (N : ℝ) ^ (1 + e * (2 : ℕ)) := by
      rw [Real.rpow_add hNpos, Real.rpow_one]
    rw [hN1, ← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have h2 : (N : ℝ) ^ (1 - v) * (N : ℝ) ^ ((1 - e) * (2 : ℕ)) = (N : ℝ) ^ ((1 - v) + (1 - e) * 2) := by
    rw [← Real.rpow_add hNpos]; congr 1
  rw [h1, mul_assoc, h2]
  congr 2
  dsimp only [e]; ring

private def blockSeq (L : ℕ) : ℕ → ℕ
  | 0 => L
  | j + 1 => 5 * blockSeq L j / 4

private theorem blockSeq_ge_init (L : ℕ) (hL : 16 ≤ L) : ∀ j, L ≤ blockSeq L j := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [blockSeq]
    omega

private theorem blockSeq_mono (L : ℕ) (hL : 16 ≤ L) {i j : ℕ} (hij : i ≤ j) :
    blockSeq L i ≤ blockSeq L j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hge := blockSeq_ge_init L hL m
    dsimp only [blockSeq]
    omega

private theorem blockSeq_step_overlap (L j : ℕ) :
    5 * (2 * blockSeq L (j + 1)) ≤ 7 * (2 * blockSeq L j) := by
  dsimp only [blockSeq]
  omega

private theorem blockSeq_rpow_lower (L : ℕ) (hL : 16 ≤ L) :
    ∀ j, (L : ℝ) * (6 / 5 : ℝ) ^ j ≤ (blockSeq L j : ℝ) := by
  intro j
  induction j with
  | zero => simp [blockSeq]
  | succ j ih =>
    have hge : 16 ≤ blockSeq L j := hL.trans (blockSeq_ge_init L hL j)
    have hstep : 6 * blockSeq L j ≤ 5 * blockSeq L (j + 1) := by
      dsimp only [blockSeq]; omega
    have hstepR : (6 / 5 : ℝ) * (blockSeq L j : ℝ) ≤ (blockSeq L (j + 1) : ℝ) := by
      have : (6 : ℝ) * (blockSeq L j : ℝ) ≤ 5 * (blockSeq L (j + 1) : ℝ) := by exact_mod_cast hstep
      linarith only [this]
    calc (L : ℝ) * (6 / 5 : ℝ) ^ (j + 1) = (6 / 5 : ℝ) * ((L : ℝ) * (6 / 5 : ℝ) ^ j) := by rw [pow_succ]; ring
      _ ≤ (6 / 5 : ℝ) * (blockSeq L j : ℝ) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ (blockSeq L (j + 1) : ℝ) := hstepR

private theorem blockSeq_cover {L K T : ℕ} (hL : 16 ≤ L) (hlo : 5 * (2 * L) ≤ 4 * T)
    (hhi : 4 * T < 5 * (2 * blockSeq L K)) :
    ∃ j < K, 5 * (2 * blockSeq L j) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * blockSeq L j) := by
  let S := (range K).filter (fun j => 5 * (2 * blockSeq L j) ≤ 4 * T)
  have hKpos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0
    dsimp only [blockSeq] at hhi
    omega
  have h0S : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr hKpos, hlo⟩
  let j := S.max' ⟨0, h0S⟩
  have hjS : j ∈ S := max'_mem S ⟨0, h0S⟩
  have hjK : j < K := mem_range.mp (mem_filter.mp hjS).1
  have hjlo : 5 * (2 * blockSeq L j) ≤ 4 * T := (mem_filter.mp hjS).2
  have hjhi : 4 * T < 5 * (2 * blockSeq L (j + 1)) := by
    by_cases hlast : j + 1 = K
    · rwa [hlast]
    · by_contra hge
      push Not at hge
      have hmem : j + 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hge⟩
      have hle : j + 1 ≤ j := le_max' S (j + 1) hmem
      omega
  exact ⟨j, hjK, hjlo, hjhi.le.trans (blockSeq_step_overlap L j)⟩

theorem main_shift_bound (H : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ h k : ℤ, h ≠ 0 → k ≠ 0 →
        (h.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ H →
        (k.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ H →
        ((Icc 4 X).filter (fun n => okShift n h k ∧ ¬goodShift n h k)).card ≤ (X : ℝ) ^ (1 - δ) := by
  obtain ⟨v, hv, hv', N₀, hslice⟩ := slice_bound_shift (H + 1)
  let δ := v / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith only [hv']
  have hpow_low : ∀ᶠ X : ℕ in atTop, ((max N₀ 16 : ℕ) : ℝ) + 1 ≤ (X : ℝ) ^ (1 - v / 2) := by
    have ht := (tendsto_rpow_atTop (show 0 < 1 - v / 2 by linarith only [hv'])).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop)
    exact ht.eventually_ge_atTop (((max N₀ 16 : ℕ) : ℝ) + 1)
  have hpow_sqrt : ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (X : ℝ) ^ (1 - v / 2) := by
    filter_upwards [power_slack_s (show (1 : ℝ) / 2 < 1 - v / 2 by linarith only [hv']) 2,
      eventually_ge_atTop (4 : ℕ)] with X hX h4
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
    linarith only [hX, h1]
  have hlog_big : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ^ H ≤ Real.log ((3 * ⌊(X : ℝ) ^ (1 - v / 2)⌋₊ : ℕ) : ℝ) := by
    have ht : Tendsto (fun X : ℕ => Real.log ((X : ℝ) ^ (1 / 2 : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop))
    filter_upwards [ht.eventually_ge_atTop ((2 : ℝ) ^ H), hpow_sqrt, eventually_ge_atTop (4 : ℕ)] with X hlg hsq h4
    have hfl : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (⌊(X : ℝ) ^ (1 - v / 2)⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 - v / 2))
      linarith only [hsq, hlt]
    have h3 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ ((3 * ⌊(X : ℝ) ^ (1 - v / 2)⌋₊ : ℕ) : ℝ) := by
      push_cast; linarith only [hfl, Real.rpow_nonneg (Nat.cast_nonneg X) (1 / 2 : ℝ)]
    exact hlg.trans (Real.log_le_log (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) h3)
  have htail_small : ∀ᶠ X : ℕ in atTop, 3 * (X : ℝ) ^ (1 - v / 2) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 - δ) := by
    filter_upwards [power_slack_s (show 1 - v / 2 < 1 - δ by dsimp only [δ]; linarith only [hv]) 6] with X hX
    linarith only [hX]
  have hhigh_small : ∀ᶠ X : ℕ in atTop, 16 * (2 * Real.log (X : ℝ) + 1) * (X : ℝ) ^ (1 - v) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 - δ) := by
    filter_upwards [log_absorption_c 1 (show 0 < v / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 128),
      power_slack_s (show 1 - v + v / 4 < 1 - δ by dsimp only [δ]; linarith only [hv]) 64,
      eventually_ge_atTop (4 : ℕ)] with X hlg hpw h4
    have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hl1 : 1 ≤ Real.log (X : ℝ) := by
      have h2 := Real.log_two_gt_d9
      have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (by omega : 2 ≤ X) : (2 : ℝ) ≤ X)
      have h4le : (4 : ℝ) ≤ X := by exact_mod_cast h4
      have hlog4 : 2 * Real.log 2 ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4le
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at this
        push_cast at this; exact this
      linarith only [h2, hlog4]
    rw [pow_one] at hlg
    have h1 : 16 * (2 * Real.log (X : ℝ) + 1) ≤ 32 * (X : ℝ) ^ (v / 4) := by linarith only [hlg, hl1]
    have h2 : 16 * (2 * Real.log (X : ℝ) + 1) * (X : ℝ) ^ (1 - v) ≤ 32 * (X : ℝ) ^ (1 - v + v / 4) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx.le (1 - v))
      apply hmul.trans_eq
      rw [mul_assoc, mul_comm ((X : ℝ) ^ (v / 4)), ← Real.rpow_add hx]
    linarith only [h2, hpw]
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (hpow_low.and (hpow_sqrt.and (hlog_big.and (htail_small.and (hhigh_small.and (eventually_ge_atTop 16))))))
  refine ⟨δ, hδ, hδ1, X₀, ?_⟩
  intro X hX h k hh0 hk0 hha hka
  obtain ⟨hlow, hsqrt, hlg, htail, hhigh, h16⟩ := hX₀ X hX
  let L := ⌊(X : ℝ) ^ (1 - v / 2)⌋₊
  have hL_le : (L : ℝ) ≤ (X : ℝ) ^ (1 - v / 2) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hL_ge : max N₀ 16 ≤ L := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 - v / 2))
    have : ((max N₀ 16 : ℕ) : ℝ) ≤ (L : ℝ) := by linarith only [hlow, hlt]
    exact_mod_cast this
  have hL16 : 16 ≤ L := (le_max_right N₀ 16).trans hL_ge
  have hLN₀ : N₀ ≤ L := (le_max_left N₀ 16).trans hL_ge
  have hL_sqrt : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (L : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 - v / 2))
    linarith only [hsqrt, hlt]
  let bad := (Icc 4 X).filter (fun n => okShift n h k ∧ ¬goodShift n h k)
  let badLow := bad.filter (fun T => 4 * T < 5 * (2 * L))
  let badHigh := bad.filter (fun T => 5 * (2 * L) ≤ 4 * T)
  have hsplit : bad.card ≤ badLow.card + badHigh.card := by
    have hsub : bad ⊆ badLow ∪ badHigh := by
      intro T hT
      by_cases hlt : 4 * T < 5 * (2 * L)
      · exact mem_union_left _ (mem_filter.mpr ⟨hT, hlt⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hT, not_lt.mp hlt⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hlow_card : (badLow.card : ℝ) ≤ 3 * (L : ℝ) := by
    have hsub : badLow ⊆ Icc 1 (3 * L) := by
      intro T hT
      have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hT).1).1).1
      have h2 := (mem_filter.mp hT).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hle : badLow.card ≤ 3 * L := (card_le_card hsub).trans (by simp)
    exact_mod_cast hle
  let K := 4 * (Nat.log 2 X + 1)
  have hK_big : 4 * X < 5 * (2 * blockSeq L K) := by
    have hpow2 : (X : ℝ) < (2 : ℝ) ^ (Nat.log 2 X + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide) X
    have h65 : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4 := by norm_num
    have hpow65 : (2 : ℝ) ^ (Nat.log 2 X + 1) ≤ (6 / 5 : ℝ) ^ K := by
      dsimp only [K]; rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h65 _
    have hbr := blockSeq_rpow_lower L hL16 K
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hXlt : (X : ℝ) < (blockSeq L K : ℝ) := by nlinarith only [hpow2, hpow65, hbr, hL1]
    have hXltN : X < blockSeq L K := by exact_mod_cast hXlt
    omega
  let sliceAt (j : ℕ) := badHigh.filter (fun T => 5 * (2 * blockSeq L j) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * blockSeq L j))
  have hcover : badHigh ⊆ (range K).biUnion sliceAt := by
    intro T hT
    have hTX : T ≤ X := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hT).1).1).2
    have hlo : 5 * (2 * L) ≤ 4 * T := (mem_filter.mp hT).2
    obtain ⟨j, hjK, h1, h2⟩ := blockSeq_cover hL16 hlo (by omega : 4 * T < 5 * (2 * blockSeq L K))
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hjK, mem_filter.mpr ⟨hT, h1, h2⟩⟩
  have hslice_le (j : ℕ) (_hj : j ∈ range K) : ((sliceAt j).card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - v) := by
    by_cases hemp : (sliceAt j).Nonempty
    · obtain ⟨T₀, hT₀⟩ := hemp
      have hT₀X : T₀ ≤ X := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hT₀).1).1).1).2
      have hT₀lo : 5 * (2 * blockSeq L j) ≤ 4 * T₀ := (mem_filter.mp hT₀).2.1
      let N := blockSeq L j
      have hNX : N ≤ X := by dsimp only [N]; omega
      have hNL : L ≤ N := blockSeq_ge_init L hL16 j
      have hNN₀ : N₀ ≤ N := hLN₀.trans hNL
      have hX_le_sq : (X : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ 2 := by
        have h1 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
          have hLN : (L : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNL
          push_cast; linarith only [hL_sqrt, hLN, Nat.cast_nonneg (α := ℝ) L]
        have h2 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 2
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at h2
        norm_num at h2
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2
      have hlog_rel : Real.log (X : ℝ) ≤ 2 * Real.log ((3 * N : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hX_le_sq
        rw [Real.log_pow] at h1
        simpa only [Nat.cast_ofNat] using h1
      have h2H_le : (2 : ℝ) ^ H ≤ Real.log ((3 * N : ℕ) : ℝ) :=
        hlg.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.mul_le_mul_left 3 hNL)))
      have hshift_log (a : ℕ) (ha : (a : ℝ) ≤ (Real.log (X : ℝ)) ^ H) :
          (a : ℝ) ≤ (Real.log ((3 * N : ℕ) : ℝ)) ^ (H + 1) := by
        have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
        have h1 : (Real.log (X : ℝ)) ^ H ≤ (2 * Real.log ((3 * N : ℕ) : ℝ)) ^ H :=
          pow_le_pow_left₀ hlogX_nn hlog_rel H
        rw [mul_pow] at h1
        have h2 : (2 : ℝ) ^ H * (Real.log ((3 * N : ℕ) : ℝ)) ^ H ≤ (Real.log ((3 * N : ℕ) : ℝ)) ^ (H + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right h2H_le (pow_nonneg (Real.log_natCast_nonneg _) H)
        exact ha.trans (h1.trans h2)
      have hsc := hslice N hNN₀ h k hh0 hk0 (hshift_log h.natAbs hha) (hshift_log k.natAbs hka) (sliceAt j) (by
        intro T hT
        obtain ⟨hTh, h1, h2⟩ := mem_filter.mp hT
        have hok := (mem_filter.mp (mem_filter.mp hTh).1).2
        exact ⟨h1, h2, hok.1, hok.2⟩)
      exact hsc.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNX) (by linarith only [hv'])) (by norm_num))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, card_empty, Nat.cast_zero]
      positivity
  have hhigh_card : (badHigh.card : ℝ) ≤ (K : ℝ) * (4 * (X : ℝ) ^ (1 - v)) := by
    have h1 : badHigh.card ≤ ∑ j ∈ range K, (sliceAt j).card := (card_le_card hcover).trans card_biUnion_le
    have h2 : (badHigh.card : ℝ) ≤ ∑ j ∈ range K, ((sliceAt j).card : ℝ) := by exact_mod_cast h1
    apply h2.trans
    calc (∑ j ∈ range K, ((sliceAt j).card : ℝ)) ≤ ∑ _j ∈ range K, (4 * (X : ℝ) ^ (1 - v)) := sum_le_sum hslice_le
      _ = (K : ℝ) * (4 * (X : ℝ) ^ (1 - v)) := by simp
  have hK_le : (K : ℝ) ≤ 4 * (2 * Real.log (X : ℝ) + 1) := by
    have hlg2 := log2_width_s (J := X) (by omega)
    dsimp only [K]; push_cast; linarith only [hlg2]
  have hhigh_tot : (badHigh.card : ℝ) ≤ 16 * (2 * Real.log (X : ℝ) + 1) * (X : ℝ) ^ (1 - v) := by
    apply hhigh_card.trans
    have hmul := mul_le_mul_of_nonneg_right hK_le (show 0 ≤ 4 * (X : ℝ) ^ (1 - v) by positivity)
    linarith only [hmul]
  have htot_cast : (bad.card : ℝ) ≤ (badLow.card : ℝ) + (badHigh.card : ℝ) := by exact_mod_cast hsplit
  have hlow_tot : (badLow.card : ℝ) ≤ 3 * (X : ℝ) ^ (1 - v / 2) :=
    hlow_card.trans (mul_le_mul_of_nonneg_left hL_le (by norm_num))
  linarith only [htot_cast, hlow_tot, hhigh_tot, htail, hhigh]

end DyadicCover

end
end ChenPairAdmissibleShifts

theorem Conjectures.Goldbach.ChenPairAdmissibleShifts :
    (let ok := fun (n : ℕ) (h k : ℤ) => ∀ l : ℕ, Nat.Prime l → ∃ a : ℤ, ¬ (l : ℤ) ∣ a*(a+h)*((n : ℤ)-a)*((n : ℤ)-a+k); let good := fun (n : ℕ) (h k : ℤ) => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ 1 < (p : ℤ)+h ∧ 1 < (q : ℤ)+k ∧ ((p : ℤ)+h).toNat.primeFactorsList.length ≤ 2 ∧ ((q : ℤ)+k).toNat.primeFactorsList.length ≤ 2; ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k → (h.natAbs : ℝ) ≤ (Real.log (X : ℝ))^H → (k.natAbs : ℝ) ≤ (Real.log (X : ℝ))^H → let bad := fun n : ℕ => Even n ∧ ok n h k ∧ ¬good n h k; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ (X : ℝ)^(1-δ)) := by
  classical
  intro ok good H
  obtain ⟨δ, hδ, hδ1, X₀, hX₀⟩ := ChenPairAdmissibleShifts.main_shift_bound H
  refine ⟨δ, hδ, hδ1, X₀, ?_⟩
  intro X hX h k hh0 hk0 _ _ hha hka bad
  have hsub : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)) ⊆
      (Finset.Icc 4 X).filter (fun n => ChenPairAdmissibleShifts.okShift n h k ∧ ¬ChenPairAdmissibleShifts.goodShift n h k) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2.1, hn.2.2.2⟩
  have hle : ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤
      (((Finset.Icc 4 X).filter (fun n => ChenPairAdmissibleShifts.okShift n h k ∧ ¬ChenPairAdmissibleShifts.goodShift n h k)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact hle.trans (hX₀ X hX h k hh0 hk0 hha hka)
