import Mathlib
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/- Uses the verified Chen sieve and bilinear Fourier machinery from
   Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d, extended to prescribed
   arithmetic progressions via residue-class masking and L2 Parseval. -/

namespace ChenPrescribedProgressions
noncomputable section

open Finset Filter
open ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open scoped BigOperators Classical Topology

/-! ### Part 1: Basic local helpers, residue masks, L2 Parseval, and asymmetric lower sieve -/

private theorem primes_eq (z : ℕ) : FareyBrun.primes z = z.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

private theorem density_nonneg (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ)
    (hr : ∀ p, p.Prime → localMass R p ≤ 4 / 5) : 0 ≤ density R z := by
  apply prod_nonneg
  intro p hp
  linarith only [hr p (Nat.prime_of_mem_primesLE hp)]

private theorem admissible {n : ℕ} (hn : Nat.mod n 6 = 4) (p : ℕ) (hp : p.Prime) :
    (forbidden n p).card ≤ 4 ∧ localMass (forbidden n) p ≤ 4 / 5 := by
  have hcard : (forbidden n p).card ≤ 4 := by
    have h₁ := card_insert_le (0 : ZMod p) ({-2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p))
    have h₂ := card_insert_le (-2 : ZMod p) ({(n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p))
    have h₃ := card_insert_le (n : ZMod p) ({(n : ZMod p) + 2} : Finset (ZMod p))
    simp only [card_singleton] at h₃
    unfold forbidden
    omega
  refine ⟨hcard, ?_⟩
  have hdec : 6 * (n / 6) + Nat.mod n 6 = n := Nat.div_add_mod n 6
  rw [hn] at hdec
  by_cases h2 : p = 2
  · subst p
    have nc : (n : ZMod 2) = 0 := (ZMod.natCast_eq_natCast_iff' n 0 2).mpr (by omega)
    have cc : (forbidden n 2).card = 1 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass, cc]
  by_cases h3 : p = 3
  · subst p
    have nc : (n : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' n 1 3).mpr (by omega)
    have cc : (forbidden n 3).card = 2 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass, cc]
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 5 ≤ p)
  change ((forbidden n p).card : ℝ) / (p : ℝ) ≤ 4 / 5
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < p) (by norm_num)]
  have hc : ((forbidden n p).card : ℝ) ≤ 4 := by exact_mod_cast hcard
  linarith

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

private theorem affine_card (R : (p : ℕ) → Finset (ZMod p)) (a d : ℕ) {p : ℕ} (hp : p.Prime) :
    (affineForbidden R a d p).card = if p ∣ d then 0 else (R p).card := by
  letI : Fact p.Prime := ⟨hp⟩
  simp only [affineForbidden, dif_pos hp]
  split_ifs with hd
  · exact card_empty
  · apply card_image_of_injective
    intro v u h
    have hn : (d : ZMod p) ≠ 0 := fun hh => hd ((ZMod.natCast_eq_zero_iff d p).mp hh)
    have he := congrArg (fun x : ZMod p => x * (d : ZMod p)) h
    simp only [div_mul_cancel₀ _ hn] at he
    exact sub_left_injective he

private theorem affine_admissible (R : (p : ℕ) → Finset (ZMod p)) (a d : ℕ)
    (hr : ∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) :
    ∀ p, p.Prime → (affineForbidden R a d p).card ≤ 4 ∧ localMass (affineForbidden R a d) p ≤ 4 / 5 := by
  intro p hp
  have hh := affine_card R a d hp
  by_cases hpd : p ∣ d
  · simp only [if_pos hpd] at hh
    norm_num [localMass, hh]
  · rw [if_neg hpd] at hh
    simpa only [localMass, hh] using hr p hp

private theorem affine_density (R : (p : ℕ) → Finset (ZMod p)) (a d y : ℕ) :
    density (affineForbidden R a d) y = ∏ p ∈ y.primesLE.filter (fun p => ¬p ∣ d), (1 - localMass R p) := by
  rw [density, prod_filter]
  apply prod_congr rfl
  intro p hp
  have h := affine_card R a d (Nat.prime_of_mem_primesLE hp)
  by_cases hd : p ∣ d <;> simp only [localMass, h, hd, not_true_eq_false, not_false_eq_true,
    if_true, if_false, Nat.cast_zero, zero_div, sub_zero]

private theorem affine_density_eq (R : (p : ℕ) → Finset (ZMod p)) (a b d y : ℕ) :
    density (affineForbidden R a d) y = density (affineForbidden R b d) y := by
  rw [affine_density, affine_density]

private theorem density_le_affine (R : (p : ℕ) → Finset (ZMod p)) (a d y : ℕ)
    (hr : ∀ p, p.Prime → localMass R p ≤ 4 / 5) :
    density R y ≤ density (affineForbidden R a d) y := by
  rw [affine_density, density]
  have hfac : (∏ p ∈ y.primesLE.filter (fun p => p ∣ d), (1 - localMass R p)) *
      (∏ p ∈ y.primesLE.filter (fun p => ¬p ∣ d), (1 - localMass R p)) =
      ∏ p ∈ y.primesLE, (1 - localMass R p) := prod_filter_mul_prod_filter_not ..
  rw [← hfac]
  have hle1 : (∏ p ∈ y.primesLE.filter (fun p => p ∣ d), (1 - localMass R p)) ≤ 1 := by
    have hstep : ∀ S : Finset ℕ, (∀ p ∈ S, 0 ≤ 1 - localMass R p ∧ 1 - localMass R p ≤ 1) →
        (∏ p ∈ S, (1 - localMass R p)) ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p S hp ih =>
        intro hS
        rw [prod_insert hp]
        have h1 := hS p (mem_insert_self ..)
        have h2 := ih (fun q hq => hS q (mem_insert_of_mem hq))
        have h3 : 0 ≤ ∏ q ∈ S, (1 - localMass R q) := prod_nonneg (fun q hq => (hS q (mem_insert_of_mem hq)).1)
        exact mul_le_one₀ h1.2 h3 h2
    apply hstep
    intro p hp
    have hnon : 0 ≤ localMass R p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact ⟨by linarith only [hr p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)], by linarith only [hnon]⟩
  have hpos : 0 ≤ ∏ p ∈ y.primesLE.filter (fun p => ¬p ∣ d), (1 - localMass R p) := by
    apply prod_nonneg
    intro p hp
    linarith only [hr p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)]
  calc
    _ ≤ 1 * (∏ p ∈ y.primesLE.filter (fun p => ¬p ∣ d), (1 - localMass R p)) :=
      mul_le_mul_of_nonneg_right hle1 hpos
    _ = _ := one_mul _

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

private theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

private theorem envelope_nonneg (z b K n : ℕ) : 0 ≤ envelope z b K n :=
  (abs_nonneg _).trans (envelope_bounds z b K n).1

private theorem errorWeight_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (w b K n : ℕ) : 0 ≤ errorWeight w b K δ n := by
  unfold errorWeight
  have ht : 0 ≤ tolerance w n δ := by unfold tolerance; split_ifs <;> simp_all
  have he := mul_nonneg (envelope_nonneg w b K n) (envelope_nonneg w b K (n + 2))
  have hd : 0 ≤ divisorMoment 2 n := by unfold divisorMoment; positivity
  exact mul_nonneg (mul_nonneg ht he) hd

private theorem range_pair_comm (n : ℕ) (u v : ℕ → ℝ) :
    pairValue n u v = pairValue n v u := by
  unfold pairValue
  rw [← sum_range_reflect (fun a => v a * u (n - a)) (n + 1)]
  apply sum_congr rfl
  intro a ha
  have h : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have h1 : n + 1 - 1 - a = n - a := by omega
  have h2 : n - (n - a) = a := by omega
  rw [h1, h2, mul_comm]

private theorem rank_sum {z : ℕ} (b K D : ℕ) (hb : D + 3 ≤ b) {α : ℝ} (hα : 0 < α) :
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

private theorem tendsto_triple_nat : Tendsto (fun N : ℕ => 3 * N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun a ha => show n ≤ 3 * a by omega))

private theorem log_power_le (k : ℕ) {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ k ≤ c * (N : ℝ) ^ e := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) he).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).bound hc
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  change ‖(Real.log (N : ℝ)) ^ (k : ℝ)‖ ≤ c * ‖(N : ℝ) ^ e‖ at hN
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) k),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) e)] at hN
  exact hN

private def mask (d r : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Nat.mod n d = r then f n else 0

private theorem fourier_mask {S : Finset ℕ} {f : ℕ → ℝ} {M : ℝ} {d r : ℕ}
    (hd : 0 < d) (hr : r < d) (hf : FourierBound S f M) :
    FourierBound S (mask d r f) M := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hcongr : ∀ n ∈ S, mask d r f n = if (n : ZMod d) = (r : ZMod d) then f n else 0 := by
    intro n _
    unfold mask
    have hiff : (n : ZMod d) = (r : ZMod d) ↔ Nat.mod n d = r := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
      exact Iff.rfl
    by_cases h : Nat.mod n d = r
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (mt hiff.mp h)]
  have hb : FourierBound S (fun a => if (a : ZMod d) = (r : ZMod d) then f a else 0) M :=
    fun x => ChenSquareSample.SieveFourier.progression_bound S f d (r : ZMod d) x M
      (fun j => hf (x - (j.val : ℝ) / d))
  exact hb.congr (fun n hn => (hcongr n hn).symm)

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
      congr 1
      push_cast
      ring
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

private theorem l2_conv_bound (N : ℕ) (u g : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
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

private theorem lower_sieve_pair_asym (T d a b : ℕ) (ν m u v : ℕ → ℝ)
    (hν : ∀ n, 0 ≤ ν n) (hm : ∀ n, 0 ≤ m n)
    (hlower : ∀ n, m n + u n - v n ≤ ν n) :
    pairValue T (mask d a m) (mask d b m) +
      pairValue T (mask d a u) (mask d b ν) +
      pairValue T (mask d b u) (mask d a m) -
      pairValue T (mask d a v) (mask d b ν) -
      pairValue T (mask d b v) (mask d a m) ≤
      pairValue T (mask d a ν) (mask d b ν) := by
  have hmask_nonneg (r : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (n : ℕ) : 0 ≤ mask d r f n := by
    unfold mask; split_ifs; exact hf n; exact le_rfl
  have hmask_low (r : ℕ) (n : ℕ) : mask d r m n + mask d r u n - mask d r v n ≤ mask d r ν n := by
    unfold mask; split_ifs; exact hlower n; linarith
  have apply_weight (r : ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
      pairValue T (mask d r m) w + pairValue T (mask d r u) w - pairValue T (mask d r v) w ≤
        pairValue T (mask d r ν) w := by
    simp only [pairValue, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro n _
    simpa only [sub_mul, add_mul] using mul_le_mul_of_nonneg_right (hmask_low r n) (hw (T - n))
  have h₁ := apply_weight a (mask d b ν) (hmask_nonneg b ν hν)
  have h₂ := apply_weight b (mask d a m) (hmask_nonneg a m hm)
  have sym₁ : pairValue T (mask d b m) (mask d a m) = pairValue T (mask d a m) (mask d b m) :=
    range_pair_comm T _ _
  have sym₂ : pairValue T (mask d b ν) (mask d a m) = pairValue T (mask d a m) (mask d b ν) :=
    range_pair_comm T _ _
  linarith only [h₁, h₂, sym₁, sym₂]

/-! ### Part 2: Model pair lower bound on prescribed residue classes -/

private theorem coprime_of_prod {a b d : ℕ} (h : Nat.Coprime (a * (a + 2) * b * (b + 2)) d) :
    Nat.Coprime a d ∧ Nat.Coprime (a + 2) d ∧ Nat.Coprime b d ∧ Nat.Coprime (b + 2) d := by
  obtain ⟨h1, h2⟩ := Nat.coprime_mul_iff_left.mp h
  obtain ⟨h3, h4⟩ := Nat.coprime_mul_iff_left.mp h1
  obtain ⟨h5, h6⟩ := Nat.coprime_mul_iff_left.mp h3
  exact ⟨h5, h6, h4, h2⟩

private theorem sifted_le_conv_mod {N T d a b w : ℕ}
    (hd : 1 ≤ d) (ha : a < d) (hb : b < d)
    (hcop : Nat.Coprime (a * (a + 2) * b * (b + 2)) d)
    (hTd : Nat.mod T d = Nat.mod (a + b) d)
    (hN : 1 ≤ N) (hlow : 5 * (2 * N) ≤ 4 * T)
    (hahi : a ≤ min (2 * N) (T - N - 1)) :
    let lo := max (N + 1) (T - 2 * N)
    let hi := min (2 * N) (T - N - 1)
    let lo' := lo / d + 1
    let hi' := (hi - a) / d
    ((sifted (affineForbidden (forbidden T) a d) w lo' hi').card : ℝ) ≤
      pairValue T (mask d a (roughWeight (2 * N) w)) (mask d b (roughWeight (2 * N) w)) := by
  intro lo hi lo' hi'
  obtain ⟨hca, hca2, hcb, hcb2⟩ := coprime_of_prod hcop
  let R' := affineForbidden (forbidden T) a d
  let V := sifted R' w lo' hi'
  let f := fun t : ℕ => a + d * t
  have hinj : Set.InjOn f V := by
    intro t₁ _ t₂ _ he
    dsimp only [f] at he
    have : d * t₁ = d * t₂ := Nat.add_left_cancel he
    exact Nat.eq_of_mul_eq_mul_left hd this
  have hwin (t : ℕ) (ht : t ∈ V) :
      N < f t ∧ f t ≤ 2 * N ∧ N < T - f t ∧ T - f t ≤ 2 * N ∧ f t ≤ T := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp ht).1
    have hlo : lo ≤ f t := by
      have hlt : lo < d * lo' := by
        dsimp only [lo']
        exact Nat.lt_mul_div_succ lo hd
      have hmul : d * lo' ≤ d * t := Nat.mul_le_mul_left d h1
      dsimp only [f]
      omega
    have hhi : f t ≤ hi := by
      have hmul : d * t ≤ d * hi' := Nat.mul_le_mul_left d h2
      have hdiv : d * hi' ≤ hi - a := Nat.mul_div_le (hi - a) d
      dsimp only [f]
      omega
    dsimp only [lo, hi] at hlo hhi
    omega
  have hmod (t : ℕ) (ht : t ∈ V) : Nat.mod (f t) d = a ∧ Nat.mod (T - f t) d = b := by
    have hftT := (hwin t ht).2.2.2.2
    have hma : Nat.mod (f t) d = a :=
      (Nat.add_mul_mod_self_left a d t).trans (Nat.mod_eq_of_lt ha)
    refine ⟨hma, ?_⟩
    have h1 : Nat.ModEq d (a + (T - f t)) (f t + (T - f t)) :=
      Nat.ModEq.add_right (T - f t) (show Nat.ModEq d a (f t) from (Nat.mod_eq_of_lt ha).trans hma.symm)
    have h2 : Nat.ModEq d (f t + (T - f t)) (a + b) := by
      rw [Nat.add_sub_of_le hftT]
      exact hTd
    have h3 : Nat.ModEq d (T - f t) b := Nat.ModEq.add_left_cancel' a (h1.trans h2)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hb] at h3
    exact h3
  have hclean_cop (x r : ℕ) (hmr : Nat.mod x d = r) (hcr : Nat.Coprime r d) (hcr2 : Nat.Coprime (r + 2) d)
      {p : ℕ} (hp : p.Prime) (hpd : p ∣ d) : (x : ZMod p) ≠ 0 ∧ (x : ZMod p) ≠ -2 := by
    have hdec : r + d * (x / d) = x := by rw [← hmr]; exact Nat.mod_add_div x d
    constructor
    · intro h0
      have hpx : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h0
      have hpr : p ∣ r := by
        have h' : p ∣ r + d * (x / d) := hdec.symm ▸ hpx
        exact (Nat.dvd_add_left (hpd.trans (dvd_mul_right d _))).mp h'
      exact hp.not_dvd_one (hcr.gcd_eq_one ▸ Nat.dvd_gcd hpr hpd)
    · intro h2
      have h0 : ((x + 2 : ℕ) : ZMod p) = 0 := by
        push_cast; rw [h2]; ring
      have hpx : p ∣ x + 2 := (ZMod.natCast_eq_zero_iff (x + 2) p).mp h0
      have hpr : p ∣ r + 2 := by
        have hdec2 : (r + 2) + d * (x / d) = x + 2 := by omega
        have h' : p ∣ (r + 2) + d * (x / d) := hdec2.symm ▸ hpx
        exact (Nat.dvd_add_left (hpd.trans (dvd_mul_right d _))).mp h'
      exact hp.not_dvd_one (hcr2.gcd_eq_one ▸ Nat.dvd_gcd hpr hpd)
  have hboth (t : ℕ) (ht : t ∈ V) :
      mask d a (roughWeight (2 * N) w) (f t) = 1 ∧
      mask d b (roughWeight (2 * N) w) (T - f t) = 1 := by
    obtain ⟨h1, h2, h3, h4, hftT⟩ := hwin t ht
    obtain ⟨hma, hmb⟩ := hmod t ht
    have hgood := (mem_filter.mp ht).2
    have hres (p : ℕ) (hp : p ∈ FareyBrun.primes w) :
        ((f t : ZMod p) ≠ 0 ∧ (f t : ZMod p) ≠ -2) ∧
        (((T - f t : ℕ) : ZMod p) ≠ 0 ∧ ((T - f t : ℕ) : ZMod p) ≠ -2) := by
      have hprime := (mem_filter.mp hp).2
      by_cases hpd : p ∣ d
      · exact ⟨hclean_cop (f t) a hma hca hca2 hprime hpd,
          hclean_cop (T - f t) b hmb hcb hcb2 hprime hpd⟩
      · have hnot : (f t : ZMod p) ∉ forbidden T p := by
          intro hmem
          apply hgood p hp
          letI : Fact p.Prime := ⟨hprime⟩
          simp only [R', affineForbidden, dif_pos hprime, if_neg hpd, mem_image]
          refine ⟨(f t : ZMod p), hmem, ?_⟩
          have hd0 : (d : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)
          dsimp only [f]
          push_cast
          rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd0]
        have h4ne : (f t : ZMod p) ≠ 0 ∧ (f t : ZMod p) ≠ -2 ∧
            (f t : ZMod p) ≠ (T : ZMod p) ∧ (f t : ZMod p) ≠ (T : ZMod p) + 2 := by
          simpa only [forbidden, mem_insert, mem_singleton, not_or] using hnot
        refine ⟨⟨h4ne.1, h4ne.2.1⟩, ?_⟩
        rw [Nat.cast_sub hftT]
        refine ⟨fun he => h4ne.2.2.1 (sub_eq_zero.mp he).symm, fun he => h4ne.2.2.2 ?_⟩
        linear_combination -he
    constructor
    · rw [mask, if_pos hma, roughWeight, if_pos ⟨by omega, h2, fun p hp => (hres p hp).1⟩]
    · rw [mask, if_pos hmb, roughWeight, if_pos ⟨by omega, h4, fun p hp => (hres p hp).2⟩]
  have hsub : V.image f ⊆ range (T + 1) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (hwin t ht).2.2.2.2)
  have hm_nonneg (r : ℕ) (n : ℕ) : 0 ≤ mask d r (roughWeight (2 * N) w) n := by
    unfold mask; split_ifs; exact (rough_weight_bounds ..).1; exact le_rfl
  calc
    (V.card : ℝ) = ((V.image f).card : ℝ) := by rw [card_image_of_injOn hinj]
    _ = ∑ n ∈ V.image f, mask d a (roughWeight (2 * N) w) n * mask d b (roughWeight (2 * N) w) (T - n) := by
      trans ∑ _n ∈ V.image f, (1 : ℝ)
      · simp
      · apply sum_congr rfl
        intro n hn
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
        rw [(hboth t ht).1, (hboth t ht).2, one_mul]
    _ ≤ pairValue T (mask d a (roughWeight (2 * N) w)) (mask d b (roughWeight (2 * N) w)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (hm_nonneg a n) (hm_nonneg b (T - n)))

private theorem model_pair_lower_mod :
    ∀ᶠ N : ℕ in atTop, ∀ (d a b T w : ℕ) (m : ℝ),
      1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
      Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
      w ≤ FareyBrun.cut ((2 * N) / d) 131072 →
      5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) →
      Nat.mod T 6 = 4 → Nat.mod T d = Nat.mod (a + b) d →
      m ^ 2 * ((2 * N : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) w / 32 ≤
        pairValue T (mask d a (fun n => m * roughWeight (2 * N) w n))
          (mask d b (fun n => m * roughWeight (2 * N) w n)) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp sifted_at_cut
  have ht1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 31 / 32)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  filter_upwards [ht1.eventually_ge_atTop ((M₀ + 64 : ℕ) : ℝ), eventually_ge_atTop (128 : ℕ)]
    with N hbig hN d a b T w m hd hdN ha hb hcop hw hlow hhigh hT hTd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hNd : ((M₀ + 64 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    have h1 : (N : ℝ) ^ (31 / 32 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 32 : ℝ) := by
      rw [show (31 / 32 : ℝ) = 1 - 1 / 32 by norm_num, Real.rpow_sub hNpos, Real.rpow_one]
    exact hbig.trans (h1.le.trans (div_le_div_of_nonneg_left hNpos.le hdpos hdN))
  have h2Nd_ge : M₀ ≤ (2 * N) / d := by
    have hlt : (2 * (N : ℝ)) / (d : ℝ) - 1 < (((2 * N) / d : ℕ) : ℝ) := by
      have hdiv := Nat.lt_mul_div_succ (2 * N) hd
      have hdiv' : (2 * (N : ℝ)) < (d : ℝ) * ((((2 * N) / d : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]
      linarith only [hdiv']
    have hge : (M₀ : ℝ) ≤ (((2 * N) / d : ℕ) : ℝ) := by
      have h1 : (M₀ : ℝ) + 64 ≤ (N : ℝ) / (d : ℝ) := by exact_mod_cast hNd
      have h2 : (2 * (N : ℝ)) / (d : ℝ) = 2 * ((N : ℝ) / (d : ℝ)) := mul_div_assoc 2 (N : ℝ) (d : ℝ)
      have h3 : 0 ≤ (N : ℝ) / (d : ℝ) := div_nonneg hNpos.le hdpos.le
      linarith only [hlt, h1, h2, h3]
    exact_mod_cast hge
  have h16d : 16 * d + 16 ≤ 2 * N := by
    have h1 : (64 : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
      have h' := (le_div_iff₀ hdpos).mp hNd
      push_cast at h'
      nlinarith only [h', hdpos]
    have h2 : 64 * d ≤ N := by exact_mod_cast h1
    omega
  let lo := max (N + 1) (T - 2 * N)
  let hi := min (2 * N) (T - N - 1)
  let lo' := lo / d + 1
  let hi' := (hi - a) / d
  have hahi : a ≤ hi := by dsimp only [hi]; omega
  have hdiff2 : N + 2 * lo ≤ 2 * hi + 4 := by dsimp only [lo, hi]; omega
  have hlo'hi' : lo' ≤ hi' := by
    have h1 : d * (lo / d) ≤ lo := Nat.mul_div_le lo d
    have h2 : hi - a < d * (hi' + 1) := Nat.lt_mul_div_succ (hi - a) hd
    have h2' : hi < a + d * (hi' + 1) := by omega
    have hlt' : d * lo' < d * (hi' + 1) := by
      dsimp only [lo']
      nlinarith only [h1, h2', hdiff2, h16d, ha]
    have hlt := Nat.lt_of_mul_lt_mul_left hlt'
    omega
  have hlen_nat : 2 * N ≤ 8 * (d * (hi' - lo' + 1)) := by
    have h1 : d * (lo / d) ≤ lo := Nat.mul_div_le lo d
    have h2 : hi - a < d * (hi' + 1) := Nat.lt_mul_div_succ (hi - a) hd
    have h2' : hi < a + d * (hi' + 1) := by omega
    have h4 : d * (hi' - lo' + 1) + d * lo' = d * (hi' + 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    dsimp only [lo'] at h4
    nlinarith only [h1, h2', h4, hdiff2, h16d, ha]
  have hlen_div : (2 * N) / d ≤ 8 * (hi' - lo' + 1) := by
    have h1 : d * ((2 * N) / d) ≤ 2 * N := Nat.mul_div_le (2 * N) d
    exact Nat.le_of_mul_le_mul_left (h1.trans (hlen_nat.trans_eq (by ring))) hd
  let R' := affineForbidden (forbidden T) a d
  have hlocal := affine_admissible (forbidden T) a d (admissible hT)
  have hV : 0 ≤ density R' w := density_nonneg R' w (fun p hp => (hlocal p hp).2)
  have hsift := hM₀ ((2 * N) / d) h2Nd_ge (restrictAt R' w) (restrict_admissible R' w hlocal) lo' hi' hlo'hi' hlen_div
  dsimp only at hsift
  rw [restrict_density R' hw, restrict_sifted R' hw] at hsift
  have hlen_real : ((2 * N : ℝ) / (d : ℝ)) / 32 ≤ ((hi' - lo' + 1 : ℕ) : ℝ) / 4 := by
    have h1 : (2 * N : ℝ) ≤ 8 * (d : ℝ) * ((hi' - lo' + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlen_nat.trans_eq (by ring)
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h1]
  have hbase : ((2 * N : ℝ) / (d : ℝ)) * density R' w / 32 ≤
      pairValue T (mask d a (roughWeight (2 * N) w)) (mask d b (roughWeight (2 * N) w)) := by
    have h1 : ((2 * N : ℝ) / (d : ℝ)) * density R' w / 32 ≤ ((hi' - lo' + 1 : ℕ) : ℝ) * density R' w / 4 := by
      have := mul_le_mul_of_nonneg_right hlen_real hV
      linarith only [this]
    exact h1.trans (hsift.trans (sifted_le_conv_mod hd ha hb hcop hTd (by omega) hlow hahi))
  have hpull : pairValue T (mask d a (fun n => m * roughWeight (2 * N) w n))
        (mask d b (fun n => m * roughWeight (2 * N) w n)) =
      m ^ 2 * pairValue T (mask d a (roughWeight (2 * N) w)) (mask d b (roughWeight (2 * N) w)) := by
    unfold pairValue
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    unfold mask
    split_ifs <;> ring
  rw [hpull]
  calc
    m ^ 2 * ((2 * N : ℝ) / (d : ℝ)) * density R' w / 32 =
        m ^ 2 * (((2 * N : ℝ) / (d : ℝ)) * density R' w / 32) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (sq_nonneg m)

/-! ### Part 3: Relative divisor moment and physical presieve in a residue class -/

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
  have hy₁ : (y : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 131072) :=
    (Nat.cast_le.mpr hy).trans (Nat.floor_le (Real.rpow_nonneg hx.le _))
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
    _ ≤ (c * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 / 8 : ℝ) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hx.le _) hbig'
    _ = ((X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) * (c * (X : ℝ) ^ (-(1 / 8 : ℝ))) := by
      rw [show (X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (1 - 1 / 4 : ℝ) by
        rw [Real.rpow_sub hx, Real.rpow_one]]
      rw [mul_assoc, ← Real.rpow_add hx,
        show (X : ℝ) ^ (1 - 1 / 4 : ℝ) * (c * (X : ℝ) ^ (-(1 / 8 : ℝ))) =
          c * ((X : ℝ) ^ (1 - 1 / 4 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ))) by ring,
        ← Real.rpow_add hx]
      norm_num
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left hx.le (Nat.cast_pos.mpr hD) hd) hV
      (mul_nonneg hc.le (Real.rpow_nonneg hx.le _)) (div_nonneg hx.le (Nat.cast_nonneg _))

private theorem expand_short_divisors (P : Finset ℕ) (n D : ℕ) (hn : 0 < n) (hP : n.primeFactors ⊆ P)
    (F : ℕ → ℝ) :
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

private theorem double_divisor_expand (A U : Finset ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ A, (∑ d ∈ U, if d ∣ n then F d else 0) * (∑ e ∈ U, if e ∣ n + 2 then F e else 0)) =
      ∑ d ∈ U, ∑ e ∈ U, (F d * F e) * ((A.filter (fun n => d ∣ n ∧ e ∣ n + 2)).card : ℝ) := by
  simp_rw [sum_mul_sum]
  rw [sum_comm (s := A) (t := U)]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have he (n : ℕ) : (if d ∣ n then F d else 0) * (if e ∣ n + 2 then F e else 0) =
      if d ∣ n ∧ e ∣ n + 2 then F d * F e else 0 := by split_ifs <;> simp_all
  simp_rw [he]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private theorem double_divisor_count_mod (R : (p : ℕ) → Finset (ZMod p)) (y B d a u v : ℕ) (A : Finset ℕ)
    (hr : ∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5)
    (hA : A ⊆ sifted R y 0 B) (hAmod : ∀ n ∈ A, Nat.mod n d = a)
    (hd : 1 ≤ d) (hca : Nat.Coprime a d) (hca2 : Nat.Coprime (a + 2) d)
    (hu : 0 < u) (hv : 0 < v) (ht : u * v ≤ B / d)
    (hcost : ((y ^ (8 * (128 + 2)) : ℕ) : ℝ) ^ 2 ≤
      ((B / d : ℕ) : ℝ) / ((u * v : ℕ) : ℝ) * density (affineForbidden R a d) y) :
    ((A.filter (fun n => u ∣ n ∧ v ∣ n + 2)).card : ℝ) ≤
      17 * (((B : ℝ) / (d : ℝ)) / ((u * v : ℕ) : ℝ)) * density (affineForbidden R a d) y *
        (u.divisors.card : ℝ) ^ 3 * (v.divisors.card : ℝ) ^ 3 := by
  let S := A.filter (fun n => u ∣ n ∧ v ∣ n + 2)
  let Xd := B / d
  let R' := affineForbidden R a d
  let l := u.lcm v
  let g := u.gcd v
  let V := density R' y
  let D := (u * v : ℕ)
  have hlocal := affine_admissible R a d hr
  have hV : 0 ≤ V := density_nonneg R' y (fun p hp => (hlocal p hp).2)
  have hD : 0 < D := Nat.mul_pos hu hv
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hl : 0 < l := Nat.lcm_pos hu hv
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hld : l ∣ D := Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
  have hτ := (tau_dvd hD hld).trans (tau_mul_le hu hv)
  have hτ' : (l.divisors.card : ℝ) ^ 3 ≤ (u.divisors.card : ℝ) ^ 3 * (v.divisors.card : ℝ) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hτ) 3
  have htau : (1 : ℝ) ≤ (l.divisors.card : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr (tau_pos hl))
  change (S.card : ℝ) ≤ 17 * (((B : ℝ) / (d : ℝ)) / D) * V * (u.divisors.card : ℝ) ^ 3 * (v.divisors.card : ℝ) ^ 3
  rcases S.eq_empty_or_nonempty with hz | hne
  · rw [hz, card_empty, Nat.cast_zero]; positivity
  obtain ⟨n₀, hn₀⟩ := hne
  obtain ⟨ha₀, hu₀, hv₀⟩ := mem_filter.mp hn₀
  have hn_eq (n : ℕ) (hn : n ∈ A) : a + d * (n / d) = n := by
    rw [← hAmod n hn]
    exact Nat.mod_add_div n d
  have hcop_u : u.Coprime d := by
    by_contra h
    obtain ⟨p, hpr, hpu, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpn : p ∣ a + d * (n₀ / d) := (hn_eq n₀ ha₀).symm ▸ (hpu.trans hu₀)
    have hpa : p ∣ a := (Nat.dvd_add_left (hpd.trans (dvd_mul_right d _))).mp hpn
    exact hpr.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd hpa hpd)
  have hcop_v : v.Coprime d := by
    by_contra h
    obtain ⟨p, hpr, hpv, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpn : p ∣ (a + 2) + d * (n₀ / d) := by
      have : (a + 2) + d * (n₀ / d) = n₀ + 2 := by have := hn_eq n₀ ha₀; omega
      exact this.symm ▸ (hpv.trans hv₀)
    have hpa : p ∣ a + 2 := (Nat.dvd_add_left (hpd.trans (dvd_mul_right d _))).mp hpn
    exact hpr.not_dvd_one (hca2.gcd_eq_one ▸ Nat.dvd_gcd hpa hpd)
  have hcop_l : d.Coprime l := ((hcop_u.mul_left hcop_v).coprime_dvd_left hld).symm
  have hg₁ : g ∣ n₀ := (Nat.gcd_dvd_left ..).trans hu₀
  have hg₂ : g ∣ n₀ + 2 := (Nat.gcd_dvd_right ..).trans hv₀
  have hg2 := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right hg₁).mp hg₂)
  have hinj : Set.InjOn (fun n => n / d) S := by
    intro n₁ h₁ n₂ h₂ he
    have ha₁ := (mem_filter.mp h₁).1
    have ha₂ := (mem_filter.mp h₂).1
    exact (hn_eq n₁ ha₁).symm.trans ((congrArg (fun k => a + d * k) he).trans (hn_eq n₂ ha₂))
  have hsub : S.image (fun n => n / d) ⊆ (sifted R' y 0 Xd).filter (fun t => Nat.ModEq l t (n₀ / d)) := by
    intro t ht
    obtain ⟨n, hnS, rfl⟩ := mem_image.mp ht
    obtain ⟨ha, hu', hv'⟩ := mem_filter.mp hnS
    obtain ⟨hI, hgood⟩ := mem_filter.mp (hA ha)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (mem_Icc.mp hI).2⟩, ?_⟩, ?_⟩
    · intro p hp hbad
      have hprime := (mem_filter.mp hp).2
      letI : Fact p.Prime := ⟨hprime⟩
      simp only [R', affineForbidden, dif_pos hprime] at hbad
      by_cases hpd : p ∣ d
      · simpa only [if_pos hpd, notMem_empty] using hbad
      rw [if_neg hpd] at hbad
      obtain ⟨w, hw, hw'⟩ := mem_image.mp hbad
      apply hgood p hp
      have h₀ : (d : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)
      have h₁ := (div_eq_iff h₀).mp hw'
      have h₂ := congrArg (fun k : ℕ => (k : ZMod p)) (hn_eq n ha)
      simp only [Nat.cast_add, Nat.cast_mul] at h₂
      have heq : (n : ZMod p) = w := by linear_combination -h₁ - h₂
      rwa [heq]
    · have h₁ := hu'.modEq_zero_nat.trans hu₀.modEq_zero_nat.symm
      have h₂ := hv'.modEq_zero_nat.trans hv₀.modEq_zero_nat.symm
      have hlmod : Nat.ModEq l n n₀ := Nat.mod_lcm h₁ (Nat.ModEq.add_right_cancel' 2 h₂)
      rw [← hn_eq n ha, ← hn_eq n₀ ha₀] at hlmod
      exact Nat.ModEq.cancel_left_of_coprime hcop_l.symm (Nat.ModEq.add_left_cancel' a hlmod)
  have hcard : S.card ≤ ((sifted R' y 0 Xd).filter (fun t => Nat.ModEq l t (n₀ / d))).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hsum := (Nat.cast_le.mpr hcard).trans (sifted_progression R' y Xd (n₀ / d) hl hlocal)
  have hDX : (l : ℝ) ≤ Xd := Nat.cast_le.mpr ((Nat.le_of_dvd hD hld).trans ht)
  have h₁ : 1 ≤ (Xd : ℝ) / l := (one_le_div hl').mpr hDX
  have hmul : (g : ℝ) * (l : ℝ) = D := by exact_mod_cast Nat.gcd_mul_lcm u v
  have hg' : (g : ℝ) ≤ 2 := by exact_mod_cast hg2
  have hratio : (Xd : ℝ) / l ≤ 2 * ((Xd : ℝ) / D) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hl' hD']
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg' hl'.le) (Nat.cast_nonneg Xd)
    rw [hmul] at hh
    linarith only [hh]
  have hhead : 4 * ((Xd : ℝ) / l + 1) ≤ 16 * ((Xd : ℝ) / D) := by linarith only [h₁, hratio]
  have hc := hcost.trans (le_mul_of_one_le_right (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hD'.le) hV) htau)
  have hh := mul_le_mul_of_nonneg_right hhead (mul_nonneg hV (pow_nonneg (Nat.cast_nonneg (α := ℝ) l.divisors.card) 3))
  have ht₃ : (S.card : ℝ) ≤ 17 * ((Xd : ℝ) / D) * V * (l.divisors.card : ℝ) ^ 3 := by
    change (S.card : ℝ) ≤ 4 * ((Xd : ℝ) / l + 1) * (V * (l.divisors.card : ℝ) ^ 3) + _ at hsum
    change ((y ^ (8 * (128 + 2)) : ℕ) : ℝ) ^ 2 ≤ ((Xd : ℝ) / D) * V * (l.divisors.card : ℝ) ^ 3 at hc
    linarith only [hsum, hc, hh]
  have hXd : (Xd : ℝ) ≤ (B : ℝ) / (d : ℝ) := Nat.cast_div_le
  have ht₄ : (S.card : ℝ) ≤ 17 * (((B : ℝ) / (d : ℝ)) / D) * V * (l.divisors.card : ℝ) ^ 3 :=
    ht₃.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hXd hD'.le) (by norm_num)) hV)
      (pow_nonneg (Nat.cast_nonneg _) 3))
  exact ht₄.trans ((mul_le_mul_of_nonneg_left hτ' (by positivity : 0 ≤ 17 * (((B : ℝ) / (d : ℝ)) / D) * V)).trans_eq (by ring))

set_option maxRecDepth 8192 in
private theorem rough_divisor_moment_mod (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (d a y : ℕ),
        1 ≤ d → (d : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) →
        Nat.Coprime a d → Nat.Coprime (a + 2) d →
        y ≤ FareyBrun.cut (B / d) 131072 →
        (∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) →
        A ⊆ sifted R y 0 B →
        (∀ n ∈ A, Nat.mod n d = a ∧ 0 < n ∧ ∀ p ∈ y.primesLE, ¬p ∣ n ∧ ¬p ∣ n + 2) →
        (∑ n ∈ A, (n.divisors.card : ℝ) ^ m * ((n + 2).divisors.card : ℝ) ^ m) ≤
          C * ((B : ℝ) / (d : ℝ)) * density (affineForbidden R a d) y *
            (primeProduct ((B + 2).primesLE \ y.primesLE)) ^ D := by
  let k := 64 * m
  obtain ⟨D, hE⟩ := divisor_euler_bound (k + 3)
  let c := (2 : ℝ) ^ k
  refine ⟨17 * c ^ 2, 2 * D, by dsimp only [c]; positivity, ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp absorb_progression_round_local
  let M1 := max M₀ (2 ^ 32)
  have ht1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have ht2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [ht1.eventually_ge_atTop ((M1 + 4 : ℕ) : ℝ),
    ht2.eventually_ge_atTop (16 : ℝ), eventually_ge_atTop (16 : ℕ)]
    with B hbig hbig2 hB R A d a y hd hdB hca hca2 hy hr hA hrough
  let Xd := B / d
  let R' := affineForbidden R a d
  let V := (Xd : ℝ) ^ (1 / 32 : ℝ)
  let Y := ⌈V⌉₊
  let P := (B + 2).primesLE \ y.primesLE
  let U := (Icc 1 (Y ^ 2)).filter (fun u => u.primeFactors ⊆ P)
  let F := fun n : ℕ => (n.divisors.card : ℝ) ^ k
  let G := fun n : ℕ => (n.divisors.card : ℝ) ^ (k + 3) / n
  let Ω := density R' y
  have hBpos : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hBd_ge : (B : ℝ) ^ (3 / 4 : ℝ) ≤ (B : ℝ) / (d : ℝ) := by
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.rpow_sub hBpos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hBpos.le hdpos hdB
  have hXd_gt : (B : ℝ) / (d : ℝ) - 1 < (Xd : ℝ) := by
    have hdiv : (B : ℝ) < (d : ℝ) * ((Xd : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ B hd
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]
    linarith only [hdiv]
  have hXd_big : M1 ≤ Xd := by
    have h1 : (M1 : ℝ) + 4 ≤ (B : ℝ) / (d : ℝ) := by
      have h0 : ((M1 + 4 : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) := hbig.trans hBd_ge
      rw [Nat.cast_add, Nat.cast_ofNat] at h0
      exact h0
    have h2 : (M1 : ℝ) ≤ (Xd : ℝ) := by linarith only [h1, hXd_gt]
    exact_mod_cast h2
  have hXd_half : (B : ℝ) ^ (3 / 4 : ℝ) / 2 ≤ (Xd : ℝ) := by
    have h4 : (4 : ℝ) ≤ (B : ℝ) ^ (3 / 4 : ℝ) := by
      have h4' : (4 : ℝ) ≤ ((M1 + 4 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_ofNat]
        linarith only [Nat.cast_nonneg (α := ℝ) M1]
      exact h4'.trans hbig
    linarith only [hXd_gt, hBd_ge, h4]
  have hx : 0 < (Xd : ℝ) := by
    have : (2 ^ 32 : ℕ) ≤ Xd := (le_max_right ..).trans hXd_big
    exact Nat.cast_pos.mpr (by omega)
  have h₁ : 1 ≤ (Xd : ℝ) := Nat.one_le_cast.mpr (by have : 2 ^ 32 ≤ Xd := (le_max_right ..).trans hXd_big; omega)
  have hV : 2 ≤ V := by
    have h1 : (2 ^ 32 : ℝ) ≤ (Xd : ℝ) := by exact_mod_cast (le_max_right M₀ (2 ^ 32)).trans hXd_big
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rw [show ((2 ^ 32 : ℝ)) ^ (1 / 32 : ℝ) = 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h2
    exact h2
  have hY : 2 ≤ Y := by exact_mod_cast hV.trans (Nat.le_ceil V)
  have hY' : (Y : ℝ) ≤ (Xd : ℝ) ^ (1 / 16 : ℝ) := by
    have he : V ^ 2 = (Xd : ℝ) ^ (1 / 16 : ℝ) := by
      dsimp only [V]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
    rw [← he]
    nlinarith only [Nat.ceil_lt_add_one (show 0 ≤ V by linarith only [hV]), hV, sq_nonneg (V - 2)]
  have hlarge : B + 2 < Y ^ 64 := by
    have he : V ^ 64 = (Xd : ℝ) ^ 2 := by
      dsimp only [V]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
    have hh := pow_le_pow_left₀ (show 0 ≤ V by linarith only [hV]) (Nat.le_ceil V) 64
    rw [he] at hh
    have hsq : ((B : ℝ) ^ (3 / 4 : ℝ) / 2) ^ 2 ≤ (Xd : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hXd_half 2
    have hpow : ((B : ℝ) ^ (3 / 4 : ℝ) / 2) ^ 2 = (B : ℝ) * (B : ℝ) ^ (1 / 2 : ℝ) / 4 := by
      rw [div_pow, ← Real.rpow_mul_natCast hBpos.le]
      have : (B : ℝ) ^ ((3 / 4 : ℝ) * (2 : ℕ)) = (B : ℝ) * (B : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num, Real.rpow_add hBpos, Real.rpow_one]
      rw [this]; norm_num
    rw [hpow] at hsq
    have hBgt : (B : ℝ) + 2 < (B : ℝ) * (B : ℝ) ^ (1 / 2 : ℝ) / 4 := by
      change (16 : ℝ) ≤ (B : ℝ) ^ (1 / 2 : ℝ) at hbig2
      have hB16 : (16 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith only [hbig2, hB16]
    exact_mod_cast (hBgt.trans_le (hsq.trans hh))
  have hends (u : ℕ) (hu : u ∈ U) := mem_Icc.mp (mem_filter.mp hu).1
  have hlev (u v : ℕ) (hu : u ∈ U) (hv : v ∈ U) : ((u * v : ℕ) : ℝ) ≤ (Xd : ℝ) ^ (1 / 4 : ℝ) := by
    have h₀ := Nat.mul_le_mul (hends u hu).2 (hends v hv).2
    have hh : u * v ≤ Y ^ 4 := h₀.trans_eq (by ring)
    apply (Nat.cast_le.mpr hh).trans
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg Y) hY' 4).trans_eq (by rw [← Real.rpow_mul_natCast hx.le]; norm_num)
  have hlocal := affine_admissible R a d hr
  have hC₀ : 0 ≤ c := by dsimp only [c]; positivity
  have hΩ : 0 ≤ Ω := density_nonneg R' y (fun p hp => (hlocal p hp).2)
  have hs (n : ℕ) (hn : 0 < n) (hbound : n ≤ B + 2) (hr' : ∀ p ∈ y.primesLE, ¬p ∣ n) :
      (n.divisors.card : ℝ) ^ m ≤ c * ∑ u ∈ U, if u ∣ n then F u else 0 := by
    have hp' : n.primeFactors ⊆ P := by
      intro p hp
      refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hbound,
        Nat.prime_of_mem_primeFactors hp⟩, fun hh => hr' p hh (Nat.dvd_of_mem_primeFactors hp)⟩
    have hh := short_divisor_sum hn hY (hbound.trans_lt hlarge) m
    change _ ≤ c * (∑ u ∈ n.divisors.filter (fun u => u ≤ Y ^ 2), F u) at hh
    rwa [expand_short_divisors P n (Y ^ 2) hn hp' F] at hh
  have hF (n : ℕ) : 0 ≤ F n := pow_nonneg (Nat.cast_nonneg _) _
  have hpoint (n : ℕ) (hn : n ∈ A) :
      (n.divisors.card : ℝ) ^ m * ((n + 2).divisors.card : ℝ) ^ m ≤
        c ^ 2 * ((∑ u ∈ U, if u ∣ n then F u else 0) * (∑ v ∈ U, if v ∣ n + 2 then F v else 0)) := by
    have hnx := (mem_Icc.mp (mem_filter.mp (hA hn)).1).2
    obtain ⟨_, hn₀, hh⟩ := hrough n hn
    exact (mul_le_mul (hs n hn₀ (by omega) (fun p hp => (hh p hp).1))
      (hs (n + 2) (by omega) (by omega) (fun p hp => (hh p hp).2))
      (pow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg hC₀ (sum_nonneg (fun u _ => by split_ifs <;> simp_all)))).trans_eq (by ring)
  have hround := hM₀ Xd ((le_max_left ..).trans hXd_big)
  have hb (u v : ℕ) (hu : u ∈ U) (hv : v ∈ U) :
      (F u * F v) * ((A.filter (fun n => u ∣ n ∧ v ∣ n + 2)).card : ℝ) ≤
        (17 * ((B : ℝ) / (d : ℝ)) * Ω) * (G u * G v) := by
    have hu' : 0 < u := (hends u hu).1
    have hv' : 0 < v := (hends v hv).1
    have hDX : u * v ≤ Xd := Nat.cast_le.mp ((hlev u v hu hv).trans
      ((Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one _)))
    have hh := double_divisor_count_mod R y B d a u v A hr hA (fun n hn => (hrough n hn).1)
      hd hca hca2 hu' hv' hDX (hround R' y (u * v) (Nat.mul_pos hu' hv') hy (hlev u v hu hv) hlocal)
    apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (hF u) (hF v))).trans_eq
    simp only [F, G, Ω, pow_add, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  have hEuler := hE P U (Y ^ 2) (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
    (fun u hu => ⟨(hends u hu).1, (hends u hu).2, (mem_filter.mp hu).2⟩)
  change (∑ u ∈ U, G u) ≤ primeProduct P ^ D at hEuler
  have hSum := sum_le_sum (s := U) (fun u hu => sum_le_sum (s := U) (fun v hv => hb u v hu hv))
  simp only [← mul_sum, ← sum_mul] at hSum
  apply (sum_le_sum hpoint).trans
  rw [← mul_sum, double_divisor_expand]
  have hsq := pow_le_pow_left₀ (sum_nonneg (fun u _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg u))) hEuler 2
  calc
    _ ≤ c ^ 2 * ((17 * ((B : ℝ) / (d : ℝ)) * Ω) * ((∑ u ∈ U, G u) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hSum.trans_eq (by ring)) (sq_nonneg c)
    _ ≤ c ^ 2 * ((17 * ((B : ℝ) / (d : ℝ)) * Ω) * (primeProduct P ^ D) ^ 2) := by gcongr
    _ = _ := by
      rw [← pow_mul (primeProduct P), Nat.mul_comm D 2]
      change c ^ 2 * (17 * ((B : ℝ) / (d : ℝ)) * Ω * primeProduct P ^ (2 * D)) =
        17 * c ^ 2 * ((B : ℝ) / (d : ℝ)) * Ω * primeProduct P ^ (2 * D)
      ring

private theorem relative_divisor_moment_mod (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (d a y z : ℕ),
        1 ≤ d → (d : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) →
        Nat.Coprime a d → Nat.Coprime (a + 2) d →
        y ≤ z → z ≤ FareyBrun.cut (B / d) 131072 →
        (∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) →
        A ⊆ sifted R y 0 B →
        (∀ n ∈ A, Nat.mod n d = a ∧ 0 < n ∧ ∀ p ∈ y.primesLE, ¬p ∣ n ∧ ¬p ∣ n + 2) →
        (∑ n ∈ A, (n.divisors.card : ℝ) ^ m * ((n + 2).divisors.card : ℝ) ^ m) ≤
          C * ((B : ℝ) / (d : ℝ)) * density (affineForbidden R a d) z *
            ((1 + Real.log ((B : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1))) ^ D := by
  obtain ⟨C, D, hC, hm⟩ := rough_divisor_moment_mod m
  obtain ⟨K, hK, hband⟩ := prime_product_band
  refine ⟨C * K ^ (20 + D), 20 + D, by positivity, ?_⟩
  have ht1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [hm, ht1.eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (4 : ℕ)]
    with B hB hbig hB4 R A d a y z hd hdB hca hca2 hyz hz hr hA hn
  have hBpos : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hXd2 : 2 ≤ B / d := by
    have hBd : (B : ℝ) ^ (3 / 4 : ℝ) ≤ (B : ℝ) / (d : ℝ) := by
      rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.rpow_sub hBpos, Real.rpow_one]
      exact div_le_div_of_nonneg_left hBpos.le hdpos hdB
    have hlt : (B : ℝ) / (d : ℝ) - 1 < ((B / d : ℕ) : ℝ) := by
      have hdiv : (B : ℝ) < (d : ℝ) * (((B / d : ℕ) : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ B hd
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]; linarith only [hdiv]
    change (4 : ℝ) ≤ (B : ℝ) ^ (3 / 4 : ℝ) at hbig
    exact_mod_cast (show (2 : ℝ) ≤ ((B / d : ℕ) : ℝ) by linarith only [hbig, hBd, hlt])
  have hzXd : z ≤ B / d := hz.trans ((FareyBrun.cut_le_sqrt (B / d) 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self _))
  have hzB : z ≤ B := hzXd.trans (Nat.div_le_self B d)
  let L := (1 + Real.log ((B : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1))
  have hden : 0 ≤ 1 + Real.log ((y : ℝ) + 1) := by
    have h := Real.log_nonneg (show 1 ≤ (y : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
    linarith only [h]
  have hL : 0 ≤ L := div_nonneg (by have := Real.log_nonneg (show 1 ≤ (B : ℝ) + 3 by linarith only [Nat.cast_nonneg (α := ℝ) B]); linarith) hden
  have h₁ := hband (B + 2) y (by omega)
  have he : ((B + 2 : ℕ) : ℝ) + 1 = (B : ℝ) + 3 := by push_cast; ring
  rw [he, mul_div_assoc] at h₁
  have h₂ : primeProduct (z.primesLE \ y.primesLE) ≤ K * L := by
    apply (hband z y hyz).trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
    apply div_le_div_of_nonneg_right _ hden
    have hg := Real.log_le_log (by positivity : 0 < (z : ℝ) + 1)
      (show (z : ℝ) + 1 ≤ (B : ℝ) + 3 by linarith only [show (z : ℝ) ≤ B from Nat.cast_le.mpr hzB])
    linarith only [hg]
  have hprod (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) : 0 ≤ primeProduct S :=
    prod_nonneg (fun p hp => by
      have hh : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (hs p hp).two_le
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith only [hh])))
  have hp (w : ℕ) : 0 ≤ primeProduct (w.primesLE \ y.primesLE) :=
    hprod _ (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  let R' := affineForbidden R a d
  have hlocal := affine_admissible R a d hr
  have hV := density_nonneg R' z (fun p hp => (hlocal p hp).2)
  have hd_cut := (density_cut R' hyz hlocal).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp z) h₂ 20) hV)
  apply (hB R A d a y hd hdB hca hca2 (hyz.trans hz) hr hA hn).trans
  calc
    _ ≤ C * ((B : ℝ) / (d : ℝ)) * (density R' z * (K * L) ^ 20) * (K * L) ^ D :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd_cut (by positivity))
        (pow_le_pow_left₀ (hp (B + 2)) h₁ D) (pow_nonneg (hp (B + 2)) _) (by positivity)
    _ = _ := by dsimp only [L]; rw [pow_add, pow_add]; simp only [mul_pow]; ring

private theorem slice_estimate_mod (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (d a T z y : ℕ) (A : Finset ℕ),
        1 ≤ d → (d : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) →
        Nat.Coprime a d → Nat.Coprime (a + 2) d →
        Nat.mod T 6 = 4 → z ≤ FareyBrun.cut (B / d) 131072 → y ≤ z →
        A ⊆ (partners B T z).filter (fun n => Nat.mod n d = a) →
        (∑ n ∈ slice A y, divisorMoment m n) ≤
          C * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) z *
            ((1 + Real.log ((B : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1))) ^ D := by
  obtain ⟨C, D, hC, hm⟩ := relative_divisor_moment_mod m
  refine ⟨C, D, hC, ?_⟩
  filter_upwards [hm] with B hB d a T z y A hd hdB hca hca2 hT hz hy hA
  apply hB (forbidden T) (slice A y) d a y z hd hdB hca hca2 hy hz (admissible hT)
  · intro n hn
    obtain ⟨ha, h₁, h₂⟩ := mem_filter.mp hn
    obtain ⟨hp, _⟩ := mem_filter.mp (hA ha)
    obtain ⟨hb, h₃, h₄⟩ := mem_filter.mp hp
    obtain ⟨hnT, hnB⟩ := le_min_iff.mp (mem_Icc.mp hb).2
    exact four_clean hnT hnB h₁ h₂ (clean_mono hy h₃) (clean_mono hy h₄)
  · intro n hn
    obtain ⟨ha, h₁, h₂⟩ := mem_filter.mp hn
    obtain ⟨hp, hmod⟩ := mem_filter.mp (hA ha)
    exact ⟨hmod, (mem_Icc.mp (mem_filter.mp hp).1).1, fun p hp' => ⟨h₁ p hp', h₂ p hp'⟩⟩

private theorem physical_presieve_mod (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (d a T z b K : ℕ) (A : Finset ℕ) (α δ : ℝ),
        1 ≤ d → (d : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) →
        Nat.Coprime a d → Nat.Coprime (a + 2) d →
        Nat.mod T 6 = 4 → 2 ≤ z → z ≤ FareyBrun.cut (B / d) 131072 → D + 3 ≤ b →
        A ⊆ (partners B T z).filter (fun n => Nat.mod n d = a) →
        0 < α → α ≤ 1 → α * Real.log ((B : ℝ) + 3) ≤ Real.log (z : ℝ) → 0 ≤ δ →
        (∑ n ∈ A, tolerance z n δ * pairEnvelope z b K n * divisorMoment m n) ≤
          C * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) z *
            ((δ + 18 / (2 : ℝ) ^ K) / α ^ D) := by
  obtain ⟨C, D, hC, hs⟩ := slice_estimate_mod (m + 2)
  refine ⟨C, D, hC, ?_⟩
  filter_upwards [hs] with B hB d a T z b K A α δ hd hdB hca hca2 hT hz hzB hb hA hα ha hscale hδ
  let V := C * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) z
  let coeff' := fun j : Index z => (2 * (j.val : ℝ) + 3) ^ 2 / (2 : ℝ) ^ (deg b K j)
  let G := fun n : ℕ => divisorMoment (m + 2) n
  let incl := fun y n : ℕ => if Clean y n ∧ Clean y (n + 2) then G n else 0
  have hG (n : ℕ) : 0 ≤ G n := by dsimp only [G, divisorMoment]; positivity
  have hI (y n : ℕ) : 0 ≤ incl y n := by dsimp only [incl]; split_ifs <;> simp_all
  have hc (j : Index z) : 0 ≤ coeff' j := by dsimp only [coeff']; positivity
  have hlocal := affine_admissible (forbidden T) a d (admissible hT)
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hC.le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (density_nonneg _ _ (fun p hp => (hlocal p hp).2))
  have hpt (n : ℕ) (hn : n ∈ A) : tolerance z n δ * pairEnvelope z b K n * divisorMoment m n ≤
      δ * incl z n + ∑ j : Index z, coeff' j * incl (bottom j) n := by
    have hn' : 0 < n := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hA hn)).1).1).1
    have hrest : 0 ≤ ∑ j : Index z, coeff' j * incl (bottom j) n :=
      sum_nonneg (fun j _ => mul_nonneg (hc j) (hI _ _))
    by_cases h : Clean z n ∧ Clean z (n + 2)
    · have hm : divisorMoment m n ≤ G n := by
        apply mul_le_mul
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (tau_pos hn')) (by omega)
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (tau_pos (by omega))) (by omega)
        · positivity
        · positivity
      simp only [tolerance, if_pos h, pairEnvelope, (envelope_clean hz h.1 b K).1,
        (envelope_clean hz h.2 b K).1, one_mul, mul_one, incl] at *
      exact (mul_le_mul_of_nonneg_left hm hδ).trans (by linarith only [hrest])
    · simp only [tolerance, if_neg h, one_mul]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hδ (hI z n)))
      by_cases he : pairEnvelope z b K n = 0
      · rw [he, zero_mul]; exact hrest
      obtain ⟨j, h₁, h₂, hj⟩ := last_occupied hz hn' b K m h he
      have hsingle := single_le_sum (s := (univ : Finset (Index z)))
        (f := fun i => coeff' i * incl (bottom i) n)
        (fun i _ => mul_nonneg (hc i) (hI _ _)) (mem_univ j)
      apply le_trans _ hsingle
      simpa only [incl, if_pos (And.intro h₁ h₂), coeff', G] using hj
  have hrow (y : ℕ) (hy : y ≤ z) :
      (∑ n ∈ A, incl y n) ≤ V * ((1 + Real.log ((B : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1))) ^ D := by
    dsimp only [incl]
    rw [← sum_filter]
    exact hB d a T z y A hd hdB hca hca2 hT hzB hy hA
  have hratio (y : ℕ) : 0 ≤ (1 + Real.log ((B : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1)) := by
    have h₁ := Real.log_nonneg (show 1 ≤ (B : ℝ) + 3 by linarith only [Nat.cast_nonneg (α := ℝ) B])
    have h₂ := Real.log_nonneg (show 1 ≤ (y : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
    exact div_nonneg (by linarith only [h₁]) (by linarith only [h₂])
  have hzrow := (hrow z le_rfl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hratio z) (full_log_ratio hα ha (by omega) hscale) D) hV)
  have hjrow (j : Index z) := (hrow (bottom j) (bottom_le hz j)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hratio (bottom j)) (RoughModel.edge_log_ratio hα ha (by omega) hscale (j.val + 1)) D) hV)
  apply (sum_le_sum hpt).trans
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left hzrow hδ)
    (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hjrow j) (hc j)))).trans
  have hterm (j : Index z) : coeff' j * (V * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) =
      V * (coeff' j * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) := by ring
  simp_rw [hterm]
  rw [← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (rank_sum (z := z) b K D hb hα) hV
  apply (add_le_add le_rfl hh).trans_eq
  change δ * (V * (1 / α) ^ D) + V * (18 / ((2 : ℝ) ^ K * α ^ D)) = V * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D)
  rw [one_div_pow]
  field_simp
  <;> ring

/-! ### Part 4: Squares debit and density in a residue class -/

private theorem square_divisor_step (M j : ℕ) (hj : 0 < j) :
    M / (j + 1) ^ 2 + M / (j + 1) ≤ M / j := by
  let a := M / (j + 1) ^ 2
  let b := M / (j + 1)
  have ha : a * (j + 1) ≤ b := (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr
    (by simpa only [Nat.mul_assoc, ← sq] using Nat.div_mul_le_self M ((j + 1) ^ 2))
  apply (Nat.le_div_iff_mul_le hj).mpr
  calc
    (a + b) * j = a * j + b * j := Nat.add_mul _ _ _
    _ ≤ b + b * j := Nat.add_le_add_right ((Nat.mul_le_mul_left a (Nat.le_succ j)).trans ha) _
    _ = b * (j + 1) := by ring
    _ ≤ M := Nat.div_mul_le_self M (j + 1)

private theorem rough_square_loss_mod (B z d r : ℕ) (hz : 0 < z) (hd : 1 ≤ d) (hdz : d ≤ z) :
    ((Icc 1 B).filter (fun m => Nat.mod m d = r ∧ Rough z m ∧ ¬Squarefree m)).card ≤
      (B / d) / z + Nat.sqrt B := by
  let E := (Icc 1 B).filter (fun m => Nat.mod m d = r ∧ Rough z m ∧ ¬Squarefree m)
  let P := (Ioc z (Nat.sqrt B)).filter Nat.Prime
  let A (p : ℕ) := (Icc 1 B).filter (fun m => Nat.mod m d = r ∧ p ^ 2 ∣ m)
  have hcov : E ⊆ P.biUnion A := by
    intro m hm
    obtain ⟨hmI, hmr, hr, hns⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmB⟩ := mem_Icc.mp hmI
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨p, hp, hpp⟩ := hns
    have hpm : p ∣ m := (dvd_mul_right p p).trans hpp
    have hzp : z < p := hr p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
    have hp2le : p ^ 2 ≤ B := (Nat.le_of_dvd hm1 (by simpa only [sq] using hpp)).trans hmB
    have hpsqrt : p ≤ Nat.sqrt B := Nat.le_sqrt.mpr (by simpa only [sq] using hp2le)
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzp, hpsqrt⟩, hp⟩,
      mem_filter.mpr ⟨hmI, hmr, by simpa only [sq] using hpp⟩⟩
  have hAp (p : ℕ) (hp : p ∈ P) : (A p).card ≤ (B / d) / p ^ 2 + 1 := by
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp
    have hzp := (mem_Ioc.mp hI).1
    have hcop : d.Coprime (p ^ 2) := by
      have hpd : ¬p ∣ d := fun h => (hdz.trans_lt hzp).not_ge (Nat.le_of_dvd hd h)
      exact (hpr.coprime_iff_not_dvd.mpr hpd).symm.pow_right 2
    rcases (A p).eq_empty_or_nonempty with hz' | ⟨m₀, hm₀⟩
    · rw [hz', card_empty]; exact Nat.zero_le _
    obtain ⟨_, hmr₀, hp₀⟩ := mem_filter.mp hm₀
    let q := d * p ^ 2
    have hq : 0 < q := Nat.mul_pos hd (pow_pos hpr.pos 2)
    have hmod (m : ℕ) (hm : m ∈ A p) : Nat.ModEq q m m₀ := by
      obtain ⟨_, hmr, hpm⟩ := mem_filter.mp hm
      have h1 : Nat.ModEq d m m₀ := hmr.trans hmr₀.symm
      have h2 : Nat.ModEq (p ^ 2) m m₀ := hpm.modEq_zero_nat.trans hp₀.modEq_zero_nat.symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    have hinj : Set.InjOn (fun m => m / q) (A p) := by
      intro m₁ h₁ m₂ h₂ he
      have hm₁ : Nat.mod m₁ q = Nat.mod m₀ q := hmod m₁ h₁
      have hm₂ : Nat.mod m₂ q = Nat.mod m₀ q := hmod m₂ h₂
      have e₁ : Nat.mod m₁ q + q * (m₁ / q) = m₁ := Nat.mod_add_div m₁ q
      have e₂ : Nat.mod m₂ q + q * (m₂ / q) = m₂ := Nat.mod_add_div m₂ q
      rw [hm₁] at e₁; rw [hm₂] at e₂
      dsimp only at he
      rw [← e₁, ← e₂, he]
    have hsub : (A p).image (fun m => m / q) ⊆ range (B / q + 1) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hm).1).2))
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at hc
    simpa only [q, ← Nat.div_div_eq_div_mul] using hc
  have htel (k : ℕ) : (∑ j ∈ range k, (B / d) / (z + j + 1) ^ 2) + (B / d) / (z + k) ≤ (B / d) / z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.add_succ, Nat.add_assoc]
      exact (Nat.add_le_add_left (square_divisor_step (B / d) (z + k) (by omega)) _).trans ih
  have hPsum : (∑ p ∈ P, (B / d) / p ^ 2) ≤ (B / d) / z := by
    let k := Nat.sqrt B
    have hsub : P ⊆ (range k).image (fun j => z + j + 1) := by
      intro p hp
      obtain ⟨hzp, hpk⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      exact mem_image.mpr ⟨p - z - 1, mem_range.mpr (by omega), by omega⟩
    have h1 := sum_le_sum_of_subset hsub (f := fun p => (B / d) / p ^ 2)
    rw [sum_image (fun _ _ _ _ h => by omega)] at h1
    exact h1.trans ((Nat.le_add_right _ _).trans (htel k))
  have hPcard : P.card ≤ Nat.sqrt B := by
    have h1 := card_le_card (show P ⊆ Ioc z (Nat.sqrt B) from filter_subset ..)
    simp only [Nat.card_Ioc] at h1
    omega
  calc
    E.card ≤ (P.biUnion A).card := card_le_card hcov
    _ ≤ ∑ p ∈ P, (A p).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, ((B / d) / p ^ 2 + 1) := sum_le_sum hAp
    _ = (∑ p ∈ P, (B / d) / p ^ 2) + P.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    _ ≤ (B / d) / z + Nat.sqrt B := Nat.add_le_add hPsum hPcard

private theorem squares_total_mod {A : Finset ℕ} {B z d a : ℕ}
    (hz : 0 < z) (hd : 1 ≤ d) (hdz : d ≤ z)
    (hB : ∀ n ∈ A, n + 2 ≤ B ∧ Nat.mod n d = a) (hL : 0 ≤ Real.log B) :
    (∑ n ∈ A, squares B z n) ≤ Real.log B * (((B / d) / z + Nat.sqrt B : ℕ) : ℝ) := by
  let T := A.filter (fun n => Rough z (n + 2) ∧ ¬Squarefree (n + 2))
  let U := (Icc 1 B).filter (fun m => Nat.mod m d = Nat.mod (a + 2) d ∧ Rough z m ∧ ¬Squarefree m)
  have hs : T.image (· + 2) ⊆ U := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hnA, hh⟩ := mem_filter.mp hn
    obtain ⟨hnB, hmod⟩ := hB n hnA
    have hmod2 : Nat.mod (n + 2) d = Nat.mod (a + 2) d := by
      have ha' : a < d := hmod ▸ Nat.mod_lt n hd
      exact Nat.ModEq.add_right 2 (show Nat.ModEq d n a from hmod.trans (Nat.mod_eq_of_lt ha').symm)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hnB⟩, hmod2, hh⟩
  have hcard : T.card ≤ (B / d) / z + Nat.sqrt B := by
    have h := card_le_card hs
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)] at h
    exact h.trans (rough_square_loss_mod B z d (Nat.mod (a + 2) d) hz hd hdz)
  have he : (∑ n ∈ A, squares B z n) = Real.log B * T.card := by
    change (∑ n ∈ A, Real.log B * ind (Rough z (n + 2) ∧ ¬Squarefree (n + 2))) = _
    rw [← mul_sum]; congr 1
    trans ∑ _n ∈ T, (1 : ℝ)
    · rw [show T = A.filter (fun n => Rough z (n + 2) ∧ ¬Squarefree (n + 2)) from rfl, sum_filter]
      apply sum_congr rfl; intro n _
      by_cases hh : Rough z (n + 2) ∧ ¬Squarefree (n + 2) <;> simp [ind, hh]
    · simp
  exact he.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hL)

private theorem square_density_mod {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ (d a T z w : ℕ),
      1 ≤ d → (d : ℝ) ≤ (B : ℝ) ^ (1 / 32 : ℝ) →
      Nat.mod T 6 = 4 → w ≤ B → (B : ℝ) ^ (1 / 16 : ℝ) ≤ z →
      (((B / d) / z + Nat.sqrt B : ℕ) : ℝ) ≤
        ε * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) w := by
  obtain ⟨c, hc, hV⟩ := euler_subpower (by norm_num : (0 : ℝ) < 1 / 64)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 64)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (2 / (ε * c)), eventually_ge_atTop (2 : ℕ)]
    with B hbig hB d a T z w hd hdB hT hw hz
  have hx : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (B : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 := hV (forbidden T) B w hB hw (admissible hT)
  rw [primes_eq] at h1
  have h2 := density_le_affine (forbidden T) a d w (fun p hp => (admissible hT p hp).2)
  have hVd : c * (B : ℝ) ^ (-(1 / 64 : ℝ)) ≤ density (affineForbidden (forbidden T) a d) w := h1.trans h2
  change 2 / (ε * c) ≤ (B : ℝ) ^ (3 / 64 : ℝ) at hbig
  have hbig' : 2 ≤ (ε * c) * (B : ℝ) ^ (3 / 64 : ℝ) := by
    have := (div_le_iff₀ (mul_pos hε hc)).mp hbig; linarith only [this]
  have hterm1 : (((B / d) / z : ℕ) : ℝ) ≤ (ε / 2) * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) w := by
    have hdiv1 : (((B / d) / z : ℕ) : ℝ) ≤ ((B / d : ℕ) : ℝ) / (z : ℝ) := Nat.cast_div_le
    have hdiv2 : ((B / d : ℕ) : ℝ) / (z : ℝ) ≤ ((B : ℝ) / (d : ℝ)) / (B : ℝ) ^ (1 / 16 : ℝ) :=
      (div_le_div_of_nonneg_right (Nat.cast_div_le (α := ℝ)) (Nat.cast_nonneg z)).trans
        (div_le_div_of_nonneg_left (div_nonneg hx.le hdpos.le) (Real.rpow_pos_of_pos hx _) hz)
    have hmass : 1 ≤ (ε / 2 * c) * ((B : ℝ) ^ (1 / 16 : ℝ) * (B : ℝ) ^ (-(1 / 64 : ℝ))) := by
      rw [← Real.rpow_add hx]; norm_num; linarith only [hbig']
    apply (hdiv1.trans hdiv2).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hVd (by positivity))
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
    have := mul_le_mul_of_nonneg_left hmass (div_nonneg hx.le hdpos.le)
    linarith only [this]
  have hterm2 : ((Nat.sqrt B : ℕ) : ℝ) ≤ (ε / 2) * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) w := by
    have hsq : ((Nat.sqrt B : ℕ) : ℝ) ≤ (B : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq' : (Nat.sqrt B) ^ 2 ≤ B := by rw [sq]; exact Nat.sqrt_le B
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast hsq')
    have hBd : (B : ℝ) ^ (31 / 32 : ℝ) ≤ (B : ℝ) / (d : ℝ) := by
      rw [show (31 / 32 : ℝ) = 1 - 1 / 32 by norm_num, Real.rpow_sub hx, Real.rpow_one]
      exact div_le_div_of_nonneg_left hx.le hdpos hdB
    have hpow : (B : ℝ) ^ (3 / 64 : ℝ) ≤ (B : ℝ) ^ (29 / 64 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
    have hmass : (B : ℝ) ^ (1 / 2 : ℝ) ≤ (ε / 2) * (B : ℝ) ^ (31 / 32 : ℝ) * (c * (B : ℝ) ^ (-(1 / 64 : ℝ))) := by
      have h3 : 1 ≤ (ε / 2 * c) * (B : ℝ) ^ (29 / 64 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hpow (mul_nonneg (half_pos hε).le hc.le)
        linarith only [hbig', this]
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx.le (1 / 2 : ℝ))
      rw [one_mul] at h4
      apply h4.trans_eq
      have heq : (B : ℝ) ^ (29 / 64 : ℝ) * (B : ℝ) ^ (1 / 2 : ℝ) =
          (B : ℝ) ^ (31 / 32 : ℝ) * (B : ℝ) ^ (-(1 / 64 : ℝ)) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; norm_num
      linear_combination (ε / 2 * c) * heq
    apply (hsq.trans hmass).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hBd (by positivity)) hVd (by positivity) (by positivity)
  push_cast
  linarith only [hterm1, hterm2]

private theorem debit_pair_mod (N B T z w b K d a r : ℕ) (C δ G : ℝ) (g : ℕ → ℝ)
    (hB : 2 * N + 2 ≤ B) (hz : 0 < z) (hd : 1 ≤ d) (hdz : d ≤ z)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hL : 0 ≤ Real.log B)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ G) (hs : ∀ n, g n ≠ 0 → Clean w n ∧ Clean w (n + 2)) :
    pairValue T (mask d a (onBlock N (debit B z w b K C δ))) (mask d r g) ≤
      G * ((16 * C ^ 3) * Real.log B *
          (∑ n ∈ (partners B T w).filter (fun n => Nat.mod n d = a), errorWeight w b K δ n) +
        Real.log B * (((B / d) / z + Nat.sqrt B : ℕ) : ℝ)) := by
  let S := range (T + 1)
  let A := S.filter (fun n => n ∈ Ioc N (2 * N) ∧ Nat.mod n d = a ∧ mask d r g (T - n) ≠ 0)
  let V := 16 * C ^ 3 * Real.log B
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hG : 0 ≤ G := (hg 0).1.trans (hg 0).2
  have he : pairValue T (mask d a (onBlock N (debit B z w b K C δ))) (mask d r g) =
      ∑ n ∈ A, debit B z w b K C δ n * mask d r g (T - n) := by
    unfold pairValue
    rw [show A = S.filter (fun n => n ∈ Ioc N (2 * N) ∧ Nat.mod n d = a ∧ mask d r g (T - n) ≠ 0) from rfl,
      sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : mask d r g (T - n) = 0
    · simp [h]
    · by_cases hn : n ∈ Ioc N (2 * N) <;> by_cases hma : Nat.mod n d = a
      · rw [if_pos ⟨hn, hma, h⟩, mask, if_pos hma, onBlock, if_pos hn]
      · rw [if_neg (fun hh => hma hh.2.1), mask, if_neg hma, zero_mul]
      · rw [if_neg (fun hh => hn hh.1), mask, onBlock, if_neg hn]; split_ifs <;> simp
      · rw [if_neg (fun hh => hn hh.1), mask, if_neg hma, zero_mul]
  rw [he]
  have hA : A ⊆ (partners B T w).filter (fun n => Nat.mod n d = a) := by
    intro n hn
    obtain ⟨hnS, hi, hma, hg'⟩ := mem_filter.mp hn
    have h₁ := mem_range.mp hnS
    have h₂ := mem_Ioc.mp hi
    have hgn : g (T - n) ≠ 0 := by
      intro hz'; apply hg'; simp [mask, hz']
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩, hs _ hgn⟩, hma⟩
  have h₁ (n : ℕ) : 0 ≤ debit B z w b K C δ n := by
    exact add_nonneg (mul_nonneg hV (errorWeight_nonneg hδ ..)) (mul_nonneg hL (ind_nonneg _))
  have hmg (n : ℕ) : mask d r g n ≤ G := by
    unfold mask; split_ifs; exact (hg n).2; exact hG
  apply (sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hmg (T - n)) (h₁ n))).trans
  rw [← sum_mul, mul_comm _ G]
  apply mul_le_mul_of_nonneg_left _ hG
  simp only [debit, sum_add_distrib, ← mul_sum]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hA (fun n _ _ => errorWeight_nonneg hδ ..)) hV
  · exact squares_total_mod hz hd hdz (fun n hn =>
      ⟨by have := (mem_Ioc.mp (mem_filter.mp hn).2.1).2; omega, (mem_filter.mp hn).2.2.1⟩) hL

/-! ### Part 5: Asymmetric margin and block saving in residue classes -/

private theorem pair_margin_mod {N B T w z b K D d a b' : ℕ} (C C₀ G a₀ δ α m : ℝ)
    (hB : 2 * N + 2 ≤ B) (hBN : B ≤ 4 * N) (hz : 0 < z) (hd : 1 ≤ d) (hdz : d ≤ z)
    (hL : 0 ≤ Real.log B) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hG : 0 ≤ G)
    (ha : 0 ≤ a₀) (hδ : 0 ≤ δ) (hα : 0 < α)
    (hM : a₀ * Real.log B ≤ m) (hpartner : Real.log B + m ≤ G * Real.log B)
    (hV : 0 ≤ density (affineForbidden (forbidden T) a d) w)
    (hmain : m ^ 2 * ((2 * N : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) w / 32 ≤
      pairValue T (mask d a (fun n => m * roughWeight (2 * N) w n))
        (mask d b' (fun n => m * roughWeight (2 * N) w n)))
    (hSa : (∑ n ∈ (partners B T w).filter (fun n => Nat.mod n d = a), errorWeight w b K δ n) ≤
      C₀ * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) w * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D))
    (hSb : (∑ n ∈ (partners B T w).filter (fun n => Nat.mod n d = b'), errorWeight w b K δ n) ≤
      C₀ * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) b' d) w * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D))
    (hQ : (((B / d) / z + Nat.sqrt B : ℕ) : ℝ) ≤
      a₀ ^ 2 / (512 * (G + 1)) * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) w)
    (hsmall : G * (16 * C ^ 3) * (2 * C₀) * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D) ≤ a₀ ^ 2 / 256) :
    let ν := onBlock N (genuine B w)
    let gm := fun n => m * roughWeight (2 * N) w n
    let v := onBlock N (debit B z w b K C δ)
    a₀ ^ 2 / 128 * (Real.log B) ^ 2 * ((B : ℝ) / (d : ℝ)) * density (affineForbidden (forbidden T) a d) w +
      pairValue T (mask d a v) (mask d b' ν) +
      pairValue T (mask d b' v) (mask d a gm) ≤
      pairValue T (mask d a gm) (mask d b' gm) := by
  intro ν gm v
  let L := Real.log B
  let V := density (affineForbidden (forbidden T) a d) w
  let Bd := (B : ℝ) / (d : ℝ)
  let E := (δ + 18 / (2 : ℝ) ^ K) / α ^ D
  have hm₀ := (mul_nonneg ha hL).trans hM
  have hBd : 0 ≤ Bd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbase : 0 ≤ L ^ 2 * Bd * V := mul_nonneg (mul_nonneg (sq_nonneg _) hBd) hV
  have hν_cap : (∀ n, 0 ≤ ν n ∧ ν n ≤ G * L) ∧ (∀ n, ν n ≠ 0 → Clean w n ∧ Clean w (n + 2)) := by
    constructor
    · intro n
      by_cases hn : n ∈ Ioc N (2 * N)
      · have hb := genuine_bounds hL w n
        simp only [ν, onBlock, if_pos hn]
        exact ⟨hb.1, by linarith only [hb.2, hm₀, hpartner]⟩
      · simp only [ν, onBlock, if_neg hn]
        exact ⟨le_rfl, mul_nonneg hG hL⟩
    · intro n hn
      have hg : genuine B w n ≠ 0 := by
        intro h; apply hn; by_cases hi : n ∈ Ioc N (2 * N) <;> simp [ν, onBlock, hi, h]
      exact (genuine_support hg).2.2
  have hgm_cap : (∀ n, 0 ≤ gm n ∧ gm n ≤ G * L) ∧ (∀ n, gm n ≠ 0 → Clean w n ∧ Clean w (n + 2)) := by
    constructor
    · intro n
      have h := rough_weight_bounds (2 * N) w n
      exact ⟨mul_nonneg hm₀ h.1, by
        have : m * roughWeight (2 * N) w n ≤ m := (mul_le_mul_of_nonneg_left h.2 hm₀).trans_eq (mul_one _)
        linarith only [this, hL, hpartner]⟩
    · intro n hn
      by_contra hc
      apply hn
      change m * roughWeight (2 * N) w n = 0
      rw [rough_on_block]
      by_cases hi : n ∈ Ioc N (2 * N) <;> simp [onBlock, ind, hi, hc]
  have hdeba := debit_pair_mod N B T z w b K d a b' C δ (G * L) ν hB hz hd hdz hC hδ hL hν_cap.1 hν_cap.2
  have hdebb := debit_pair_mod N B T z w b K d b' a C δ (G * L) gm hB hz hd hdz hC hδ hL hgm_cap.1 hgm_cap.2
  have hsmall' : G * (16 * C ^ 3) * C₀ * E ≤ a₀ ^ 2 / 512 := by linarith only [hsmall]
  have hfrac : G * (a₀ ^ 2 / (512 * (G + 1))) ≤ a₀ ^ 2 / 512 := by
    have hpos : 0 < G + 1 := by linarith only [hG]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg a₀]
  have hser_bound (S : ℝ) (hS : S ≤ C₀ * Bd * V * E) :
      G * L * (16 * C ^ 3 * L * S) ≤ (a₀ ^ 2 / 512) * (L ^ 2 * Bd * V) := by
    calc
      _ ≤ G * L * (16 * C ^ 3 * L * (C₀ * Bd * V * E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by positivity)) (mul_nonneg hG hL)
      _ = (G * (16 * C ^ 3) * C₀ * E) * (L ^ 2 * Bd * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall' hbase
  have hsq : G * L * (L * (((B / d) / z + Nat.sqrt B : ℕ) : ℝ)) ≤ (a₀ ^ 2 / 512) * (L ^ 2 * Bd * V) := by
    calc
      _ ≤ G * L * (L * (a₀ ^ 2 / (512 * (G + 1)) * Bd * V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hL) (mul_nonneg hG hL)
      _ = (G * (a₀ ^ 2 / (512 * (G + 1)))) * (L ^ 2 * Bd * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hbase
  rw [affine_density_eq (forbidden T) b' a d w] at hSb
  have hsera := hser_bound _ hSa
  have hserb := hser_bound _ hSb
  rw [mul_add] at hdeba hdebb
  have hN : Bd ≤ 2 * ((2 * N : ℝ) / (d : ℝ)) := by
    have hB2N : (B : ℝ) ≤ 2 * (2 * N : ℝ) := by exact_mod_cast (by omega : B ≤ 2 * (2 * N))
    dsimp only [Bd]
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hB2N hdpos.le
  have hm := pow_le_pow_left₀ (mul_nonneg ha hL) hM 2
  have hmain' := mul_le_mul_of_nonneg_right (mul_le_mul hm hN hBd (sq_nonneg m)) hV
  change m ^ 2 * ((2 * N : ℝ) / (d : ℝ)) * V / 32 ≤ _ at hmain
  change a₀ ^ 2 / 128 * L ^ 2 * Bd * V + _ + _ ≤ _
  linarith only [hmain, hmain', hdeba, hdebb, hsera, hserb, hsq]

private theorem gain_power_local {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ T w : ℕ, Nat.mod T 6 = 4 → w ≤ B →
      (B : ℝ) ^ (1 - ε) ≤ a ^ 2 / 128 * (Real.log B) ^ 2 * B * density (forbidden T) w := by
  obtain ⟨c, hc, hV⟩ := euler_subpower (half_pos he)
  have ht := (tendsto_rpow_atTop (half_pos he)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (128 / (a ^ 2 * c)), hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℕ)] with B hbig hL hB T w hT hw
  have hx : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hV (forbidden T) B w hB hw (admissible hT)
  rw [primes_eq] at h
  change c * (B : ℝ) ^ (-(ε / 2)) ≤ density (forbidden T) w at h
  change 128 / (a ^ 2 * c) ≤ (B : ℝ) ^ (ε / 2) at hbig
  change 1 ≤ Real.log (B : ℝ) at hL
  have h₁ := (div_le_iff₀ (mul_pos (sq_pos_of_pos ha) hc)).mp hbig
  have h₂ : 1 ≤ a ^ 2 / 128 * c * (B : ℝ) ^ (ε / 2) := by linarith only [h₁]
  have h₃ := one_le_pow₀ hL (n := 2)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  calc
    _ ≤ (B : ℝ) ^ (1 - ε) * (a ^ 2 / 128 * c * (B : ℝ) ^ (ε / 2)) :=
      le_mul_of_one_le_right (Real.rpow_nonneg hx.le _) h₂
    _ = a ^ 2 / 128 * (B : ℝ) * (c * (B : ℝ) ^ (-(ε / 2))) := by
      have h₄ : (B : ℝ) ^ (1 - ε) * (B : ℝ) ^ (ε / 2) = (B : ℝ) * (B : ℝ) ^ (-(ε / 2)) := by
        calc
          _ = (B : ℝ) ^ ((1 : ℝ) + (-(ε / 2))) := by rw [← Real.rpow_add hx]; congr 1; ring
          _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
      linear_combination (a ^ 2 / 128 * c) * h₄
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right h₃
        (show 0 ≤ a ^ 2 / 128 * (B : ℝ) * (c * (B : ℝ) ^ (-(ε / 2))) by positivity)]

private theorem small_cut_mod_bound {q : ℕ} (hα : 2 * rankAlpha q < 1 / 262144) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) →
      smallCut (3 * N) q ≤ FareyBrun.cut ((2 * N) / d) 131072 ∧
      smallCut (3 * N) q ≤ FareyBrun.cut ((3 * N) / d) 131072 := by
  have ht1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 32)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  filter_upwards [ht1.eventually_ge_atTop (16 : ℝ),
    eventually_ge_atTop (16 : ℕ)] with N h1 hN d hd hdN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hBpos : 0 < ((3 * N : ℕ) : ℝ) := by positivity
  have hdiv_low : ((3 * N : ℕ) : ℝ) ^ (7 / 8 : ℝ) ≤ (((2 * N) / d : ℕ) : ℝ) := by
    have hlt : (2 * (N : ℝ)) / (d : ℝ) - 1 < (((2 * N) / d : ℕ) : ℝ) := by
      have hdiv : (2 * (N : ℝ)) < (d : ℝ) * ((((2 * N) / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ (2 * N) hd
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]; linarith only [hdiv]
    have hNd : 2 * (N : ℝ) ^ (31 / 32 : ℝ) ≤ (2 * (N : ℝ)) / (d : ℝ) := by
      rw [show (31 / 32 : ℝ) = 1 - 1 / 32 by norm_num, Real.rpow_sub hNpos, Real.rpow_one, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hNpos.le hdpos hdN) (by norm_num)
    have h3N : ((3 * N : ℕ) : ℝ) ^ (7 / 8 : ℝ) ≤ 3 * (N : ℝ) ^ (7 / 8 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hNpos.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num)).trans_eq (Real.rpow_one _))
        (Real.rpow_nonneg hNpos.le _)
    have hpow : 4 * (N : ℝ) ^ (7 / 8 : ℝ) ≤ 2 * (N : ℝ) ^ (31 / 32 : ℝ) := by
      change (16 : ℝ) ≤ (N : ℝ) ^ (3 / 32 : ℝ) at h1
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le (7 / 8 : ℝ))
      rw [← Real.rpow_add hNpos, show (3 / 32 : ℝ) + 7 / 8 = 31 / 32 by norm_num] at hm
      linarith only [hm, Real.rpow_nonneg hNpos.le (7 / 8 : ℝ)]
    have h1le : (1 : ℝ) ≤ (N : ℝ) ^ (7 / 8 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    linarith only [hlt, hNd, h3N, hpow, h1le]
  have hcut1 : smallCut (3 * N) q ≤ FareyBrun.cut ((2 * N) / d) 131072 := by
    apply Nat.floor_le_floor
    have h3 : ((3 * N : ℕ) : ℝ) ^ (2 * rankAlpha q) ≤ ((3 * N : ℕ) : ℝ) ^ (7 / 1048576 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega))
      linarith only [hα]
    apply h3.trans
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hBpos.le _) hdiv_low (by norm_num : (0 : ℝ) ≤ 1 / 131072)
    rw [← Real.rpow_mul hBpos.le, show (7 / 8 : ℝ) * (1 / 131072) = 7 / 1048576 by norm_num] at h4
    exact h4
  refine ⟨hcut1, hcut1.trans (Nat.floor_le_floor (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.div_le_div_right (by omega : 2 * N ≤ 3 * N))) (by norm_num)))⟩

private theorem block_saving_mod :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
      ∃ ν m u v : ℕ → ℝ,
        (∀ n, 0 ≤ ν n ∧ 0 ≤ m n ∧ 0 ≤ v n) ∧
        (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n) ∧
        (∀ n, m n + u n - v n ≤ ν n) ∧
        (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n = 0 ∧ m n = 0) ∧
        (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
        FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
        ∀ d a b T : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
          Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
          5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) →
          Nat.mod T 6 = 4 → Nat.mod T d = Nat.mod (a + b) d →
          (N : ℝ) ^ (1 - e) / (d : ℝ) +
            pairValue T (mask d a v) (mask d b ν) +
            pairValue T (mask d b v) (mask d a m) ≤
            pairValue T (mask d a m) (mask d b m) := by
  obtain ⟨c₀, η, τ, K, hc₀, hη, hη', hτ, hτ', hpositive⟩ := positive_parameters
  obtain ⟨Cw, c, hCw, hc, hwindows⟩ := physical_block
  obtain ⟨C₀, D, hC₀, hphys⟩ := physical_presieve_mod 2
  obtain ⟨U, s, hU, hmeans⟩ := mean_parameters
  let σ := τ / 32
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ' : σ ≤ 1 / 32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ, hκ, hκ', hmedium⟩ := medium_fourier hσ hσ'
  let b := D + 3
  let A := U + Cw
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCw, hU]
  let j := min (κ / 4) (min (η / 16) (τ / 16))
  have hj : 0 < j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨q, rank⟩ := (choose_rank hc hCw hc₀ (show 0 < 2 * C₀ by positivity) hA hj b s D).exists
  obtain ⟨hq, hθ, hθloss, hθ₁, hα, hα', hℓ, hℓγ, hℓj, hC, hδ, hδ', hbudget⟩ := rank
  let θ := rankTheta q
  let α := rankAlpha q
  let ℓ := rankExtent b q
  let C := A * (q : ℝ) ^ s
  let G := 5 * C ^ 3
  let a₀ := c₀ * α ^ 2
  let δ := rankError Cw c q
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hG : 0 < G := by dsimp only [G]; positivity
  have ha : 0 < a₀ := mul_pos hc₀ (sq_pos_of_pos hα)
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
  have hinc : U * (q : ℝ) ^ s ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw ≤ C :=
    (le_add_of_nonneg_left (zero_le_one.trans hU)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q := q) (b := b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k, hk, hk', hrows⟩ := fourier_rows (q := q) (b := b) (η := η) (τ := τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0 < arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q ≤ 1 / 128 := by
    unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q ≤ 1 / 32 := by linarith only [hα']
  obtain ⟨v, hv, hv', hfour⟩ := block_fourier (q := q) (b := b) (η := η) (τ := τ) hk hk' hC hγ hγ' hα hα₂
  refine ⟨v, hv, hv', ?_⟩
  intro e he
  let e' := min e (1 / 2)
  have he' : 0 < e' := lt_min he (by norm_num)
  let ε := a₀ ^ 2 / (512 * (G + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W, tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q := q) hη hη' hτ hτ' hα' K, hnum, hcore, hrows, hfour,
    block_energy (η := η) (τ := τ) (b := b) (q := q) he hC hδ hδ',
    tendsto_triple_nat.eventually hphys, model_pair_lower_mod,
    tendsto_triple_nat.eventually (square_density_mod hε),
    tendsto_triple_nat.eventually (gain_power_local ha he'),
    small_cut_mod_bound hα', eventually_ge_atTop (5 : ℕ)]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hg₀ hcutm hN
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
  have hBplus : 2 * N + 2 ≤ B := by dsimp only [B]; omega
  have sb : SieveBounds N B q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hq hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV'
    (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hm : a₀ * L ≤ m := hpositive hB hα sm sc sb
  have hm' := (mul_nonneg ha.le hL).trans hm
  have hegy := energy W sm hm' co
  let ν := onBlock N (genuine B w)
  let gm := fun n => m * roughWeight (2 * N) w n
  let u := onBlock N (fun n => blockRaw B q b η τ n - blockCore B q b η τ n)
  let debit' := onBlock N (debit B z w b q C δ)
  have hw : 2 ≤ w := (show 2 ≤ max W 3 from (by decide : 2 ≤ 3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0 < z := (show 0 < w by omega).trans_le sb.w_z
  refine ⟨ν, gm, u, debit', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, mul_nonneg hm' (rough_weight_bounds ..).1, ?_⟩
    · by_cases hn : n ∈ Ioc N (2 * N)
      · exact (genuine_bounds hL w n).1.trans_eq (show ν n = genuine B w n from if_pos hn).symm
      · change 0 ≤ onBlock N (genuine B w) n; rw [onBlock, if_neg hn]
    · by_cases hn : n ∈ Ioc N (2 * N)
      · rw [show debit' n = debit B z w b q C δ n from if_pos hn]
        unfold debit squares
        exact add_nonneg (mul_nonneg (by positivity) (errorWeight_nonneg hδ ..)) (mul_nonneg hL (ind_nonneg _))
      · change 0 ≤ onBlock N (debit B z w b q C δ) n; rw [onBlock, if_neg hn]
  · intro n hn
    have hg : genuine B w n ≠ 0 := by
      intro h; apply hn; by_cases h' : n ∈ Ioc N (2 * N) <;> simp [ν, onBlock, h', h]
    exact ⟨(genuine_support hg).1, (genuine_support hg).2.1⟩
  · intro n
    exact lower_on_block N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) _ _ co.lower co.approx n
  · intro n hn
    have hν : ν n = 0 := if_neg hn
    have hgm : roughWeight (2 * N) w n = 0 := (rough_on_block N w n).trans (if_neg hn)
    exact ⟨if_neg hn, hν, by dsimp only [gm]; rw [hgm, mul_zero]⟩
  · intro n hn
    change |onBlock N _ n| ≤ _ ∧ _
    rw [onBlock, if_pos hn]
    exact hegy n hn
  · exact hf.congr (fun n hn => (if_pos hn).symm)
  · intro d a b' T hd hdN ha' hb' hcop hlow hhigh hT hTd
    obtain ⟨hca, hca2, hcb, hcb2⟩ := coprime_of_prod hcop
    have hdB32 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 32 : ℝ) :=
      hdN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNB) (by norm_num))
    have hdB4 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
      hdB32.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num))
    have hdz : d ≤ z := Nat.cast_le.mp ((hdB32.trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16))).trans sb.z_min)
    obtain ⟨hcut2N, hcutB⟩ := hcutm d hd hdN
    let Vd := density (affineForbidden (forbidden T) a d) w
    have hV : 0 ≤ Vd := density_nonneg _ _ (fun p hp => (affine_admissible (forbidden T) a d (admissible hT) p hp).2)
    have hmodel := hm₀ d a b' T w m hd hdN ha' hb' hcop hcut2N hlow hhigh hT hTd
    have hdebita := hb₀ d a T w b q ((partners B T w).filter (fun n => Nat.mod n d = a)) α δ
      hd hdB4 hca hca2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hdebitb := hb₀ d b' T w b q ((partners B T w).filter (fun n => Nat.mod n d = b')) α δ
      hd hdB4 hcb hcb2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hsquare := hs₀ d a T z w hd hdB32 hT (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := pair_margin_mod (N := N) (B := B) (T := T) (w := w) (z := z) (b := b) (K := q) (D := D)
      (d := d) (a := a) (b' := b') C C₀ G a₀ δ α m
      hBplus hBN hz hd hdz hL hCp.le hC₀.le hG.le ha.le hδ hα hm co.scalar hV hmodel hdebita hdebitb hsquare hbudget
    have hgain1 : (B : ℝ) ^ (1 - e') ≤ a₀ ^ 2 / 128 * L ^ 2 * (B : ℝ) * Vd :=
      (hg₀ T w hT (sb.w_z.trans sb.z_B)).trans
        (mul_le_mul_of_nonneg_left (density_le_affine (forbidden T) a d w (fun p hp => (admissible hT p hp).2))
          (by positivity))
    have hNp : (N : ℝ) ^ (1 - e) ≤ (B : ℝ) ^ (1 - e') :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ N))
        (sub_le_sub_left (min_le_left ..) 1)).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNB)
          (show 0 ≤ 1 - e' by have ht : e' ≤ 1 / 2 := min_le_right ..; linarith only [ht]))
    have hgain_div : (N : ℝ) ^ (1 - e) / (d : ℝ) ≤ a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) * Vd := by
      have hdiv := div_le_div_of_nonneg_right (hNp.trans hgain1) (Nat.cast_nonneg d)
      apply hdiv.trans_eq
      ring
    linarith only [hgain_div, hmargin]

/-! ### Part 6: Box exceptions, 3-box dyadic cover, and main theorem -/

private theorem box_exceptions_mod :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ d a b : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
        Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        let bad := fun T : ℕ =>
          5 * (2 * N) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * N) ∧
          Nat.mod T 6 = 4 ∧ Nat.mod T d = Nat.mod (a + b) d ∧
          ¬∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p + q = T ∧ Nat.mod p d = a ∧ Nat.mod q d = b
        (((range (4 * N + 1)).filter bad).card : ℝ) ≤
          4 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
  obtain ⟨κ, hκ, hκ', hsave⟩ := block_saving_mod
  let e := κ / 8
  have he : 0 < e := by dsimp only [e]; positivity
  refine ⟨κ, hκ, hκ', ?_⟩
  filter_upwards [hsave e he, eventually_ge_atTop (2 : ℕ)] with N hN hN2 d a b hd hdN ha hb hcop bad
  obtain ⟨ν, m, u, v, hpos, hsupp, hlow, hout, hin, hF, hmain⟩ := hN
  let I := Ioc N (2 * N)
  let E := (range (4 * N + 1)).filter bad
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let H := (N : ℝ) ^ (1 - e) / (d : ℝ)
  have hHpos : 0 < H := div_pos (Real.rpow_pos_of_pos hNpos _) hdpos
  have hpt (T : ℕ) (hT : T ∈ E) :
      H ^ 2 ≤ 2 * (pairValue T (mask d a u) (mask d b ν)) ^ 2 +
        2 * (pairValue T (mask d b u) (mask d a m)) ^ 2 := by
    obtain ⟨h1, h2, h6, hdT, hmiss⟩ := (mem_filter.mp hT).2
    have hzero : pairValue T (mask d a ν) (mask d b ν) = 0 := by
      unfold pairValue
      apply sum_eq_zero
      intro p hp
      by_cases hpa : mask d a ν p = 0
      · rw [hpa, zero_mul]
      by_cases hqb : mask d b ν (T - p) = 0
      · rw [hqb, mul_zero]
      have hma : Nat.mod p d = a := by
        by_contra h; apply hpa; simp [mask, h]
      have hmb : Nat.mod (T - p) d = b := by
        by_contra h; apply hqb; simp [mask, h]
      have hνp : ν p ≠ 0 := by intro h; apply hpa; simp [mask, h]
      have hνq : ν (T - p) ≠ 0 := by intro h; apply hqb; simp [mask, h]
      have hpT : p ≤ T := Nat.lt_succ_iff.mp (mem_range.mp hp)
      exact (hmiss ⟨p, T - p, (hsupp p hνp).2, (hsupp (T - p) hνq).2, by omega, hma, hmb⟩).elim
    have hpair := lower_sieve_pair_asym T d a b ν m u v (fun n => (hpos n).1) (fun n => (hpos n).2.1) hlow
    have hmg := hmain d a b T hd hdN ha hb hcop h1 h2 h6 hdT
    have hHle : H ≤ |pairValue T (mask d a u) (mask d b ν)| + |pairValue T (mask d b u) (mask d a m)| := by
      have hsub : H ≤ -pairValue T (mask d a u) (mask d b ν) - pairValue T (mask d b u) (mask d a m) := by
        dsimp only [H]; linarith only [hzero, hpair, hmg]
      linarith only [hsub, neg_le_abs (pairValue T (mask d a u) (mask d b ν)),
        neg_le_abs (pairValue T (mask d b u) (mask d a m))]
    have hsq := pow_le_pow_left₀ hHpos.le hHle 2
    have htwo : (|pairValue T (mask d a u) (mask d b ν)| + |pairValue T (mask d b u) (mask d a m)|) ^ 2 ≤
        2 * (pairValue T (mask d a u) (mask d b ν)) ^ 2 + 2 * (pairValue T (mask d b u) (mask d a m)) ^ 2 := by
      have := sq_nonneg (|pairValue T (mask d a u) (mask d b ν)| - |pairValue T (mask d b u) (mask d a m)|)
      have s1 := sq_abs (pairValue T (mask d a u) (mask d b ν))
      have s2 := sq_abs (pairValue T (mask d b u) (mask d a m))
      nlinarith only [this, s1, s2]
    exact hsq.trans htwo
  have hsum_le : H ^ 2 * (E.card : ℝ) ≤
      2 * (∑ T ∈ range (4 * N + 1), (pairValue T (mask d a u) (mask d b ν)) ^ 2) +
      2 * (∑ T ∈ range (4 * N + 1), (pairValue T (mask d b u) (mask d a m)) ^ 2) := by
    calc
      H ^ 2 * (E.card : ℝ) = ∑ _T ∈ E, H ^ 2 := by simp [mul_comm]
      _ ≤ ∑ T ∈ E, (2 * (pairValue T (mask d a u) (mask d b ν)) ^ 2 +
          2 * (pairValue T (mask d b u) (mask d a m)) ^ 2) := sum_le_sum hpt
      _ = 2 * (∑ T ∈ E, (pairValue T (mask d a u) (mask d b ν)) ^ 2) +
          2 * (∑ T ∈ E, (pairValue T (mask d b u) (mask d a m)) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)) (by norm_num))
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)) (by norm_num))
  have hM0 : 0 ≤ (N : ℝ) ^ (1 - κ) := Real.rpow_nonneg hNpos.le _
  have hmask_out (r : ℕ) (f : ℕ → ℝ) (hf : ∀ n, n ∉ I → f n = 0) (n : ℕ) (hn : n ∉ I) : mask d r f n = 0 := by
    unfold mask; rw [hf n hn]; split_ifs <;> rfl
  have hl2a := l2_conv_bound N (mask d a u) (mask d b ν) hM0
    (hmask_out a u (fun n hn => (hout n hn).1))
    (hmask_out b ν (fun n hn => (hout n hn).2.1))
    (fourier_mask hd ha hF)
  have hl2b := l2_conv_bound N (mask d b u) (mask d a m) hM0
    (hmask_out b u (fun n hn => (hout n hn).1))
    (hmask_out a m (fun n hn => (hout n hn).2.2))
    (fourier_mask hd hb hF)
  have hegy (r : ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ I, 0 ≤ f n ∧ f n ≤ (N : ℝ) ^ e) :
      (∑ n ∈ I, (mask d r f n) ^ 2) ≤ (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by
    have h1 : ∀ n ∈ I, (mask d r f n) ^ 2 ≤ ((N : ℝ) ^ e) ^ 2 := by
      intro n hn
      unfold mask
      split_ifs
      · exact pow_le_pow_left₀ (hf n hn).1 (hf n hn).2 2
      · simp only [zero_pow (by decide : 2 ≠ 0)]; positivity
    calc
      (∑ n ∈ I, (mask d r f n) ^ 2) ≤ ∑ _n ∈ I, ((N : ℝ) ^ e) ^ 2 := sum_le_sum h1
      _ = (I.card : ℝ) * ((N : ℝ) ^ e) ^ 2 := by simp
      _ = (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by
        have hc : I.card = N := by dsimp only [I]; rw [Nat.card_Ioc]; omega
        rw [hc]
  have hν_in : ∀ n ∈ I, 0 ≤ ν n ∧ ν n ≤ (N : ℝ) ^ e := by
    intro n hn
    have h1 := (hin n hn).2
    rw [abs_of_nonneg (add_nonneg (hpos n).1 (hpos n).2.1)] at h1
    exact ⟨(hpos n).1, by linarith only [h1, (hpos n).2.1]⟩
  have hm_in : ∀ n ∈ I, 0 ≤ m n ∧ m n ≤ (N : ℝ) ^ e := by
    intro n hn
    have h1 := (hin n hn).2
    rw [abs_of_nonneg (add_nonneg (hpos n).1 (hpos n).2.1)] at h1
    exact ⟨(hpos n).2.1, by linarith only [h1, (hpos n).1]⟩
  have htot : H ^ 2 * (E.card : ℝ) ≤ 4 * ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ e) ^ 2) := by
    have ha' := hl2a.trans (mul_le_mul_of_nonneg_left (hegy b ν hν_in) (sq_nonneg _))
    have hb' := hl2b.trans (mul_le_mul_of_nonneg_left (hegy a m hm_in) (sq_nonneg _))
    linarith only [hsum_le, ha', hb']
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hHpos)
  apply htot.trans_eq
  dsimp only [H]
  rw [div_pow]
  have hpow_eq : ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ e) ^ 2) =
      ((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
    simp only [← Real.rpow_mul_natCast hNpos.le]
    have hNpow : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    calc
      (N : ℝ) ^ ((1 - κ) * (2 : ℕ)) * ((N : ℝ) * (N : ℝ) ^ (e * (2 : ℕ))) =
          (N : ℝ) ^ ((1 - κ) * (2 : ℕ)) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (e * (2 : ℕ))) := by
        rw [← hNpow]
      _ = (N : ℝ) ^ ((1 - κ) * (2 : ℕ) + (1 + e * (2 : ℕ))) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      _ = (N : ℝ) ^ ((1 - e) * (2 : ℕ) + (1 - 3 * κ / 2)) := by
        congr 1; dsimp only [e]; push_cast; ring
      _ = (N : ℝ) ^ ((1 - e) * (2 : ℕ)) * (N : ℝ) ^ (1 - 3 * κ / 2) := by
        rw [Real.rpow_add hNpos]
  have hd2ne : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hdpos.ne'
  calc
    4 * ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ e) ^ 2) =
        4 * (((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ e) ^ 2)) := by ring
    _ = 4 * (((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) := by rw [hpow_eq]
    _ = ((N : ℝ) ^ (1 - e)) ^ 2 / (d : ℝ) ^ 2 * (4 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) := by
      field_simp [hd2ne]

private theorem dyadic_of_boxes_mod (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ∀ d a b : ℕ, 1 ≤ d → d.Coprime 6 → (d : ℝ) ≤ (Real.log (X : ℝ)) ^ k →
        a < d → b < d → Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        let bad := fun n : ℕ => Nat.mod n 6 = 4 ∧ Nat.mod n d = Nat.mod (a + b) d ∧
          ¬∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p + q = n ∧ Nat.mod p d = a ∧ Nat.mod q d = b
        (((Icc X (2 * X)).filter bad).card : ℝ) ≤ ((X : ℝ) / (d : ℝ)) ^ (1 - δ) := by
  obtain ⟨κ, hκ, hκ', hbox⟩ := box_exceptions_mod
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hbox
  let δ := κ / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith only [hκ']
  refine ⟨δ, hδ, hδ1, eventually_atTop.mp ?_⟩
  filter_upwards [log_power_le k (by norm_num : (0 : ℝ) < 1 / 32) (by positivity : (0 : ℝ) < (1 / 3 : ℝ) ^ (1 / 32 : ℝ)),
    log_power_le (3 * k) hκ (by norm_num : (0 : ℝ) < 1 / 12),
    eventually_ge_atTop (max 200 (3 * M₀ + 200))] with X hlog1 hlog2 hXbig d a b hd _ hdlog ha hb hcop bad
  have hX200 : 200 ≤ X := (le_max_left ..).trans hXbig
  have hXM : 3 * M₀ + 200 ≤ X := (le_max_right ..).trans hXbig
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let u := X / 20
  let N₁ := 8 * u
  let N₂ := 11 * u
  let N₃ := 13 * u
  have hu_lo : 20 * u ≤ X := Nat.mul_div_le X 20
  have hu_hi : X < 20 * u + 20 := by
    have := Nat.lt_mul_div_succ X (by decide : 0 < 20); omega
  have hN_bounds (N : ℕ) (h1 : N = N₁ ∨ N = N₂ ∨ N = N₃) :
      M₀ ≤ N ∧ N ≤ X ∧ (X : ℝ) / 3 ≤ (N : ℝ) := by
    have hNlo : 8 * u ≤ N := by rcases h1 with rfl | rfl | rfl <;> dsimp only [N₁, N₂, N₃] <;> omega
    have hNhi : N ≤ 13 * u := by rcases h1 with rfl | rfl | rfl <;> dsimp only [N₁, N₂, N₃] <;> omega
    have h3N : X ≤ 3 * N := by omega
    refine ⟨by omega, by omega, ?_⟩
    have : (X : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h3N
    linarith only [this]
  let boxBad (N : ℕ) := (range (4 * N + 1)).filter (fun T =>
    5 * (2 * N) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * N) ∧ bad T)
  have hcov : (Icc X (2 * X)).filter bad ⊆ boxBad N₁ ∪ (boxBad N₂ ∪ boxBad N₃) := by
    intro T hT
    obtain ⟨hTI, hbad⟩ := mem_filter.mp hT
    obtain ⟨hTX, hT2X⟩ := mem_Icc.mp hTI
    by_cases h1 : 4 * T ≤ 7 * (2 * N₁)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by dsimp only [N₁] at *; omega),
        ⟨by dsimp only [N₁]; omega, h1, hbad⟩⟩)
    · by_cases h2 : 4 * T ≤ 7 * (2 * N₂)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by dsimp only [N₂] at *; omega),
          ⟨by dsimp only [N₁, N₂] at *; omega, h2, hbad⟩⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by dsimp only [N₃] at *; omega),
          ⟨by dsimp only [N₂, N₃] at *; omega, by dsimp only [N₃]; omega, hbad⟩⟩))
  have hcard_nat : ((Icc X (2 * X)).filter bad).card ≤ (boxBad N₁).card + (boxBad N₂).card + (boxBad N₃).card := by
    have h1 := card_le_card hcov
    have h2 := card_union_le (boxBad N₁) (boxBad N₂ ∪ boxBad N₃)
    have h3 := card_union_le (boxBad N₂) (boxBad N₃)
    omega
  have hbox_le (N : ℕ) (h1 : N = N₁ ∨ N = N₂ ∨ N = N₃) :
      ((boxBad N).card : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (X : ℝ) ^ (1 - 3 * κ / 2) := by
    obtain ⟨hNM, hNX, hXN⟩ := hN_bounds N h1
    have hdN : (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) := by
      apply hdlog.trans
      apply hlog1.trans
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 3) hXpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith only [hXN]) (by norm_num)
    have hb := hM₀ N hNM d a b hd hdN ha hb hcop
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hNX) (by linarith only [hκ'])
  have hsum : (((Icc X (2 * X)).filter bad).card : ℝ) ≤ 12 * (d : ℝ) ^ 2 * (X : ℝ) ^ (1 - 3 * κ / 2) := by
    have hcast : (((Icc X (2 * X)).filter bad).card : ℝ) ≤
        ((boxBad N₁).card : ℝ) + ((boxBad N₂).card : ℝ) + ((boxBad N₃).card : ℝ) := by exact_mod_cast hcard_nat
    linarith only [hcast, hbox_le N₁ (Or.inl rfl), hbox_le N₂ (Or.inr (Or.inl rfl)), hbox_le N₃ (Or.inr (Or.inr rfl))]
  apply hsum.trans
  rw [Real.div_rpow hXpos.le hdpos.le, le_div_iff₀ (Real.rpow_pos_of_pos hdpos _)]
  have hd_pow : (d : ℝ) ^ 2 * (d : ℝ) ^ (1 - δ) ≤ (d : ℝ) ^ 3 := by
    have h1 : (d : ℝ) ^ (1 - δ) ≤ (d : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [hδ])).trans_eq (Real.rpow_one _)
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (d : ℝ))]
  have h12d3 : 12 * (d : ℝ) ^ 3 ≤ (X : ℝ) ^ κ := by
    have hd3 : (d : ℝ) ^ 3 ≤ (Real.log (X : ℝ)) ^ (3 * k) := by
      have h3 := pow_le_pow_left₀ hdpos.le hdlog 3
      rw [← pow_mul, Nat.mul_comm k 3] at h3
      exact h3
    linarith only [hlog2, mul_le_mul_of_nonneg_left hd3 (by norm_num : (0 : ℝ) ≤ 12)]
  have hXsplit : (X : ℝ) ^ (1 - δ) = (X : ℝ) ^ κ * (X : ℝ) ^ (1 - 3 * κ / 2) := by
    rw [← Real.rpow_add hXpos]; congr 1; dsimp only [δ]; ring
  rw [hXsplit]
  calc
    12 * (d : ℝ) ^ 2 * (X : ℝ) ^ (1 - 3 * κ / 2) * (d : ℝ) ^ (1 - δ) =
        12 * ((d : ℝ) ^ 2 * (d : ℝ) ^ (1 - δ)) * (X : ℝ) ^ (1 - 3 * κ / 2) := by ring
    _ ≤ (12 * (d : ℝ) ^ 3) * (X : ℝ) ^ (1 - 3 * κ / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_pow (by norm_num)) (Real.rpow_nonneg hXpos.le _)
    _ ≤ (X : ℝ) ^ κ * (X : ℝ) ^ (1 - 3 * κ / 2) :=
      mul_le_mul_of_nonneg_right h12d3 (Real.rpow_nonneg hXpos.le _)

end
end ChenPrescribedProgressions

theorem Conjectures.Goldbach.ChenPrescribedProgressions : (by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2
  exact ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
    ∀ d a b : ℕ, 1 ≤ d → d.Coprime 6 → (d : ℝ) ≤ (Real.log (X : ℝ)) ^ k →
    a < d → b < d → Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
    let bad := fun n : ℕ => Nat.mod n 6 = 4 ∧ Nat.mod n d = Nat.mod (a + b) d ∧
      ¬∃ p q : ℕ, chen p ∧ chen q ∧ p + q = n ∧ Nat.mod p d = a ∧ Nat.mod q d = b
    (((Finset.Icc X (2 * X)).filter bad).card : ℝ) ≤ ((X : ℝ) / (d : ℝ)) ^ (1 - δ)) := by
  classical
  exact ChenPrescribedProgressions.dyadic_of_boxes_mod
