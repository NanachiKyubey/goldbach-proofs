import Mathlib
import Conjectures.Cuts.Taskcaa983ad2e4cf85fd9e7f35d
import Conjectures.Goldbach.FareyInitialSieveUpper
import Conjectures.Goldbach.CosetNormalizedEuler
import Conjectures.Goldbach.CosetEulerLower
import Conjectures.Goldbach.BeaumontOneSidedHoleCluster
import Conjectures.Goldbach.ShortProgressionsMeanTheta

namespace FareyShortWindow

open Finset Filter
open scoped Topology

private def center (n : ℕ) := Icc ((n + 2) / 3) (2 * n / 3)

private def primesTo (z : ℕ) := (Icc 2 z).filter Nat.Prime

private noncomputable def cutoff (n : ℕ) := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊

private noncomputable def volume (n z : ℕ) : ℝ :=
  ((center n).card : ℝ) * (n.totient : ℝ) / n *
    ∏ p ∈ (primesTo z).filter (fun p => ¬ p ∣ n), (1 - 2 / (p : ℝ))

private def survivors (n z : ℕ) :=
  (center n).filter (fun u => u.Coprime n ∧ z < (u * (n-u)).minFac)

private noncomputable def pairRatio (n : ℕ) : ℝ :=
  ((survivors n (cutoff n)).card : ℝ) / volume n (cutoff n)

private noncomputable def marginal (n : ℕ) : ℝ :=
  (((center n).filter (fun u => cutoff n < u.minFac)).card : ℝ) /
    (((center n).card : ℝ) * ∏ p ∈ primesTo (cutoff n), (1 - 1 / (p : ℝ)))

private noncomputable def buchstab : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (1 + Real.log 2) / 3

private def targets (X H : ℕ) := (Icc X (X + H)).filter Even

private def smallWindowMeanSquare (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X →
    (∑ n ∈ targets X H, (f n)^2) ≤ ε * ((targets X H).card : ℝ)

private def frozenStatement : Prop := by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter Even; (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ ε*(D.card:ℝ)

private theorem marginal_limit : Tendsto marginal atTop (𝓝 buchstab) :=
  Conjectures.Cuts.Taskcaa983ad2e4cf85fd9e7f35d

private theorem add_vanishing (f g : ℕ → ℝ) (hf : smallWindowMeanSquare f)
    (hg : Tendsto g atTop (𝓝 0)) :
    smallWindowMeanSquare (fun n => f n + g n) := by
  intro ε hε
  have hpos : 0 < ε / 4 := by positivity
  obtain ⟨T, hT⟩ := hf (ε / 4) hpos
  have hsq : Tendsto (fun n => g n ^ 2) atTop (𝓝 0) := by simpa using hg.pow 2
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hsq.eventually_lt_const hpos)
  refine ⟨max T U, ?_⟩
  intro X H hX hH hHX
  set D := targets X H
  have hF := hT X H (le_trans (le_max_left _ _) hX) hH hHX
  change (∑ n ∈ D, (f n)^2) ≤ (ε / 4) * (D.card : ℝ) at hF
  have hG : (∑ n ∈ D, (g n)^2) ≤ (ε / 4) * (D.card : ℝ) := calc
    _ ≤ ∑ _n ∈ D, ε / 4 := by
      apply sum_le_sum
      intro n hn
      have hnX := (mem_Icc.mp (mem_filter.mp hn).1).1
      exact (hU n ((le_max_right T U).trans (hX.trans hnX))).le
    _ = _ := by simp [mul_comm]
  calc
    _ ≤ ∑ n ∈ D, (2 * (f n)^2 + 2 * (g n)^2) := by
      apply sum_le_sum
      intro n _
      nlinarith [sq_nonneg (f n - g n)]
    _ = 2 * (∑ n ∈ D, (f n)^2) + 2 * (∑ n ∈ D, (g n)^2) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ ε * (D.card : ℝ) := by linarith

private theorem frozen_iff_centered :
    frozenStatement ↔ smallWindowMeanSquare (fun n => pairRatio n - (marginal n)^2) := by
  change smallWindowMeanSquare (fun n => pairRatio n - buchstab^2) ↔ _
  have h : Tendsto (fun n => (marginal n)^2) atTop (𝓝 (buchstab^2)) :=
    marginal_limit.pow 2
  have hc : Tendsto (fun _ : ℕ => buchstab^2) atTop (𝓝 (buchstab^2)) :=
    tendsto_const_nhds
  constructor
  · intro hS
    have hz : Tendsto (fun n => buchstab^2 - (marginal n)^2) atTop (𝓝 0) := by
      rw [← sub_self (buchstab^2)]
      exact hc.sub h
    simpa only [sub_add_sub_cancel] using add_vanishing _ _ hS hz
  · intro hS
    have hz : Tendsto (fun n => (marginal n)^2 - buchstab^2) atTop (𝓝 0) := by
      rw [← sub_self (buchstab^2)]
      exact h.sub hc
    simpa only [sub_add_sub_cancel] using add_vanishing _ _ hS hz

private def roughPairs (n z : ℕ) :=
  (center n).filter (fun u => z < (u * (n-u)).minFac)

private def largeDivisors (n z : ℕ) :=
  n.primeFactors.filter (fun p => z < p)

private def positiveMultiples (n p : ℕ) :=
  (range n.succ).filter (fun k => k ≠ 0 ∧ p ∣ k)

private theorem cube_straddles_cutoff (n : ℕ) :
    cutoff n ^ 3 ≤ n ∧ n < (cutoff n + 1)^3 := by
  have nonneg : 0 ≤ (n : ℝ)^(1/3 : ℝ) := by positivity
  have hc := Real.rpow_inv_natCast_pow (by positivity : (0 : ℝ) ≤ n)
    (by decide : (3 : ℕ) ≠ 0)
  norm_num only [Nat.cast_ofNat] at hc
  have hlow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (cutoff n))
    (Nat.floor_le nonneg) 3
  have hhigh := pow_lt_pow_left₀ (Nat.lt_floor_add_one ((n : ℝ)^(1/3 : ℝ)))
    nonneg (by decide : (3 : ℕ) ≠ 0)
  rw [hc] at hlow hhigh
  constructor
  · exact_mod_cast hlow
  · change n < (⌊(n : ℝ)^(1/3 : ℝ)⌋₊ + 1)^3
    exact_mod_cast hhigh

private theorem largeDivisors_card (n : ℕ) (hn : 0 < n) :
    (largeDivisors n (cutoff n)).card ≤ 2 := by
  let s := largeDivisors n (cutoff n)
  have hprod : (∏ p ∈ s, p) ∣ n :=
    (prod_dvd_prod_of_subset s n.primeFactors id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have hbound : (cutoff n + 1)^s.card ≤ ∏ p ∈ s, p := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => (mem_filter.mp hp).2
  by_contra! h
  change 2 < s.card at h
  have hc := Nat.pow_le_pow_right (by omega : 0 < cutoff n + 1) (by omega : 3 ≤ s.card)
  exact (cube_straddles_cutoff n).2.not_ge (hc.trans (hbound.trans (Nat.le_of_dvd hn hprod)))

/-- A discarded pair shares one of at most two prime divisors above the cutoff with its target. -/
private theorem discarded_coprime_bound (n : ℕ) (hn : 3 ≤ n) :
    (roughPairs n (cutoff n)).card ≤
      (survivors n (cutoff n)).card + 2 * (n / (cutoff n + 1)) := by
  let z := cutoff n
  let s := largeDivisors n z
  let bad := (roughPairs n z).filter (fun u => ¬ u.Coprime n)
  let mults := positiveMultiples n
  have cover : bad ⊆ s.biUnion mults := by
    intro u hu
    obtain ⟨huR, hnc⟩ := mem_filter.mp hu
    obtain ⟨huI, hrough⟩ := mem_filter.mp huR
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp huI
    let p := (u.gcd n).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hnc
    have hgu := Nat.gcd_dvd_left u n
    have hgn := Nat.gcd_dvd_right u n
    have hpu : p ∣ u := (Nat.minFac_dvd _).trans hgu
    have hpn : p ∣ n := (Nat.minFac_dvd _).trans hgn
    have hzp : z < p := hrough.trans_le
      (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_of_dvd_left hpu (n-u)))
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp.mem_primeFactors hpn (by omega), hzp⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hpu⟩⟩
  have hbad : bad.card ≤ 2 * (n / (z+1)) := calc
    bad.card ≤ (s.biUnion mults).card := card_le_card cover
    _ ≤ ∑ p ∈ s, (mults p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ s, n / (z+1) := by
      apply sum_le_sum
      intro p hp
      rw [show (mults p).card = n / p from Nat.card_multiples' n p]
      exact Nat.div_le_div_left (mem_filter.mp hp).2 (by omega)
    _ = s.card * (n / (z+1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (largeDivisors_card n (by omega))
  have good : (roughPairs n z).filter (fun u => u.Coprime n) = survivors n z := by
    ext u
    simp only [roughPairs, survivors, mem_filter]
    tauto
  have hpart := card_filter_add_card_filter_not (s := roughPairs n z) (fun u => u.Coprime n)
  rw [good] at hpart
  change (survivors n z).card + bad.card = _ at hpart
  change (roughPairs n z).card ≤ (survivors n z).card + 2 * (n / (z+1))
  omega

private theorem sqrt_volume_le (n : ℕ) (hn : 1 ≤ n) (he : Even n) :
    FareyBrun.mainTerm n n.sqrt ≤ volume n (cutoff n) := by
  change FareyBrun.scale n * _ ≤ FareyBrun.scale n * _
  apply mul_le_mul_of_nonneg_left _ (by unfold FareyBrun.scale; positivity)
  have hcut : cutoff n ≤ n.sqrt := FareyBrun.cut_le_sqrt n 3 (by omega) (by decide)
  apply prod_le_prod_of_subset_of_le_one₀ (FareyBrun.good_mono n hcut)
  · intro p hp
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast FareyBrun.good_odd he hp
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<p)).mpr (by linarith))
  · intro p _ _
    exact sub_le_self _ (by positivity)

private theorem volume_floor : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 64 ≤ n → Even n →
    c * (n:ℝ)^(7/8:ℝ) ≤ volume n (cutoff n) := by
  obtain ⟨c, hc, lower⟩ := FareyBrun.terminal_floor_power
  exact ⟨c, hc, fun n hn he => (lower n hn he).trans (sqrt_volume_le n (by omega) he)⟩

private noncomputable def rawRatio (n : ℕ) : ℝ :=
  ((roughPairs n (cutoff n)).card : ℝ) / volume n (cutoff n)

private noncomputable def coprimeError (n : ℕ) : ℝ :=
  if Even n then rawRatio n - pairRatio n else 0

private theorem coprimeError_limit : Tendsto coprimeError atTop (𝓝 0) := by
  obtain ⟨c, hc, lower⟩ := volume_floor
  have hlim : Tendsto (fun n : ℕ => (2/c) * (n:ℝ)^(-(5/24):ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/24)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h.const_mul (2/c)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (64:ℕ)] with n hn
    by_cases he : Even n
    · rw [coprimeError, ite_eq_left he, rawRatio, pairRatio, ← sub_div]
      have hs : survivors n (cutoff n) ⊆ roughPairs n (cutoff n) := by
        intro u hu
        obtain ⟨hi, _, h⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hi,h⟩
      have hh : ((survivors n (cutoff n)).card : ℝ) ≤ (roughPairs n (cutoff n)).card :=
        by exact_mod_cast card_le_card hs
      exact div_nonneg (sub_nonneg.mpr hh) ((by positivity : 0 ≤ c*(n:ℝ)^(7/8:ℝ)).trans (lower n hn he))
    · simp [coprimeError, he]
  · filter_upwards [eventually_ge_atTop (64:ℕ)] with n hn
    by_cases he : Even n
    · rw [coprimeError, ite_eq_left he, rawRatio, pairRatio, ← sub_div]
      have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hcut : (n:ℝ)^(1/3:ℝ) ≤ ((cutoff n + 1 : ℕ) : ℝ) := by
        push_cast
        exact (Nat.lt_floor_add_one _).le
      have he1 : ((roughPairs n (cutoff n)).card:ℝ) ≤
          (survivors n (cutoff n)).card + 2 * ((n / (cutoff n+1) : ℕ) : ℝ) := by
        exact_mod_cast discarded_coprime_bound n (by omega)
      have he2 : ((n / (cutoff n+1) : ℕ) : ℝ) ≤ (n:ℝ) / (n:ℝ)^(1/3:ℝ) :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_left hn0.le (by positivity) hcut)
      have hnum : ((roughPairs n (cutoff n)).card:ℝ) - (survivors n (cutoff n)).card ≤
          2 * ((n:ℝ) / (n:ℝ)^(1/3:ℝ)) := by linarith
      have hden : 0 < c*(n:ℝ)^(7/8:ℝ) := by positivity
      have hvol := lower n hn he
      calc _ ≤ (2 * ((n:ℝ) / (n:ℝ)^(1/3:ℝ))) / (c*(n:ℝ)^(7/8:ℝ)) :=
          (div_le_div_of_nonneg_right hnum (hden.le.trans hvol)).trans
            (div_le_div_of_nonneg_left (by positivity) hden hvol)
        _ = _ := by
          rw [show (-(5/24):ℝ) = 1 - 1/3 - 7/8 by norm_num, Real.rpow_sub hn0,
            Real.rpow_sub hn0, Real.rpow_one]
          ring
    · rw [coprimeError, ite_eq_right he]
      positivity

private theorem mean_congr_even {f g : ℕ → ℝ} (heq : ∀ n, Even n → f n = g n) :
    smallWindowMeanSquare f ↔ smallWindowMeanSquare g := by
  have hs (X H : ℕ) : (∑ n ∈ targets X H, (f n)^2) = ∑ n ∈ targets X H, (g n)^2 :=
    sum_congr rfl fun n hn => by rw [heq n (mem_filter.mp hn).2]
  simp only [smallWindowMeanSquare, hs]

private theorem frozen_iff_raw : frozenStatement ↔
    smallWindowMeanSquare (fun n => rawRatio n - (marginal n)^2) := by
  rw [frozen_iff_centered]
  constructor
  · intro h
    apply (mean_congr_even (f := fun n => pairRatio n - (marginal n)^2 + coprimeError n) ?_).mp
      (add_vanishing _ _ h coprimeError_limit)
    intro n he
    simp only [coprimeError, ite_eq_left he]
    ring
  · intro h
    have hneg : Tendsto (fun n => -coprimeError n) atTop (𝓝 0) := by
      simpa using coprimeError_limit.neg
    apply (mean_congr_even (f := fun n => rawRatio n - (marginal n)^2 + -coprimeError n) ?_).mp
      (add_vanishing _ _ h hneg)
    intro n he
    simp only [coprimeError, ite_eq_left he]
    ring

private def blockStart (n : ℕ) := n.sqrt^2

private theorem block_cutoff (n : ℕ) :
    cutoff (blockStart n) ≤ cutoff n ∧ cutoff n ≤ cutoff (blockStart n) + 1 := by
  let m := n.sqrt
  let t := cutoff (blockStart n) + 1
  have hsq : m^2 < t^3 := (cube_straddles_cutoff (blockStart n)).2
  have ht : 0 < t := Nat.succ_pos _
  have hm : m < t^2 := by
    by_contra! h
    have h4 := Nat.pow_le_pow_left h 2
    have h34 := Nat.pow_le_pow_right ht (by decide : 3 ≤ 4)
    rw [← pow_mul] at h4
    change t^4 ≤ m^2 at h4
    omega
  have hab : n < (t+1)^3 := by
    have hh : n < (m+1)^2 := Nat.lt_succ_sqrt' n
    nlinarith only [hh, hm, hsq, sq_nonneg (t:ℤ), ht]
  constructor
  · exact Nat.floor_mono (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (Nat.sqrt_le' n)) (by norm_num : (0:ℝ) ≤ 1/3))
  · by_contra! h
    have hh := Nat.pow_le_pow_left (show t+1 ≤ cutoff n from h) 3
    exact hab.not_ge (hh.trans (cube_straddles_cutoff n).1)

private theorem cutoff_loss_one (n z : ℕ) (hn : 6 ≤ n) :
    (roughPairs n z).card ≤ (roughPairs n (z+1)).card + 2 * (n/(z+1)) := by
  let s := roughPairs n z
  let t := roughPairs n (z+1)
  let m := positiveMultiples n (z+1)
  have ht : t ⊆ s := by
    intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1, (Nat.lt_succ_self _).trans (mem_filter.mp hu).2⟩
  have hcover : s \ t ⊆ m ∪ m.image (fun v => n - v) := by
    intro u hu
    obtain ⟨hs, ht⟩ := mem_sdiff.mp hu
    obtain ⟨hi, hlo⟩ := mem_filter.mp hs
    obtain ⟨ha, hb⟩ := mem_Icc.mp hi
    have hnot : ¬ z+1 < (u*(n-u)).minFac := fun h => ht (mem_filter.mpr ⟨hi,h⟩)
    have heq : (u*(n-u)).minFac = z+1 := by omega
    have hu2 : 2 ≤ u := by omega
    have hv2 : 2 ≤ n-u := by omega
    have hne : u*(n-u) ≠ 1 := by nlinarith [Nat.mul_le_mul hu2 hv2]
    have hp : (z+1).Prime := heq ▸ Nat.minFac_prime hne
    have hd : z+1 ∣ u*(n-u) := heq ▸ Nat.minFac_dvd _
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hd⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n-u,
        mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hd⟩, by omega⟩)
  have hcard : m.card = n/(z+1) := Nat.card_multiples' n (z+1)
  have hb := (card_le_card hcover).trans (card_union_le _ _)
  have hr := card_image_le (s := m) (f := fun v => n-v)
  have ht' := card_sdiff_add_card_eq_card ht
  change s.card ≤ t.card + 2 * (n/(z+1))
  omega

private theorem center_change (m n : ℕ) (hm : m ≤ n) (f : ℕ → Prop) [DecidablePred f] :
    ((center m).filter f).card ≤ ((center n).filter f).card + (n-m) ∧
    ((center n).filter f).card ≤ ((center m).filter f).card + (n-m) := by
  let s := (center m).filter f
  let t := (center n).filter f
  have hL : s \ t ⊆ Ico ((m+2)/3) ((n+2)/3) := by
    intro u hu
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hu
    obtain ⟨hi, hf⟩ := mem_filter.mp hu
    have hnot : ¬u ∈ center n := fun h => hn (mem_filter.mpr ⟨h,hf⟩)
    simp only [center, mem_Icc, mem_Ico] at hi hnot ⊢
    omega
  have hR : t \ s ⊆ Ioc (2*m/3) (2*n/3) := by
    intro u hu
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hu
    obtain ⟨hi, hf⟩ := mem_filter.mp hu
    have hnot : ¬u ∈ center m := fun h => hn (mem_filter.mpr ⟨h,hf⟩)
    simp only [center, mem_Icc, mem_Ioc] at hi hnot ⊢
    omega
  have hl := (le_card_sdiff t s).trans (card_le_card hL)
  have hr := (le_card_sdiff s t).trans (card_le_card hR)
  rw [Nat.card_Ico] at hl
  rw [Nat.card_Ioc] at hr
  change s.card ≤ t.card + _ ∧ t.card ≤ s.card + _
  omega

private theorem split_minFac {a b z : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    z < (a*b).minFac ↔ z < a.minFac ∧ z < b.minFac := by
  have hne : a*b ≠ 1 := by nlinarith [Nat.mul_le_mul ha hb]
  constructor
  · intro h
    exact ⟨h.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : a ≠ 1)).two_le
        ((Nat.minFac_dvd a).trans (dvd_mul_right a b))),
      h.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
        ((Nat.minFac_dvd b).trans (dvd_mul_left b a)))⟩
  · rintro ⟨h1,h2⟩
    have hp := Nat.minFac_prime hne
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (a*b)) with hd | hd
    · exact h1.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)
    · exact h2.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)

/-- Both roughness tests use the cutoff at the left endpoint of the square block. -/
private noncomputable def blockPairs (n : ℕ) :=
  let b := blockStart n
  (center b).filter (fun u => cutoff b < u.minFac ∧ cutoff b < (n-u).minFac)

private theorem block_count_error (n : ℕ) (hn : 64 ≤ n) :
    let z := cutoff n
    let A := (roughPairs n z).card
    let B := (blockPairs n).card
    A ≤ B + 2*n.sqrt ∧ B ≤ A + 2*(n/z) + 2*n.sqrt := by
  let b := blockStart n
  let w := cutoff b
  let z := cutoff n
  have hbn : b ≤ n := Nat.sqrt_le' n
  have hb64 : 64 ≤ b := Nat.pow_le_pow_left
    (Nat.le_sqrt'.mpr (show 8^2 ≤ n from hn)) 2
  have hd : n-b ≤ 2*n.sqrt := by
    have h := Nat.sqrt_le_add n
    change n-n.sqrt^2 ≤ 2*n.sqrt
    simp only [sq]
    omega
  have hfix : ((center b).filter (fun u => w < (u*(n-u)).minFac)) = blockPairs n := by
    ext u
    simp only [blockPairs, mem_filter]
    apply and_congr_right
    intro hu
    obtain ⟨h1,h2⟩ := mem_Icc.mp hu
    change (b+2)/3 ≤ u at h1
    change u ≤ 2*b/3 at h2
    exact split_minFac (by omega) (by omega)
  have hcent := center_change b n hbn (fun u => w < (u*(n-u)).minFac)
  rw [hfix] at hcent
  change (blockPairs n).card ≤ (roughPairs n w).card + _ ∧
    (roughPairs n w).card ≤ (blockPairs n).card + _ at hcent
  obtain ⟨hlo,hhi⟩ := block_cutoff n
  change w ≤ z at hlo
  change z ≤ w+1 at hhi
  have hsub : roughPairs n z ⊆ roughPairs n w := fun _ hu =>
    mem_filter.mpr ⟨(mem_filter.mp hu).1,hlo.trans_lt (mem_filter.mp hu).2⟩
  have hstep : (roughPairs n w).card ≤ (roughPairs n z).card + 2*(n/z) := by
    rcases eq_or_lt_of_le hlo with h | h
    · rw [h]
      omega
    · have he : z=w+1 := by omega
      rw [he]
      exact cutoff_loss_one n w (by omega)
  have hle := card_le_card hsub
  dsimp only
  change (roughPairs n z).card ≤ (blockPairs n).card + 2*n.sqrt ∧
    (blockPairs n).card ≤ (roughPairs n z).card + 2*(n/z) + 2*n.sqrt
  omega

private noncomputable def blockRatio (n : ℕ) : ℝ :=
  ((blockPairs n).card : ℝ) / volume n (cutoff n)

private noncomputable def blockError (n : ℕ) : ℝ :=
  if Even n then blockRatio n - rawRatio n else 0

private theorem blockError_limit : Tendsto blockError atTop (𝓝 0) := by
  obtain ⟨c, hc, lower⟩ := volume_floor
  have hlim : Tendsto (fun n : ℕ => (6/c) * (n:ℝ)^(-(5/24):ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/24)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h.const_mul (6/c)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop (64:ℕ)] with n hn
  by_cases he : Even n
  · let z := cutoff n
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn0 : (0:ℝ) < n := by linarith
    have hroot := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
    change (n:ℝ)^(1/3:ℝ) < (z:ℝ)+1 at hroot
    have hz1 : 1 ≤ z := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow h1 (by norm_num))
    have hzR : (1:ℝ) ≤ z := by exact_mod_cast hz1
    have hdiv : ((n/z : ℕ):ℝ) ≤ 2*(n:ℝ)^(2/3:ℝ) := calc
      _ ≤ (n:ℝ)/z := Nat.cast_div_le
      _ ≤ (n:ℝ)/((n:ℝ)^(1/3:ℝ)/2) :=
        div_le_div_of_nonneg_left hn0.le (by positivity) (by linarith)
      _ = _ := by
        rw [show (2/3:ℝ) = 1-1/3 by norm_num, Real.rpow_sub hn0, Real.rpow_one]
        ring
    have hsqrt : (n.sqrt:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := calc
      _ ≤ Real.sqrt (n:ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    obtain ⟨ha,hb⟩ := block_count_error n hn
    have ha' : ((roughPairs n z).card:ℝ) ≤ (blockPairs n).card + 2*(n.sqrt:ℝ) := by
      exact_mod_cast ha
    have hb' : ((blockPairs n).card:ℝ) ≤ (roughPairs n z).card +
        2*((n/z : ℕ):ℝ) + 2*(n.sqrt:ℝ) := by exact_mod_cast hb
    have hnum : |((blockPairs n).card:ℝ) - (roughPairs n z).card| ≤ 6*(n:ℝ)^(2/3:ℝ) := by
      rw [abs_le]
      constructor <;> linarith [show (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ) by positivity]
    have hden : 0 < c*(n:ℝ)^(7/8:ℝ) := by positivity
    have hvol := lower n hn he
    change |blockError n| ≤ _
    rw [blockError, ite_eq_left he, blockRatio, rawRatio, ← sub_div, abs_div,
      abs_of_pos (hden.trans_le hvol)]
    calc _ ≤ (6*(n:ℝ)^(2/3:ℝ))/(c*(n:ℝ)^(7/8:ℝ)) :=
        (div_le_div_of_nonneg_right hnum (hden.le.trans hvol)).trans
          (div_le_div_of_nonneg_left (by positivity) hden hvol)
      _ = _ := by
        rw [show (-(5/24):ℝ) = 2/3 - 7/8 by norm_num, Real.rpow_sub hn0]
        ring
  · rw [blockError, ite_eq_right he, abs_zero]
    positivity

private theorem frozen_iff_block : frozenStatement ↔
    smallWindowMeanSquare (fun n => blockRatio n - (marginal n)^2) := by
  rw [frozen_iff_raw]
  constructor
  · intro h
    apply (mean_congr_even (f := fun n => rawRatio n - (marginal n)^2 + blockError n) ?_).mp
      (add_vanishing _ _ h blockError_limit)
    intro n he
    simp only [blockError, ite_eq_left he]
    ring
  · intro h
    have hneg : Tendsto (fun n => -blockError n) atTop (𝓝 0) := by
      simpa using blockError_limit.neg
    apply (mean_congr_even (f := fun n => blockRatio n - (marginal n)^2 + -blockError n) ?_).mp
      (add_vanishing _ _ h hneg)
    intro n he
    simp only [blockError, ite_eq_left he]
    ring

private def squareTargets (k : ℕ) := (Ico (k^2) ((k+1)^2)).filter Even

private def squareMean (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
    (∑ n ∈ squareTargets k, (f n)^2) ≤ ε * ((squareTargets k).card : ℝ)

private theorem targets_card_lower (X H : ℕ) : H ≤ 2*(targets X H).card := by
  have hc : (targets X H).card = (Icc ((X+1)/2) ((X+H)/2)).card := by
    apply card_nbij' (fun n : ℕ => n/2) (fun k : ℕ => 2*k)
    · intro n hn
      obtain ⟨hi, k, hk⟩ := mem_filter.mp hn
      obtain ⟨hl, hr⟩ := mem_Icc.mp hi
      change n/2 ∈ Icc ((X+1)/2) ((X+H)/2)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      obtain ⟨hl, hr⟩ := mem_Icc.mp hk
      change 2*k ∈ targets X H
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
    · intro n hn
      obtain ⟨k, hk⟩ := (mem_filter.mp hn).2
      change 2*(n/2) = n
      omega
    · intro k _
      change 2*k/2 = k
      omega
  rw [hc, Nat.card_Icc]
  omega

private theorem mem_squareTargets {k n : ℕ} :
    n ∈ squareTargets k ↔ k = n.sqrt ∧ Even n := by
  simp only [squareTargets, mem_filter, mem_Ico, Nat.eq_sqrt']

private theorem targets_square (k : ℕ) : targets (k^2) (2*k) = squareTargets k := by
  ext n
  simp only [targets,squareTargets,mem_filter,mem_Icc,mem_Ico]
  rw [show (k+1)^2 = k^2+2*k+1 by ring]
  simp only [Nat.lt_succ_iff]

/-- Covering an admissible window by whole square blocks costs at most a fixed size factor. -/
private theorem square_test (f : ℕ → ℝ) : smallWindowMeanSquare f ↔ squareMean f := by
  constructor
  · intro h ε hε
    obtain ⟨T,hT⟩ := h ε hε
    refine ⟨max T 2, ?_⟩
    intro k hk
    have hk2 := (le_max_right T 2).trans hk
    have hTk := (le_max_left T 2).trans hk
    rw [← targets_square k]
    exact hT (k^2) (2*k) (by nlinarith) (by nlinarith) (by nlinarith)
  · intro h ε hε
    obtain ⟨K,hK⟩ := h (ε/16) (by positivity)
    refine ⟨max (K^2) 1, ?_⟩
    intro X H hX hXH _hHX
    let a := X.sqrt
    let b := (X+H).sqrt
    let s := Icc a b
    let U := s.biUnion squareTargets
    have ha : K ≤ a := Nat.le_sqrt'.mpr ((le_max_left (K^2) 1).trans hX)
    have hab : a ≤ b := Nat.sqrt_le_sqrt (Nat.le_add_right X H)
    have hp : 0 < H := by
      have hx := (le_max_right (K^2) 1).trans hX
      by_contra! hz
      have : H = 0 := by omega
      simp [this] at hXH
      omega
    have hdis : (s : Set ℕ).PairwiseDisjoint squareTargets := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro n hi hj
      exact hij ((mem_squareTargets.mp hi).1.trans (mem_squareTargets.mp hj).1.symm)
    have hCU : targets X H ⊆ U := by
      intro n hn
      obtain ⟨hi,he⟩ := mem_filter.mp hn
      obtain ⟨hl,hr⟩ := mem_Icc.mp hi
      exact mem_biUnion.mpr ⟨n.sqrt, mem_Icc.mpr ⟨Nat.sqrt_le_sqrt hl, Nat.sqrt_le_sqrt hr⟩,
        mem_squareTargets.mpr ⟨rfl,he⟩⟩
    have hUD : U ⊆ Ico (a^2) ((b+1)^2) := by
      intro n hn
      obtain ⟨k,hk,hn⟩ := mem_biUnion.mp hn
      obtain ⟨hl,hr⟩ := mem_Icc.mp hk
      obtain ⟨hl',hr'⟩ := mem_Ico.mp (mem_filter.mp hn).1
      exact mem_Ico.mpr ⟨(Nat.pow_le_pow_left hl 2).trans hl',
        hr'.trans_le (Nat.pow_le_pow_left (by omega : k+1 ≤ b+1) 2)⟩
    have haH : a ≤ H := by
      by_contra! h
      have hh := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
      exact hh.not_ge ((Nat.sqrt_le' X).trans hXH)
    have hbH : b ≤ 2*H := by
      by_contra! h
      have hh := (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).trans_le (Nat.sqrt_le' (X+H))
      nlinarith [Nat.mul_le_mul_right H hp]
    have hsize : U.card ≤ 16*(targets X H).card := by
      have hUC := card_le_card hUD
      rw [Nat.card_Ico] at hUC
      have hb : b^2 ≤ X+H := Nat.sqrt_le' _
      have ha' : X ≤ a^2 + 2*a := by
        have hh := Nat.sqrt_le_add X
        change X ≤ X.sqrt^2 + 2*X.sqrt
        simpa only [sq, two_mul, Nat.add_assoc] using hh
      rw [show (b+1)^2 = b^2+2*b+1 by ring] at hUC
      have hpad : (b+1)^2 ≥ a^2 := Nat.pow_le_pow_left (by omega) 2
      rw [show (b+1)^2 = b^2+2*b+1 by ring] at hpad
      have hlo := targets_card_lower X H
      omega
    calc
      _ ≤ ∑ n ∈ U, (f n)^2 := sum_le_sum_of_subset_of_nonneg hCU (fun _ _ _ => sq_nonneg _)
      _ = ∑ k ∈ s, ∑ n ∈ squareTargets k, (f n)^2 := sum_biUnion hdis
      _ ≤ ∑ k ∈ s, ε/16 * ((squareTargets k).card : ℝ) :=
        sum_le_sum fun k hk => hK k (ha.trans (mem_Icc.mp hk).1)
      _ = ε/16 * (U.card : ℝ) := by
        rw [← mul_sum, ← Nat.cast_sum, show U.card = _ from card_biUnion hdis]
      _ ≤ ε * ((targets X H).card : ℝ) := by
        have hh : (U.card:ℝ) ≤ 16*((targets X H).card:ℝ) := by exact_mod_cast hsize
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) hε.le]

private theorem frozen_iff_square_blocks : frozenStatement ↔
    squareMean (fun n => blockRatio n - (marginal n)^2) :=
  frozen_iff_block.trans (square_test _)

private theorem ratio_bounded : ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n : ℕ in atTop, Even n → 0 ≤ pairRatio n ∧ pairRatio n ≤ M := by
  obtain ⟨U,hU,h₀⟩ := FareyBrun.initial_sieve_upper
  obtain ⟨N,hN,hupper⟩ := h₀ U le_rfl
  obtain ⟨c,hc,lower⟩ := volume_floor
  let e := Real.exp (-12*(U:ℝ))
  have hpos : 0 < e := Real.exp_pos _
  refine ⟨1/e + 1/8, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro he
  have hn64 := hN.trans hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hvol : 0 < volume n (cutoff n) :=
    (show 0 < c*(n:ℝ)^(7/8:ℝ) by positivity).trans_le (lower n hn64 he)
  have hcut : FareyBrun.cut n U ≤ cutoff n := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤n))
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ U)))
  have hsub : survivors n (cutoff n) ⊆ survivors n (FareyBrun.cut n U) := by
    intro u hu
    obtain ⟨hi,hc',hz⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hi,hc',hcut.trans_lt hz⟩
  have hle : ((survivors n (cutoff n)).card:ℝ) ≤ FareyBrun.sift n (FareyBrun.cut n U) := by
    exact_mod_cast card_le_card hsub
  have hterminal := sqrt_volume_le n (by omega) he
  have hmain : FareyBrun.mainTerm n (FareyBrun.cut n U) ≤ volume n (cutoff n)/e := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact (FareyBrun.terminal_ratio n U (by omega) he (by omega)).trans hterminal
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hvol.le
  · apply (div_le_iff₀ hvol).mpr
    calc _ ≤ _ := hle.trans (hupper n hn he)
      _ ≤ volume n (cutoff n)/e + volume n (cutoff n)/8 := by
        exact add_le_add hmain (div_le_div_of_nonneg_right hterminal (by norm_num))
      _ = _ := by ring

private theorem block_deviation_bounded : ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n : ℕ in atTop, Even n → |blockRatio n - (marginal n)^2| ≤ M := by
  obtain ⟨C,hC,h⟩ := ratio_bounded
  have hs : Tendsto (fun n => (marginal n)^2) atTop (𝓝 (buchstab^2)) := marginal_limit.pow 2
  refine ⟨C + buchstab^2 + 3, by positivity, ?_⟩
  filter_upwards [h, hs.eventually_lt_const (show buchstab^2 < buchstab^2+1 by linarith),
    coprimeError_limit.eventually_lt_const (by norm_num : (0:ℝ)<1),
    blockError_limit.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn hm hcop hblock
  intro he
  rw [coprimeError, ite_eq_left he] at hcop
  rw [blockError, ite_eq_left he] at hblock
  have hvol : 0 ≤ volume n (cutoff n) := FareyBrun.mainTerm_nonneg n (cutoff n)
  have hnon : 0 ≤ blockRatio n := div_nonneg (Nat.cast_nonneg _) hvol
  have hp := (hn he).2
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (marginal n), sq_nonneg buchstab]

private def rareSquareDeviations (f : ℕ → ℝ) : Prop :=
  ∀ δ η : ℝ, 0 < δ → 0 < η → ∃ K : ℕ, ∀ k ≥ K,
    (((squareTargets k).filter (fun n => δ < |f n|)).card : ℝ) ≤
      η * ((squareTargets k).card : ℝ)

private theorem square_exception_test (f : ℕ → ℝ)
    (bound : ∃ M : ℝ, 0<M ∧ ∀ᶠ n : ℕ in atTop, Even n → |f n| ≤ M) :
    squareMean f ↔ rareSquareDeviations f := by
  constructor
  · intro h δ η hδ hη
    obtain ⟨K,hK⟩ := h (δ^2*η) (by positivity)
    refine ⟨K, ?_⟩
    intro k hk
    let s := squareTargets k
    let bad := s.filter (fun n => δ < |f n|)
    have hle : δ^2 * (bad.card:ℝ) ≤ ∑ n ∈ s, (f n)^2 := calc
      _ = ∑ _n ∈ bad, δ^2 := by simp [mul_comm]
      _ ≤ ∑ n ∈ bad, (f n)^2 := by
        apply sum_le_sum
        intro n hn
        have hh := pow_le_pow_left₀ hδ.le (mem_filter.mp hn).2.le 2
        simpa only [sq_abs] using hh
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hall := hle.trans (hK k hk)
    rw [mul_assoc] at hall
    exact (le_of_mul_le_mul_left hall (sq_pos_of_pos hδ))
  · intro h ε hε
    obtain ⟨M,hM,hu⟩ := bound
    obtain ⟨N,hN⟩ := eventually_atTop.mp hu
    let δ := Real.sqrt (ε/2)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hδsq : δ^2 = ε/2 := Real.sq_sqrt (by positivity)
    obtain ⟨K,hK⟩ := h δ (ε/(2*M^2)) hδ (by positivity)
    refine ⟨max K N, ?_⟩
    intro k hk
    let s := squareTargets k
    let bad := s.filter (fun n => δ < |f n|)
    have hexc := hK k ((le_max_left K N).trans hk)
    change (bad.card:ℝ) ≤ ε/(2*M^2) * (s.card:ℝ) at hexc
    calc
      _ ≤ ∑ n ∈ s, (δ^2 + if δ < |f n| then M^2 else 0) := by
        apply sum_le_sum
        intro n hn
        by_cases hb : δ < |f n|
        · rw [ite_eq_left hb]
          have hkn := (mem_Ico.mp (mem_filter.mp hn).1).1
          have hnN : N ≤ n := ((le_max_right K N).trans hk).trans
            ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k).trans hkn)
          have hh := pow_le_pow_left₀ (abs_nonneg _) (hN n hnN (mem_filter.mp hn).2) 2
          rw [sq_abs] at hh
          linarith [sq_nonneg δ]
        · rw [ite_eq_right hb, add_zero]
          have hh := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hb) 2
          simpa only [sq_abs] using hh
      _ = (s.card:ℝ)*δ^2 + (bad.card:ℝ)*M^2 := by
        rw [sum_add_distrib, ← sum_filter]
        simp [bad]
      _ ≤ (s.card:ℝ)*(ε/2) + (ε/(2*M^2) * (s.card:ℝ))*M^2 := by
        rw [hδsq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hexc (sq_nonneg M))
      _ = _ := by field_simp; ring

/-- It remains to bound the proportion of exceptional even targets for the reflected count.
The denominator in the count is still evaluated at each target. -/
private theorem frozen_iff_rare_square_deviations : frozenStatement ↔
    rareSquareDeviations (fun n => blockRatio n - (marginal n)^2) :=
  frozen_iff_square_blocks.trans (square_exception_test _ block_deviation_bounded)

private noncomputable def roughUpto (n y : ℕ) :=
  (Icc 1 y).filter (fun u => cutoff n < u.minFac)

private noncomputable def primeCoverCount (n y : ℕ) (f : ℕ → Prop) [DecidablePred f] :=
  (y.primesLE.filter f).card + ∑ p ∈ BuchstabCount30.P n,
    ((y/p).primesLE.filter (fun v => f (p*v))).card

private theorem rough_cofactor_prime {u : ℕ} (hu : 1 < u) (hc : u < u.minFac^3)
    (hnp : ¬ u.Prime) : (u/u.minFac).Prime := by
  let p := u.minFac
  let v := u/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpv : p ≤ v := Nat.minFac_le_div (by omega) hnp
  have hv : 2 ≤ v := hp.two_le.trans hpv
  have he : p*v = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  by_contra hcomp
  change ¬ v.Prime at hcomp
  have hd : v.minFac ∣ u := he ▸ ((Nat.minFac_dvd v).trans (dvd_mul_left v p))
  have hmin : p ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : v≠1)).two_le hd
  have hs := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hcomp)
  change u < p^3 at hc
  nlinarith [Nat.mul_le_mul_left p hs]

/-- Selecting the least factor gives an injection into primes and ordered prime products.
The same injection applies after restricting the integer to any set of residue classes. -/
private theorem rough_restriction_le_cover (n y : ℕ) (hn : 8 ≤ n) (hy : y ≤ n)
    (f : ℕ → Prop) [DecidablePred f] :
    ((roughUpto n y).filter f).card ≤ primeCoverCount n y f := by
  let s := (roughUpto n y).filter f
  let t := (y.primesLE.filter f).disjSum ((BuchstabCount30.P n).sigma
    (fun p => (y/p).primesLE.filter (fun v => f (p*v))))
  let enc (u : ℕ) : ℕ ⊕ (Σ _ : ℕ, ℕ) :=
    if u.Prime then Sum.inl u else Sum.inr ⟨u.minFac, u/u.minFac⟩
  let val : (ℕ ⊕ (Σ _ : ℕ, ℕ)) → ℕ := Sum.elim id (fun b => b.1*b.2)
  have hinv (u : ℕ) : val (enc u) = u := by
    dsimp [enc,val]
    split
    · rfl
    · exact Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have hc : s.card ≤ t.card := by
    apply card_le_card_of_injOn enc
    · intro u h
      obtain ⟨hR,hf⟩ := mem_filter.mp h
      obtain ⟨hi,hz⟩ := mem_filter.mp hR
      obtain ⟨hu1,huy⟩ := mem_Icc.mp hi
      have hun := huy.trans hy
      by_cases hpr : u.Prime
      · change enc u ∈ t
        rw [show enc u = Sum.inl u by simp [enc,hpr]]
        exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨huy,hpr⟩,hf⟩)
      · have hZ : 1 ≤ cutoff n := (Nat.one_le_floor_iff _).mpr
          (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
        have hu : 1 < u := by
          by_contra! h
          obtain rfl : u=1 := by omega
          simp at hz
          omega
        have hp := Nat.minFac_prime (by omega : u ≠ 1)
        have hp3 := ((cube_straddles_cutoff n).2).trans_le (Nat.pow_le_pow_left hz 3)
        have hv := rough_cofactor_prime hu (hun.trans_lt hp3) hpr
        have hs : u.minFac ≤ n.sqrt := Nat.le_sqrt'.mpr
          ((Nat.minFac_sq_le_self (by omega) hpr).trans hun)
        change enc u ∈ t
        rw [show enc u = Sum.inr ⟨u.minFac,u/u.minFac⟩ by simp [enc,hpr]]
        exact inr_mem_disjSum.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hs⟩,hp⟩,
          mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.div_le_div_right huy,hv⟩,
            by rwa [Nat.mul_div_cancel' (Nat.minFac_dvd u)]⟩⟩)
    · intro u _ v _ huv
      simpa only [hinv] using congrArg val huv
  simpa only [t,s,card_disjSum,card_sigma,primeCoverCount] using hc

private theorem cover_complement (n y : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    primeCoverCount n y f + primeCoverCount n y (fun u => ¬f u) =
      y.primeCounting + ∑ p ∈ BuchstabCount30.P n, (y/p).primeCounting := by
  unfold primeCoverCount
  rw [add_add_add_comm, card_filter_add_card_filter_not, Nat.primesLE_card_eq_primeCounting,
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [card_filter_add_card_filter_not, Nat.primesLE_card_eq_primeCounting]

private theorem restricted_count_error (n y : ℕ) (hn : 8 ≤ n) (hz : cutoff n ≤ y)
    (hy : y ≤ n) (f : ℕ → Prop) [DecidablePred f] :
    let R := ((roughUpto n y).filter f).card
    let A := primeCoverCount n y f
    R ≤ A ∧ A ≤ R + (cutoff n).primeCounting + n.sqrt.primeCounting^2 := by
  have hc := card_filter_add_card_filter_not (s := roughUpto n y) f
  change _ + _ = BuchstabCount30.R n y at hc
  have hneg := rough_restriction_le_cover n y hn hy (fun u => ¬ f u)
  have ht := cover_complement n y f
  have hb := (BuchstabCount30.count_bounds n y hn hz hy).2
  change _ ≤ BuchstabCount30.R n y + (cutoff n).primeCounting + n.sqrt.primeCounting^2 at hb
  exact ⟨rough_restriction_le_cover n y hn hy f, by omega⟩

private def primeClass {q : ℕ} (a : ZMod q) (y : ℕ) :=
  (y.primesLE.filter (fun p : ℕ => (p : ZMod q) = a)).card

private theorem prime_fraction_limit {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    Tendsto (fun y : ℕ => (primeClass (a:ZMod q) y : ℝ)/y.primeCounting) atTop
      (𝓝 (q.totient:ℝ)⁻¹) := by
  have hs (y : ℕ) : y.primesLE.filter (fun p : ℕ => (p:ZMod q) = a) =
      (Ioc 0 y).filter (fun p => p.Prime ∧ p ≡ (a:ZMod q).val [MOD q]) := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,mem_Ioc,←ZMod.natCast_eq_natCast_iff,
      ZMod.natCast_zmod_val]
    exact ⟨fun ⟨⟨h,hp⟩,ha⟩ => ⟨⟨hp.pos,h⟩,hp,ha⟩, fun ⟨⟨_,h⟩,hp,ha⟩ => ⟨⟨h,hp⟩,ha⟩⟩
  have ha : Tendsto (fun y : ℕ => (primeClass (a:ZMod q) y : ℝ)*Real.log y/y) atTop
      (𝓝 (q.totient:ℝ)⁻¹) := by
    simpa only [Function.comp_def, Nat.floor_natCast, primeClass, hs] using
      (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (ZMod.val_coe_unit_coprime a)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp : Tendsto (fun y : ℕ => (y.primeCounting:ℝ)*Real.log y/y) atTop (𝓝 1) := by
    simpa only [one_mul,Nat.floor_natCast] using BuchstabPNT30.single_pnt 1 (by norm_num)
  have h := ha.div hp (by norm_num)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with y hy
  have hy' : (1:ℝ) < y := by exact_mod_cast (by omega : 1<y)
  have hy0 : (0:ℝ) < y := by linarith
  change (_*Real.log y/y)/(_*Real.log y/y) = _
  field_simp [hy0.ne',(Real.log_pos hy').ne']

private theorem prime_classes_uniform (q : ℕ) [NeZero q] (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ y ≥ T, ∀ a : (ZMod q)ˣ,
      |(primeClass (a:ZMod q) y:ℝ) - (y.primeCounting:ℝ)*(q.totient:ℝ)⁻¹| ≤
        δ*(y.primeCounting:ℝ) := by
  have h : ∀ᶠ y : ℕ in atTop, ∀ a : (ZMod q)ˣ,
      |(primeClass (a:ZMod q) y:ℝ)/y.primeCounting - (q.totient:ℝ)⁻¹| < δ :=
    eventually_all.mpr fun a => (Metric.tendsto_nhds.mp (prime_fraction_limit a) δ hδ)
  apply eventually_atTop.mp
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with y hy hy2 a
  have hπ : 0 < y.primeCounting := (by decide : 0 < Nat.primeCounting 2).trans_le
    (Nat.monotone_primeCounting hy2)
  have hπ' : (0:ℝ) < y.primeCounting := by exact_mod_cast hπ
  have hh := mul_le_mul_of_nonneg_right (hy a).le hπ'.le
  calc _ = |((primeClass (a:ZMod q) y:ℝ)/y.primeCounting - (q.totient:ℝ)⁻¹) * y.primeCounting| := by
         congr 1
         field_simp [hπ'.ne']
       _ ≤ _ := by rwa [abs_mul, abs_of_pos hπ']

private noncomputable def fullCoverCount (n y : ℕ) :=
  y.primeCounting + ∑ p ∈ BuchstabCount30.P n, (y/p).primeCounting

private theorem cover_class_error {q : ℕ} [NeZero q] (a : (ZMod q)ˣ)
    {n y T : ℕ} {δ : ℝ} (hq : q ≤ cutoff n) (hT : T ≤ y)
    (hdiv : ∀ p ∈ BuchstabCount30.P n, T ≤ y/p)
    (hπ : ∀ Y ≥ T, ∀ b : (ZMod q)ˣ,
      |(primeClass (b:ZMod q) Y:ℝ) - (Y.primeCounting:ℝ)*(q.totient:ℝ)⁻¹| ≤
        δ*Y.primeCounting) :
    |(primeCoverCount n y (fun u : ℕ => (u:ZMod q) = a) : ℝ) -
        (fullCoverCount n y:ℝ)*(q.totient:ℝ)⁻¹| ≤ δ*(fullCoverCount n y:ℝ) := by
  let w : ℝ := (q.totient:ℝ)⁻¹
  let s := BuchstabCount30.P n
  let B (p : ℕ) : ℝ := (((y/p).primesLE.filter (fun v : ℕ => ((p*v : ℕ):ZMod q) = a)).card:ℝ)
  let A (p : ℕ) : ℝ := ((y/p).primeCounting:ℝ)
  have hB (p : ℕ) (hp : p ∈ s) : |B p - A p*w| ≤ δ*A p := by
    have hpr := (mem_filter.mp hp).2
    have hzp := (mem_Ioc.mp (mem_filter.mp hp).1).1
    change cutoff n < p at hzp
    have hpq : p.Coprime q :=
      hpr.coprime_iff_not_dvd.mpr (fun hd => (hq.trans_lt hzp).not_ge (Nat.le_of_dvd (NeZero.pos q) hd))
    let u := ZMod.unitOfCoprime p hpq
    have hset : (y/p).primesLE.filter (fun v : ℕ => ((p*v:ℕ):ZMod q)=a) =
        (y/p).primesLE.filter (fun v : ℕ => (v:ZMod q) = ((u⁻¹*a : (ZMod q)ˣ):ZMod q)) := by
      ext v
      simp only [mem_filter,Nat.cast_mul,Units.val_mul]
      apply and_congr_right
      intro _
      change (u:ZMod q)*(v:ZMod q)=a ↔ (v:ZMod q)=(↑u⁻¹:ZMod q)*a
      exact ⟨fun h => (u.inv_mul_eq_iff_eq_mul.mpr h.symm).symm,
        fun h => (u.inv_mul_eq_iff_eq_mul.mp h.symm).symm⟩
    have hcount : B p = (primeClass ((u⁻¹*a : (ZMod q)ˣ):ZMod q) (y/p):ℝ) := by
      unfold B primeClass
      rw [hset]
    rw [hcount]
    exact hπ _ (hdiv p hp) _
  have hsum := (abs_sum_le_sum_abs (fun p => B p - A p*w) s).trans (sum_le_sum hB)
  have hfirst := hπ y hT a
  have hfull : (fullCoverCount n y:ℝ) = y.primeCounting + ∑ p ∈ s, A p := by
    simp only [fullCoverCount,Nat.cast_add,Nat.cast_sum,A,s]
  have hclass : (primeCoverCount n y (fun u : ℕ => (u:ZMod q)=a):ℝ) =
      (primeClass (a:ZMod q) y:ℝ) + ∑ p ∈ s, B p := by
    simp only [primeCoverCount,Nat.cast_add,Nat.cast_sum,primeClass,B,s]
  rw [hclass,hfull]
  change |(_+_)-(_+_)*w| ≤ _
  calc _ = |((primeClass (a:ZMod q) y:ℝ)-(y.primeCounting:ℝ)*w) + ∑ p ∈ s, (B p - A p*w)| := by
         rw [sum_sub_distrib, ← sum_mul]
         congr 1
         ring
       _ ≤ _ := (abs_add_le _ _).trans (add_le_add hfirst hsum)
       _ = _ := by rw [← mul_sum]; ring

private theorem cover_arguments (c : ℝ) (hc : 0<c) (T : ℕ) : ∀ᶠ n : ℕ in atTop,
    T ≤ ⌊c*(n:ℝ)⌋₊ ∧ cutoff n ≤ ⌊c*(n:ℝ)⌋₊ ∧
    ∀ p ∈ BuchstabCount30.P n, T ≤ ⌊c*(n:ℝ)⌋₊/p := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hs.eventually_ge_atTop (((T+1:ℕ):ℝ)/c),eventually_ge_atTop (1:ℕ)] with n hx hn
  have hh := (div_le_iff₀ hc).mp hx
  change ((T+1:ℕ):ℝ) ≤ Real.sqrt n*c at hh
  have hbig : (T+1)*n.sqrt ≤ ⌊c*(n:ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc ((T:ℝ)+1)*(n.sqrt:ℝ) ≤ ((T:ℝ)+1)*Real.sqrt n :=
           mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity)
         _ ≤ (Real.sqrt n*c)*Real.sqrt n := mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
         _ = _ := by rw [mul_right_comm,Real.mul_self_sqrt (by positivity),mul_comm]
  have hs1 : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by norm_num; exact hn)
  have hz : cutoff n ≤ n.sqrt := FareyBrun.cut_le_sqrt n 3 hn (by decide)
  constructor
  · exact (by nlinarith [Nat.mul_le_mul_left (T+1) hs1] : T ≤ (T+1)*n.sqrt).trans hbig
  refine ⟨hz.trans ((by nlinarith : n.sqrt ≤ (T+1)*n.sqrt).trans hbig),?_⟩
  intro p hp
  have hp' := (mem_filter.mp hp).2
  have hps := (mem_Ioc.mp (mem_filter.mp hp).1).2
  apply (Nat.le_div_iff_mul_le hp'.pos).mpr
  exact (Nat.mul_le_mul (Nat.le_succ T) hps).trans hbig

private theorem cover_size_limit (c : ℝ) (hc : 0<c) :
    Tendsto (fun n : ℕ => (fullCoverCount n ⌊c*(n:ℝ)⌋₊:ℝ)*(Real.log n/n)) atTop
      (𝓝 (c*(1+Real.log 2))) := by
  have h := (BuchstabPNT30.single_pnt c hc).add
    (BuchstabPNT30.sum_pnt c hc BuchstabWeight30.weight_limit)
  convert h using 1
  · funext n
    simp only [fullCoverCount,Nat.cast_add,Nat.cast_sum]
    change ((_ : ℝ) + (∑ p ∈ BuchstabCount30.P n, _)) * _ = _ + _
    unfold BuchstabCount30.P BuchstabCount30.z BuchstabCount30.r BuchstabPNT30.P
    ring
  · congr 1
    ring

private theorem cover_ratio_limit {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (c : ℝ) (hc : 0<c) :
    Tendsto (fun n : ℕ => (primeCoverCount n ⌊c*(n:ℝ)⌋₊ (fun u : ℕ => (u:ZMod q)=a):ℝ) /
      fullCoverCount n ⌊c*(n:ℝ)⌋₊) atTop (𝓝 (q.totient:ℝ)⁻¹) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨T,hT⟩ := prime_classes_uniform q (δ/2) (by positivity)
  have hqr := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (q:ℝ)
  filter_upwards [hqr, cover_arguments c hc T, cover_arguments c hc 2] with n hn hy h2
  let y := ⌊c*(n:ℝ)⌋₊
  have hq : q ≤ cutoff n := Nat.le_floor hn
  have hb := cover_class_error a hq hy.1 hy.2.2 hT
  have hπ : 0 < y.primeCounting := (by decide : 0 < Nat.primeCounting 2).trans_le
    (Nat.monotone_primeCounting h2.1)
  have hfull : 0 < fullCoverCount n y := by unfold fullCoverCount; positivity
  have hfull' : (0:ℝ) < fullCoverCount n y := by exact_mod_cast hfull
  change dist ((primeCoverCount n y (fun u : ℕ => (u:ZMod q)=a):ℝ)/fullCoverCount n y) _ < δ
  rw [Real.dist_eq, div_sub' hfull'.ne', abs_div, abs_of_pos hfull', div_lt_iff₀ hfull']
  exact hb.trans_lt (mul_lt_mul_of_pos_right (by linarith) hfull')

private theorem rough_class_upto_limit {q : ℕ} [NeZero q] (a : (ZMod q)ˣ)
    (c : ℝ) (hc : 0<c) (hc1 : c≤1) :
    Tendsto (fun n : ℕ => (((roughUpto n ⌊c*(n:ℝ)⌋₊).filter
      (fun u : ℕ => (u:ZMod q)=a)).card:ℝ) * (Real.log n/n)) atTop
      (𝓝 ((q.totient:ℝ)⁻¹*(c*(1+Real.log 2)))) := by
  let y (n : ℕ) := ⌊c*(n:ℝ)⌋₊
  let f (u : ℕ) := (u:ZMod q)=a
  let w (n : ℕ) := Real.log n/n
  have ha : Tendsto (fun n : ℕ => (primeCoverCount n (y n) f:ℝ)*w n) atTop
      (𝓝 ((q.totient:ℝ)⁻¹*(c*(1+Real.log 2)))) := by
    apply ((cover_ratio_limit a c hc).mul (cover_size_limit c hc)).congr'
    filter_upwards [cover_arguments c hc 2] with n h
    have hπ : 0 < (y n).primeCounting :=
      (by decide : 0<Nat.primeCounting 2).trans_le (Nat.monotone_primeCounting h.1)
    have hfull : (0:ℝ) < fullCoverCount n (y n) := by
      exact_mod_cast (by unfold fullCoverCount; positivity : 0<fullCoverCount n (y n))
    change ((primeCoverCount n (y n) f:ℝ)/fullCoverCount n (y n))*
      ((fullCoverCount n (y n):ℝ)*w n) = (primeCoverCount n (y n) f:ℝ)*w n
    rw [← mul_assoc, div_mul_cancel₀ _ hfull.ne']
  let E (n : ℕ) : ℝ := (n.sqrt.primeCounting:ℝ)^2 + (cutoff n).primeCounting
  have he : Tendsto (fun n => E n*w n) atTop (𝓝 0) := by
    simpa only [E,w,cutoff,mul_div_assoc] using BuchstabPNT30.count_error
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using ha.sub he) ha
  all_goals
    filter_upwards [eventually_ge_atTop (8:ℕ), cover_arguments c hc 1] with n hn h
    have hyn : y n ≤ n := Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (α:=ℝ) n))
    have hbound := restricted_count_error n (y n) hn h.2.1 hyn f
    have hscale := div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg (α:=ℝ) n)
  · have hh : (primeCoverCount n (y n) f:ℝ) ≤ ((roughUpto n (y n)).filter f).card +
        ((cutoff n).primeCounting:ℝ) + (n.sqrt.primeCounting:ℝ)^2 := by exact_mod_cast hbound.2
    change _*w n - E n*w n ≤ _*w n
    rw [← sub_mul]
    apply mul_le_mul_of_nonneg_right _ hscale
    dsimp only [E]
    linarith
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbound.1) hscale

private noncomputable def centralClass {q : ℕ} (a : ZMod q) (n : ℕ) :=
  ((center n).filter (fun u : ℕ => cutoff n < u.minFac ∧ (u:ZMod q)=a)).card

private theorem central_edge (n : ℕ) (hn : 3 ≤ n) (f : ℕ → Prop) [DecidablePred f] :
    let L := ((roughUpto n (n/3)).filter f).card
    let C := ((center n).filter (fun u => cutoff n < u.minFac ∧ f u)).card
    let U := ((roughUpto n (2*n/3)).filter f).card
    U ≤ L+C ∧ L+C ≤ U+1 := by
  let l := (roughUpto n (n/3)).filter f
  let s := (center n).filter (fun u => cutoff n < u.minFac ∧ f u)
  let t := (roughUpto n (2*n/3)).filter f
  have he : l ∪ s = t := by
    ext u
    simp only [l,s,t,roughUpto,center,mem_union,mem_filter,mem_Icc]
    by_cases h : cutoff n < u.minFac <;> by_cases hu : f u <;> simp [h,hu]
    omega
  have hs : l ∩ s ⊆ {n/3} := by
    intro u hu
    obtain ⟨hl,hr⟩ := mem_inter.mp hu
    have hl' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hl).1).1).2
    have hr' := (mem_Icc.mp (mem_filter.mp hr).1).1
    exact mem_singleton.mpr (by omega)
  have hi := card_le_card hs
  rw [card_singleton] at hi
  have hh := card_union_add_card_inter l s
  rw [he] at hh
  change t.card ≤ l.card+s.card ∧ l.card+s.card ≤ t.card+1
  omega

/-- The full rough indicator, including products of two large primes, is equidistributed
among the unit classes of each fixed modulus on the actual central interval. -/
private theorem central_unit_limit {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    Tendsto (fun n : ℕ => (centralClass (a:ZMod q) n:ℝ)*(Real.log n/n)) atTop
      (𝓝 ((q.totient:ℝ)⁻¹*((1+Real.log 2)/3))) := by
  let f := fun u : ℕ => (u:ZMod q) = a
  let w (n : ℕ) := Real.log n/n
  have hL := rough_class_upto_limit a (1/3) (by norm_num) (by norm_num)
  have hU := rough_class_upto_limit a (2/3) (by norm_num) (by norm_num)
  have hl (n : ℕ) : ⌊(1/3:ℝ)*n⌋₊ = n/3 := by
    rw [show (1/3:ℝ)*n = (n:ℝ)/(3:ℕ) by push_cast; ring, Nat.floor_div_natCast, Nat.floor_natCast]
  have hu (n : ℕ) : ⌊(2/3:ℝ)*n⌋₊ = 2*n/3 := by
    rw [show (2/3:ℝ)*n = ((2*n:ℕ):ℝ)/(3:ℕ) by push_cast; ring, Nat.floor_div_natCast, Nat.floor_natCast]
  simp_rw [hl] at hL
  simp_rw [hu] at hU
  have main := hU.sub hL
  rw [show (q.totient:ℝ)⁻¹*((2/3)*(1+Real.log 2)) -
      (q.totient:ℝ)⁻¹*((1/3)*(1+Real.log 2)) =
      (q.totient:ℝ)⁻¹*((1+Real.log 2)/3) by ring] at main
  have hw : Tendsto w atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' main (by simpa only [add_zero] using main.add hw)
  all_goals
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    obtain ⟨h₁,h₂⟩ := central_edge n hn f
    let L := ((roughUpto n (n/3)).filter f).card
    let U := ((roughUpto n (2*n/3)).filter f).card
    let C := centralClass (a:ZMod q) n
    have hlow : (U:ℝ) ≤ L + (C:ℝ) := by exact_mod_cast h₁
    have hhigh : (L:ℝ) + C ≤ U + (1:ℝ) := by exact_mod_cast h₂
    have hw0 : 0 ≤ w n := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  · change (U:ℝ)*w n - (L:ℝ)*w n ≤ (C:ℝ)*w n
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hw0
  · change (C:ℝ)*w n ≤ (U:ℝ)*w n - (L:ℝ)*w n + w n
    have hh := mul_le_mul_of_nonneg_right (show (C:ℝ) ≤ (U:ℝ)-L+1 by linarith) hw0
    simpa only [add_mul,sub_mul,one_mul] using hh

private noncomputable def classMass {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  (centralClass a n:ℝ)*(Real.log n/n)

open scoped Classical

private noncomputable def classMain {q : ℕ} (a : ZMod q) : ℝ :=
  if IsUnit a then (q.totient:ℝ)⁻¹*((1+Real.log 2)/3) else 0

private theorem classMass_limit {q : ℕ} [NeZero q] (a : ZMod q) :
    Tendsto (classMass a) atTop (𝓝 (classMain a)) := by
  by_cases ha : IsUnit a
  · obtain ⟨v,rfl⟩ := ha
    rw [classMain,ite_eq_left v.isUnit]
    exact central_unit_limit v
  · rw [classMain,ite_eq_right ha]
    apply tendsto_const_nhds.congr'
    have hg := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (q:ℝ)
    filter_upwards [hg] with n hn
    have hz : q ≤ cutoff n := Nat.le_floor hn
    have he : (center n).filter (fun u : ℕ => cutoff n < u.minFac ∧ (u:ZMod q)=a) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro u _ h
      have hp := Nat.coprime_of_lt_minFac (NeZero.ne q) (hz.trans_lt h.1)
      exact ha (h.2 ▸ (ZMod.unitOfCoprime u hp).isUnit)
    simp [classMass,centralClass,he]

private noncomputable def residuePairs (n : ℕ) {q : ℕ} [NeZero q] (r : ZMod q) : ℝ :=
  ∑ a : ZMod q, classMass a n * classMass (r-a) n

private noncomputable def compatibleClasses {q : ℕ} [NeZero q] (r : ZMod q) :=
  (univ : Finset (ZMod q)).filter (fun a => IsUnit a ∧ IsUnit (r-a))

/-- Here the two coordinates are related only modulo the fixed modulus. The bound
is uniform over the target residue, so the residue may vary with the target integer. -/
private theorem compatible_pair_limit (q : ℕ) [NeZero q] (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ZMod q,
      |residuePairs n r - (compatibleClasses r).card *
        ((q.totient:ℝ)⁻¹*((1+Real.log 2)/3))^2| < δ := by
  apply eventually_all.mpr
  intro r
  have h := tendsto_finsetSum (univ : Finset (ZMod q)) (fun a _ =>
    (classMass_limit a).mul (classMass_limit (r-a)))
  have he : (∑ a : ZMod q, classMain a * classMain (r-a)) =
      ((compatibleClasses r).card : ℝ) * ((q.totient:ℝ)⁻¹*((1+Real.log 2)/3))^2 := by
    let c := (q.totient:ℝ)⁻¹*((1+Real.log 2)/3)
    calc _ = ∑ a : ZMod q, (if IsUnit a ∧ IsUnit (r-a) then c^2 else 0) := by
           apply sum_congr rfl
           intro a _
           by_cases hu : IsUnit a <;> by_cases hv : IsUnit (r-a) <;> simp [classMain,c,hu,hv,sq]
         _ = _ := by rw [← sum_filter]; simp [compatibleClasses,c]
  change Tendsto (fun n => residuePairs n r) atTop (𝓝 (∑ a : ZMod q, classMain a * classMain (r-a))) at h
  rw [he] at h
  exact Metric.tendsto_nhds.mp h δ hδ

private noncomputable def localFactor (n p : ℕ) : ℝ :=
  (p:ℝ) * (if p ∣ n then (p:ℝ)-1 else (p:ℝ)-2) / ((p:ℝ)-1)^2

private theorem compatible_euler (n q : ℕ) [NeZero q] :
    (q:ℝ) * (compatibleClasses (n:ZMod q)).card / (q.totient:ℝ)^2 =
      ∏ p ∈ q.primeFactors, localFactor n p := by
  let s := (range q).filter (fun a => a.Coprime q ∧ ((n+q-a) % q).Coprime q)
  have hmem (a : ℕ) (ha : a < q) :
      a ∈ s ↔ (a:ZMod q) ∈ compatibleClasses (n:ZMod q) := by
    have he : (((n+q-a) % q:ℕ):ZMod q) = (n:ZMod q)-a := by
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega : a ≤ n+q), Nat.cast_add,
        ZMod.natCast_self, add_zero]
    simp only [s, compatibleClasses, mem_filter, mem_range, ha, mem_univ, true_and]
    rw [← ZMod.isUnit_iff_coprime a q, ← ZMod.isUnit_iff_coprime ((n+q-a) % q) q, he]
  have heq : s.card = (compatibleClasses (n:ZMod q)).card := by
    apply card_nbij' (fun a : ℕ => (a:ZMod q)) ZMod.val
    · intro a ha
      exact (hmem a (mem_range.mp (mem_filter.mp ha).1)).mp ha
    · intro x hx
      exact (hmem x.val x.val_lt).mpr (by simpa using hx)
    · intro a ha
      exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)
    · intro x _
      exact ZMod.natCast_zmod_val x
  rw [← heq]
  exact Conjectures.Goldbach.CosetNormalizedEuler n q (NeZero.pos q)

/-- The convolution of the observed residue counts gives the finite Euler product,
including its dependence on the residue of the target integer. -/
private theorem residue_euler_limit (q : ℕ) [NeZero q] :
    Tendsto (fun n : ℕ => (q:ℝ)*residuePairs n (n:ZMod q) -
      ((1+Real.log 2)/3)^2 * ∏ p ∈ q.primeFactors, localFactor n p) atTop (𝓝 0) := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [compatible_pair_limit q (ε/q) (div_pos hε hq)] with n hn
  have hb := (lt_div_iff₀ hq).mp (hn (n:ZMod q))
  rw [Real.dist_eq, sub_zero, ← compatible_euler n q]
  have he : (q:ℝ)*residuePairs n (n:ZMod q) - ((1+Real.log 2)/3)^2 *
      (q * ((compatibleClasses (n:ZMod q)).card:ℝ) / (q.totient:ℝ)^2) =
      (residuePairs n (n:ZMod q) - (compatibleClasses (n:ZMod q)).card *
        ((q.totient:ℝ)⁻¹*((1+Real.log 2)/3))^2) * q := by
    simp only [div_eq_mul_inv]
    ring
  rwa [he, abs_mul, abs_of_pos hq]

private noncomputable def singleFactor (p : ℕ) : ℝ := 1-1/(p:ℝ)

private noncomputable def unsievedDivisors (n z : ℕ) : ℝ :=
  ∏ p ∈ largeDivisors n z, singleFactor p

private theorem single_pair_factor (n p : ℕ) (hp : p.Prime) :
    (singleFactor p)^2 * localFactor n p =
      if p ∣ n then singleFactor p else 1-2/(p:ℝ) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (p:ℝ) ≠ 0 := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  by_cases hd : p ∣ n <;> simp only [singleFactor,localFactor,hd,ite_true,ite_false]
  all_goals field_simp [h0,h1]

/-- The same local factors that describe pairs of unit residue classes occur
in the exact normalization of the claimed statement. -/
private theorem volume_euler (n z : ℕ) (hn : 0 < n) :
    volume n z = ((center n).card:ℝ) * (∏ p ∈ primesTo z, singleFactor p)^2 *
      (∏ p ∈ primesTo z, localFactor n p) * unsievedDivisors n z := by
  let s := primesTo z
  let t := s.filter (fun p => p ∣ n)
  let u := s.filter (fun p => ¬p ∣ n)
  have ht : n.primeFactors.filter (fun p => p ≤ z) = t := by
    ext p
    simp only [t,s,primesTo,mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp,hd,_⟩,hz⟩
      exact ⟨⟨⟨hp.two_le,hz⟩,hp⟩,hd⟩
    · rintro ⟨⟨⟨_,hz⟩,hp⟩,hd⟩
      exact ⟨⟨hp,hd,hn.ne'⟩,hz⟩
  have hphi : (n.totient:ℝ)/n = (∏ p ∈ t, singleFactor p)*unsievedDivisors n z := by
    have hcast := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
    push_cast at hcast
    have hs : (∏ p ∈ n.primeFactors, singleFactor p) =
        (∏ p ∈ t, singleFactor p)*unsievedDivisors n z := by
      rw [← prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ z) singleFactor, ht]
      simp only [unsievedDivisors,largeDivisors,not_le]
    rw [← hs, div_eq_iff (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0), mul_comm]
    simpa only [singleFactor,one_div] using hcast
  let f (p : ℕ) : ℝ := if p ∣ n then singleFactor p else 1-2/(p:ℝ)
  have hsplit : (∏ p ∈ s, f p) = (∏ p ∈ t, singleFactor p)*(∏ p ∈ u, (1-2/(p:ℝ))) := by
    rw [← prod_filter_mul_prod_filter_not s (fun p => p ∣ n) f]
    congr 1
    · exact prod_congr rfl fun p hp => ite_eq_left (mem_filter.mp hp).2
    · exact prod_congr rfl fun p hp => ite_eq_right (mem_filter.mp hp).2
  have hmodel : (∏ p ∈ s, singleFactor p)^2 * (∏ p ∈ s, localFactor n p) = ∏ p ∈ s, f p := by
    rw [← prod_pow, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp => single_pair_factor n p (mem_filter.mp hp).2
  change ((center n).card:ℝ) * n.totient / n * (∏ p ∈ u, (1-2/(p:ℝ))) =
    ((center n).card:ℝ) * (∏ p ∈ s, singleFactor p)^2 * (∏ p ∈ s, localFactor n p) *
      unsievedDivisors n z
  rw [mul_div_assoc, hphi, mul_assoc ((center n).card:ℝ) _ (∏ p ∈ s, localFactor n p),
    hmodel, hsplit]
  ring

private theorem cutoff_atTop : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  have h := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (N:ℝ)
  exact h.mono fun _ hx => Nat.le_floor hx

private theorem unsievedDivisors_limit :
    Tendsto (fun n => unsievedDivisors n (cutoff n)) atTop (𝓝 1) := by
  let b (n : ℕ) : ℝ := 1-1/((cutoff n:ℝ)+1)
  have hb : Tendsto b atTop (𝓝 1) := by
    have hi : Tendsto (fun n : ℕ => (1:ℝ)/((cutoff n:ℝ)+1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp cutoff_atTop
    have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using hc.sub hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hb.pow 2) tendsto_const_nhds
  all_goals
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let s := largeDivisors n (cutoff n)
    have hrec : 1/((cutoff n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) (cutoff n)])
    have hb0 : 0 ≤ b n := sub_nonneg.mpr hrec
    have hb1 : b n ≤ 1 := sub_le_self _ (by positivity)
    have hcomp (p : ℕ) (hp : p ∈ s) : b n ≤ singleFactor p := by
      have hzp : cutoff n+1 ≤ p := (mem_filter.mp hp).2
      have hh : (cutoff n:ℝ)+1 ≤ p := by exact_mod_cast hzp
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hh) 1
  · change b n ^ 2 ≤ ∏ p ∈ s, singleFactor p
    calc b n ^ 2 ≤ b n ^ s.card := pow_le_pow_of_le_one hb0 hb1 (largeDivisors_card n hn)
         _ ≤ _ := by
           rw [← prod_const]
           exact prod_le_prod₀ (fun _ _ => hb0) hcomp
  · change (∏ p ∈ s, singleFactor p) ≤ 1
    exact prod_le_one₀ (fun p hp => hb0.trans (hcomp p hp)) (fun p _ => sub_le_self _ (by positivity))

private theorem window_multiples (X H p : ℕ) (hX : 0 < X) (hp : 0 < p) :
    (((targets X H).filter (p ∣ ·)).card:ℝ) ≤ (H:ℝ)/p+1 := by
  let s := (Icc X (X+H)).filter (p ∣ ·)
  let t (b : ℕ) := (Ioc 0 b).filter (p ∣ ·)
  have hu : t (X-1) ∪ s = t (X+H) := by
    ext a
    simp only [s,t,mem_union,mem_filter,mem_Icc,mem_Ioc]
    omega
  have hd : Disjoint (t (X-1)) s := by
    refine disjoint_left.mpr fun a ha hb => ?_
    have hl := (mem_Ioc.mp (mem_filter.mp ha).1).2
    have hr := (mem_Icc.mp (mem_filter.mp hb).1).1
    omega
  have he := card_union_of_disjoint hd
  rw [hu] at he
  change (t (X+H)).card = (t (X-1)).card + s.card at he
  simp only [t,Nat.Ioc_filter_dvd_card_eq_div] at he
  have h1 := Nat.div_mul_le_self (X+H) p
  have h2 := @Nat.lt_div_mul_add (X-1) p hp
  rw [he,add_mul] at h1
  have hc : s.card*p ≤ H+p := by omega
  have hs : ((targets X H).filter (p ∣ ·)) ⊆ s := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  calc _ ≤ (s.card:ℝ) := by exact_mod_cast card_le_card hs
       _ ≤ _ := by
         have hp' : (0:ℝ) < p := by exact_mod_cast hp
         rw [show (H:ℝ)/p+1 = (H+p)/p by rw [add_div, div_self hp'.ne'], le_div_iff₀ hp']
         exact_mod_cast hc

private noncomputable def tailPrimes (n y : ℕ) := (primesTo (cutoff n)).filter (y < ·)

private noncomputable def factorDrift (n y : ℕ) : ℝ :=
  ∑ p ∈ tailPrimes n y, |localFactor n p-1|

private noncomputable def invPrev (p : ℕ) : ℝ := 1/((p:ℝ)-1)

private theorem factor_drift_one (n p : ℕ) (hp : 2 ≤ p) :
    |localFactor n p-1| ≤ (if p ∣ n then invPrev p else 0) + (invPrev p)^2 := by
  have h : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hn : (p:ℝ)-1 ≠ 0 := by linarith
  have hi : 0 ≤ invPrev p := one_div_nonneg.mpr (sub_nonneg.mpr h.le)
  by_cases hd : p ∣ n
  · have he : localFactor n p - 1 = invPrev p := by
      simp only [localFactor,invPrev,ite_eq_left hd]
      field_simp [hn]
      ring
    rw [he,abs_of_nonneg hi,ite_eq_left hd]
    linarith [sq_nonneg (invPrev p)]
  · have he : localFactor n p - 1 = -(invPrev p)^2 := by
      simp only [localFactor,invPrev,ite_eq_right hd]
      field_simp [hn]
      ring
    rw [he,abs_neg,abs_of_nonneg (sq_nonneg _),ite_eq_right hd,zero_add]

private theorem cutoff_le_window (X H n : ℕ) (hH : 2 ≤ H) (hX : X ≤ H^2)
    (hn : n ≤ X+H) : cutoff n ≤ H := by
  have hh : H ≤ H^2 := Nat.le_self_pow (by decide) H
  have hc : H^2+H ≤ H^3 := calc
    _ ≤ 2*H^2 := by omega
    _ ≤ H*H^2 := Nat.mul_le_mul_right _ hH
    _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    ((cube_straddles_cutoff n).1.trans (hn.trans ((Nat.add_le_add_right hX H).trans hc)))

private theorem invPrev_succ (m : ℕ) : invPrev (m+1) = 1/(m:ℝ) := by
  simp [invPrev]

private theorem reciprocal_step (p : ℕ) (hp : 2 ≤ p) :
    invPrev p/(p:ℝ) = invPrev p - invPrev (p+1) ∧
      (invPrev p)^2 ≤ 2*(invPrev p - invPrev (p+1)) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  rw [invPrev_succ]
  unfold invPrev
  constructor
  · field_simp
    ring
  · field_simp
    nlinarith

private theorem telescope_tail (y H : ℕ) (hy : 0 < y) :
    ∑ p ∈ Icc (y+1) H, (invPrev p-invPrev (p+1)) ≤ 1/(y:ℝ) := by
  by_cases h : y+1 ≤ H
  · have ht := sum_Icc_sub h invPrev
    rw [sum_sub_distrib] at ht ⊢
    rw [invPrev_succ y] at ht
    have he := invPrev_succ H
    have hh : 0 ≤ invPrev (H+1) := by rw [he]; positivity
    linarith
  · rw [Icc_eq_empty_of_lt (by omega : H < y+1),sum_empty]
    positivity

/-- Averaging over any admissible window controls the omitted Euler factors.
The estimate is uniform in the location of the window and in the truncation. -/
private theorem window_factor_drift (X H y : ℕ) (hX : 0 < X) (hH : 2 ≤ H)
    (hsize : X ≤ H^2) (hy : 0 < y) :
    ∑ n ∈ targets X H, factorDrift n y ≤ (6/(y:ℝ))*(targets X H).card := by
  let D := targets X H
  let B := Icc (y+1) H
  let w (n p : ℕ) : ℝ := (if p ∣ n then invPrev p else 0) + (invPrev p)^2
  let d (p : ℕ) := invPrev p-invPrev (p+1)
  have hyR : (0:ℝ)<y := by exact_mod_cast hy
  have bound (n : ℕ) (hn : n ∈ D) : factorDrift n y ≤ ∑ p ∈ B, w n p := by
    have hN := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hsub : tailPrimes n y ⊆ B := by
      intro p hp
      obtain ⟨hz,hyp⟩ := mem_filter.mp hp
      have hcut := (mem_Icc.mp (mem_filter.mp hz).1).2
      exact mem_Icc.mpr ⟨hyp,hcut.trans (cutoff_le_window X H n hH hsize hN)⟩
    apply (sum_le_sum (s:=tailPrimes n y) (g:=fun p => w n p) (fun p hp =>
      factor_drift_one n p (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)).trans
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have h : (1:ℝ) < p := by exact_mod_cast (by have := (mem_Icc.mp hp).1; omega : 1 < p)
    have hi : 0 ≤ invPrev p := one_div_nonneg.mpr (sub_nonneg.mpr h.le)
    dsimp only [w]
    split_ifs <;> linarith [sq_nonneg (invPrev p)]
  have single (p : ℕ) (hp : p ∈ B) :
      ∑ n ∈ D, w n p ≤ ((H:ℝ)+2*D.card)*d p + 1/(y:ℝ) := by
    have hpN : y+1 ≤ p := (mem_Icc.mp hp).1
    have hp2 : 2 ≤ p := by omega
    have hr : (y:ℝ)+1 ≤ p := by exact_mod_cast hpN
    have hi : 0 ≤ invPrev p := one_div_nonneg.mpr (by linarith)
    have hw : invPrev p ≤ 1/(y:ℝ) := one_div_le_one_div_of_le hyR (by linarith)
    have hm := mul_le_mul_of_nonneg_right (window_multiples X H p hX (by omega)) hi
    have hsq := mul_le_mul_of_nonneg_left (reciprocal_step p hp2).2 (Nat.cast_nonneg (α:=ℝ) D.card)
    have ha : (H:ℝ)/p * invPrev p = H*d p := by
      rw [show d p = invPrev p/p from (reciprocal_step p hp2).1.symm]
      ring
    change (((D.filter (p ∣ ·)).card:ℝ) * invPrev p) ≤ _ at hm
    rw [add_mul,one_mul,ha] at hm
    change (D.card:ℝ) * _ ≤ (D.card:ℝ)*(2*d p) at hsq
    simp only [w,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    linarith
  have hcard : B.card ≤ H := by
    change (Icc (y+1) H).card ≤ H
    rw [Nat.card_Icc]
    omega
  have hD : (H:ℝ) ≤ 2*D.card := by exact_mod_cast targets_card_lower X H
  have hcoeff : 0 ≤ (H:ℝ)+2*D.card := by positivity
  calc ∑ n ∈ D, factorDrift n y ≤ ∑ n ∈ D, ∑ p ∈ B, w n p := sum_le_sum bound
       _ = ∑ p ∈ B, ∑ n ∈ D, w n p := sum_comm
       _ ≤ ∑ p ∈ B, (((H:ℝ)+2*D.card)*d p + 1/(y:ℝ)) := sum_le_sum single
       _ = ((H:ℝ)+2*D.card)*(∑ p ∈ B, d p) + B.card*(1/(y:ℝ)) := by
         rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
       _ ≤ ((H:ℝ)+2*D.card)*(1/(y:ℝ)) + H*(1/(y:ℝ)) := by
         exact add_le_add (mul_le_mul_of_nonneg_left (telescope_tail y H hy) hcoeff)
           (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
       _ ≤ _ := by
         change _ ≤ 6/(y:ℝ)*(D.card:ℝ)
         calc _ = (2*(H:ℝ)+2*D.card)*(1/(y:ℝ)) := by ring
              _ ≤ (6*(D.card:ℝ))*(1/(y:ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith only [hD]) (by positivity)
              _ = _ := by ring

private theorem omitted_product_bound (n y : ℕ) :
    |(∏ p ∈ tailPrimes n y, localFactor n p)-1| ≤ Real.exp (factorDrift n y)-1 := by
  have h := (tailPrimes n y).norm_prod_one_add_sub_one_le (fun p => localFactor n p-1)
  simpa only [factorDrift, Real.norm_eq_abs, show ∀ x : ℝ, 1+(x-1)=x by intro x; ring] using h

private noncomputable def finiteEuler (n y : ℕ) : ℝ := ∏ p ∈ primesTo y, localFactor n p

private noncomputable def sieveScale (n : ℕ) : ℝ :=
  ((center n).card:ℝ) * (∏ p ∈ primesTo (cutoff n), singleFactor p)^2

private theorem primorial_factors (y : ℕ) : (primorial y).primeFactors = primesTo y := by
  rw [primeFactors_primorial]
  ext p
  simp only [Nat.mem_primesLE,primesTo,mem_filter,mem_Icc]
  exact ⟨fun ⟨h,hp⟩ => ⟨⟨hp.two_le,h⟩,hp⟩, fun ⟨⟨_,h⟩,hp⟩ => ⟨h,hp⟩⟩

private theorem finiteEuler_lower (n y : ℕ) (he : Even n) : 1/2 ≤ finiteEuler n y := by
  have h := Conjectures.Goldbach.CosetEulerLower n (primorial y) he (primorial_pos y)
  have heq := Conjectures.Goldbach.CosetNormalizedEuler n (primorial y) (primorial_pos y)
  exact h.trans (by simpa only [primorial_factors, finiteEuler, localFactor] using heq.le)

private noncomputable def observedEuler (n y : ℕ) : ℝ := by
  letI : NeZero (primorial y) := ⟨primorial_ne_zero y⟩
  exact (primorial y:ℝ)*residuePairs n (n:ZMod (primorial y))/((1+Real.log 2)/3)^2

private theorem observedEuler_limit (y : ℕ) :
    Tendsto (fun n => observedEuler n y - finiteEuler n y) atTop (𝓝 0) := by
  let : NeZero (primorial y) := ⟨primorial_ne_zero y⟩
  let c : ℝ := ((1+Real.log 2)/3)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have h := (residue_euler_limit (primorial y)).div_const c
  rw [zero_div] at h
  apply h.congr
  intro n
  change ((primorial y:ℝ)*residuePairs n (n:ZMod (primorial y)) -
    c*(∏ p ∈ (primorial y).primeFactors, localFactor n p))/c =
    (primorial y:ℝ)*residuePairs n (n:ZMod (primorial y))/c - finiteEuler n y
  rw [primorial_factors,sub_div,mul_div_cancel_left₀ _ hc.ne']
  rfl

private noncomputable def omittedEuler (n y : ℕ) : ℝ :=
  (∏ p ∈ tailPrimes n y, localFactor n p)*unsievedDivisors n (cutoff n)

private theorem volume_truncated (n y : ℕ) (hn : 0 < n) (hy : y ≤ cutoff n) :
    volume n (cutoff n) = sieveScale n * finiteEuler n y * omittedEuler n y := by
  have hs : (primesTo (cutoff n)).filter (· ≤ y) = primesTo y := by
    ext p
    simp only [primesTo,mem_filter,mem_Icc]
    exact ⟨fun ⟨⟨⟨hl,_⟩,hp⟩,hu⟩ => ⟨⟨hl,hu⟩,hp⟩,
      fun ⟨⟨hl,hu⟩,hp⟩ => ⟨⟨⟨hl,hu.trans hy⟩,hp⟩,hu⟩⟩
  have hp := prod_filter_mul_prod_filter_not (primesTo (cutoff n)) (· ≤ y) (localFactor n)
  rw [hs] at hp
  simp only [not_le] at hp
  rw [volume_euler n (cutoff n) hn, ← hp]
  unfold sieveScale finiteEuler omittedEuler tailPrimes
  ring

private theorem volume_relative_error {s E C A δ θ : ℝ} (hs : 0 ≤ s) (hE : 1/2 ≤ E)
    (hθ : 0 ≤ θ) (hhalf : θ ≤ 1/2) (hδ : 4*θ ≤ δ)
    (hC : |C-1| ≤ θ) (hA : |A-E| ≤ θ/2) :
    |s*E*C - s*A| ≤ δ*(s*E*C) := by
  have he : 0 ≤ E := by linarith
  have hc : 1/2 ≤ C := by linarith [(abs_le.mp hC).1]
  have hd : 0 ≤ δ := by linarith
  have hmain : 2*θ ≤ δ*C := calc
    _ ≤ δ*(1/2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hd
  have hab : |E-A| ≤ E*θ := by
    rw [abs_sub_comm]
    exact hA.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hE) hθ])
  calc |s*E*C - s*A| = s*|E*(C-1)+(E-A)| := by
         rw [show s*E*C-s*A = s*(E*(C-1)+(E-A)) by ring, abs_mul, abs_of_nonneg hs]
       _ ≤ s*(|E*(C-1)|+|E-A|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hs
       _ ≤ s*(E*θ+E*θ) := by
         rw [abs_mul,abs_of_nonneg he]
         exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hC he) hab) hs
       _ = (s*E)*(2*θ) := by ring
       _ ≤ (s*E)*(δ*C) := mul_le_mul_of_nonneg_left hmain (mul_nonneg hs he)
       _ = _ := by ring

/-- In every sufficiently large admissible window, a single fixed modulus recovers
the exact sieve volume up to any prescribed relative error off a small set.
The measured counts used by the model are those of the full central rough set. -/
private theorem observed_volume_in_short_windows (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ Y : ℕ, ∀ y ≥ Y, ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 →
      (((targets X H).filter (fun n => δ * volume n (cutoff n) <
        |volume n (cutoff n) - sieveScale n * observedEuler n y|)).card:ℝ) ≤
        η * (targets X H).card := by
  let θ := min (1/2:ℝ) (δ/4)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hhalf : θ ≤ 1/2 := min_le_left _ _
  have hsmall : 4*θ ≤ δ := by linarith [min_le_right (1/2:ℝ) (δ/4)]
  let t := Real.log (1+θ/4)
  have ht : 0 < t := Real.log_pos (by linarith)
  obtain ⟨Y,hY⟩ := exists_nat_gt (6/(η*t))
  refine ⟨Y,?_⟩
  intro y hyY
  have hy := hY.trans_le (by exact_mod_cast hyY : (Y:ℝ) ≤ y)
  have hyR : (0:ℝ) < y := (by positivity : 0 < 6/(η*t)).trans hy
  have hyN : 0 < y := by exact_mod_cast hyR
  have hyCost : 6/(y:ℝ) ≤ η*t := (div_le_iff₀ hyR).mpr
    (by simpa only [mul_comm] using ((div_lt_iff₀ (mul_pos hη ht)).mp hy).le)
  have hz := cutoff_atTop.eventually_ge_atTop y
  have hu := Metric.tendsto_nhds.mp unsievedDivisors_limit (θ/2) (by positivity)
  have ha := Metric.tendsto_nhds.mp (observedEuler_limit y) (θ/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.and (hu.and ha))
  refine ⟨max 4 N,?_⟩
  intro X H hTX hsize
  have hX := (le_max_left 4 N).trans hTX
  have hH : 2 ≤ H := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : H ≤ 1) 2
    omega
  let D := targets X H
  let bad := D.filter (fun n => δ * volume n (cutoff n) <
    |volume n (cutoff n) - sieveScale n * observedEuler n y|)
  have high (n : ℕ) (hn : n ∈ bad) : t ≤ factorDrift n y := by
    obtain ⟨hD,hbad⟩ := mem_filter.mp hn
    obtain ⟨hI,he⟩ := mem_filter.mp hD
    have hnX := (mem_Icc.mp hI).1
    obtain ⟨hyz,hu,ha⟩ := hN n ((le_max_right 4 N).trans (hTX.trans hnX))
    rw [Real.dist_eq] at hu ha
    rw [sub_zero] at ha
    by_contra! hlow
    have hp : |(∏ p ∈ tailPrimes n y, localFactor n p)-1| ≤ θ/4 := calc
      _ ≤ _ := omitted_product_bound n y
      _ ≤ Real.exp t-1 := sub_le_sub_right (Real.exp_le_exp.mpr hlow.le) 1
      _ = _ := by rw [Real.exp_log (by linarith : 0 < 1+θ/4)]; ring
    set U := unsievedDivisors n (cutoff n)
    have hU : |U| ≤ 2 := by
      have hh := abs_lt.mp hu
      exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
    set P := ∏ p ∈ tailPrimes n y, localFactor n p
    have hC : |omittedEuler n y - 1| ≤ θ := calc
      _ = |(P-1)*U+(U-1)| := by
        change |P*U-1| = _
        congr 1
        ring
      _ ≤ |(P-1)*U|+|U-1| := abs_add_le _ _
      _ ≤ (θ/4)*2 + θ/2 := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hp hU (abs_nonneg _) (by positivity)) hu.le
      _ = θ := by ring
    have hs : 0 ≤ sieveScale n := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [volume_truncated n y (by omega) hyz] at hbad
    exact hbad.not_ge (volume_relative_error hs (finiteEuler_lower n y he) hθ.le hhalf
      hsmall hC ha.le)
  have hsum : t*(bad.card:ℝ) ≤ ∑ n ∈ D, factorDrift n y := calc
    _ = ∑ _n ∈ bad, t := by simp [mul_comm]
    _ ≤ ∑ n ∈ bad, factorDrift n y := sum_le_sum high
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n _ _ => sum_nonneg fun p _ => abs_nonneg (localFactor n p-1))
  have hupper := window_factor_drift X H y (by omega) hH hsize hyN
  have hcost := hsum.trans (hupper.trans (mul_le_mul_of_nonneg_right hyCost (Nat.cast_nonneg _)))
  change (bad.card:ℝ) ≤ η*D.card
  apply le_of_mul_le_mul_left _ ht
  convert hcost using 1
  ring

private noncomputable def centralRough (n : ℕ) :=
  (center n).filter (fun u => cutoff n < u.minFac)

private noncomputable def congruentPairs (n q : ℕ) :=
  (centralRough n ×ˢ centralRough n).filter
    (fun uv => (uv.1:ZMod q)+(uv.2:ZMod q) = (n:ZMod q))

private theorem congruent_pairs_mass (n q : ℕ) [NeZero q] :
    residuePairs n (n:ZMod q) = ((congruentPairs n q).card:ℝ)*(Real.log n/n)^2 := by
  let c (a : ZMod q) := (center n).filter (fun u : ℕ => cutoff n < u.minFac ∧ (u:ZMod q)=a)
  let f (uv : ℕ × ℕ) : ZMod q := uv.1
  have hf (a : ZMod q) : (congruentPairs n q).filter (fun uv => f uv=a) =
      c a ×ˢ c ((n:ZMod q)-a) := by
    ext ⟨u,v⟩
    simp only [congruentPairs,c,centralRough,f,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨⟨hu,hru⟩,⟨hv,hrv⟩⟩,he⟩,rfl⟩
      exact ⟨⟨hu,hru,rfl⟩,hv,hrv,eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using he)⟩
    · rintro ⟨⟨hu,hru,hua⟩,⟨hv,hrv,hva⟩⟩
      exact ⟨⟨⟨⟨hu,hru⟩,hv,hrv⟩,by rw [hua,hva]; abel⟩,hua⟩
  have hc := card_eq_sum_card_fiberwise (s:=congruentPairs n q) (t:=univ) (f:=f)
    (fun _ _ => mem_univ _)
  simp only [hf,card_product] at hc
  rw [hc,Nat.cast_sum]
  unfold residuePairs
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  change (c a).card*(Real.log n/(n:ℝ))*((c ((n:ZMod q)-a)).card*(Real.log n/(n:ℝ))) =
    (((c a).card*(c ((n:ZMod q)-a)).card:ℕ):ℝ)*(Real.log n/(n:ℝ))^2
  push_cast
  ring

private noncomputable def projectedCount (n y : ℕ) : ℝ :=
  (primorial y:ℝ)*(congruentPairs n (primorial y)).card/(center n).card

private noncomputable def totalMass (n : ℕ) : ℝ :=
  ((centralRough n).card:ℝ)*(Real.log n/n)

private noncomputable def calibration (n : ℕ) : ℝ :=
  (((1+Real.log 2)/3)*marginal n/totalMass n)^2

private theorem totalMass_limit : Tendsto totalMass atTop (𝓝 ((1+Real.log 2)/3)) :=
  BuchstabCentral30.mass_limit (BuchstabPNT30.counting_limit BuchstabCount30.R
    BuchstabCount30.count_bounds BuchstabWeight30.weight_limit)

private theorem calibration_limit : Tendsto calibration atTop (𝓝 (buchstab^2)) := by
  let c : ℝ := (1+Real.log 2)/3
  have hc : 0 < c := by dsimp only [c]; positivity
  have h := ((marginal_limit.const_mul c).div totalMass_limit hc.ne').pow 2
  change Tendsto calibration atTop (𝓝 ((c*buchstab/c)^2)) at h
  rwa [mul_div_cancel_left₀ _ hc.ne'] at h

private theorem projected_count_eq (y : ℕ) : ∀ᶠ n : ℕ in atTop,
    projectedCount n y = calibration n*(sieveScale n * observedEuler n y) := by
  let : NeZero (primorial y) := ⟨primorial_ne_zero y⟩
  let c : ℝ := (1+Real.log 2)/3
  have hc : 0 < c := by dsimp only [c]; positivity
  filter_upwards [totalMass_limit.eventually_const_lt hc, eventually_ge_atTop (3:ℕ)] with n h hn
  let L : ℝ := (center n).card
  let M : ℝ := ∏ p ∈ primesTo (cutoff n), singleFactor p
  let w : ℝ := Real.log n/n
  let S : ℝ := (centralRough n).card
  have hL : 0 < L := by
    change (0:ℝ) < ((center n).card:ℝ)
    exact_mod_cast card_pos.mpr (nonempty_Icc.mpr (by omega : (n+2)/3 ≤ 2*n/3))
  have hM : 0 < M := by
    apply prod_pos
    intro p hp
    have hpr := (mem_filter.mp hp).2
    have hr : (1:ℝ)<p := by exact_mod_cast hpr.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hr)
  have hw : 0 < w := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1<n))) (by positivity)
  have hS : 0 < S := by
    change 0 < S*w at h
    exact pos_of_mul_pos_left h hw.le
  unfold projectedCount calibration observedEuler
  rw [congruent_pairs_mass]
  change (primorial y:ℝ)*(congruentPairs n (primorial y)).card/L =
    (c*(S/(L*M))/(S*w))^2*((L*M^2)*((primorial y:ℝ)*
      (((congruentPairs n (primorial y)).card:ℝ)*w^2)/c^2))
  field_simp [hL.ne',hM.ne',hS.ne',hw.ne',hc.ne']

/-- Averaging the unrestricted central pair count in a residue class and multiplying
by the inverse fraction of that class yields the required main term for most targets.
The normalization by the length of the central interval corresponds to its central sum. -/
private theorem projected_count_in_short_windows (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ Y : ℕ, ∀ y ≥ Y, ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 →
      (((targets X H).filter (fun n => ε * volume n (cutoff n) <
        |projectedCount n y - buchstab^2 * volume n (cutoff n)|)).card:ℝ) ≤
        η * (targets X H).card := by
  let K := buchstab^2
  have hK : 0 ≤ K := sq_nonneg _
  let d := ε/(2*(K+1))
  have hd : 0 < d := div_pos hε (by linarith)
  have hbalance : (K+1)*d + ε/2 = ε := by
    dsimp only [d]
    field_simp [show K+1 ≠ 0 by linarith]
    ring
  obtain ⟨Y,hY⟩ := observed_volume_in_short_windows d η hd hη
  refine ⟨Y,?_⟩
  intro y hy
  obtain ⟨T,hT⟩ := hY y hy
  have ha := Metric.tendsto_nhds.mp calibration_limit (min 1 (ε/2)) (lt_min one_pos (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((projected_count_eq y).and ha)
  obtain ⟨c,hc,hfloor⟩ := volume_floor
  refine ⟨max (max N T) 64,?_⟩
  intro X H hX hsize
  let D := targets X H
  have hNT := (le_max_left (max N T) 64).trans hX
  apply le_trans (b:=((D.filter (fun n => d*volume n (cutoff n) <
    |volume n (cutoff n) - sieveScale n * observedEuler n y|)).card:ℝ))
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hDn,hbad⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hDn,?_⟩
    have hnX := (mem_Icc.mp (mem_filter.mp hDn).1).1
    obtain ⟨heq,hh⟩ := hN n ((le_max_left N T).trans (hNT.trans hnX))
    change |calibration n-K| < min 1 (ε/2) at hh
    have h1 := hh.le.trans (min_le_left _ _)
    have h2 := hh.le.trans (min_le_right _ _)
    have hcal : |calibration n| ≤ K+1 := by
      have hpos : 0 ≤ calibration n := sq_nonneg _
      rw [abs_of_nonneg hpos]
      linarith [(abs_le.mp h1).2]
    let V := volume n (cutoff n)
    let P := sieveScale n * observedEuler n y
    have hv : 0 ≤ V := (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      (hfloor n ((le_max_right (max N T) 64).trans (hX.trans hnX)) (mem_filter.mp hDn).2)
    by_contra! hgood
    change |V-P| ≤ d*V at hgood
    rw [abs_sub_comm] at hgood
    apply hbad.not_ge
    rw [heq]
    change |calibration n*P-K*V| ≤ ε*V
    calc _ = |calibration n*(P-V)+(calibration n-K)*V| := by congr 1; ring
         _ ≤ |calibration n*(P-V)| + |(calibration n-K)*V| := abs_add_le _ _
         _ ≤ (K+1)*(d*V) + (ε/2)*V := by
           rw [abs_mul,abs_mul,abs_of_nonneg hv]
           exact add_le_add (mul_le_mul hcal hgood (abs_nonneg _) (by linarith))
             (mul_le_mul_of_nonneg_right h2 hv)
         _ = ((K+1)*d+ε/2)*V := by ring
         _ = ε*V := by rw [hbalance]
  · exact hT X H ((le_max_right N T).trans hNT) hsize

private noncomputable def exactPairs (n : ℕ) :=
  (centralRough n ×ˢ centralRough n).filter (fun uv => uv.1+uv.2 = n)

private theorem exact_pair_card (n : ℕ) (hn : 6 ≤ n) :
    (exactPairs n).card = (roughPairs n (cutoff n)).card := by
  apply card_nbij' Prod.fst (fun u : ℕ => (u,n-u))
  · rintro ⟨u,v⟩ h
    change (u,v) ∈ exactPairs n at h
    obtain ⟨⟨hu,hv⟩,he⟩ := (show (u ∈ centralRough n ∧ v ∈ centralRough n) ∧ u+v=n
      by simpa only [exactPairs,mem_filter,mem_product] using h)
    obtain ⟨hi,hur⟩ := mem_filter.mp hu
    obtain ⟨hj,hvr⟩ := mem_filter.mp hv
    have hul := (mem_Icc.mp hi).1
    have hvl := (mem_Icc.mp hj).1
    have hvu : n-u = v := by omega
    exact mem_filter.mpr ⟨hi,by rw [hvu]; exact (split_minFac (by omega) (by omega)).mpr ⟨hur,hvr⟩⟩
  · intro u hu
    obtain ⟨hi,hr⟩ := mem_filter.mp hu
    obtain ⟨hl,hh⟩ := mem_Icc.mp hi
    have hv : n-u ∈ center n := mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨hur,hvr⟩ := (split_minFac (a:=u) (b:=n-u) (by omega) (by omega)).mp hr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hi,hur⟩,mem_filter.mpr ⟨hv,hvr⟩⟩,
      by change u+(n-u)=n; omega⟩
  · rintro ⟨u,v⟩ h
    have he : u+v=n := (mem_filter.mp h).2
    change (u,n-u)=(u,v)
    congr 1
    omega
  · intro _ _
    rfl

private noncomputable def diagonalRatio (n : ℕ) : ℝ :=
  ((exactPairs n).card:ℝ)/volume n (cutoff n)

private noncomputable def projectedRatio (y n : ℕ) : ℝ :=
  projectedCount n y/volume n (cutoff n)

private def squareExceptions (f g : ℕ → ℝ) (δ η : ℝ) : Prop :=
  ∃ B : ℕ, ∀ k ≥ B, (((squareTargets k).filter (fun n => δ < |f n-g n|)).card:ℝ) ≤
    η*(squareTargets k).card

private theorem squareExceptions_symm {f g : ℕ → ℝ} {δ η : ℝ}
    (h : squareExceptions f g δ η) : squareExceptions g f δ η := by
  simpa only [squareExceptions, abs_sub_comm (g _) (f _)] using h

private theorem squareExceptions_triangle {f g j : ℕ → ℝ} {δ η : ℝ}
    (h₁ : squareExceptions f g (δ/2) (η/2))
    (h₂ : squareExceptions g j (δ/2) (η/2)) : squareExceptions f j δ η := by
  obtain ⟨A,hA⟩ := h₁
  obtain ⟨B,hB⟩ := h₂
  refine ⟨max A B,?_⟩
  intro k hk
  let D := squareTargets k
  let bad (a b : ℕ → ℝ) := D.filter (fun n => δ/2 < |a n-b n|)
  have hs : D.filter (fun n => δ < |f n-j n|) ⊆ bad f g ∪ bad g j := by
    intro n hn
    obtain ⟨hD,he⟩ := mem_filter.mp hn
    by_cases hb : δ/2 < |f n-g n|
    · exact mem_union_left _ (mem_filter.mpr ⟨hD,hb⟩)
    · have htri := abs_sub_le (f n) (g n) (j n)
      exact mem_union_right _ (mem_filter.mpr ⟨hD,by linarith⟩)
  have hc : ((D.filter (fun n => δ < |f n-j n|)).card:ℝ) ≤
      (bad f g).card + ((bad g j).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le ..)
  have ha := hA k ((le_max_left A B).trans hk)
  have hb := hB k ((le_max_right A B).trans hk)
  change ((bad f g).card:ℝ) ≤ (η/2)*D.card at ha
  change ((bad g j).card:ℝ) ≤ (η/2)*D.card at hb
  change _ ≤ η*D.card
  linarith only [hc,ha,hb]

private theorem projected_squareExceptions (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ Y : ℕ, ∀ y ≥ Y, squareExceptions (projectedRatio y) (fun _ => buchstab^2) δ η := by
  obtain ⟨Y,hY⟩ := projected_count_in_short_windows δ η hδ hη
  obtain ⟨c,hc,hfloor⟩ := volume_floor
  refine ⟨Y,?_⟩
  intro y hy
  obtain ⟨T,hT⟩ := hY y hy
  refine ⟨max T 64,?_⟩
  intro k hk
  have hk2 := Nat.le_self_pow (by decide : 2 ≠ 0) k
  have h := hT (k^2) (2*k) (((le_max_left T 64).trans hk).trans hk2)
    (by rw [mul_pow]; omega)
  rw [targets_square k] at h
  apply le_trans (b:=_) _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hD,hab⟩ := mem_filter.mp hn
  have hlow := (mem_Ico.mp (mem_filter.mp hD).1).1
  have hv : 0 < volume n (cutoff n) := (show 0 < c*(n:ℝ)^(7/8:ℝ) by
    have : 0 < n := by have := (le_max_right T 64).trans hk; omega
    positivity).trans_le (hfloor n (by have := (le_max_right T 64).trans hk; omega) (mem_filter.mp hD).2)
  refine mem_filter.mpr ⟨hD,?_⟩
  change δ < |projectedCount n y / volume n (cutoff n) - buchstab^2| at hab
  rw [show projectedCount n y / volume n (cutoff n) - buchstab^2 =
    (projectedCount n y - buchstab^2*volume n (cutoff n))/volume n (cutoff n) by
      rw [sub_div,mul_div_cancel_right₀ _ hv.ne'], abs_div,abs_of_pos hv,lt_div_iff₀ hv] at hab
  exact hab

private theorem frozen_iff_diagonal_centered : frozenStatement ↔
    smallWindowMeanSquare (fun n => diagonalRatio n-buchstab^2) := by
  let e (n : ℕ) := if Even n then diagonalRatio n-pairRatio n else 0
  have hv : Tendsto e atTop (𝓝 0) := by
    apply coprimeError_limit.congr'
    filter_upwards [eventually_ge_atTop (6:ℕ)] with n hn
    simp only [e,coprimeError,diagonalRatio,exact_pair_card n hn,rawRatio]
  change smallWindowMeanSquare (fun n => pairRatio n-buchstab^2) ↔ _
  constructor
  · intro h
    apply (mean_congr_even (f:=fun n => pairRatio n-buchstab^2+e n) ?_).mp
      (add_vanishing _ _ h hv)
    intro n he
    simp only [e,ite_eq_left he]
    ring
  · intro h
    have hneg : Tendsto (fun n => -(e n)) atTop (𝓝 0) := by simpa using hv.neg
    apply (mean_congr_even (f:=fun n => diagonalRatio n-buchstab^2 + -(e n)) ?_).mp
      (add_vanishing _ _ h hneg)
    intro n he
    simp only [e,ite_eq_left he]
    ring

private theorem diagonal_bounded : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, Even n →
    |diagonalRatio n-buchstab^2| ≤ M := by
  obtain ⟨C,hC,h⟩ := ratio_bounded
  refine ⟨C+buchstab^2+1,by positivity,?_⟩
  filter_upwards [h,coprimeError_limit.eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (6:ℕ)] with n hn hcost h6
  intro he
  have hpos : 0 ≤ rawRatio n := div_nonneg (Nat.cast_nonneg _) (FareyBrun.mainTerm_nonneg _ _)
  have hc := (hn he).2
  rw [coprimeError,ite_eq_left he] at hcost
  rw [diagonalRatio,exact_pair_card n h6]
  change |rawRatio n-buchstab^2| ≤ _
  rw [abs_le]
  constructor <;> linarith [sq_nonneg buchstab]

/-- The only remaining estimate concerns the actual integer sum compared with
its finite congruence projection on the same two central rough sets. -/
private theorem frozen_iff_diagonal_projection : frozenStatement ↔
    ∀ δ η : ℝ, 0 < δ → 0 < η → ∀ Y : ℕ, ∃ y ≥ Y,
      squareExceptions diagonalRatio (projectedRatio y) δ η := by
  rw [frozen_iff_diagonal_centered, square_test,
    square_exception_test _ diagonal_bounded]
  change (∀ δ η : ℝ, 0 < δ → 0 < η → squareExceptions diagonalRatio
    (fun _ => buchstab^2) δ η) ↔ _
  constructor
  · intro h δ η hδ hη Y
    obtain ⟨Z,hZ⟩ := projected_squareExceptions (δ/2) (η/2) (by positivity) (by positivity)
    refine ⟨max Y Z,le_max_left _ _,?_⟩
    exact squareExceptions_triangle (h _ _ (half_pos hδ) (half_pos hη))
      (squareExceptions_symm (hZ _ (le_max_right _ _)))
  · intro h δ η hδ hη
    obtain ⟨Z,hZ⟩ := projected_squareExceptions (δ/2) (η/2) (by positivity) (by positivity)
    obtain ⟨y,hy,hmix⟩ := h _ _ (half_pos hδ) (half_pos hη) Z
    exact squareExceptions_triangle hmix (hZ y hy)

open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley

private noncomputable def sieveDensity (z : ℕ) : ℝ := ∏ p ∈ primesTo z, singleFactor p

private theorem divisibility_intersection (a h : ℕ) (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    |intersectionCount (Icc a (a+h)) (fun p u => p ∣ u) s -
      (h+1:ℕ) * (∏ p ∈ s, (1/(p:ℝ)))| ≤ 1 := by
  let d := ∏ p ∈ s, p
  have hd : 0 < d := prod_pos fun p hs => (hp p hs).pos
  have he : intersectionCount (Icc a (a+h)) (fun p u => p ∣ u) s =
      (((Icc a (a+h)).filter (fun u => u ≡ 0 [MOD d])).card:ℝ) := by
    unfold intersectionCount
    apply congrArg (fun k : ℕ => (k:ℝ))
    apply congrArg Finset.card
    ext u
    simp only [mem_filter,Nat.modEq_zero_iff_dvd]
    exact and_congr_right fun _ =>
      ⟨fun hs => Finset.prod_primes_dvd _ (fun p h => (hp p h).prime) hs,
       fun hu p h => (dvd_prod_of_mem (fun k : ℕ => k) h).trans hu⟩
  have hw : (∏ p ∈ s, 1/(p:ℝ)) = 1/(d:ℝ) := by simp [d]
  have hm := Conjectures.Goldbach.FareyFullSieveRemainder_aux.card_modEq_Icc d 0 a (a+h)
    hd (by omega)
  rw [he,hw]
  simpa only [Nat.add_sub_cancel_left,mul_one_div] using hm

private theorem block_count_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ℕ) (P : ι → Finset ℕ) (hit : ℕ → ℕ → Prop) (r : ι → ℕ) (w : ℕ → ℝ)
    (X e : ℝ) (hX : 0 ≤ X) (hw : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p < 1)
    (hE : (∑ j, ((∑ p ∈ P j, w p)^(2*r j+1)/((2*r j+1).factorial:ℝ))/
      (∏ p ∈ P j, (1-w p))) ≤ e)
    (hround : ∀ f ∈ choices P (fun j => 2*r j),
      |intersectionCount A hit (selected f) - X*∏ j, ∏ p ∈ f j, w p| ≤ 1) :
    ((A.filter (fun u => ∀ j p, p ∈ P j → ¬hit p u)).card:ℝ) ≤
      X*((∏ j, ∏ p ∈ P j,(1-w p))*Real.exp e) + (choices P (fun j => 2*r j)).card := by
  have he := FareyBrun.box_mean A P hit (fun j => 2*r j) w X 1 hround
  have hpoint : ((A.filter (fun u => ∀ j p, p ∈ P j → ¬hit p u)).card:ℝ) ≤
      ∑ u ∈ A, FareyBrun.box P (fun p => if hit p u then 1 else 0) (fun j => 2*r j) := by
    rw [card_filter]
    push_cast
    exact sum_le_sum fun u _ => sift_indicator_le_weight P (fun p => hit p u) r
  have hnon : 0 ≤ ∏ j, ∏ p ∈ P j,(1-w p) :=
    prod_nonneg fun j _ => prod_nonneg fun p h => sub_nonneg.mpr (hw j p h).2.le
  have hbox := (product_truncation_upper P w hw r).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) hnon)
  calc _ ≤ _ := hpoint
       _ ≤ X*FareyBrun.box P w (fun j => 2*r j) + (choices P (fun j => 2*r j)).card := by
         have h := (abs_le.mp he).2
         rw [mul_one] at h
         linarith only [h]
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hbox hX) le_rfl

/-- A translated interval has the usual one-dimensional upper sieve. Keeping
sixteen powers of the sieving level suffices for the divisor-counting error. -/
private theorem rough_interval_sieve (a h z : ℕ) (hz : 2 ≤ z) :
    (((Icc a (a+h)).filter (fun u => z < u.minFac)).card:ℝ) ≤
      (h+1:ℕ) * (2*sieveDensity z) * Real.exp (FareyBrun.tiltError 0) + (z:ℝ)^16 := by
  let P := fun j : Fin (FareyBrun.blockCount z) => FareyBrun.blocks 2 z j.val
  let r := fun j : Fin (FareyBrun.blockCount z) => FareyBrun.rank 0 j.val
  let w (p : ℕ) : ℝ := 1/(p:ℝ)
  let A := Icc a (a+h)
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) := FareyBrun.block_disjoint 2 z hz
  have hp (j) (p : ℕ) (h : p ∈ P j) : p.Prime := FareyBrun.blocks_prime 2 z j.val p h
  have hcover : univ.biUnion P = FareyBrun.good 2 z := FareyBrun.block_cover 2 z hz
  have hodd (j) (p : ℕ) (h : p ∈ P j) : 2 < p := by
    have hs := (mem_filter.mp (mem_filter.mp h).1).2
    have htwo := (hp j p h).two_le
    by_contra! hle
    have : p=2 := by omega
    exact hs (by simp [this])
  have hw (j) (p : ℕ) (h : p ∈ P j) : 0 ≤ w p ∧ w p < 1 := by
    have htt : (1:ℝ)<p := by exact_mod_cast (hp j p h).one_lt
    exact ⟨by dsimp [w]; positivity, (div_lt_one (by linarith)).mpr htt⟩
  have hE := FareyBrun.rank_tail 0 P w (fun j =>
    (sum_le_sum (fun p _ => div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2)
      (Nat.cast_nonneg p))).trans (FareyBrun.block_mass 2 z j.val hz))
    (fun j p h => (hw j p h).1) (fun j =>
      (FareyBrun.block_euler 2 z j.val (by decide) hz).trans (by
        apply prod_le_prod₀
        · intro p h
          have hh : (2:ℝ) < p := by exact_mod_cast hodd j p h
          exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hh.le)
        · intro p _
          exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2)
            (Nat.cast_nonneg p)) 1))
  have hchoices := choices_card_le_of_product_le P hp hd (fun j => 2*r j) (z^16) (by
    intro f hf
    have ha := FareyBrun.rank_support 0 P hd (z:=(z:ℝ))
      (by exact_mod_cast (by omega : 1 ≤ z))
      (fun j p h => (mem_filter.mp h).2.2) (fun j => 2*r j) (fun j => Nat.le_succ _) hf
    exact_mod_cast ha)
  have hupper := block_count_upper A P (fun p u => p ∣ u) r w (h+1:ℕ) (FareyBrun.tiltError 0)
    (Nat.cast_nonneg _) hw hE (by
      intro f hf
      have hsplit : (∏ p ∈ selected f,w p) = ∏ j, ∏ p ∈ f j,w p := by
        apply prod_biUnion
        intro j _ k _ hjk
        exact (hd hjk).mono (mem_choices.mp hf j).1 (mem_choices.mp hf k).1
      rw [← hsplit]
      exact divisibility_intersection a h (selected f) (selected_primes hp hf))
  have hsub : ((A.filter (fun u => z < u.minFac)).card:ℝ) ≤
      (h+1:ℕ)*((∏ j, ∏ p ∈ P j,(1-w p))*Real.exp (FareyBrun.tiltError 0)) +
        (choices P (fun j => 2*r j)).card := by
    apply le_trans (b:=_) _ hupper
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    simp only [mem_filter] at hu ⊢
    refine ⟨hu.1,?_⟩
    intro j p hs hpu
    have hz' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).1).2
    exact hu.2.not_ge ((Nat.minFac_le_of_dvd (hp j p hs).two_le hpu).trans hz')
  have hprod : 2*sieveDensity z = ∏ j, ∏ p ∈ P j, (1-w p) := by
    have h2 : 2 ∈ primesTo z := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hz⟩,Nat.prime_two⟩
    have hgood : FareyBrun.good 2 z = (primesTo z).erase 2 := by
      ext p
      simp only [FareyBrun.good,FareyBrun.primes,primesTo,mem_filter,mem_erase,mem_Icc]
      constructor
      · rintro ⟨hs,hnd⟩
        exact ⟨fun he => hnd (by rw [he]),hs⟩
      · rintro ⟨hne,hs⟩
        exact ⟨hs,fun hd => hne ((Nat.prime_dvd_prime_iff_eq hs.2 Nat.prime_two).mp hd)⟩
    rw [←prod_biUnion (hd.set_pairwise _),hcover,hgood]
    have hmain := mul_prod_erase (primesTo z) singleFactor h2
    have hval : singleFactor 2 = 1/2 := by norm_num [singleFactor]
    rw [hval] at hmain
    change 2*(∏ p ∈ primesTo z, singleFactor p) = ∏ p ∈ (primesTo z).erase 2,singleFactor p
    linarith only [hmain]
  have hc : ((choices P (fun j => 2*r j)).card:ℝ) ≤ (z:ℝ)^16 := by exact_mod_cast hchoices
  rw [←hprod,←mul_assoc] at hsub
  exact hsub.trans (add_le_add le_rfl hc)

private noncomputable def powerFloor (x : ℕ) (a : ℝ) := ⌊(x:ℝ)^a⌋₊

private theorem density_power_log {a : ℝ} (ha : 0 < a) : Tendsto
    (fun x : ℕ => sieveDensity (powerFloor x a)*Real.log x) atTop
    (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/a)) := by
  let g (x : ℕ) := (x:ℝ)^a
  have hg : Tendsto g atTop atTop := (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun x => Mertens.E₃ (g x)) atTop (𝓝 0) :=
    ((Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound').comp hg
  have hh := he.rexp.const_mul (Real.exp (-Real.eulerMascheroniConstant)/a)
  rw [Real.exp_zero,mul_one] at hh
  apply hh.congr'
  filter_upwards [hg.eventually_gt_atTop 1,eventually_ge_atTop (2:ℕ)] with x hx hx2
  have hP : primesTo (powerFloor x a) = (Ioc 0 ⌊g x⌋₊).filter Nat.Prime := by
    ext p
    simp only [primesTo,mem_filter,mem_Icc,mem_Ioc,powerFloor,g]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2⟩⟩
  rw [sieveDensity,hP]
  change _ = (∏ p ∈ (Ioc 0 ⌊g x⌋₊).filter Nat.Prime, (1-1/(p:ℝ)))*Real.log x
  rw [Mertens.prod_one_minus_div_prime_eq hx,show Real.log (g x) = a*Real.log x from
    Real.log_rpow (by positivity) _]
  have hxlog := Real.log_pos (show (1:ℝ)<x by exact_mod_cast (by omega : 1<x))
  field_simp [ha.ne',hxlog.ne']

private theorem rough_interval_uniform : ∃ C : ℝ, 0 < C ∧ ∃ H : ℕ, ∀ h ≥ H, ∀ a z : ℕ,
    powerFloor h (1/32) ≤ z →
      (((Icc a (a+h)).filter (fun u => z < u.minFac)).card:ℝ)*Real.log h ≤ C*h := by
  let v := Real.exp (-Real.eulerMascheroniConstant)/(1/32)
  let E := Real.exp (FareyBrun.tiltError 0)
  have hE : 0 < E := Real.exp_pos _
  have hv : 0 < v := by dsimp [v]; positivity
  refine ⟨4*(v+1)*E+1,by positivity,?_⟩
  have hd := (density_power_log (a:=1/32) (by norm_num)).eventually_lt_const
    (show v < v+1 by linarith)
  have he := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_lt_const (by norm_num : (0:ℝ)<1)
  have hz := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  apply eventually_atTop.mp
  filter_upwards [hd,he,hz,eventually_ge_atTop (2:ℕ)] with h hd he hz hh
  intro a z hcut
  let t := powerFloor h (1/32)
  have ht : 2 ≤ t := Nat.le_floor (by exact_mod_cast hz)
  have hl : 0 < Real.log h := Real.log_pos (by exact_mod_cast (by omega : 1<h))
  have hr : 0 < (h:ℝ) := by positivity
  have hp : (t:ℝ)^16 ≤ (h:ℝ)^(1/2:ℝ) := calc
    _ ≤ ((h:ℝ)^(1/32:ℝ))^16 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
    _ = _ := by rw [← Real.rpow_mul_natCast hr.le]; norm_num
  have herr : (t:ℝ)^16*Real.log h ≤ h := calc
    _ ≤ (h:ℝ)^(1/2:ℝ)*(h:ℝ)^(1/2:ℝ) := by
      apply mul_le_mul hp _ hl.le (Real.rpow_nonneg hr.le _)
      exact ((div_lt_one (by positivity : 0 < (h:ℝ)^(1/2:ℝ))).mp he).le
    _ = _ := by rw [←Real.rpow_add hr]; norm_num
  have hsub : (Icc a (a+h)).filter (fun u => z < u.minFac) ⊆
      (Icc a (a+h)).filter (fun u => t < u.minFac) := fun u hu =>
    mem_filter.mpr ⟨(mem_filter.mp hu).1,hcut.trans_lt (mem_filter.mp hu).2⟩
  have hb := (show (((Icc a (a+h)).filter (fun u => z < u.minFac)).card:ℝ) ≤ _
    by exact_mod_cast card_le_card hsub).trans (rough_interval_sieve a h t ht)
  have ha : (h:ℝ)+1 ≤ 2*h := by have := hr; linarith [show (1:ℝ)≤h by exact_mod_cast (by omega : 1≤h)]
  have hmain : ((h:ℝ)+1)*2*(sieveDensity t*Real.log h)*E ≤
      (2*(h:ℝ))*2*(v+1)*E := by
    apply mul_le_mul_of_nonneg_right _ hE.le
    exact mul_le_mul_of_nonneg_left hd.le (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by norm_num)) (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hb hl.le
  push_cast at hmul
  change _ ≤ (4*(v+1)*E+1)*h
  dsimp only [E] at hmain ⊢
  linarith only [hmul,hmain,herr]

private noncomputable def factorBand (k : ℕ) (s : ℝ) :=
  (Ioc (powerFloor k s) k).filter Nat.Prime

private theorem factorBand_reciprocal {s : ℝ} (hs : 0<s) (hs1 : s≤1) :
    Tendsto (fun k : ℕ => ∑ p ∈ factorBand k s, 1/(p:ℝ)) atTop (𝓝 (-Real.log s)) := by
  let g (k : ℕ) := (k:ℝ)^s
  have hg : Tendsto g atTop atTop := (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  have herror := (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have he := ((herror.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).sub
    (herror.comp hg)).const_add (-Real.log s)
  simp only [sub_zero,add_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
  have hkr : (1:ℝ)<k := by exact_mod_cast (by omega : 1<k)
  have hx : g k ≤ k := (Real.rpow_le_rpow_of_exponent_le hkr.le hs1).trans_eq (Real.rpow_one _)
  have hcut : powerFloor k s ≤ k := Nat.floor_le_of_le hx
  let A := (Ioc 0 (powerFloor k s)).filter Nat.Prime
  have hu : A ∪ factorBand k s = (Ioc 0 k).filter Nat.Prime := by
    rw [show A ∪ factorBand k s = (Ioc 0 (powerFloor k s) ∪ Ioc (powerFloor k s) k).filter Nat.Prime
      from (filter_union ..).symm, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hcut]
  have hd : Disjoint A (factorBand k s) := by
    refine disjoint_left.mpr fun p ha hb => ?_
    exact (mem_Ioc.mp (mem_filter.mp hb).1).1.not_ge (mem_Ioc.mp (mem_filter.mp ha).1).2
  have htop := Mertens.sum_prime_div_eq (k:ℝ)
  have hbot := Mertens.sum_prime_div_eq (g k)
  simp only [Nat.floor_natCast] at htop
  rw [←hu,sum_union hd] at htop
  change (∑ p ∈ A,1/(p:ℝ)) = _ at hbot
  rw [hbot] at htop
  rw [show Real.log (g k) = s*Real.log k from Real.log_rpow (by positivity) _,
    Real.log_mul hs.ne' (Real.log_pos hkr).ne'] at htop
  change -Real.log s + (Mertens.E₂p k-Mertens.E₂p (g k)) = _
  linarith only [htop]

private noncomputable def balancedProducts (k : ℕ) (s : ℝ) :=
  (factorBand k s).biUnion (fun p => ((k^2/p).primesLE).image (p*·))

private theorem prime_cofactor_mass {T k p : ℕ} (hTk : T ≤ k) (hk : 2 ≤ k)
    (hpp : p.Prime) (hpk : p ≤ k)
    (hT : ∀ v ≥ T, (v.primeCounting:ℝ)*Real.log v/v < 2) :
    ((k^2/p).primeCounting:ℝ)*Real.log k ≤ 2*(k:ℝ)^2*(1/(p:ℝ)) := by
  let v := k^2/p
  have hkv : k ≤ v := (Nat.le_div_iff_mul_le hpp.pos).mpr (by
    simpa only [sq] using Nat.mul_le_mul_left k hpk)
  have hvr : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have hkr : (0:ℝ)<k := by positivity
  have hdiv : (v:ℝ) ≤ ((k^2:ℕ):ℝ)/(p:ℝ) := Nat.cast_div_le
  rw [Nat.cast_pow] at hdiv
  calc ((v.primeCounting:ℝ)*Real.log k) ≤ (v.primeCounting:ℝ)*Real.log v :=
         mul_le_mul_of_nonneg_left (Real.log_le_log hkr (by exact_mod_cast hkv)) (Nat.cast_nonneg _)
       _ ≤ 2*v := ((div_lt_iff₀ hvr).mp (hT v (hTk.trans hkv))).le
       _ ≤ 2*((k:ℝ)^2/p) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
       _ = _ := by ring

private theorem balanced_mass_bound : ∀ᶠ k : ℕ in atTop, ∀ s : ℝ,
    ((balancedProducts k s).card:ℝ)*Real.log k ≤
      2*(k:ℝ)^2 * ∑ p ∈ factorBand k s, 1/(p:ℝ) := by
  have hpnt : Tendsto (fun u : ℕ => (u.primeCounting:ℝ)*Real.log u/u) atTop (𝓝 1) := by
    simpa only [one_mul,Nat.floor_natCast] using BuchstabPNT30.single_pnt 1 (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hpnt.eventually_lt_const (by norm_num : (1:ℝ)<2))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℕ)] with k hTk hk
  intro s
  let B := factorBand k s
  have hb : (balancedProducts k s).card ≤ ∑ p ∈ B, (k^2/p).primeCounting := calc
    _ ≤ ∑ p ∈ B, (((k^2/p).primesLE).image (p*·)).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun p _ => (card_image_le).trans_eq (Nat.primesLE_card_eq_primeCounting _)
  have hlog : 0 ≤ Real.log k := Real.log_natCast_nonneg _
  calc _ ≤ ((∑ p ∈ B,(k^2/p).primeCounting:ℕ):ℝ)*Real.log k :=
         mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hlog
       _ = ∑ p ∈ B, ((k^2/p).primeCounting:ℝ)*Real.log k := by rw [Nat.cast_sum,sum_mul]
       _ ≤ ∑ p ∈ B, 2*(k:ℝ)^2*(1/(p:ℝ)) := by
         apply sum_le_sum
         intro p hpb
         exact prime_cofactor_mass hTk hk (mem_filter.mp hpb).2 (mem_Ioc.mp (mem_filter.mp hpb).1).2 hT
       _ = _ := (mul_sum ..).symm

private theorem volume_log_floor : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
    c*n ≤ volume n (cutoff n)*(Real.log n)^2 := by
  let b := Real.exp (-Real.eulerMascheroniConstant)/(1/3)
  have hb : 0 < b := by dsimp only [b]; positivity
  have h := (density_power_log (a:=1/3) (by norm_num)).eventually_const_lt
    (show b/2 < b by linarith)
  have hu := unsievedDivisors_limit.eventually_const_lt (by norm_num : (1:ℝ)/2<1)
  refine ⟨b^2/64,by positivity,?_⟩
  filter_upwards [h,hu,eventually_ge_atTop (24:ℕ)] with n hd hu hn
  intro he
  have hcnt : n ≤ 4*(center n).card := by
    simp only [center,Nat.card_Icc]
    omega
  have hcn : (n:ℝ)/4 ≤ (center n).card := by
    have hh : (n:ℝ) ≤ 4*((center n).card:ℝ) := by exact_mod_cast hcnt
    linarith only [hh]
  have hE := finiteEuler_lower n (cutoff n) he
  have hEn : 0 ≤ finiteEuler n (cutoff n) := (by norm_num : (0:ℝ) ≤ 1/2).trans hE
  change b/2 < sieveDensity (cutoff n)*Real.log n at hd
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ b/2) hd.le 2
  have hbound := mul_le_mul (mul_le_mul
    (mul_le_mul hcn hsq (sq_nonneg _) (Nat.cast_nonneg _)) hE
      (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)) hu.le
        (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)
  rw [volume_euler n (cutoff n) (by omega)]
  change _ ≤ ((center n).card:ℝ)*(sieveDensity (cutoff n))^2*finiteEuler n (cutoff n)*
    unsievedDivisors n (cutoff n)*(Real.log n)^2
  convert hbound using 1 <;> ring

private noncomputable def retainedPairs (s : ℝ) (n : ℕ) :=
  (exactPairs n).filter (fun uv => (uv.1.Prime ∨ uv.1.minFac ≤ powerFloor n.sqrt s) ∧
    (uv.2.Prime ∨ uv.2.minFac ≤ powerFloor n.sqrt s))

private theorem bad_factor_in_band {k n u : ℕ} {s : ℝ} (hk : 6 ≤ k)
    (hn : n ∈ squareTargets k) (hu : u ∈ centralRough n)
    (hbad : ¬(u.Prime ∨ u.minFac ≤ powerFloor k s)) : u ∈ balancedProducts k s := by
  obtain ⟨hb,ht⟩ := mem_Ico.mp (mem_filter.mp hn).1
  obtain ⟨hi,hcut⟩ := mem_filter.mp hu
  obtain ⟨hl,hh⟩ := mem_Icc.mp hi
  have hgeom : 2*(k+1)^2 ≤ 3*k^2 := by
    nlinarith only [Nat.mul_le_mul_left k hk,hk]
  have huk : u ≤ k^2 := by omega
  have hku : 1<u := by have := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k; omega
  have hnp : ¬u.Prime := fun h => hbad (Or.inl h)
  have hp := Nat.minFac_prime (by omega : u≠1)
  have hpk := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.minFac_sq_le_self (by omega) hnp).trans huk)
  have hpn : u ≤ n := by omega
  have hcube := ((cube_straddles_cutoff n).2).trans_le (Nat.pow_le_pow_left hcut 3)
  have hv := rough_cofactor_prime hku (hpn.trans_lt hcube) hnp
  apply mem_biUnion.mpr
  refine ⟨u.minFac,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,hpk⟩,hp⟩,?_⟩
  · exact lt_of_not_ge (fun h => hbad (Or.inr h))
  · exact mem_image.mpr ⟨u/u.minFac, Nat.mem_primesLE.mpr ⟨Nat.div_le_div_right huk,hv⟩,
      Nat.mul_div_cancel' (Nat.minFac_dvd u)⟩

private noncomputable def discardedPairs (s : ℝ) (n : ℕ) := exactPairs n \ retainedPairs s n

private theorem square_partner_level (k n : ℕ) (hk : 2 ≤ k) (hn : n ∈ squareTargets k) :
    powerFloor (2*k) (1/32) ≤ cutoff n := by
  have hb := (mem_Ico.mp (mem_filter.mp hn).1).1
  have hl := Nat.mul_le_mul_right k hk
  have hl' : 2*k ≤ k^2 := by simpa only [sq] using hl
  have hkn : 2*k ≤ n := hl'.trans hb
  apply Nat.floor_le_floor
  have ht : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1≤n)
  exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkn) (by norm_num : (0:ℝ)≤1/32)).trans
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num))

private theorem discarded_window_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ s : ℝ,
      (∑ n ∈ squareTargets k, ((discardedPairs s n).card:ℝ))*Real.log k ≤
        C*k*(balancedProducts k s).card := by
  obtain ⟨C,hC,T,hT⟩ := rough_interval_uniform
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (6:ℕ)] with k hTk hk
  intro s
  let B := balancedProducts k s
  let D := squareTargets k
  let L (n : ℕ) := (exactPairs n).filter (fun uv => uv.1 ∈ B)
  let R (n : ℕ) := (exactPairs n).filter (fun uv => uv.2 ∈ B)
  let h := 2*k
  let W (u : ℕ) := (Icc (k^2-u) (k^2-u+h)).filter (fun v => powerFloor h (1/32) < v.minFac)
  have hpair {n : ℕ} {uv : ℕ × ℕ} (hp : uv ∈ exactPairs n) :
      uv.1 ∈ centralRough n ∧ uv.2 ∈ centralRough n ∧ uv.1+uv.2=n := by
    obtain ⟨hh,hs⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp hh).1,(mem_product.mp hh).2,hs⟩
  have hswap {n : ℕ} {uv : ℕ × ℕ} (hx : uv ∈ exactPairs n) : uv.swap ∈ exactPairs n := by
    obtain ⟨hu,hv,hs⟩ := hpair hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩, (Nat.add_comm _ _).trans hs⟩
  have hLR n : (R n).card = (L n).card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro uv hx
      exact mem_filter.mpr ⟨hswap (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    · intro uv hx
      exact mem_filter.mpr ⟨hswap (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    · intro _ _
      rfl
    · intro _ _
      rfl
  have hside n (hn : n ∈ D) : (discardedPairs s n).card ≤ 2*(L n).card := by
    have hs : discardedPairs s n ⊆ L n ∪ R n := by
      intro uv huv
      obtain ⟨he,hg⟩ := mem_sdiff.mp huv
      obtain ⟨hu,hv,_⟩ := hpair he
      have hs := (mem_squareTargets.mp hn).1
      by_cases h₁ : uv.1.Prime ∨ uv.1.minFac ≤ powerFloor k s
      · have h₂ : ¬(uv.2.Prime ∨ uv.2.minFac ≤ powerFloor k s) := fun h =>
          hg (mem_filter.mpr ⟨he,by simpa only [←hs] using And.intro h₁ h⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨he,bad_factor_in_band hk hn hv h₂⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨he,bad_factor_in_band hk hn hu h₁⟩)
    have hcard := (card_le_card hs).trans (card_union_le ..)
    rw [hLR] at hcard
    omega
  have htotal : (∑ n ∈ D,(L n).card) ≤ ∑ u ∈ B,(W u).card := by
    rw [←card_sigma,←card_sigma]
    let enc : ((_ : ℕ) × (ℕ × ℕ)) → ((_ : ℕ) × ℕ) := fun x => ⟨x.2.1,x.2.2⟩
    apply card_le_card_of_injOn enc
    · rintro ⟨n,u,v⟩ hx
      obtain ⟨hD,hr⟩ := mem_sigma.mp hx
      obtain ⟨huv,hub⟩ := mem_filter.mp hr
      obtain ⟨_,hv,hn⟩ := hpair huv
      obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_filter.mp hD).1
      change k^2 ≤ n at hl
      change n < (k+1)^2 at hh
      rw [show (k+1)^2 = k^2+2*k+1 by ring] at hh
      change u+v=n at hn
      refine mem_sigma.mpr ⟨hub,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩⟩
      · change k^2-u ≤ v
        omega
      · change v ≤ k^2-u+2*k
        omega
      · exact (square_partner_level k n (by omega) hD).trans_lt (mem_filter.mp hv).2
    · rintro ⟨n,u,v⟩ hx ⟨j,b,c⟩ hy heq
      have hn := (hpair (mem_filter.mp (mem_sigma.mp hx).2).1).2.2
      have hj := (hpair (mem_filter.mp (mem_sigma.mp hy).2).1).2.2
      change u+v=n at hn
      change b+c=j at hj
      have hu : u=b := congrArg Sigma.fst heq
      have hv : v=c := congrArg (fun x : (_ : ℕ) × ℕ => x.2) heq
      subst b
      subst c
      exact congrArg (fun t : ℕ => (⟨t,(u,v)⟩ : (_ : ℕ) × (ℕ × ℕ))) (hn.symm.trans hj)
  have hl : 0 ≤ Real.log k := Real.log_natCast_nonneg _
  have hlh : Real.log k ≤ Real.log h := Real.log_le_log (by positivity)
    (by exact_mod_cast (by dsimp [h]; omega : k≤h))
  have hrow u : ((W u).card:ℝ)*Real.log k ≤ C*h := by
    exact (mul_le_mul_of_nonneg_left hlh (Nat.cast_nonneg _)).trans
      (hT h (by dsimp [h]; omega) (k^2-u) _ le_rfl)
  have hc : (∑ n ∈ D,(discardedPairs s n).card) ≤ 2*∑ u ∈ B,(W u).card := calc
    _ ≤ ∑ n ∈ D,2*(L n).card := sum_le_sum hside
    _ = 2*∑ n ∈ D,(L n).card := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 2 htotal
  have hr : (∑ n ∈ D,((discardedPairs s n).card:ℝ)) ≤ 2*∑ u ∈ B,((W u).card:ℝ) := by
    exact_mod_cast hc
  calc _ ≤ (2*∑ u ∈ B,((W u).card:ℝ))*Real.log k := mul_le_mul_of_nonneg_right hr hl
       _ = 2*∑ u ∈ B,((W u).card:ℝ)*Real.log k := by rw [←sum_mul,mul_assoc]
       _ ≤ 2*∑ _u ∈ B,C*h := mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hrow u) (by norm_num)
       _ = _ := by simp [B,h]; ring

private theorem discard_ratio_band_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ s : ℝ,
      (∑ n ∈ squareTargets k, (discardedPairs s n).card/volume n (cutoff n)) ≤
        C*(squareTargets k).card * ∑ p ∈ factorBand k s, 1/(p:ℝ) := by
  obtain ⟨c,hc,hlower⟩ := volume_log_floor
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlower
  obtain ⟨A,hA,hwindow⟩ := discarded_window_count
  refine ⟨18*A/c,by positivity,?_⟩
  filter_upwards [hwindow,balanced_mass_bound,eventually_ge_atTop N,eventually_ge_atTop (6:ℕ)]
    with k htot hmass hNk hk
  intro s
  let D := squareTargets k
  let B := balancedProducts k s
  let S : ℝ := ∑ p ∈ factorBand k s, 1/(p:ℝ)
  let L := Real.log k
  let a (n : ℕ) : ℝ := (discardedPairs s n).card
  let V (n : ℕ) := volume n (cutoff n)
  have hkpos : (0:ℝ)<k := by positivity
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1<k))
  have hS : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hscale (n : ℕ) (hn : n ∈ D) : c*(k:ℝ)^2 ≤ 9*V n*L^2 := by
    obtain ⟨hlt,hgt⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hnN := hNk.trans ((Nat.le_self_pow (by decide : 2≠0) k).trans hlt)
    have hV : 0 ≤ V n := FareyBrun.mainTerm_nonneg n (cutoff n)
    have h3 : n ≤ k^3 := by
      nlinarith only [hgt,hk,Nat.mul_le_mul_left (k^2) hk,Nat.mul_le_mul_left k hk]
    have hln : Real.log n ≤ 3*L := calc
      _ ≤ Real.log ((k:ℝ)^3) := Real.log_le_log (by exact_mod_cast (by
        have := Nat.le_self_pow (by decide : 2≠0) k; omega : 0<n)) (by exact_mod_cast h3)
      _ = _ := by rw [Real.log_pow]; norm_num [L]
    calc c*(k:ℝ)^2 ≤ c*n := mul_le_mul_of_nonneg_left (by exact_mod_cast hlt) hc.le
         _ ≤ V n*(Real.log n)^2 := hN n hnN (mem_filter.mp hn).2
         _ ≤ V n*(3*L)^2 := mul_le_mul_of_nonneg_left
           (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hln 2) hV
         _ = _ := by ring
  have hpoint (n : ℕ) (hn : n ∈ D) : a n/V n*(c*(k:ℝ)^2) ≤ a n*(9*L^2) := by
    have hv : 0 < V n := by
      have hh := (show 0 < c*(k:ℝ)^2 by positivity).trans_le (hscale n hn)
      by_contra! hx
      have hbad := mul_nonpos_of_nonpos_of_nonneg (show 9*V n ≤ 0 by linarith) (sq_nonneg L)
      linarith only [hh,hbad]
    rw [div_mul_eq_mul_div,div_le_iff₀ hv]
    have ha : 0 ≤ a n := Nat.cast_nonneg _
    calc _ ≤ a n*(9*V n*L^2) := mul_le_mul_of_nonneg_left (hscale n hn) ha
         _ = _ := by ring
  have hsum : (∑ n ∈ D,a n/V n)*(c*(k:ℝ)^2) ≤ 9*((∑ n ∈ D,a n)*L)*L := calc
    _ = ∑ n ∈ D,a n/V n*(c*(k:ℝ)^2) := sum_mul ..
    _ ≤ ∑ n ∈ D,a n*(9*L^2) := sum_le_sum hpoint
    _ = _ := by rw [←sum_mul]; ring
  have hsum' : 9*((∑ n ∈ D,a n)*L)*L ≤ 9*(A*k)*((B.card:ℝ)*L) := calc
    _ ≤ 9*(A*k*(B.card:ℝ))*L := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htot s) (by norm_num)) hL.le
    _ = _ := by ring
  have hcnt : k ≤ D.card := by
    have h := targets_card_lower (k^2) (2*k)
    rw [targets_square k] at h
    change k ≤ (squareTargets k).card
    omega
  have hu : (∑ n ∈ D,a n/V n)*(c*(k:ℝ)^2) ≤ ((18*A/c)*D.card*S)*(c*(k:ℝ)^2) := calc
    _ ≤ 9*(A*k)*((B.card:ℝ)*L) := hsum.trans hsum'
    _ ≤ 9*(A*k)*(2*(k:ℝ)^2*S) := mul_le_mul_of_nonneg_left (hmass s) (by positivity)
    _ = (18*A)*(k:ℝ)*S*(k:ℝ)^2 := by ring
    _ ≤ (18*A)*(D.card:ℝ)*S*(k:ℝ)^2 := by gcongr
    _ = _ := by field_simp
  exact le_of_mul_le_mul_right hu (by positivity)

/-- In every square block the actual reflected pairs meeting an almost balanced
semiprime have arbitrarily small normalized mean when the factor band is narrowed. -/
private theorem balanced_pairs_negligible (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 2/3 < s ∧ s < 1 ∧ ∀ᶠ k : ℕ in atTop,
      (∑ n ∈ squareTargets k, (discardedPairs s n).card/volume n (cutoff n)) ≤
        ε*(squareTargets k).card := by
  obtain ⟨C,hC,hall⟩ := discard_ratio_band_bound
  have he : Real.exp (-(ε/C)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hε hC))
  obtain ⟨s,hs,hs1⟩ := exists_between (max_lt (by norm_num : (2:ℝ)/3<1) he)
  have hs0 := (le_max_left (2/3:ℝ) (Real.exp (-(ε/C)))).trans_lt hs
  have hsp : 0 < s := by linarith
  have hlo := Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hs)
  rw [Real.log_exp] at hlo
  have hlim := (factorBand_reciprocal hsp hs1.le).eventually_lt_const
    (show -Real.log s < ε/C by linarith)
  refine ⟨s,hs0,hs1,?_⟩
  filter_upwards [hall,hlim] with k hk hh
  apply (hk s).trans
  calc _ ≤ C*(squareTargets k).card*(ε/C) :=
         mul_le_mul_of_nonneg_left hh.le (by positivity)
       _ = _ := by field_simp

/-- The same truncation is valid in the mean square used by the claim. -/
private theorem balanced_pairs_square_negligible (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 2/3 < s ∧ s < 1 ∧ ∀ᶠ k : ℕ in atTop,
      (∑ n ∈ squareTargets k, ((discardedPairs s n).card/volume n (cutoff n))^2) ≤
        ε*(squareTargets k).card := by
  obtain ⟨M,hM,hbound⟩ := diagonal_bounded
  obtain ⟨T,hT⟩ := eventually_atTop.mp hbound
  let U := M+buchstab^2
  have hU : 0 < U := by dsimp [U]; positivity
  obtain ⟨s,hs,hs1,hsmall⟩ := balanced_pairs_negligible (ε/U) (div_pos hε hU)
  refine ⟨s,hs,hs1,?_⟩
  filter_upwards [hsmall,eventually_ge_atTop T] with k hc hk
  let d (n : ℕ) : ℝ := (discardedPairs s n).card/volume n (cutoff n)
  have hpoint n (hn : n ∈ squareTargets k) : d n^2 ≤ U*d n := by
    have he := (mem_filter.mp hn).2
    have hl := (mem_Ico.mp (mem_filter.mp hn).1).1
    have ht := hk.trans ((Nat.le_self_pow (by decide : 2≠0) k).trans hl)
    have hv : 0 ≤ volume n (cutoff n) := FareyBrun.mainTerm_nonneg _ _
    have hd : 0 ≤ d n := div_nonneg (Nat.cast_nonneg _) hv
    have hle : d n ≤ diagonalRatio n := div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (sdiff_subset : discardedPairs s n ⊆ exactPairs n)) hv
    have htop := (abs_le.mp (hT n ht he)).2
    exact (sq (d n)).symm ▸ mul_le_mul_of_nonneg_right (hle.trans (by dsimp [U]; linarith)) hd
  calc (∑ n ∈ squareTargets k,d n^2) ≤ ∑ n ∈ squareTargets k,U*d n := sum_le_sum hpoint
       _ = U*(∑ n ∈ squareTargets k,d n) := (mul_sum ..).symm
       _ ≤ U*(ε/U*(squareTargets k).card) := mul_le_mul_of_nonneg_left hc hU.le
       _ = _ := by field_simp

open GoldbachBeaumontParameters GoldbachBeaumontBilinear GoldbachBeaumontHigh

private def shortPrime (z w p : ℕ) : Prop := p.Prime ∧ z<p ∧ p≤w

private def longPrime (w l : ℕ) : Prop := l.Prime ∧ w<l

private def splitProduct (z w n : ℕ) : Prop :=
  shortPrime z w n.minFac ∧ longPrime w (n/n.minFac)

private noncomputable def splitWeight (z w n : ℕ) : ℂ := if splitProduct z w n then 1 else 0

private noncomputable def shortWeight (z w p : ℕ) : ℂ := if shortPrime z w p then 1 else 0

private noncomputable def longWeight (w l : ℕ) : ℂ := if longPrime w l then 1 else 0

private theorem least_ordered_factor {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p<l) :
    (p*l).minFac = p := by
  let n := p*l
  have hpn : p ∣ n := dvd_mul_right _ _
  have hpb : p ≤ n := Nat.le_mul_of_pos_right p hl.pos
  have hn : n≠1 := by have := hp.two_le; omega
  have hf := Nat.minFac_prime hn
  have hm := Nat.minFac_le_of_dvd hp.two_le hpn
  have hsplit := hf.dvd_mul.mp (Nat.minFac_dvd n)
  rcases hsplit with h|h
  · exact (Nat.prime_dvd_prime_iff_eq hf hp).mp h
  · have he := (Nat.prime_dvd_prime_iff_eq hf hl).mp h
    omega

private theorem split_weight_term (z w n p l : ℕ) :
    (if p*l=n then shortWeight z w p*longWeight w l else 0) =
      if p=n.minFac then (if l=n/n.minFac then splitWeight z w n else 0) else 0 := by
  have hi : shortPrime z w p ∧ longPrime w l ∧ p*l=n ↔
      p=n.minFac ∧ l=n/n.minFac ∧ splitProduct z w n := by
    constructor
    · rintro ⟨hp,hl,rfl⟩
      have he := least_ordered_factor hp.1 hl.1 (hp.2.2.trans_lt hl.2)
      rw [he,Nat.mul_div_cancel_left _ hp.1.pos]
      exact ⟨rfl,rfl,by simpa only [splitProduct,he,Nat.mul_div_cancel_left _ hp.1.pos] using And.intro hp hl⟩
    · rintro ⟨rfl,rfl,h⟩
      exact ⟨h.1,h.2,Nat.mul_div_cancel' (Nat.minFac_dvd n)⟩
  by_cases hp : shortPrime z w p <;> by_cases hl : longPrime w l <;> by_cases hn : p*l=n <;>
    simp only [shortWeight,longWeight,splitWeight,ite_eq_left,hp,hl,hn,mul_one,and_true,and_false]
      at hi ⊢ <;> split_ifs <;> simp_all

private def shortBins (X z w : ℕ) :=
  (range (logScale X+1)).filter (fun j => 2^j ≤ w ∧ z < 2^j+2^j)

private noncomputable def boxWeight (X z w j : ℕ) :=
  bilinearCoefficient (Ico (2^j) (2^j+2^j)) (range (X/2^j+1)) (shortWeight z w) (longWeight w)

private theorem split_box_exact (X z w j n : ℕ) (hn : n≤X) :
    boxWeight X z w j n = if n.minFac ∈ Ico (2^j) (2^j+2^j) then splitWeight z w n else 0 := by
  unfold boxWeight bilinearCoefficient
  simp_rw [split_weight_term]
  by_cases hp : n.minFac ∈ Ico (2^j) (2^j+2^j)
  · have hM : 0<2^j := pow_pos (by decide) _
    have hlong : n/n.minFac ∈ range (X/2^j+1) := by
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le hM).mpr
      calc n/n.minFac*2^j ≤ n/n.minFac*n.minFac :=
             Nat.mul_le_mul_left _ (mem_Ico.mp hp).1
           _ = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
           _ ≤ X := hn
    simp [hp,hlong]
  · simp [hp]

private theorem split_dyadic_exact (X z w n : ℕ) (hn : n ≤ X) :
    (∑ j ∈ shortBins X z w,boxWeight X z w j n) = splitWeight z w n := by
  simp_rw [split_box_exact X z w _ n hn]
  by_cases h : splitProduct z w n
  · let p := n.minFac
    let b := Nat.log 2 p
    have hp : p.Prime := h.1.1
    have hp0 := hp.pos.ne'
    have hpn : p≤n := Nat.minFac_le (Nat.pos_of_ne_zero (by
      intro hzero
      subst n
      have hlong := h.2.1
      norm_num at hlong))
    have hlow : 2^b ≤ p := Nat.pow_log_le_self _ hp0
    have hhigh : p < 2^b+2^b := by
      simpa only [pow_succ,Nat.mul_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) p
    have hB : b ∈ shortBins X z w := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), hlow.trans h.1.2.2, h.1.2.1.trans hhigh⟩
      apply Nat.log_mono_right
      omega
    rw [sum_eq_single_of_mem b hB]
    · exact ite_eq_left (mem_Ico.mpr ⟨hlow,hhigh⟩)
    · intro j _ hne
      apply ite_eq_right
      intro hj
      have hu : p < 2^(j+1) := by simpa only [pow_succ,Nat.mul_two] using (mem_Ico.mp hj).2
      exact hne (Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp hj).1 hu).symm
  · simp [splitWeight,h]

private theorem box_weight_energy (X z w M : ℕ) (hM : M ≤ X) :
    (∑ p ∈ Ico M (M+M), ‖shortWeight z w p‖^2)*
      (∑ l ∈ range (X/M+1), ‖longWeight w l‖^2) ≤ 2*(X:ℝ) := by
  have hp : (∑ p ∈ Ico M (M+M), ‖shortWeight z w p‖^2) ≤ (M:ℝ) := calc
    _ ≤ ∑ _p ∈ Ico M (M+M), (1:ℝ) := sum_le_sum fun p _ => by
      by_cases h : shortPrime z w p <;> simp [shortWeight,h]
    _ = _ := by simp
  have hl : (∑ l ∈ range (X/M+1), ‖longWeight w l‖^2) ≤ ((X/M+1:ℕ):ℝ) := calc
    _ ≤ ∑ _l ∈ range (X/M+1), (1:ℝ) := sum_le_sum fun l _ => by
      by_cases h : longPrime w l <;> simp [longWeight,h]
    _ = _ := by simp
  have hc : M*(X/M+1) ≤ 2*X := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm M (X/M)]
    have h := Nat.div_mul_le_self X M
    omega
  exact (mul_le_mul hp hl (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast hc)

private theorem split_prefix_boxes {N X : ℕ} (hN : N≤X) (z w : ℕ) (θ : ℝ) :
    prefixPoly N (splitWeight z w) θ =
      ∑ j ∈ shortBins X z w,prefixPoly N (boxWeight X z w j) θ := by
  unfold prefixPoly
  calc _ = ∑ n ∈ range (N+1),(∑ j ∈ shortBins X z w,boxWeight X z w j n)*E (θ*(n:ℝ)) := by
         apply sum_congr rfl
         intro n hn
         rw [split_dyadic_exact X z w n ((Nat.le_of_lt_succ (mem_range.mp hn)).trans hN)]
       _ = _ := by simp only [sum_mul]; rw [sum_comm]

/-- At every high-denominator square-root cell the exponential sum of the
unbalanced semiprime indicator, truncated at any height, has a power-of-log saving. -/
private theorem split_high_cells : ∀ᶠ X : ℕ in atTop, ∀ z w N : ℕ,
    cutoff X ≤ z → w ≤ approximationBound X → N ≤ X → ∀ α : ℝ, ∀ a q : ℕ,
    denominatorCutoff X < q → q ≤ approximationBound X → a.Coprime q →
    |α-(a:ℝ)/q| ≤ 1/((q:ℝ)*(approximationBound X:ℝ)) →
    (∫ θ in α..(α+1/(window X:ℝ)), ‖prefixPoly N (splitWeight z w) θ‖^2) ≤
      4*(X:ℝ)/(logScale X:ℝ)^38 := by
  filter_upwards [BeaumontHighScales.eventually_auxiliary_geometry,
    eventually_mul_logScale_power_le_rpow 2 (by norm_num) 100 (1/3) (by norm_num),
    logScale_tendsto.eventually_ge_atTop 32,eventually_ge_atTop (1:ℕ)] with X haux hroot hg hX
  intro z w N hz hw hN α a q hqlo hqhi ha happ
  let g : ℝ := logScale X
  have hg32 : (32:ℝ) ≤ g := by dsimp only [g]; exact_mod_cast hg
  have hg1 : 1 ≤ g := by linarith
  have hg0 : 0 < g := by linarith
  have hq : 0 < q := (pow_pos (logScale_pos X) 1000).trans hqlo
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hwin : 0 < window X := haux.1.trans_le (Nat.div_le_self _ _)
  have hwX : w ≤ X := hw.trans ((Nat.div_le_self _ _).trans (Nat.sqrt_le_self X))
  have hrq : (q:ℝ) ≤ approximationBound X := by exact_mod_cast hqhi
  have hdelta : 0 ≤ 1/(window X:ℝ) := by positivity
  have hwidth : 6*(physicalWindow X:ℝ)*(1/(window X:ℝ)) ≤ 1 := by
    simpa only [mul_one_div] using haux.2.2.2
  have hqa : |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 := happ.trans (one_div_le_one_div_of_le
    (sq_pos_of_pos hqr) (by simpa only [sq] using mul_le_mul_of_nonneg_left hrq hqr.le))
  have hqint : logScale X ^ 1000 ≤ q := hqlo.le
  have hqbig : (logScale X:ℝ)^1000 ≤ (q:ℝ) := by exact_mod_cast hqint
  have hqpow : g^100 ≤ (q:ℝ) := (pow_le_pow_right₀ hg1 (by decide : 100 ≤ 1000)).trans hqbig
  have hcell j (hj : j ∈ shortBins X z w) :
      (∫ θ in α..(α+1/(window X:ℝ)), ‖prefixPoly N (boxWeight X z w j) θ‖^2) ≤ (X:ℝ)/g^40 := by
    let M : ℕ := 2^j
    obtain ⟨hMw,hzM⟩ := (mem_filter.mp hj).2
    have hM : 0<M := pow_pos (by decide) _
    have hMr : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
    have hlo : g^100 ≤ (M:ℝ) := by
      have hh := Nat.lt_floor_add_one ((X:ℝ)^(1/3:ℝ))
      have hz' : cutoff X+1 ≤ M+M := by omega
      have hcast : (cutoff X:ℝ)+1 ≤ (M:ℝ)+(M:ℝ) := by exact_mod_cast hz'
      change (X:ℝ)^(1/3:ℝ) < (cutoff X:ℝ)+1 at hh
      change 2*g^100 ≤ (X:ℝ)^(1/3:ℝ) at hroot
      linarith only [hroot,hh,hcast]
    have hhi : (M:ℝ)*g^100 ≤ physicalWindow X :=
      (mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ approximationBound X by exact_mod_cast hMw.trans hw)
        (pow_nonneg hg0.le _)).trans haux.2.1
    apply bilinear_cell_log_saving _ _ _ N M M (physicalWindow X) q α _ g (X:ℝ)
      hM haux.1 hq hdelta hwidth (a:ℤ) ha.isCoprime (by simpa using hqa)
      (by linarith) (Nat.cast_nonneg _) hlo hqpow (by linarith only [hMr]) hhi
      ((mul_le_mul_of_nonneg_right hrq (pow_nonneg hg0.le _)).trans haux.2.1)
      (GoldbachBeaumontCompletion.typeII_q_log hX hg hq hqhi)
    apply (box_weight_energy X z w M (hMw.trans hwX)).trans
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((show 2 ≤ g by linarith).trans
      (le_self_pow₀ hg1 (by decide : 50≠0))) (Nat.cast_nonneg _)
  let B := shortBins X z w
  have hcard : (B.card:ℝ) ≤ 2*g := by
    have hh : B.card ≤ (range (logScale X+1)).card := card_le_card (filter_subset ..)
    rw [card_range] at hh
    dsimp only [g]
    exact_mod_cast (by omega : B.card ≤ 2*logScale X)
  have hsum := GoldbachBeaumontSharpBoxes.integral_finset_sum_sq B
    (fun j => prefixPoly N (boxWeight X z w j)) (fun j => prefixPoly_cont _ _)
    α (α+1/(window X:ℝ)) (by linarith only [hdelta])
  simp_rw [split_prefix_boxes hN z w] at ⊢
  calc _ ≤ _ := hsum
       _ ≤ (B.card:ℝ)*(∑ _j ∈ B,(X:ℝ)/g^40) :=
         mul_le_mul_of_nonneg_left (sum_le_sum hcell) (Nat.cast_nonneg _)
       _ = (B.card:ℝ)^2*((X:ℝ)/g^40) := by simp [sq,mul_assoc]
       _ ≤ (2*g)^2*((X:ℝ)/g^40) := mul_le_mul_of_nonneg_right
         (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) (by positivity)
       _ = _ := by change _ = 4*(X:ℝ)/g^38; field_simp; ring

private theorem square_to_top : Tendsto (fun k : ℕ => k^2) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_self_pow (by decide : 2≠0) k) tendsto_id

private theorem square_window_eq (k : ℕ) : window (k^2)=k :=
  (Nat.eq_sqrt'.mpr ⟨le_rfl,Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide)⟩).symm

private theorem split_geometry {s : ℝ} (hs : 0<s) (hs1 : s<1) : ∀ᶠ k : ℕ in atTop,
    powerFloor k s ≤ approximationBound (k^2) ∧ 3*(powerFloor k s)^2 < k^2 := by
  have hgap : 0 < 1-s := sub_pos.mpr hs1
  have hpoly := square_to_top.eventually (eventually_mul_logScale_power_le_rpow 2 (by norm_num)
    2000 ((1-s)/2) (by linarith))
  have hlarge := ((tendsto_rpow_atTop hgap).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4
  filter_upwards [hpoly,hlarge,eventually_ge_atTop (2:ℕ)] with k hp h4 hk
  have hkr : 0 < (k:ℝ) := by positivity
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1≤k)
  have hprod : (k:ℝ)^(1-s)*(k:ℝ)^s = k := by rw [←Real.rpow_add hkr]; simp
  have hlog : 2*(logScale (k^2):ℝ)^2000 ≤ (k:ℝ)^(1-s) := by
    rw [Nat.cast_pow,←Real.rpow_natCast_mul hkr.le] at hp
    norm_num only [Nat.cast_ofNat] at hp
    rwa [show (2:ℝ)*((1-s)/2) = 1-s by ring] at hp
  have hf : (powerFloor k s:ℝ) ≤ (k:ℝ)^s := Nat.floor_le (by positivity)
  have hpow1 : 1 ≤ (k:ℝ)^s := Real.one_le_rpow h1 hs.le
  constructor
  · apply Nat.floor_le_of_le
    unfold approximationBound
    rw [square_window_eq]
    apply BeaumontLowScales.real_le_nat_div _ _ _ (pow_pos (logScale_pos _) _) hpow1
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hkr.le _)).trans_eq hprod
  · have hquarter : 4*(powerFloor k s:ℝ) ≤ k := calc
      _ ≤ 4*(k:ℝ)^s := mul_le_mul_of_nonneg_left hf (by norm_num)
      _ ≤ (k:ℝ)^(1-s)*(k:ℝ)^s := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hkr.le _)
      _ = _ := hprod
    have hnat : 4*powerFloor k s ≤ k := by exact_mod_cast hquarter
    have hpos : 1 ≤ powerFloor k s := Nat.le_floor (by simpa using hpow1)
    have hh := Nat.pow_le_pow_left hnat 2
    nlinarith only [hh,Nat.pow_le_pow_left hpos 2]

private theorem central_split_iff {k n w u : ℕ} (hk : 6≤k) (hn : n ∈ squareTargets k)
    (hw : 3*w^2 < k^2) (hu : u ∈ center n) :
    cutoff n < u.minFac ∧ (¬u.Prime ∧ u.minFac ≤ w) ↔ splitProduct (cutoff n) w u := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
  have hb := (mem_Ico.mp (mem_filter.mp hn).1).1
  have huk : 1<u := by have := Nat.le_self_pow (by decide : 2≠0) k; omega
  have hu2 : w^2<u := by omega
  constructor
  · rintro ⟨hcut,hcomp,hp⟩
    have hcube := ((cube_straddles_cutoff n).2).trans_le (Nat.pow_le_pow_left hcut 3)
    have hprime := rough_cofactor_prime huk ((by omega : u≤n).trans_lt hcube) hcomp
    refine ⟨⟨Nat.minFac_prime (by omega),hcut,hp⟩,hprime,?_⟩
    by_contra! hle
    have hh := Nat.mul_le_mul hp hle
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd u)] at hh
    exact hu2.not_ge (by simpa only [sq] using hh)
  · intro h
    refine ⟨h.1.2.1,?_,h.1.2.2⟩
    intro hp
    have hh := h.2.1
    rw [hp.minFac_eq,Nat.div_self hp.pos] at hh
    exact Nat.not_prime_one hh

private noncomputable def centralSemiprimePoly (n w : ℕ) (θ : ℝ) : ℂ :=
  ∑ u ∈ (centralRough n).filter (fun u => ¬u.Prime ∧ u.minFac ≤ w), E (θ*(u:ℝ))

private theorem band_as_diff (A B : ℕ) (hA : 0 < A) :
    range (B+1) \ range (A-1+1) = Icc A B := by
  rw [Nat.sub_add_cancel hA]
  apply Finset.ext
  intro u
  constructor
  · intro hu
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hu
    exact mem_Icc.mpr ⟨Nat.le_of_not_gt (fun h => h₂ (mem_range.mpr h)),
      Nat.le_of_lt_succ (mem_range.mp h₁)⟩
  · intro hu
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
    exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₂),fun h => h₁.not_gt (mem_range.mp h)⟩

private theorem central_poly_prefix {k n w : ℕ} (hk : 6≤k) (hn : n ∈ squareTargets k)
    (hw : 3*w^2 < k^2) (θ : ℝ) : centralSemiprimePoly n w θ =
    prefixPoly (2*n/3) (splitWeight (cutoff n) w) θ -
      prefixPoly ((n+2)/3-1) (splitWeight (cutoff n) w) θ := by
  have hkn := (mem_Ico.mp (mem_filter.mp hn).1).1
  have hn6 : 6 ≤ n := hk.trans ((Nat.le_self_pow (by decide : 2≠0) k).trans hkn)
  let lo := (n+2)/3-1
  let hi := 2*n/3
  have hsub : range (lo+1) ⊆ range (hi+1) := range_mono (by dsimp [lo,hi]; omega)
  have hset : range (hi+1) \ range (lo+1) = center n := band_as_diff _ _ (by omega)
  unfold prefixPoly
  rw [←sum_sdiff_eq_sub hsub,hset,centralSemiprimePoly,centralRough,filter_filter,sum_filter]
  apply sum_congr rfl
  intro u hu
  by_cases h : splitProduct (cutoff n) w u
  · simp [splitWeight,h,(central_split_iff hk hn hw hu).mpr h]
  · simp [splitWeight,h,mt (central_split_iff hk hn hw hu).mp h]

/-- Local high-denominator energy for precisely the retained composite entries on
the moving central interval, uniformly for all targets in a square block. -/
private theorem central_semiprime_high {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ squareTargets k, ∀ α : ℝ, ∀ a q : ℕ,
    denominatorCutoff (k^2) < q → q ≤ approximationBound (k^2) → a.Coprime q →
    |α-(a:ℝ)/q| ≤ 1/((q:ℝ)*(approximationBound (k^2):ℝ)) →
    (∫ θ in α..(α+1/(k:ℝ)), ‖centralSemiprimePoly n (powerFloor k s) θ‖^2) ≤
      16*(k:ℝ)^2/(logScale (k^2):ℝ)^38 := by
  filter_upwards [square_to_top.eventually split_high_cells,split_geometry hs hs1,
    eventually_ge_atTop (6:ℕ)] with k hcell hgeom hk
  intro n hn α a q hqlo hqhi ha happ
  obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hgeom' : 2*(k+1)^2 ≤ 3*k^2 := by nlinarith only [Nat.mul_le_mul_left k hk,hk]
  have hz : cutoff (k^2) ≤ cutoff n := Nat.floor_le_floor (Real.rpow_le_rpow
    (Nat.cast_nonneg _) (by exact_mod_cast hl) (by norm_num))
  let w := powerFloor k s
  let U := prefixPoly (2*n/3) (splitWeight (cutoff n) w)
  let V := prefixPoly ((n+2)/3-1) (splitWeight (cutoff n) w)
  let b := α+1/(k:ℝ)
  have hab : α ≤ b := le_add_of_nonneg_right (by positivity)
  have hhi := hcell (cutoff n) w (2*n/3) hz hgeom.1 (by omega) α a q hqlo hqhi ha happ
  have hlo := hcell (cutoff n) w ((n+2)/3-1) hz hgeom.1 (by omega) α a q hqlo hqhi ha happ
  rw [square_window_eq,Nat.cast_pow] at hhi hlo
  have hU : Continuous U := prefixPoly_cont _ _
  have hV : Continuous V := prefixPoly_cont _ _
  have hiU : IntervalIntegrable (fun t => ‖U t‖^2) MeasureTheory.volume α b :=
    (hU.norm.pow 2).intervalIntegrable α b
  have hiV : IntervalIntegrable (fun t => ‖V t‖^2) MeasureTheory.volume α b :=
    (hV.norm.pow 2).intervalIntegrable α b
  simp_rw [central_poly_prefix hk hn hgeom.2]
  calc (∫ θ in α..b, ‖U θ-V θ‖^2) ≤ ∫ θ in α..b, 2*‖U θ‖^2+2*‖V θ‖^2 := by
         apply intervalIntegral.integral_mono_on hab (((hU.sub hV).norm.pow 2).intervalIntegrable _ _)
           ((hiU.const_mul 2).add (hiV.const_mul 2))
         exact fun θ _ => GoldbachBeaumontHigh.norm_sub_sq_le _ _
       _ = 2*(∫ θ in α..b, ‖U θ‖^2)+2*(∫ θ in α..b, ‖V θ‖^2) := by
         rw [intervalIntegral.integral_add (hiU.const_mul 2) (hiV.const_mul 2),
           intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
       _ ≤ 2*(4*(k:ℝ)^2/(logScale (k^2):ℝ)^38)+2*(4*(k:ℝ)^2/(logScale (k^2):ℝ)^38) := by
         change (∫ θ in α..b, ‖U θ‖^2) ≤ _ at hhi
         change (∫ θ in α..b, ‖V θ‖^2) ≤ _ at hlo
         exact add_le_add (mul_le_mul_of_nonneg_left hhi (by norm_num))
           (mul_le_mul_of_nonneg_left hlo (by norm_num))
       _ = _ := by ring

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

private theorem positive_sum_square {ι : Type*} (S : Finset ι) (w : ι → ℝ) (v : ι → ℂ)
    (hw : ∀ i ∈ S, 0≤w i) : ‖∑ i ∈ S,(w i:ℂ)*v i‖^2 ≤
      (∑ i ∈ S,w i)*∑ i ∈ S,w i*‖v i‖^2 := by
  have hn : ‖∑ i ∈ S,(w i:ℂ)*v i‖ ≤ ∑ i ∈ S,w i*‖v i‖ := calc
    _ ≤ ∑ i ∈ S,‖(w i:ℂ)*v i‖ := norm_sum_le _ _
    _ = _ := sum_congr rfl fun i hi => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul S hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  intro i _
  exact le_of_eq (by ring)

private theorem positive_cell_energy {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (P : ι → ℝ → ℂ) (a b H : ℝ) (hab : a≤b) (hw : ∀ i ∈ S, 0≤w i)
    (hc : ∀ i, Continuous (P i))
    (he : ∀ i ∈ S, (∫ t in a..b, ‖P i t‖^2) ≤ H) :
    (∫ t in a..b, ‖∑ i ∈ S, (w i:ℂ)*P i t‖^2) ≤ (∑ i ∈ S,w i)^2*H := by
  let C := ∑ i ∈ S,w i
  let f (i : ι) (t : ℝ) := w i*‖P i t‖^2
  have hC : 0≤C := sum_nonneg hw
  have hcont : Continuous (fun t => ∑ i ∈ S,(w i:ℂ)*P i t) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)
  have hfi i : Continuous (f i) := continuous_const.mul ((hc i).norm.pow 2)
  have hpoint t : ‖∑ i ∈ S, (w i:ℂ)*P i t‖^2 ≤ C*∑ i ∈ S,f i t :=
    positive_sum_square S w (fun i => P i t) hw
  have hsum : (∫ t in a..b, ‖∑ i ∈ S,(w i:ℂ)*P i t‖^2) ≤ ∫ t in a..b,C*∑ i ∈ S,f i t :=
    intervalIntegral.integral_mono (μ:=MeasureTheory.volume) hab
    ((hcont.norm.pow 2).intervalIntegrable a b)
    ((continuous_const.mul (continuous_finsetSum S (fun i _ => hfi i))).intervalIntegrable a b) hpoint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
    (fun i _ => (hfi i).intervalIntegrable a b)] at hsum
  have hrow i (hi : i ∈ S) : (∫ t in a..b,f i t) ≤ w i*H := by
    unfold f
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
  calc _ ≤ _ := hsum
       _ ≤ C*∑ i ∈ S,w i*H := mul_le_mul_of_nonneg_left (sum_le_sum hrow) hC
       _ = _ := by rw [←sum_mul]; change C*(C*H)=C^2*H; ring

private noncomputable def invLogCap (B m : ℕ) : ℝ := if m≤B then 1/Real.log m else 0

private noncomputable def primeBandWeight (B m : ℕ) := invLogCap B m-invLogCap B (m+1)

private theorem primeBandWeight_sum {A B : ℕ} (hAB : A≤B) :
    (∑ i ∈ Icc A B,primeBandWeight B i) = 1/Real.log A := by
  have hh := Finset.sum_Icc_sub hAB (fun i => -invLogCap B i)
  simpa only [neg_sub_neg,invLogCap,ite_eq_left hAB,ite_eq_right (Nat.not_succ_le_self B),sub_zero,
    primeBandWeight] using hh

private theorem primeBandWeight_nonneg {A B m : ℕ} (hA : 2≤A) (hm : m ∈ Icc A B) :
    0 ≤ primeBandWeight B m := by
  have h2 := hA.trans (mem_Icc.mp hm).1
  have hm1 : 1 < m := by omega
  have hl := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm1)
  unfold primeBandWeight invLogCap
  rw [ite_eq_left (mem_Icc.mp hm).2]
  by_cases h : m+1≤B
  · rw [ite_eq_left h]
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le hl
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ m)
  · rw [ite_eq_right h,sub_zero]
    positivity

private noncomputable def primePolynomial (A B : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ (Icc A B).filter Nat.Prime, E (t*(p:ℝ))

private theorem primeBand_prefix {A j : ℕ} (hA : 0<A) (hj : A≤j) (t : ℝ) :
    BulkCircle.S (A-1) (j-A) t =
      ∑ p ∈ Icc A j, (GoldbachMajorArc.primeWeight p:ℂ)*E (t*(p:ℝ)) := by
  unfold BulkCircle.S GoldbachMajorArc.primeSum
  rw [show A-1+(j-A)+1=j by omega,←sum_sdiff_eq_sub (range_mono (by omega : A-1+1 ≤ j+1)),
    band_as_diff A j hA]
  apply sum_congr rfl
  intro p _
  rw [mul_comm (p:ℝ) t]
  rfl

private theorem primeBand_abel {A B : ℕ} (hA : 2≤A) (t : ℝ) :
    primePolynomial A B t = ∑ j ∈ Icc A B,(primeBandWeight B j:ℂ)*BulkCircle.S (A-1) (j-A) t := by
  let F (p : ℕ) := (GoldbachMajorArc.primeWeight p:ℂ)*E (t*(p:ℝ))
  have hpre j (hj : j ∈ Icc A B) : BulkCircle.S (A-1) (j-A) t =
      ∑ p ∈ Icc A B, if p≤j then F p else 0 := by
    rw [←sum_filter]
    have hset : (Icc A B).filter (fun p => p≤j) = Icc A j := by
      apply Finset.ext
      intro p
      simp only [mem_filter,mem_Icc]
      have h := (mem_Icc.mp hj).2
      omega
    rw [hset]
    exact primeBand_prefix (by omega) (mem_Icc.mp hj).1 _
  have hpost p (hp : p ∈ Icc A B) :
      (∑ j ∈ Icc A B,(primeBandWeight B j:ℂ)*(if p≤j then F p else 0)) =
        if p.Prime then E (t*(p:ℝ)) else 0 := by
    simp_rw [mul_ite,mul_zero]
    rw [←sum_filter,←sum_mul]
    have hset : (Icc A B).filter (fun j => p≤j) = Icc p B := by
      apply Finset.ext
      intro j
      simp only [mem_filter,mem_Icc]
      have h := (mem_Icc.mp hp).1
      omega
    rw [hset,←Complex.ofReal_sum,primeBandWeight_sum (mem_Icc.mp hp).2]
    have h2 := hA.trans (mem_Icc.mp hp).1
    have hlog := Real.log_pos (show (1:ℝ)<p by exact_mod_cast (by omega : 1<p))
    by_cases h : p.Prime
    · simp only [F,GoldbachMajorArc.primeWeight,ite_eq_left h,←mul_assoc,←Complex.ofReal_mul]
      rw [one_div_mul_cancel hlog.ne',Complex.ofReal_one,one_mul]
    · simp [F,GoldbachMajorArc.primeWeight,h]
  symm
  calc _ = ∑ j ∈ Icc A B,∑ p ∈ Icc A B,(primeBandWeight B j:ℂ)*(if p≤j then F p else 0) := by
         apply sum_congr rfl
         intro j hj
         rw [hpre j hj,mul_sum]
       _ = ∑ p ∈ Icc A B,∑ j ∈ Icc A B,(primeBandWeight B j:ℂ)*(if p≤j then F p else 0) := sum_comm
       _ = _ := by rw [primePolynomial,sum_filter]; exact sum_congr rfl hpost

private theorem unweighted_prime_cell {A B : ℕ} (hA : 2≤A) (hAB : A≤B) {a b H : ℝ} (hab : a≤b)
    (h : ∀ j ∈ Icc A B, (∫ t in a..b, ‖BulkCircle.S (A-1) (j-A) t‖^2) ≤ H) :
    (∫ t in a..b, ‖primePolynomial A B t‖^2) ≤ (1/Real.log A)^2*H := by
  simp_rw [primeBand_abel hA]
  rw [←primeBandWeight_sum hAB]
  apply positive_cell_energy _ _ _ _ _ _ hab (fun _ hj => primeBandWeight_nonneg hA hj) _ h
  intro j
  unfold BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.phase
  fun_prop

private theorem central_prime_high : ∀ᶠ k : ℕ in atTop, ∀ n ∈ squareTargets k,
    ∀ α : ℝ, ∀ a q : ℕ, denominatorCutoff (k^2) < q → q ≤ approximationBound (k^2) →
    a.Coprime q → |α-(a:ℝ)/q| ≤ 1/((q:ℝ)*(approximationBound (k^2):ℝ)) →
    (∫ θ in α..(α+1/(k:ℝ)), ‖primePolynomial ((n+2)/3) (2*n/3) θ‖^2) ≤
      192*(k:ℝ)^2/(logScale (k^2):ℝ)^5 := by
  have hhigh := GoldbachBeaumontCompletion.eventually_high_band_cells
    GoldbachBeaumontCompletion.residualCells_true
  filter_upwards [square_to_top.eventually hhigh,eventually_ge_atTop (6:ℕ)] with k hcell hk
  intro n hn α a q hqlo hqhi ha happ
  let A := (n+2)/3
  let B := 2*n/3
  let g : ℝ := logScale (k^2)
  have hg : 0 < g := by dsimp only [g]; exact_mod_cast logScale_pos _
  obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hk6 := Nat.mul_le_mul_left k hk
  have h6 : 6*k ≤ k^2 := by simpa only [sq,Nat.mul_comm] using hk6
  have hgeom : 2*(k+1)^2 ≤ 3*k^2 := by nlinarith only [hk6,hk]
  have hAk : k ≤ A := by dsimp [A]; omega
  have hA : 2≤A := by omega
  have hAB : A≤B := by dsimp [A,B]; omega
  have hB : B≤k^2 := by dsimp [B]; omega
  have hLA := Real.log_pos (show (1:ℝ)<A by exact_mod_cast (by omega : 1<A))
  have hlog : g ≤ 8*Real.log A := calc
    _ ≤ 4*Real.log (k^2:ℕ) := logScale_le_four_log (by omega)
    _ ≤ 4*Real.log ((A:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_le_pow_left hAk 2)
    _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hinv : 1/Real.log A ≤ 8/g := (div_le_div_iff₀ hLA hg).mpr (by linarith only [hlog])
  have hpart j (hj : j ∈ Icc A B) :
      (∫ θ in α..(α+1/(k:ℝ)), ‖BulkCircle.S (A-1) (j-A) θ‖^2) ≤ 3*(k:ℝ)^2/g^3 := by
    have hends := mem_Icc.mp hj
    have hlim : A-1+(j-A)+1 ≤ scale (k^2) := by dsimp [scale]; omega
    have h := hcell (A-1) (j-A) hlim α a q hqlo hqhi ha happ
    simpa only [square_window_eq,scale,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,g] using h
  have hab : α ≤ α+1/(k:ℝ) := le_add_of_nonneg_right (by positivity)
  calc _ ≤ (1/Real.log A)^2*(3*(k:ℝ)^2/g^3) := unweighted_prime_cell hA hAB hab hpart
       _ ≤ (8/g)^2*(3*(k:ℝ)^2/g^3) := mul_le_mul_of_nonneg_right
         (pow_le_pow_left₀ (by positivity) hinv 2) (by positivity)
       _ = _ := by change _ = 192*(k:ℝ)^2/g^5; field_simp; ring

private noncomputable def retainedPoly (n w : ℕ) (θ : ℝ) : ℂ :=
  ∑ u ∈ (centralRough n).filter (fun u => u.Prime ∨ u.minFac ≤ w), E (θ*(u:ℝ))

private theorem retained_poly_decomposition (n w : ℕ) (θ : ℝ) :
    retainedPoly n w θ = primePolynomial ((n+2)/3) (2*n/3) θ + centralSemiprimePoly n w θ := by
  unfold retainedPoly primePolynomial centralSemiprimePoly centralRough
  simp only [filter_filter,sum_filter]
  change (∑ u ∈ center n,_) = (∑ u ∈ center n,_)+(∑ u ∈ center n,_)
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  by_cases hp : u.Prime
  · have hlow := (mem_Icc.mp hu).1
    have hu2 := hp.two_le
    have hs := Nat.mul_le_mul_left u (Nat.pow_le_pow_left hu2 2)
    have hc : n < u^3 := by nlinarith only [hs,show n ≤ 3*u by omega,hu2]
    have hcut : cutoff n < u := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
      ((cube_straddles_cutoff n).1.trans_lt hc)
    simp [hp,hcut]
  · simp [hp]

private theorem energy_add_cell (P S : ℝ → ℂ) (hP : Continuous P) (hS : Continuous S)
    (a b : ℝ) (hab : a≤b) : (∫ t in a..b, ‖P t+S t‖^2) ≤
      2*((∫ t in a..b, ‖P t‖^2)+(∫ t in a..b, ‖S t‖^2)) := by
  let f (i : Bool) : ℝ → ℂ := if i then P else S
  have hcont i : Continuous (f i) := by cases i <;> simpa [f] using (by assumption : Continuous _)
  have h := GoldbachBeaumontSharpBoxes.integral_finset_sum_sq univ f hcont a b hab
  simpa only [Fintype.sum_bool,f,ite_true,ite_false,Bool.false_eq_true,Finset.card_univ,
    Fintype.card_bool,Nat.cast_ofNat] using h

/-- The full retained rough set, including primes and composite elements,
has a uniform local saving in each high-denominator cell. -/
private theorem retained_high_cells {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ squareTargets k, ∀ α : ℝ, ∀ a q : ℕ,
    denominatorCutoff (k^2) < q → q ≤ approximationBound (k^2) → a.Coprime q →
    |α-(a:ℝ)/q| ≤ 1/((q:ℝ)*(approximationBound (k^2):ℝ)) →
    (∫ θ in α..(α+1/(k:ℝ)), ‖retainedPoly n (powerFloor k s) θ‖^2) ≤
      416*(k:ℝ)^2/(logScale (k^2):ℝ)^5 := by
  filter_upwards [central_prime_high,central_semiprime_high hs hs1] with k hp hsieve
  intro n hn α a q hqlo hqhi ha happ
  let g : ℝ := logScale (k^2)
  have hg : 1 ≤ g := by dsimp only [g]; exact_mod_cast (logScale_pos (k^2))
  let P := primePolynomial ((n+2)/3) (2*n/3)
  let S := centralSemiprimePoly n (powerFloor k s)
  let b := α+1/(k:ℝ)
  have hP : Continuous P := by unfold P primePolynomial E; fun_prop
  have hS : Continuous S := by unfold S centralSemiprimePoly E; fun_prop
  have hpc := hp n hn α a q hqlo hqhi ha happ
  have hsc := hsieve n hn α a q hqlo hqhi ha happ
  have ht : (16*(k:ℝ)^2)/g^38 ≤ 16*(k:ℝ)^2/g^5 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hg (by decide : 5 ≤ 38))
  simp_rw [retained_poly_decomposition]
  calc _ ≤ 2*((∫ t in α..b, ‖P t‖^2)+(∫ t in α..b, ‖S t‖^2)) :=
         energy_add_cell P S hP hS α b (le_add_of_nonneg_right (by positivity))
       _ ≤ 2*(192*(k:ℝ)^2/g^5+16*(k:ℝ)^2/g^5) :=
         mul_le_mul_of_nonneg_left (add_le_add hpc (hsc.trans ht)) (by norm_num)
       _ = _ := by change _ = 416*(k:ℝ)^2/g^5; ring

private noncomputable def highIndices (k : ℕ) : Finset ℕ := (range k).filter (fun j : ℕ => ∃ a q : ℕ,
  denominatorCutoff (k^2)<q ∧ q≤approximationBound (k^2) ∧ a.Coprime q ∧
    |(j:ℝ)/k-(a:ℝ)/q| ≤ 1/((q:ℝ)*(approximationBound (k^2):ℝ)))

private noncomputable def highRegion (k : ℕ) : Set ℝ :=
  ⋃ (j : ℕ) (_ : j ∈ highIndices k), Set.Ioo ((j:ℝ)/k) (((j:ℝ)+1)/k)

private theorem high_measurable (k : ℕ) : MeasurableSet (highRegion k) := by
  unfold highRegion
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

private theorem outside_high_cell {k j : ℕ} (hk : 0<k) (hj : j ∉ highIndices k)
    {t : ℝ} (ht : t ∈ Set.Icc ((j:ℝ)/k) (((j:ℝ)+1)/k)) : t ∉ highRegion k := by
  intro h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  obtain ⟨hi,ht'⟩ := Set.mem_iUnion.mp hi
  have hkr : 0≤(k:ℝ) := by positivity
  rcases lt_trichotomy i j with hl|he|hr
  · have hs : (i:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hl)
    exact ht'.2.not_ge ((div_le_div_of_nonneg_right hs hkr).trans ht.1)
  · exact hj (he ▸ hi)
  · have hs : (j:ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hr)
    exact ht'.1.not_ge (ht.2.trans (div_le_div_of_nonneg_right hs hkr))

private theorem set_poly_global (N : ℕ) (I : Finset ℕ) (hI : I ⊆ range (N+1)) :
    (∫ t in (0:ℝ)..1, ‖∑ u ∈ I,E (t*(u:ℝ))‖^2) ≤ (N:ℝ)+1 := by
  let w (u : ℕ) : ℝ := if u∈I then 1 else 0
  have hfilter : (range (N+1)).filter (· ∈ I) = I := by
    apply Finset.ext
    intro u
    exact mem_filter.trans ⟨And.right,fun h => ⟨hI h,h⟩⟩
  have hs t : (∑ u ∈ I,E (t*(u:ℝ))) = ∑ u ∈ range (N+1),(w u:ℂ)*E ((u:ℝ)*t) := calc
    _ = ∑ u ∈ range (N+1), if u∈I then E (t*(u:ℝ)) else 0 := by rw [←sum_filter,hfilter]
    _ = _ := sum_congr rfl fun u _ => by by_cases h : u ∈ I <;> simp [w,h,mul_comm]
  have hp := Conjectures.Goldbach.ContinuousParseval N w
  change (∫ t in (0:ℝ)..1, ‖∑ u ∈ range (N+1),(w u:ℂ)*E ((u:ℝ)*t)‖^2) = _ at hp
  simp_rw [hs]
  rw [hp]
  calc _ ≤ ∑ _u ∈ range (N+1),(1:ℝ) := sum_le_sum fun u _ => by by_cases h : u∈I <;> simp [w,h]
       _ = _ := by simp

open GoldbachBeaumontLocalBessel

/-- The Fourier coefficients on the union of all high-denominator cells contribute
at most a fifth inverse logarithm on any interval of k consecutive spacings. -/
private theorem retained_high_coefficient_energy {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    ∀ᶠ k : ℕ in atTop, ∀ m ∈ squareTargets k, ∀ y : ℕ,
    (∑ n ∈ Icc y (y+k), ‖maskedCoeff (highRegion k)
      (fun θ => (retainedPoly m (powerFloor k s) θ)^2) n‖^2) ≤
      (1664*(1+4*Real.pi))*(k:ℝ)^5/(logScale (k^2):ℝ)^5 := by
  filter_upwards [retained_high_cells hs hs1,eventually_ge_atTop (6:ℕ)] with k hcells hk
  intro m hm y
  let g : ℝ := logScale (k^2)
  let H := 416*(k:ℝ)^2/g^5
  let P := retainedPoly m (powerFloor k s)
  have hk0 : 0 < k := by omega
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have hH : 0<H := by dsimp only [H]; positivity
  have hP : Continuous P := by unfold P retainedPoly E; fun_prop
  have hlocal j (_hj : j<k) : (∫ t in ((j:ℝ)/k)..(((j:ℝ)+1)/k),
      (highRegion k).indicator (fun u => ‖P u‖^2) t) ≤ H := by
    have horder : (j:ℝ)/k ≤ ((j:ℝ)+1)/k := div_le_div_of_nonneg_right (by linarith) (by positivity)
    by_cases h : j ∈ highIndices k
    · obtain ⟨a,q,hlo,hhi,ha,happ⟩ := (mem_filter.mp h).2
      have hh := hcells m hm ((j:ℝ)/k) a q hlo hhi ha happ
      rw [←add_div] at hh
      exact (masked_cell_le _ (high_measurable k) P hP _ _ horder).trans hh
    · have hzero : (∫ t in ((j:ℝ)/k)..(((j:ℝ)+1)/k),
          (highRegion k).indicator (fun u => ‖P u‖^2) t) = ∫ _t in ((j:ℝ)/k)..(((j:ℝ)+1)/k), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le horder] at ht
        exact Set.indicator_of_notMem (outside_high_cell hk0 h ht) _
      rw [hzero,intervalIntegral.integral_zero]
      exact hH.le
  have hglobal : (∫ t in (0:ℝ)..1,(highRegion k).indicator (fun u => ‖P u‖^2) t) ≤ 2*(k:ℝ)^2 := by
    apply (masked_cell_le _ (high_measurable k) P hP _ _ (by norm_num)).trans
    have hgeom : 2*(k+1)^2 ≤ 3*k^2 := by nlinarith only [Nat.mul_le_mul_left k hk,hk]
    have hmax := (mem_Ico.mp (mem_filter.mp hm).1).2
    apply (set_poly_global (k^2) _ (by
      intro u hu
      have huu : u ∈ center m := (mem_filter.mp (mem_filter.mp hu).1).1
      have hub := (mem_Icc.mp huu).2
      apply mem_range.mpr
      omega)).trans
    rw [Nat.cast_pow]
    have hkr : (1:ℝ)≤k := by exact_mod_cast (by omega : 1≤k)
    have hks := one_le_pow₀ hkr (n:=2)
    linarith only [hks]
  have hb := masked_square_window_bessel k y hk0 (highRegion k) (high_measurable k) P hP H hH hlocal
  calc _ ≤ _ := hb
       _ ≤ (2*(1+4*Real.pi)*(k:ℝ)*H)*(2*(k:ℝ)^2) := mul_le_mul_of_nonneg_left hglobal (by positivity)
       _ = _ := by dsimp only [H,g]; ring

private theorem block_volume_inverse : ∃ c : ℝ, 0<c ∧ ∀ᶠ k : ℕ in atTop,
    ∀ n ∈ squareTargets k, 1/volume n (cutoff n) ≤ (logScale (k^2):ℝ)^2/(c*(k:ℝ)^2) := by
  obtain ⟨c,hc,hfloor⟩ := volume_log_floor
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfloor
  refine ⟨c,hc,?_⟩
  filter_upwards [square_to_top.eventually (logScale_tendsto.eventually_ge_atTop 32),
    eventually_ge_atTop N,eventually_ge_atTop (6:ℕ)] with k hg hNk hk
  intro n hn
  let V := volume n (cutoff n)
  let g : ℝ := logScale (k^2)
  obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hks := Nat.le_self_pow (by decide : 2≠0) k
  have hnpos : 0 < n := by omega
  have hmargin := natural_log_margin (show 0 < k^2 by positivity) hg
  have hgeom : n ≤ scale (k^2) := by
    dsimp only [scale]
    nlinarith only [hr,hk,Nat.mul_le_mul_left k hk]
  have hlog : Real.log n ≤ g := by
    have hs : (n:ℝ) ≤ scale (k^2) := by exact_mod_cast hgeom
    have hpos : 0 ≤ (scale (k^2):ℝ) := Nat.cast_nonneg _
    have hh := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hnpos)
      (show (n:ℝ) ≤ 64*(scale (k^2):ℝ) by linarith only [hs,hpos])
    change _ ≤ (logScale (k^2):ℝ)
    linarith only [hh,hmargin]
  have hV : 0 ≤ V := FareyBrun.mainTerm_nonneg _ _
  have hmain : c*(k:ℝ)^2 ≤ V*g^2 := calc
    _ ≤ c*n := mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hc.le
    _ ≤ V*(Real.log n)^2 := hN n (hNk.trans (hks.trans hl)) (mem_filter.mp hn).2
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog _) hV
  have hVpos : 0<V := by
    by_contra! hbad
    have hh := mul_nonpos_of_nonpos_of_nonneg hbad (sq_nonneg g)
    have hh' : 0<c*(k:ℝ)^2 := by positivity
    linarith only [hh,hmain,hh']
  apply (div_le_div_iff₀ hVpos (by positivity : 0<c*(k:ℝ)^2)).mpr
  change 1*(c*(k:ℝ)^2) ≤ g^2*V
  rw [one_mul,mul_comm (g^2) V]
  exact hmain

private theorem cover_square_sum (k : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0≤f n) :
    (∑ n ∈ squareTargets k,f n) ≤
      (∑ n ∈ Icc (k^2) (k^2+k),f n) + ∑ n ∈ Icc (k^2+k) (k^2+k+k),f n := by
  let D := squareTargets k
  let mid := k^2+k
  have hlow : D.filter (· ≤ mid) ⊆ Icc (k^2) (k^2+k) := by
    intro n hn
    obtain ⟨hD,hleft⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_Ico.mp (mem_filter.mp hD).1).1,hleft⟩
  have hhigh : D.filter (fun n => ¬ n ≤ mid) ⊆ Icc (k^2+k) (k^2+k+k) := by
    intro n hn
    obtain ⟨hD,hright⟩ := mem_filter.mp hn
    have hh := (mem_Ico.mp (mem_filter.mp hD).1).2
    rw [show (k+1)^2=k^2+k+k+1 by ring] at hh
    exact mem_Icc.mpr ⟨(lt_of_not_ge hright).le,Nat.le_of_lt_succ hh⟩
  rw [←sum_filter_add_sum_filter_not D (· ≤ mid) f]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg hlow (fun n _ _ => hf n))
    (sum_le_sum_of_subset_of_nonneg hhigh (fun n _ _ => hf n))

/-- After dividing by the actual sieve volume, the high-denominator part
of the retained convolution tends to zero in the target square-block mean. -/
private theorem retained_high_negligible {s : ℝ} (hs : 0<s) (hs1 : s<1) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m ∈ squareTargets k,
    (∑ n ∈ squareTargets k, (‖maskedCoeff (highRegion k)
      (fun θ => (retainedPoly m (powerFloor k s) θ)^2) n‖/volume n (cutoff n))^2) ≤
        ε*(squareTargets k).card := by
  obtain ⟨c,hc,hfloor⟩ := block_volume_inverse
  let C := 1664*(1+4*Real.pi)
  have hC : 0<C := by dsimp only [C]; positivity
  have htop : Tendsto (fun k : ℕ => (logScale (k^2):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (logScale_tendsto.comp square_to_top)
  filter_upwards [retained_high_coefficient_energy hs hs1,hfloor,eventually_ge_atTop (2:ℕ),
    htop.eventually_ge_atTop ((2*C/c^2)/ε)] with k heng hV hk hgrow
  intro m hm
  let g : ℝ := logScale (k^2)
  let R := g^2/(c*(k:ℝ)^2)
  let F (n : ℕ) := ‖maskedCoeff (highRegion k) (fun θ => (retainedPoly m (powerFloor k s) θ)^2) n‖
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have hkr : 0<(k:ℝ) := by positivity
  have hpt n (hn : n ∈ squareTargets k) : (F n/volume n (cutoff n))^2 ≤ R^2*(F n)^2 := by
    have hv : 0 ≤ volume n (cutoff n) := FareyBrun.mainTerm_nonneg _ _
    have hf : 0 ≤ F n := norm_nonneg _
    have hh := pow_le_pow_left₀ (one_div_nonneg.mpr hv) (hV n hn) 2
    calc _ = (1/volume n (cutoff n))^2*(F n)^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have henergy : (∑ n ∈ squareTargets k,(F n)^2) ≤ 2*(C*(k:ℝ)^5/g^5) :=
    (cover_square_sum k (fun n => (F n)^2) (fun _ => sq_nonneg _)).trans
      ((add_le_add (heng m hm (k^2)) (heng m hm (k^2+k))).trans_eq (by dsimp [C,g]; ring))
  have hcard : k ≤ (squareTargets k).card := by
    have hh := targets_card_lower (k^2) (2*k)
    rw [targets_square] at hh
    omega
  have hsmall : (2*C/c^2)/g ≤ ε := (div_le_iff₀ hg).mpr (by
    have hh := (div_le_iff₀ hε).mp hgrow
    simpa only [mul_comm] using hh)
  calc _ ≤ ∑ n ∈ squareTargets k,R^2*(F n)^2 := sum_le_sum hpt
       _ = R^2*(∑ n ∈ squareTargets k,(F n)^2) := (mul_sum ..).symm
       _ ≤ R^2*(2*(C*(k:ℝ)^5/g^5)) := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
       _ = ((2*C/c^2)/g)*k := by dsimp only [R]; field_simp
       _ ≤ ε*k := mul_le_mul_of_nonneg_right hsmall hkr.le
       _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hε.le

/-- On a contour at polynomial height the character logarithmic derivative has
a uniform cubic-log bound down to a line giving an arbitrary logarithmic saving. -/
private theorem shifted_prime_strip (A K : ℕ) : ∃ C T : ℝ, 0<C ∧ 0<T ∧
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ (Real.log X)^K →
    ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ), T ≤ |t| → |t| ≤ X^2 →
    1-V1l.V2j A X ≤ σ → σ ≤ 1+1/Real.log X →
    χ.LFunction ((σ:ℂ)+Complex.I*(t:ℂ)) ≠ 0 ∧
    ‖deriv χ.LFunction ((σ:ℂ)+Complex.I*(t:ℂ))/χ.LFunction ((σ:ℂ)+Complex.I*(t:ℂ))‖ ≤
      C*(Real.log X)^3 := by
  obtain ⟨c,B,T,hc,hB,hT,hstrip⟩ := OAI.Vg.V1bc
  obtain ⟨X₁,hleft⟩ := GoldbachPolylogZeroFree.vk_width_polylog A K c hc
  obtain ⟨X₂,hright⟩ := GoldbachPolylogZeroFree.vk_width_polylog A K (1/16) (by norm_num)
  refine ⟨4*B*((K:ℝ)+5)^2,T,by positivity,hT,?_⟩
  filter_upwards [eventually_ge_atTop X₁,eventually_ge_atTop X₂,eventually_ge_atTop (2:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX₁ hX₂ hX hloglog hlog
  intro q _ hq χ t σ ht htX hσ hσ'
  let L := Real.log X
  let H := OAI.Vg.V96 (2*t)
  let W := OAI.Vg.Vcw q (2*t)
  have hL : 1 ≤ L := hlog
  have hLp := zero_lt_one.trans_le hL
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  obtain ⟨hH,hHX⟩ := Vjs.V1w7 X t hX htX
  change 1 ≤ H at hH
  change H ≤ 4*L at hHX
  have hW : 1 ≤ W := by
    change 1 ≤ 1+Real.log (q:ℝ)+Real.log H
    linarith only [Real.log_nonneg hq1,Real.log_nonneg hH]
  have hqlog : Real.log (q:ℝ) ≤ (K:ℝ)*L := calc
    _ ≤ Real.log (L^K) := Real.log_le_log (zero_lt_one.trans_le hq1) hq
    _ = (K:ℝ)*Real.log L := Real.log_pow _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self hLp.le) (Nat.cast_nonneg _)
  have hWtop : W ≤ ((K:ℝ)+5)*L := by
    change 1+Real.log (q:ℝ)+Real.log H ≤ _
    nlinarith only [hqlog,hHX,hL,Real.log_le_self (zero_le_one.trans hH)]
  have hgap := hleft X hX₁ (q:ℝ) H hq1 hq hH hHX
  change V1l.V2j A X ≤ c*OAI.Vg.V36 (2*t)/W at hgap
  have htiny := hright X hX₂ (q:ℝ) H hq1 hq hH hHX
  change V1l.V2j A X ≤ ((1/16)*OAI.Vg.V36 (2*t))/W at htiny
  have hR : 0 ≤ OAI.Vg.V36 (2*t) := Real.rpow_nonneg (zero_le_one.trans hH) _
  have hshort : 1/L ≤ V1l.V2j A X := by
    apply div_le_div_of_nonneg_right _ hLp.le
    change 1 ≤ 3*((A+14:ℕ):ℝ)*Real.log L
    have ha : (1:ℝ) ≤ (A+14:ℕ) := by exact_mod_cast (by omega : 1≤A+14)
    have hh := mul_le_mul ha (show 1 ≤ Real.log L from hloglog) (by norm_num : (0:ℝ)≤1)
      (Nat.cast_nonneg _)
    nlinarith only [hh]
  have hupper : σ ≤ 1+OAI.Vg.V36 (2*t)/16 := by
    have hshr := div_le_self (show 0 ≤ (1/16:ℝ)*OAI.Vg.V36 (2*t) by positivity) hW
    change σ ≤ 1+1/L at hσ'
    linarith only [hσ',hshort,htiny,hshr]
  obtain ⟨hne,hd⟩ := hstrip q χ t σ ht ((sub_le_sub_left hgap 1).trans hσ) hupper
  refine ⟨hne,hd.trans ?_⟩
  have hhpow : H^(2/3:ℝ) ≤ 4*L := (Real.rpow_le_self_of_one_le hH (by norm_num)).trans hHX
  calc B*W^2*H^(2/3:ℝ) ≤ B*(((K:ℝ)+5)*L)^2*(4*L) :=
         mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hW) hWtop 2) hB.le)
           hhpow (Real.rpow_nonneg (zero_le_one.trans hH) _) (by positivity)
       _ = _ := by dsimp [L]; ring

open OAI.LargePrimeGaps

private noncomputable def twistedPrimeCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  primeCoefficients χ n/(n:ℂ)^((t:ℂ)*Complex.I)

private theorem twisted_prime_term {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (twistedPrimeCoeff χ t) s n = LSeries.term (primeCoefficients χ) (s+(t:ℂ)*Complex.I) n := by
  by_cases h : n=0
  · simp [h]
  · have hn : (n:ℂ) ≠ 0 := by exact_mod_cast h
    rw [LSeries.term_of_ne_zero h,LSeries.term_of_ne_zero h,twistedPrimeCoeff,Complex.cpow_add _ _ hn]
    ring

private theorem twisted_prime_lseries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (twistedPrimeCoeff χ t) s ∧ LSeries (twistedPrimeCoeff χ t) s =
      -deriv χ.LFunction (s+(t:ℂ)*Complex.I)/χ.LFunction (s+(t:ℂ)*Complex.I) := by
  let z := s+(t:ℂ)*Complex.I
  have hz : 1 < z.re := by simpa [z] using hs
  constructor
  · exact (primeCoefficients_summable χ hz).congr (fun n => (twisted_prime_term χ t s n).symm)
  · have hh : LSeries (twistedPrimeCoeff χ t) s = LSeries (primeCoefficients χ) z :=
      tsum_congr (twisted_prime_term χ t s)
    rw [hh]
    have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz
    change LSeries (primeCoefficients χ) z = _ at h
    rw [←DirichletCharacter.LFunction_eq_LSeries χ hz,←DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hz] at h
    exact h

private noncomputable def twistedLogDerivative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (s : ℂ) := -deriv χ.LFunction (s+(t:ℂ)*Complex.I)/χ.LFunction (s+(t:ℂ)*Complex.I)

private noncomputable def contourPoint (σ v : ℝ) : ℂ := (σ:ℂ)+(v:ℂ)*Complex.I

private noncomputable def rieszIntegrand (x : ℝ) (D : ℂ → ℂ) (z : ℂ) : ℂ :=
  (x:ℂ)^z * (D z/(z*(z+1)))

private theorem twisted_riesz_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {x σ : ℝ} (hx : 0<x) (hσ : 1<σ) :
    rieszSum (twistedPrimeCoeff χ t) x = (1/(2*Real.pi):ℝ) •
      ∫ v : ℝ, rieszIntegrand x (twistedLogDerivative χ t) (contourPoint σ v) := by
  rw [←rieszSum_mellinInv hσ.le hx _ (twisted_prime_lseries χ t (s:=(σ:ℂ)) hσ).1]
  unfold mellinInv
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with v
  let z := contourPoint σ v
  have hz : 1 < z.re := by simpa [z,contourPoint] using hσ
  change ((1/x:ℝ):ℂ)^(-z) * (LSeries (twistedPrimeCoeff χ t) z/(z*(z+1))) = _
  rw [(twisted_prime_lseries χ t hz).2]
  have he : ((1/x:ℝ):ℂ)^(-z) = (x:ℂ)^z := by
    rw [one_div,Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg hx.le,Complex.cpow_neg,inv_inv]
  rw [he]
  rfl

private theorem right_line_character_bound : ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q],
    ∀ (χ : DirichletCharacter ℂ q) (t v σ : ℝ), 1<σ → σ≤2 →
    ‖twistedLogDerivative χ t (contourPoint σ v)‖ ≤ 1/(σ-1)+C := by
  obtain ⟨C,hC,hbound⟩ := OAI.Ostmann.Ved
  refine ⟨C,hC,?_⟩
  intro q _ χ t v σ hσ hσ2
  let z := contourPoint σ v
  let a (n : ℕ) := (ArithmeticFunction.vonMangoldt n:ℂ)
  have hz : 1 < z.re := by simpa [z,contourPoint] using hσ
  have ha : LSeriesSummable a (σ:ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt hσ
  have hχ := twisted_prime_lseries χ t hz
  have hdom (n : ℕ) : ‖LSeries.term (twistedPrimeCoeff χ t) z n‖ ≤
      ‖LSeries.term a (σ:ℂ) n‖ := by
    rw [twisted_prime_term]
    have hm := LSeries.norm_term_le (s:=z+(t:ℂ)*Complex.I) (f:=primeCoefficients χ) (g:=a) (n:=n)
      (show ‖primeCoefficients χ n‖ ≤ ‖a n‖ from by
        rw [primeCoefficients,norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    simpa only [LSeries.norm_term_eq,z,contourPoint,Complex.add_re,Complex.ofReal_re,
      Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero] using hm
  have hreal (n : ℕ) : ‖LSeries.term a (σ:ℂ) n‖ = (LSeries.term a (σ:ℂ) n).re := by
    by_cases h : n=0
    · simp [h]
    · unfold a
      rw [OAI.Vg.V14o σ n h,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
      exact abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hs : ‖LSeries (twistedPrimeCoeff χ t) z‖ ≤ (LSeries a (σ:ℂ)).re := calc
    _ ≤ ∑' n,‖LSeries.term (twistedPrimeCoeff χ t) z n‖ := norm_tsum_le_tsum_norm hχ.1.norm
    _ ≤ ∑' n,‖LSeries.term a (σ:ℂ) n‖ := hχ.1.norm.tsum_le_tsum hdom ha.norm
    _ = _ := by simp_rw [hreal]; exact (Complex.re_tsum ha).symm
  change ‖twistedLogDerivative χ t z‖ ≤ _
  rw [show twistedLogDerivative χ t z = LSeries (twistedPrimeCoeff χ t) z from hχ.2.symm]
  exact (hs.trans (Complex.re_le_norm _)).trans (hbound σ hσ hσ2)

private theorem contourPoint_re_im (σ v : ℝ) : (contourPoint σ v).re=σ ∧ (contourPoint σ v).im=v := by
  simp [contourPoint]

private theorem riesz_abs (x : ℝ) (hx : 0<x) (D : ℂ → ℂ) (z : ℂ) :
    ‖rieszIntegrand x D z‖ = x^z.re*(‖D z‖/(‖z‖*‖z+1‖)) := by
  rw [rieszIntegrand,norm_mul,norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]

private theorem riesz_abs_vertical {x σ v M : ℝ} (hx : 0<x) (hσ : 1/2 ≤ σ)
    (D : ℂ → ℂ) (hD : ‖D (contourPoint σ v)‖ ≤ M) :
    ‖rieszIntegrand x D (contourPoint σ v)‖ ≤ 2*x^σ*M := by
  let z := contourPoint σ v
  have hr := (contourPoint_re_im σ v).1
  have hz : 1/2 ≤ ‖z‖ := hσ.trans (hr ▸ Complex.re_le_norm z)
  have hz1 : 1 ≤ ‖z+1‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.one_re]
    change 1 ≤ (contourPoint σ v).re+1
    linarith only [hr,hσ]
  have hd : 1/2 ≤ ‖z‖*‖z+1‖ := by
    simpa only [mul_one] using mul_le_mul hz hz1 (by norm_num : (0:ℝ)≤1) (norm_nonneg _)
  have hm : 0 ≤ M := (norm_nonneg _).trans hD
  have hh : ‖D z‖/(‖z‖*‖z+1‖) ≤ 2*M := calc
    _ ≤ M/(1/2) := div_le_div₀ hm hD (by norm_num) hd
    _ = _ := by ring
  rw [riesz_abs x hx D,(contourPoint_re_im σ v).1]
  calc _ ≤ x^σ*(2*M) := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx.le _)
       _ = _ := by ring

private theorem riesz_abs_height {x σ v M : ℝ} (hx : 0<x) (hv : v≠0)
    (D : ℂ → ℂ) (hD : ‖D (contourPoint σ v)‖ ≤ M) :
    ‖rieszIntegrand x D (contourPoint σ v)‖ ≤ x^σ*M/v^2 := by
  let z := contourPoint σ v
  have hzi : z.im=v := (contourPoint_re_im σ v).2
  have hz : |v| ≤ ‖z‖ := hzi ▸ Complex.abs_im_le_norm z
  have hz1 : |v| ≤ ‖z+1‖ := by
    simpa only [Complex.add_im,Complex.one_im,add_zero,hzi] using Complex.abs_im_le_norm (z+1)
  have hd : v^2 ≤ ‖z‖*‖z+1‖ := by
    simpa only [←sq,sq_abs] using mul_le_mul hz hz1 (abs_nonneg _) (norm_nonneg _)
  have hh := div_le_div₀ ((norm_nonneg _).trans hD) hD (sq_pos_of_ne_zero hv) hd
  rw [riesz_abs x hx D,(contourPoint_re_im σ v).1,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx.le _)

private theorem rectangle_norm {F : ℂ → ℂ} {a b T : ℝ} (hab : a≤b) (hT : 0≤T)
    (hF : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ T → DifferentiableAt ℂ F z) :
    ‖∫ v in (-T)..T, F (contourPoint b v)‖ ≤
      ‖∫ v in (-T)..T, F (contourPoint a v)‖ +
      ‖∫ σ in a..b, F (contourPoint σ (-T))‖ + ‖∫ σ in a..b, F (contourPoint σ T)‖ := by
  let z := contourPoint a (-T)
  let w := contourPoint b T
  have hre := (contourPoint_re_im a (-T)).1
  have him := (contourPoint_re_im a (-T)).2
  have hre' := (contourPoint_re_im b T).1
  have him' := (contourPoint_re_im b T).2
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w (by
    intro u hu
    rw [Complex.mem_reProdIm] at hu
    change u.re ∈ Set.uIcc (contourPoint a (-T)).re (contourPoint b T).re ∧
      u.im ∈ Set.uIcc (contourPoint a (-T)).im (contourPoint b T).im at hu
    rw [hre,hre',him,him',Set.uIcc_of_le hab,Set.uIcc_of_le (by linarith : -T ≤ T)] at hu
    exact (hF u hu.1.1 hu.1.2 (abs_le.mpr hu.2)).differentiableWithinAt)
  dsimp only [z,w] at hrect
  rw [hre,hre',him,him'] at hrect
  let L := ∫ v in (-T)..T,F (contourPoint a v)
  let R := ∫ v in (-T)..T,F (contourPoint b v)
  let U := ∫ σ in a..b,F (contourPoint σ T)
  let B := ∫ σ in a..b,F (contourPoint σ (-T))
  change B-U+Complex.I*R-Complex.I*L=0 at hrect
  have he : Complex.I*R = (Complex.I*L-B)+U := by linear_combination hrect
  calc ‖R‖ = ‖Complex.I*R‖ := by rw [norm_mul,Complex.norm_I,one_mul]
       _ ≤ (‖Complex.I*L‖+‖B‖)+‖U‖ := he ▸ (norm_add_le _ _).trans
         (add_le_add (norm_sub_le _ _) le_rfl)
       _ = _ := by rw [norm_mul,Complex.norm_I,one_mul]

private theorem truncated_riesz_contour {x a b T M : ℝ} (hx : 1≤x) (ha : 1/2 ≤ a)
    (hab : a≤b) (hb : b≤2) (hT : 0<T) (D : ℂ → ℂ)
    (hD : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ T →
      DifferentiableAt ℂ D z ∧ ‖D z‖ ≤ M) :
    ‖∫ v in (-T)..T, rieszIntegrand x D (contourPoint b v)‖ ≤
      4*T*x^a*M+4*x^b*M/T^2 := by
  let F := rieszIntegrand x D
  have hx0 := zero_lt_one.trans_le hx
  have hle : -T ≤ T := by linarith
  have hM : 0≤M := (norm_nonneg (D (contourPoint a 0))).trans ((hD _
    (by simp [contourPoint]) (by simpa [contourPoint] using hab) (by simpa [contourPoint] using hT.le)).2)
  have hderiv z (hza : a≤z.re) (hzb : z.re≤b) (hzt : |z.im|≤T) : DifferentiableAt ℂ F z := by
    have hz : z≠0 := by intro he; rw [he,Complex.zero_re] at hza; linarith
    have hz1 : z+1≠0 := by intro he; have hh := congrArg Complex.re he; simp at hh; linarith
    have hx' : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    exact (differentiableAt_id.const_cpow (.inl hx')).mul ((hD z hza hzb hzt).1.div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hz hz1))
  have hleft : ‖∫ v in (-T)..T,F (contourPoint a v)‖ ≤ 4*T*x^a*M := calc
    _ ≤ (2*x^a*M)*|T-(-T)| := intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv => by
      rw [Set.uIoc_of_le hle] at hv
      apply riesz_abs_vertical hx0 ha
      exact (hD _ (by simp [contourPoint]) (by simpa [contourPoint] using hab) (by
        rw [(contourPoint_re_im a v).2]; exact abs_le.mpr ⟨hv.1.le,hv.2⟩)).2)
    _ = _ := by rw [abs_of_nonneg (by linarith : 0≤T-(-T))]; ring
  have hside v (hv : |v|=T) : ‖∫ σ in a..b,F (contourPoint σ v)‖ ≤ 2*x^b*M/T^2 := by
    have hv0 : v≠0 := fun h => by simp [h] at hv; linarith
    have hv2 : v^2=T^2 := by rw [←hv,sq_abs]
    have hmax σ (hσ : σ ∈ Set.uIoc a b) : ‖F (contourPoint σ v)‖ ≤ x^b*M/T^2 := by
      rw [Set.uIoc_of_le hab] at hσ
      have hh := riesz_abs_height hx0 hv0 D ((hD (contourPoint σ v)
        (by simpa [contourPoint] using hσ.1.le) (by simpa [contourPoint] using hσ.2)
        (by rw [(contourPoint_re_im σ v).2,hv])).2)
      rw [hv2] at hh
      exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hx hσ.2) hM) (sq_nonneg T))
    calc _ ≤ (x^b*M/T^2)*|b-a| := intervalIntegral.norm_integral_le_of_norm_le_const hmax
         _ ≤ (x^b*M/T^2)*2 := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith)
           (by positivity)
         _ = _ := by ring
  have hnorm := rectangle_norm hab hT.le hderiv
  have h₁ := hside (-T) (by simp [abs_of_pos hT])
  have h₂ := hside T (abs_of_pos hT)
  exact hnorm.trans ((add_le_add (add_le_add hleft h₁) h₂).trans_eq (by ring))

private theorem one_tail_bound {T Q : ℝ} (hT : 0<T) (f : ℝ → ℂ)
    (h : ∀ v : ℝ, T<v → ‖f v‖ ≤ Q/v^2) :
    ‖∫ v in Set.Ioi T, f v‖ ≤ Q/T := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hT
  calc _ ≤ ∫ v in Set.Ioi T, Q*v^(-2:ℝ) := by
         apply MeasureTheory.norm_integral_le_of_norm_le (hi.const_mul Q)
         filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
         have hv0 : 0<v := hT.trans hv
         simpa only [Real.rpow_neg hv0.le,Real.rpow_two,div_eq_mul_inv] using h v hv
       _ = _ := by
         rw [MeasureTheory.integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hT]
         norm_num [Real.rpow_neg_one,div_eq_mul_inv]

private theorem two_tail_bound {T Q : ℝ} (hT : 0<T) (f : ℝ → ℂ) (hi : MeasureTheory.Integrable f)
    (h : ∀ v : ℝ, T ≤ |v| → ‖f v‖ ≤ Q/v^2) :
    ‖∫ v : ℝ,f v‖ ≤ ‖∫ v in (-T)..T,f v‖+2*Q/T := by
  have hplus := one_tail_bound hT f (fun v hv => h v (by rw [abs_of_pos (hT.trans hv)]; exact hv.le))
  have hminus := one_tail_bound hT (fun v => f (-v)) (fun v hv => by
    simpa only [neg_sq] using h (-v) (by rw [abs_neg,abs_of_pos (hT.trans hv)]; exact hv.le))
  rw [integral_comp_neg_Ioi] at hminus
  have hsplit := MeasureTheory.integral_add_compl (s:=Set.Iic (-T)) measurableSet_Iic hi
  rw [Set.compl_Iic] at hsplit
  have hmid := intervalIntegral.integral_interval_add_Ioi (a:= -T) (b:=T)
    (f:=f) hi.integrableOn hi.integrableOn
  rw [←hmid] at hsplit
  rw [←hsplit]
  calc _ ≤ ‖∫ v in Set.Iic (-T),f v‖+(‖∫ v in (-T)..T,f v‖+‖∫ v in Set.Ioi T,f v‖) :=
         (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
       _ ≤ Q/T+(‖∫ v in (-T)..T,f v‖+Q/T) := add_le_add hminus (add_le_add le_rfl hplus)
       _ = _ := by ring

private theorem riesz_vertical_integrable {x σ Q : ℝ} (hx : 0<x) (hσ : 1≤σ)
    (D : ℂ → ℂ) (hcont : Continuous (fun t => rieszIntegrand x D (contourPoint σ t)))
    (hD : ∀ t, ‖D (contourPoint σ t)‖ ≤ Q) :
    MeasureTheory.Integrable (fun t => rieszIntegrand x D (contourPoint σ t)) := by
  have hQ := (norm_nonneg _).trans (hD 0)
  apply (integrable_inv_one_add_sq.const_mul (4*x^σ*Q)).mono' hcont.aestronglyMeasurable
  filter_upwards [] with t
  have hd : 0 < 1+t^2 := by positivity
  rw [←div_eq_mul_inv,le_div_iff₀ hd]
  have hw : 0 ≤ x^σ*Q := mul_nonneg (Real.rpow_nonneg hx.le _) hQ
  by_cases ht : t^2 ≤ 1
  · have h := riesz_abs_vertical hx (by linarith : 1/2≤σ) D (hD t)
    calc _ ≤ (2*x^σ*Q)*2 := mul_le_mul h (by linarith) hd.le (by positivity)
         _ = _ := by ring
  · have htpos : 0<t^2 := by linarith
    have hv : t≠0 := by intro he; rw [he] at ht; norm_num at ht
    have hh := (le_div_iff₀ htpos).mp (riesz_abs_height hx hv D (hD t))
    have hnorm := norm_nonneg (rieszIntegrand x D (contourPoint σ t))
    have hle : 1+t^2 ≤ 2*t^2 := by linarith
    calc _ ≤ ‖rieszIntegrand x D (contourPoint σ t)‖*(2*t^2) := mul_le_mul_of_nonneg_left hle hnorm
         _ = 2*(‖rieszIntegrand x D (contourPoint σ t)‖*t^2) := by ring
         _ ≤ 2*(x^σ*Q) := mul_le_mul_of_nonneg_left hh (by norm_num)
         _ ≤ _ := by linarith only [hw]

private theorem twisted_log_diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ)
    (hp : z+(t:ℂ)*Complex.I ≠ 1) (hz : χ.LFunction (z+(t:ℂ)*Complex.I) ≠ 0) :
    DifferentiableAt ℂ (twistedLogDerivative χ t) z := by
  let u := z+(t:ℂ)*Complex.I
  have hu : AnalyticAt ℂ χ.LFunction u := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have he : ∀ᶠ y : ℂ in 𝓝 u, y ≠ 1 := isOpen_ne.mem_nhds hp
    filter_upwards [he] with y hy
    exact χ.differentiableAt_LFunction y (Or.inl hy)
  have hf : DifferentiableAt ℂ (fun v => -deriv χ.LFunction v/χ.LFunction v) u :=
    hu.deriv.differentiableAt.neg.div hu.differentiableAt hz
  exact hf.comp z (differentiableAt_id.add_const _)

private theorem twisted_riesz_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x b : ℝ} (hx0 : 0<x) (hb : 1<b) :
    Continuous (fun v => rieszIntegrand x (twistedLogDerivative χ t) (contourPoint b v)) := by
    rw [continuous_iff_continuousAt]
    intro v
    let z := contourPoint b v
    have hr : 1 < (z+(t:ℂ)*Complex.I).re := by simpa [z,contourPoint] using hb
    have hin : z+(t:ℂ)*Complex.I ≠ 1 := by intro h; rw [h,Complex.one_re] at hr; linarith
    have hDz := (twisted_log_diff χ t z hin (χ.LFunction_ne_zero_of_one_le_re (Or.inr hin) hr.le)).continuousAt
    have hzre := (contourPoint_re_im b v).1
    have hz : z ≠ 0 := by intro h; have hh := congrArg Complex.re h; change (contourPoint b v).re=0 at hh; linarith
    have hz1 : z+1 ≠ 0 := by intro h; have hh := congrArg Complex.re h; simp [z,contourPoint] at hh; linarith
    have hpt : ContinuousAt (contourPoint b) v := by unfold contourPoint; fun_prop
    have hF : ContinuousAt (rieszIntegrand x (twistedLogDerivative χ t)) z :=
      (continuousAt_const_cpow (Complex.ofReal_ne_zero.mpr hx0.ne')).mul
        (hDz.div (continuousAt_id.mul (continuousAt_id.add_const 1)) (mul_ne_zero hz hz1))
    exact ContinuousAt.comp (f:=contourPoint b) (g:=rieszIntegrand x (twistedLogDerivative χ t)) hF hpt

private theorem full_riesz_contour {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x a b T M Q : ℝ} (hx : 1≤x) (ha : 1/2≤a) (hab : a≤b) (hb : 1<b) (hb2 : b≤2)
    (hT : 0<T) (hrect : ∀ z : ℂ, a≤z.re → z.re≤b → |z.im|≤T →
      DifferentiableAt ℂ (twistedLogDerivative χ t) z ∧ ‖twistedLogDerivative χ t z‖ ≤ M)
    (hright : ∀ v, ‖twistedLogDerivative χ t (contourPoint b v)‖ ≤ Q) :
    ‖rieszSum (twistedPrimeCoeff χ t) x‖ ≤
      4*T*x^a*M+4*x^b*M/T^2+2*(x^b*Q)/T := by
  let D := twistedLogDerivative χ t
  let f (v : ℝ) := rieszIntegrand x D (contourPoint b v)
  have hx0 := zero_lt_one.trans_le hx
  have hcont : Continuous f := twisted_riesz_continuous χ t hx0 hb
  have hi := riesz_vertical_integrable hx0 hb.le D hcont hright
  have htail := two_tail_bound hT f hi (fun v hv => riesz_abs_height hx0
    (by intro h; rw [h,abs_zero] at hv; linarith) D (hright v))
  have hrect' := truncated_riesz_contour hx ha hab hb2 hT D hrect
  rw [twisted_riesz_integral χ t hx0 hb,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hpi : (1:ℝ)/(2*Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  calc _ ≤ ‖∫ v : ℝ,f v‖ := mul_le_of_le_one_left (norm_nonneg _) hpi
       _ ≤ _ := htail.trans (add_le_add hrect' le_rfl)

private theorem absorb_log_power {L B : ℝ} (hL : 1≤L) (hB : 0≤B) {a b k : ℕ}
    (h : a+k≤b) : B*L^a/L^b ≤ B/L^k := by
  have hp := zero_lt_one.trans_le hL
  apply (div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)).mpr
  rw [mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL h) hB

/-- Uniform cancellation for smoothed prime sums twisted by a character and an imaginary power. -/
private theorem twisted_riesz_log_saving (A K : ℕ) : ∃ B : ℝ, 0<B ∧
    ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ (Real.log x)^K →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), 2*(Real.log x)^(A+6) ≤ |t| →
    |t| ≤ x^2/2 → ‖rieszSum (twistedPrimeCoeff χ t) x‖ ≤ B*x/(Real.log x)^A := by
  let J := A+6
  let D := A+J
  obtain ⟨C,T₀,hC,hT₀,hstrip⟩ := shifted_prime_strip D K
  obtain ⟨E,hE,hright⟩ := right_line_character_bound
  use 4*C+4*Real.exp 1*C+2*Real.exp 1*(1+E)
  refine ⟨by positivity,?_⟩
  filter_upwards [hstrip,V1l.Vgn D,Real.tendsto_log_atTop.eventually_ge_atTop T₀] with x hs hx hL₀
  obtain ⟨hx,hL,hδ,hδ2⟩ := hx
  let L := Real.log x
  let T := L^J
  let a := 1-V1l.V2j D x/3
  let b := 1+1/L
  change 1≤L at hL
  have hp := zero_lt_one.trans_le hL
  have hx0 := zero_lt_one.trans hx
  have hT : 0<T := pow_pos hp _
  have hLT : L≤T := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1≤J by dsimp [J]; omega)
  have hb : 1<b := by dsimp [b]; linarith [one_div_pos.mpr hp]
  have hb2 : b≤2 := by dsimp [b]; linarith [(div_le_one hp).mpr hL]
  have ha : 1/2≤a := by dsimp [a]; linarith
  have hab : a≤b := by dsimp [a]; linarith
  have hleft : x^a = x/L^(D+14) := by
    rw [show a=1+(-V1l.V2j D x/3) by dsimp [a]; ring,Real.rpow_add hx0,Real.rpow_one,V1l.V20i D hx]
    rfl
  have hrightpow : x^b=Real.exp 1*x := rpow_one_add_inv_log hx
  intro q _ hq χ t ht ht'
  change 2*T ≤ |t| at ht
  have hrect (z : ℂ) (hz : a≤z.re) (hz' : z.re≤b) (hv : |z.im|≤T) :
      DifferentiableAt ℂ (twistedLogDerivative χ t) z ∧ ‖twistedLogDerivative χ t z‖ ≤ C*L^3 := by
    have htri := abs_add_le (z.im+t) (-z.im)
    rw [show z.im+t+ -z.im=t by ring,abs_neg] at htri
    have hmin : T₀≤|z.im+t| := by linarith [hL₀.trans hLT]
    have hmax : |z.im+t|≤x^2 := by linarith [abs_add_le z.im t]
    have hleft' : 1-V1l.V2j D x ≤ z.re := by dsimp [a] at hz; linarith
    obtain ⟨hne,hnorm⟩ := hs q hq χ (z.im+t) z.re hmin hmax hleft' hz'
    have he : z+(t:ℂ)*Complex.I=(z.re:ℂ)+Complex.I*((z.im+t:ℝ):ℂ) := by
      apply Complex.ext <;> simp
    have hne1 : z+(t:ℂ)*Complex.I ≠ 1 := by
      intro heq
      have hi := congrArg Complex.im heq
      simp at hi
      rw [hi,abs_zero] at hmin
      linarith
    rw [←he] at hne hnorm
    refine ⟨twisted_log_diff χ t z hne1 hne,?_⟩
    simpa only [twistedLogDerivative,neg_div,norm_neg] using hnorm
  have hr (v : ℝ) : ‖twistedLogDerivative χ t (contourPoint b v)‖ ≤ (1+E)*L := by
    have hh := hright q χ t v b hb hb2
    have he : 1/(b-1)=L := by dsimp [b]; field_simp; ring
    rw [he] at hh
    nlinarith only [hh,mul_nonneg hE.le (sub_nonneg.mpr hL)]
  have h := full_riesz_contour χ t hx.le ha hab hb hb2 hT hrect hr
  rw [hleft,hrightpow] at h
  have h₁ : 4*T*(x/L^(D+14))*(C*L^3) ≤ 4*C*x/L^A := calc
    _ = (4*C*x)*L^(J+3)/L^(D+14) := by dsimp [T]; rw [pow_add L J 3]; ring
    _ ≤ _ := absorb_log_power hL (by positivity) (by dsimp [D]; omega)
  have h₂ : 4*(Real.exp 1*x)*(C*L^3)/T^2 ≤ 4*Real.exp 1*C*x/L^A := calc
    _ = (4*Real.exp 1*C*x)*L^3/L^(J*2) := by dsimp [T]; rw [pow_mul]; ring
    _ ≤ _ := absorb_log_power hL (by positivity) (by dsimp [J]; omega)
  have h₃ : 2*(Real.exp 1*x*((1+E)*L))/T ≤ 2*Real.exp 1*(1+E)*x/L^A := calc
    _ = (2*Real.exp 1*(1+E)*x)*L^1/L^J := by dsimp [T]; rw [pow_one]; ring
    _ ≤ _ := absorb_log_power hL (by positivity) (by dsimp [J]; omega)
  change _ ≤ (4*C+4*Real.exp 1*C+2*Real.exp 1*(1+E))*x/L^A
  exact h.trans (((add_le_add (add_le_add h₁ h₂) h₃)).trans_eq (by ring))

private theorem twisted_coeff_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {n : ℕ} (hn : 0<n) : ‖twistedPrimeCoeff χ t n‖ ≤ Real.log n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [twistedPrimeCoeff,norm_div,←Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hn']
  simpa using primeCoefficients_norm_le χ n

/-- Removing the triangular weight preserves arbitrary logarithmic savings for the sharp sum. -/
private theorem twisted_mangoldt_log_saving (A K : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ (Real.log x)^K →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), 2*(Real.log (2*x))^(2*A+12) ≤ |t| →
    |t| ≤ x^2/2 → ‖∑ n ∈ Ioc 0 ⌊x⌋₊,twistedPrimeCoeff χ t n‖ ≤ C*x/(Real.log x)^A := by
  let S := 2*A+6
  let J := A+2
  obtain ⟨B,hB,hs⟩ := twisted_riesz_log_saving S K
  obtain ⟨x₀,hs⟩ := eventually_atTop.mp hs
  refine ⟨8*B+4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_log_rpow_le_rpow (J:ℝ) (by norm_num : (0:ℝ)<1)] with x h₀ hx hL hg
  let L := Real.log x
  let h := x/L^J
  change 1≤L at hL
  have hLp := zero_lt_one.trans_le hL
  have hx0 : 0<x := by linarith
  have hh0 : 0<h := div_pos hx0 (pow_pos hLp J)
  have hhle : h≤x := div_le_self hx0.le (one_le_pow₀ hL)
  have hhone : 1≤h := (one_le_div (pow_pos hLp J)).mpr (by simpa [L] using hg)
  have h2log : Real.log (2*x) ≤ 2*L := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
    change Real.log 2+L≤2*L
    linarith
  intro q _ hq χ t ht ht'
  have hweight (y : ℝ) (hy : x≤y) (hy2 : y≤2*x) :
      ‖weightedPrefix (twistedPrimeCoeff χ t) y‖ ≤ 4*B*x^2/L^S := by
    have hyp := hx0.trans_le hy
    have hlog := Real.log_le_log hx0 hy
    have hyq := hq.trans (pow_le_pow_left₀ hLp.le hlog K)
    have hyt : 2*(Real.log y)^(S+6) ≤ |t| := by
      have hm := pow_le_pow_left₀ (hLp.le.trans hlog) (Real.log_le_log hyp hy2) (S+6)
      exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans (by simpa [S,Nat.add_assoc] using ht)
    have hhigh : |t|≤y^2/2 := ht'.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0.le hy 2) (by norm_num))
    have hr := hs y (h₀.trans hy) q hyq χ t hyt hhigh
    rw [weightedPrefix_eq_mul_rieszSum _ hyp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hyp]
    have hbound : B*y/(Real.log y)^S ≤ B*(2*x)/L^S :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy2 hB.le)
        (pow_pos hLp _) (pow_le_pow_left₀ hLp.le hlog _)
    calc _ ≤ (2*x)*(B*(2*x)/L^S) := mul_le_mul hy2 (hr.trans hbound) (norm_nonneg _) (by positivity)
         _ = _ := by ring
  have hcoeff n (hn : n∈Ioc ⌊x⌋₊ ⌊x+h⌋₊) : ‖twistedPrimeCoeff χ t n‖ ≤ 2*L := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hn
    have hn0 : 0<n := by omega
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
    have hnle := (Nat.le_floor_iff (show 0≤x+h by positivity)).mp hhi
    exact (twisted_coeff_bound χ t hn0).trans ((Real.log_le_log hnr (hnle.trans (by linarith))).trans h2log)
  have he := prefix_unsmoothing hx0.le hh0 (show 0≤2*L by positivity) (twistedPrimeCoeff χ t) 0 hcoeff
  simp only [zero_mul,zero_div,sub_zero,norm_zero,add_zero] at he
  have h₁ := hweight (x+h) (by linarith) (by linarith)
  have h₂ := hweight x le_rfl (by linarith)
  have hmain : (4*B*x^2/L^S+4*B*x^2/L^S)/h ≤ 8*B*x/L^A := calc
    _ = (8*B*x)*L^J/L^S := by dsimp [h]; field_simp; ring
    _ ≤ _ := absorb_log_power hL (by positivity) (by dsimp [S,J]; omega)
  have herror : (h+1)*(2*L) ≤ 4*x/L^A := calc
    _ ≤ (2*h)*(2*L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (4*x)*L^1/L^J := by dsimp [h]; rw [pow_one]; ring
    _ ≤ _ := absorb_log_power hL (by positivity) (by dsimp [J]; omega)
  change _ ≤ (8*B+4)*x/L^A
  exact he.trans ((add_le_add ((div_le_div_of_nonneg_right (add_le_add h₁ h₂) hh0.le).trans hmain)
    herror).trans_eq (by ring))

private noncomputable def twistedUnit {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  χ (n:ZMod q)/(n:ℂ)^((t:ℂ)*Complex.I)

private noncomputable def primeTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  (GoldbachMajorArc.primeWeight n:ℂ)*twistedUnit χ t n

private theorem twisted_unit_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 0<n) :
    ‖twistedUnit χ t n‖ ≤ 1 := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  rw [twistedUnit,norm_div,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simpa using χ.norm_le_one (n:ZMod q)

private theorem prime_power_twist_error {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {x : ℝ} (hx : 1≤x) :
    ‖(∑ n ∈ Ioc 0 ⌊x⌋₊,twistedPrimeCoeff χ t n)-(∑ n ∈ Ioc 0 ⌊x⌋₊,primeTwist χ t n)‖ ≤
      2*Real.sqrt x*Real.log x := by
  let d n := ArithmeticFunction.vonMangoldt n-GoldbachMajorArc.primeWeight n
  have hd n : 0≤d n := by
    by_cases hp : Nat.Prime n <;> simp [d,GoldbachMajorArc.primeWeight,hp,ArithmeticFunction.vonMangoldt_apply_prime]
  have he n : twistedPrimeCoeff χ t n-primeTwist χ t n = (d n:ℂ)*twistedUnit χ t n := by
    simp only [twistedPrimeCoeff,primeCoefficients,primeTwist,d,Complex.ofReal_sub,twistedUnit]
    ring
  rw [←sum_sub_distrib]
  simp_rw [he]
  calc _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊,‖(d n:ℂ)*twistedUnit χ t n‖ := norm_sum_le _ _
       _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊,d n := by
         apply sum_le_sum
         intro n hn
         rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd n)]
         exact mul_le_of_le_one_right (hd n) (twisted_unit_bound χ t (mem_Ioc.mp hn).1)
       _ = Chebyshev.psi x-Chebyshev.theta x := by
         simp [d,Chebyshev.psi,Chebyshev.theta,GoldbachMajorArc.primeWeight,sum_filter,sum_sub_distrib]
       _ ≤ _ := Chebyshev.psi_sub_theta_le hx

private theorem twisted_prime_weighted_saving (A K : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ (Real.log x)^K →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), 2*(Real.log (2*x))^(2*A+12) ≤ |t| →
    |t| ≤ x^2/2 → ‖∑ n ∈ Ioc 0 ⌊x⌋₊,primeTwist χ t n‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨B,hB,hb⟩ := twisted_mangoldt_log_saving A K
  refine ⟨B+2,by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop (1:ℝ),
    eventually_log_rpow_le_rpow ((A+1:ℕ):ℝ) (by norm_num : (0:ℝ)<1/2)] with x hh hx hlog
  have hLp := Real.log_pos hx
  have hx0 := zero_lt_one.trans hx
  have hlog' : (Real.log x)^(A+1) ≤ Real.sqrt x := by
    simpa only [Real.rpow_natCast,Real.sqrt_eq_rpow] using hlog
  have herr : 2*Real.sqrt x*Real.log x ≤ 2*x/(Real.log x)^A := by
    apply (le_div_iff₀ (pow_pos hLp _)).mpr
    calc _ = (2*Real.sqrt x)*(Real.log x)^(A+1) := by rw [pow_succ]; ring
         _ ≤ (2*Real.sqrt x)*Real.sqrt x := mul_le_mul_of_nonneg_left hlog' (by positivity)
         _ = 2*x := by rw [mul_assoc,Real.mul_self_sqrt hx0.le]
  intro q _ hq χ t ht ht'
  have hm := hh q hq χ t ht ht'
  have he := prime_power_twist_error χ t hx.le
  rw [norm_sub_rev] at he
  have ht₁ := norm_le_norm_add_norm_sub' (∑ n ∈ Ioc 0 ⌊x⌋₊,primeTwist χ t n)
    (∑ n ∈ Ioc 0 ⌊x⌋₊,twistedPrimeCoeff χ t n)
  exact ht₁.trans ((add_le_add hm (he.trans herr)).trans_eq (by ring))

private theorem abel_band_bound {a b : ℕ} (hab : a≤b) (w : ℕ → ℝ) (f : ℕ → ℂ)
    (hw : ∀ i ∈ Icc a b, 0≤w i) (hdec : ∀ i ∈ Ico a b, w (i+1)≤w i)
    {M : ℝ} (h : ∀ j ∈ Icc a b, ‖∑ i ∈ Icc a j,f i‖ ≤ M) :
    ‖∑ i ∈ Icc a b,(w i:ℂ)*f i‖ ≤ w a*M := by
  let v (i : ℕ) := if i≤b then w i else 0
  let d (i : ℕ) := v i - v (i+1)
  have hsum {i : ℕ} (hi : i≤b) : ∑ j ∈ Icc i b,d j = w i := by
    simpa only [neg_sub_neg,v,d,ite_eq_left hi,ite_eq_right (Nat.not_succ_le_self b),sub_zero]
      using Finset.sum_Icc_sub hi (fun j => -v j)
  have hpos i (hi : i∈Icc a b) : 0≤d i := by
    rw [show d i=w i-v (i+1) by simp only [d,v,ite_eq_left (mem_Icc.mp hi).2]]
    by_cases hn : i+1≤b
    · simp only [v,ite_eq_left hn]
      exact sub_nonneg.mpr (hdec i (mem_Ico.mpr ⟨(mem_Icc.mp hi).1,by omega⟩))
    · simpa [v,hn] using hw i hi
  have expand j (hj : j∈Icc a b) : (∑ i ∈ Icc a j,f i) =
      ∑ i ∈ Icc a b,if i≤j then f i else 0 := by
    rw [←sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_Icc]
    have := (mem_Icc.mp hj).2
    omega
  have contract i (hi : i∈Icc a b) :
      (∑ j ∈ Icc a b,(d j:ℂ)*(if i≤j then f i else 0)) = (w i:ℂ)*f i := by
    simp_rw [mul_ite,mul_zero]
    rw [←sum_filter,←sum_mul]
    have hset : (Icc a b).filter (fun j => i≤j) = Icc i b := by
      ext j
      simp only [mem_filter,mem_Icc]
      have := (mem_Icc.mp hi).1
      omega
    rw [hset,←Complex.ofReal_sum,hsum (mem_Icc.mp hi).2]
  have he : (∑ j ∈ Icc a b,(d j:ℂ)*(∑ i ∈ Icc a j,f i)) = ∑ i ∈ Icc a b,(w i:ℂ)*f i := calc
    _ = ∑ j ∈ Icc a b,∑ i ∈ Icc a b,(d j:ℂ)*(if i≤j then f i else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [expand j hj,mul_sum]
    _ = ∑ i ∈ Icc a b,∑ j ∈ Icc a b,(d j:ℂ)*(if i≤j then f i else 0) := sum_comm
    _ = _ := sum_congr rfl contract
  rw [←he]
  calc _ ≤ ∑ j ∈ Icc a b,‖(d j:ℂ)*(∑ i ∈ Icc a j,f i)‖ := norm_sum_le _ _
       _ ≤ ∑ j ∈ Icc a b,d j*M := by
         apply sum_le_sum
         intro j hj
         rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos j hj)]
         exact mul_le_mul_of_nonneg_left (h j hj) (hpos j hj)
       _ = _ := by rw [←sum_mul,hsum hab]

/-- Prime polynomials on arbitrary subintervals of a dyadic band, including decreasing real weights. -/
private theorem twisted_dyadic_prime_saving (A K : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ P : ℕ in atTop, ∀ Q : ℕ, P≤Q → Q≤2*P → ∀ (q : ℕ) [NeZero q],
    (q:ℝ)≤(Real.log P)^K → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
    2*(Real.log (4*P))^(2*A+12) ≤ |t| → |t|≤(P:ℝ)^2/2 →
    ∀ w : ℕ → ℝ, (∀ i, 0≤w i) → AntitoneOn w (Set.Ici P) →
    ‖∑ i ∈ (Ioc P Q).filter Nat.Prime,(w i:ℂ)*twistedUnit χ t i‖ ≤ w P*(C*P/(Real.log P)^A) := by
  obtain ⟨B,hB,hs⟩ := twisted_prime_weighted_saving A K
  obtain ⟨x₀,hs⟩ := eventually_atTop.mp hs
  refine ⟨4*B,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x₀,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with P h₀ hL hP
  let L := Real.log P
  have hpr : 0<(P:ℝ) := by exact_mod_cast (by omega : 0<P)
  change 1≤L at hL
  have hLp := zero_lt_one.trans_le hL
  intro Q hPQ hQ q _ hq χ t ht ht' w hwp hw
  by_cases hEq : Q=P
  · subst Q
    simp only [Ioc_self,filter_empty,sum_empty,norm_zero]
    exact mul_nonneg (hwp P) (by positivity)
  have hPQ' : P+1≤Q := by omega
  let f := primeTwist χ t
  let g (i : ℕ) := w i/Real.log i
  have hseg (j : ℕ) (hj : P≤j) (hj' : j≤Q) : ‖∑ n ∈ Ioc 0 j,f n‖ ≤ 2*B*P/L^A := by
    have hy : (P:ℝ)≤j := by exact_mod_cast hj
    have hy2 : (j:ℝ)≤2*(P:ℝ) := by exact_mod_cast hj'.trans hQ
    have hyp := hpr.trans_le hy
    have hlog := Real.log_le_log hpr hy
    have hyq := hq.trans (pow_le_pow_left₀ hLp.le hlog K)
    have hlog2 : 0≤Real.log (2*(j:ℝ)) := Real.log_nonneg (by linarith [show (2:ℝ)≤P by exact_mod_cast hP])
    have hyt : 2*(Real.log (2*j))^(2*A+12)≤|t| :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2 (Real.log_le_log (by positivity)
        (show 2*(j:ℝ)≤4*P by linarith)) _) (by norm_num)).trans ht
    have hyt' := ht'.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hpr.le hy 2) (by norm_num))
    have hb := hs j (h₀.trans hy) q hyq χ t hyt hyt'
    rw [Nat.floor_natCast] at hb
    change ‖∑ n ∈ Ioc 0 j,f n‖ ≤ _ at hb
    exact hb.trans ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy2 hB.le)
      (pow_pos hLp A) (pow_le_pow_left₀ hLp.le hlog A)).trans_eq (by ring))
  have hset (j : ℕ) : Icc (P+1) j = Ioc P j := by
    ext i
    simp only [mem_Icc,mem_Ioc]
    omega
  have hpart j (hj : j∈Icc (P+1) Q) : ‖∑ i ∈ Icc (P+1) j,f i‖ ≤ 4*B*P/L^A := by
    have hji := mem_Icc.mp hj
    have hjp : P≤j := by omega
    have he : (∑ i ∈ Ioc 0 j,f i)=(∑ i ∈ Ioc 0 P,f i)+(∑ i ∈ Ioc P j,f i) := by
      rw [←sum_union (Ioc_disjoint_Ioc_of_le le_rfl),Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hjp]
    rw [hset,show (∑ i ∈ Ioc P j,f i)=(∑ i ∈ Ioc 0 j,f i)-(∑ i ∈ Ioc 0 P,f i) by rw [he]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add (hseg j hjp hji.2) (hseg P le_rfl hPQ)).trans_eq (by ring))
  have hgpos i (hi : i∈Icc (P+1) Q) : 0≤g i := by
    have hi' : (P:ℝ) ≤ i := by exact_mod_cast (show P ≤ i by have := (mem_Icc.mp hi).1; omega)
    exact div_nonneg (hwp _) (hLp.le.trans (Real.log_le_log hpr hi'))
  have hgdec i (hi : i∈Ico (P+1) Q) : g (i+1)≤g i := by
    have hip : P ≤ i := by have := (mem_Ico.mp hi).1; omega
    have hir : (P:ℝ) ≤ i := by exact_mod_cast hip
    have hlog := Real.log_le_log hpr hir
    exact div_le_div₀ (hwp _) (hw hip (by change P ≤ i+1; omega) (Nat.le_succ i)) (hLp.trans_le hlog)
      (Real.log_le_log (hpr.trans_le hir) (by exact_mod_cast Nat.le_succ i))
  have hab := abel_band_bound hPQ' g f hgpos hgdec hpart
  have heq : (∑ i ∈ Icc (P+1) Q,(g i:ℂ)*f i) =
      ∑ i ∈ (Ioc P Q).filter Nat.Prime,(w i:ℂ)*twistedUnit χ t i := by
    rw [hset,sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases hp : i.Prime
    · have hlog := Real.log_pos (show (1:ℝ) < i by exact_mod_cast hp.one_lt)
      simp only [g,f,primeTwist,GoldbachMajorArc.primeWeight,ite_eq_left hp,←mul_assoc,←Complex.ofReal_mul,
        div_mul_cancel₀ _ hlog.ne']
    · simp [f,primeTwist,GoldbachMajorArc.primeWeight,hp]
  have h₁ : g (P+1)≤w P := by
    have hpr' : (P:ℝ)≤(P+1:ℕ) := by exact_mod_cast Nat.le_succ P
    exact (div_le_self (hwp _) (hL.trans (Real.log_le_log hpr hpr'))).trans
      (hw (le_refl P) (Nat.le_succ _) (Nat.le_succ _))
  rw [←heq]
  exact hab.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))

private noncomputable def keptSet (m w : ℕ) :=
  (centralRough m).filter (fun u => u.Prime ∨ u.minFac≤w)

private def sumFiber (S : Finset ℕ) (n : ℕ) := (S ×ˢ S).filter (fun uv => uv.1+uv.2=n)

private theorem retained_fiber (s : ℝ) (n : ℕ) :
    retainedPairs s n = sumFiber (keptSet n (powerFloor n.sqrt s)) n := by
  ext ⟨u,v⟩
  simp only [retainedPairs,exactPairs,keptSet,sumFiber,mem_filter,mem_product]
  tauto

private theorem sumFiber_change (S T : Finset ℕ) (n : ℕ) :
    (sumFiber S n).card ≤ (sumFiber T n).card+2*(S \ T).card := by
  let D := S \ T
  let L := D.image (fun u => (u,n-u))
  let R := D.image (fun u => (n-u,u))
  have hcover : sumFiber S n \ sumFiber T n ⊆ L ∪ R := by
    rintro ⟨u,v⟩ h
    obtain ⟨hi,ho⟩ := mem_sdiff.mp h
    obtain ⟨⟨hu,hv⟩,he⟩ := (show (u∈S ∧ v∈S) ∧ u+v=n by simpa [sumFiber] using hi)
    by_cases h₁ : u∈T
    · have h₂ : v∉T := fun h' => ho (mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h'⟩,he⟩)
      exact mem_union_right _ (mem_image.mpr ⟨v,mem_sdiff.mpr ⟨hv,h₂⟩,by congr 1; omega⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,h₁⟩,by congr 1; omega⟩)
  have h₁ := (card_le_card hcover).trans (card_union_le L R)
  have h₂ : L.card≤D.card := card_image_le
  have h₃ : R.card≤D.card := card_image_le
  have h₄ := le_card_sdiff (sumFiber T n) (sumFiber S n)
  change _ ≤ _+2*D.card
  omega

private theorem center_sdiff_block {k m n : ℕ} (hm : m∈squareTargets k) (hn : n∈squareTargets k) :
    (center m \ center n).card ≤ 2*k := by
  obtain ⟨hm₁,hm₂⟩ := mem_Ico.mp (mem_filter.mp hm).1
  obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
  rw [show (k+1)^2=k^2+2*k+1 by ring] at hm₂ hn₂
  rcases le_total m n with h|h
  · have he : center m \ center n ⊆ Ico ((m+2)/3) ((n+2)/3) := by
      intro u hu
      simp only [Finset.mem_sdiff,center,mem_Icc,mem_Ico] at hu ⊢
      omega
    have hcard := card_le_card he
    rw [Nat.card_Ico] at hcard
    omega
  · have he : center m \ center n ⊆ Ioc (2*n/3) (2*m/3) := by
      intro u hu
      simp only [Finset.mem_sdiff,center,mem_Icc,mem_Ioc] at hu ⊢
      omega
    have hcard := card_le_card he
    rw [Nat.card_Ioc] at hcard
    omega

private theorem kept_sdiff_block {k m n : ℕ} (hk : 2≤k) (hm : m∈squareTargets k) (hn : n∈squareTargets k)
    (w : ℕ) : (keptSet m w \ keptSet n w).card ≤ 2*k+(k+1)^2/(cutoff (k^2)+1) := by
  let z := cutoff (k^2)
  let U := positiveMultiples ((k+1)^2) (z+1)
  have hcm := block_cutoff m
  have hcn := block_cutoff n
  rw [blockStart,←(mem_squareTargets.mp hm).1] at hcm
  rw [blockStart,←(mem_squareTargets.mp hn).1] at hcn
  have hgeom := mem_Ico.mp (mem_filter.mp hm).1
  have hcover : keptSet m w \ keptSet n w ⊆ (center m \ center n) ∪ U := by
    intro u hu
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hu
    obtain ⟨hr,hw⟩ := mem_filter.mp hi
    obtain ⟨hc,hrough⟩ := mem_filter.mp hr
    by_cases hcn' : u∈center n
    · have hbad : ¬ cutoff n < u.minFac := fun h' => ho (mem_filter.mpr ⟨mem_filter.mpr ⟨hcn',h'⟩,hw⟩)
      have he : u.minFac=z+1 := by dsimp [z]; omega
      have hp : z+1 ∣ u := he ▸ Nat.minFac_dvd u
      have hm4 : 4 ≤ m := (Nat.pow_le_pow_left hk 2).trans hgeom.1
      obtain ⟨hl,hr⟩ := mem_Icc.mp hc
      change (m+2)/3≤u at hl
      change u≤2*m/3 at hr
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hp⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hc,hcn'⟩)
  have hU : U.card=(k+1)^2/(z+1) := Nat.card_multiples' _ _
  exact (card_le_card hcover).trans ((card_union_le _ _).trans
    (add_le_add (center_sdiff_block hm hn) hU.le))

open GoldbachBeaumontSampling (wave)

private theorem wave_orthogonal (i n : ℕ) :
    (∫ θ in (0:ℝ)..1, wave i θ*(starRingEnd ℂ) (wave n θ)) = if i=n then 1 else 0 := by
  let z : ℂ := (((i:ℤ)-(n:ℤ):ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)
  have he : (fun θ : ℝ => wave i θ*(starRingEnd ℂ) (wave n θ)) = fun θ : ℝ => Complex.exp (z*(θ:ℂ)) := by
    funext θ
    rw [GoldbachBeaumontSampling.wave_eq,conj_wave,←Complex.exp_add]
    apply congrArg Complex.exp
    dsimp [z]
    push_cast
    ring
  rw [he]
  by_cases h : i=n
  · subst n
    simp [z]
  · have hz : z≠0 := by
      have hd : ((i:ℤ)-(n:ℤ):ℤ) ≠ 0 := by omega
      exact mul_ne_zero (by exact_mod_cast hd) (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have hex : Complex.exp z=1 := Complex.exp_int_mul_two_pi_mul_I _
    rw [integral_exp_mul_complex hz]
    simp [hex,h]

private theorem set_squared_coefficient (S : Finset ℕ) (n : ℕ) :
    maskedCoeff Set.univ (fun θ => (∑ u ∈ S,wave u θ)^2) n = ((sumFiber S n).card:ℂ) := by
  let W (p : ℕ × ℕ) (θ : ℝ) := wave (p.1+p.2) θ*(starRingEnd ℂ) (wave n θ)
  have he θ : (∑ u ∈ S,wave u θ)^2*(starRingEnd ℂ) (wave n θ) = ∑ p ∈ S ×ˢ S,W p θ := by
    rw [sq,sum_mul_sum,sum_mul,Finset.sum_product]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    simp only [W,wave_add]
  have hi (p : ℕ × ℕ) (_ : p ∈ S ×ˢ S) :
      IntervalIntegrable (W p) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold W GoldbachBeaumontSampling.wave
    fun_prop
  simp only [maskedCoeff,Set.indicator_univ]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum hi]
  simp only [W,wave_orthogonal,←sum_filter]
  simp [sumFiber]

private theorem masked_partition (W : Set ℝ) (hW : MeasurableSet W) (P : ℝ → ℂ) (hP : Continuous P) (n : ℕ) :
    maskedCoeff W P n+maskedCoeff Wᶜ P n=maskedCoeff Set.univ P n := by
  let f (t : ℝ) := P t*(starRingEnd ℂ) (wave n t)
  have hf : Continuous f := by
    apply hP.mul
    unfold GoldbachBeaumontSampling.wave
    fun_prop
  have hi := hf.intervalIntegrable (μ:=MeasureTheory.volume) 0 1
  have h₁ : IntervalIntegrable (W.indicator f) MeasureTheory.volume 0 1 :=
    ⟨hi.1.indicator hW,hi.2.indicator hW⟩
  have h₂ : IntervalIntegrable (Wᶜ.indicator f) MeasureTheory.volume 0 1 :=
    ⟨hi.1.indicator hW.compl,hi.2.indicator hW.compl⟩
  change (∫ t in (0:ℝ)..1,W.indicator f t)+(∫ t in (0:ℝ)..1,Wᶜ.indicator f t)=_
  rw [←intervalIntegral.integral_add h₁ h₂]
  simp only [maskedCoeff,Set.indicator_univ]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t∈W <;> simp [ht,f]

private theorem retained_partition (k m w n : ℕ) :
    maskedCoeff (highRegion k) (fun θ => (retainedPoly m w θ)^2) n+
      maskedCoeff (highRegion k)ᶜ (fun θ => (retainedPoly m w θ)^2) n =
      ((sumFiber (keptSet m w) n).card:ℂ) := by
  have hP : Continuous (fun θ => (retainedPoly m w θ)^2) := by unfold retainedPoly E; fun_prop
  rw [masked_partition _ (high_measurable k) _ hP]
  have he θ : retainedPoly m w θ=∑ u ∈ keptSet m w,wave u θ := by
    apply sum_congr rfl
    intro u _
    rw [GoldbachBeaumontSampling.wave_eq,mul_comm θ (u:ℝ)]
    rfl
  simp_rw [he]
  exact set_squared_coefficient _ _

private theorem square_cutoff_change_bound {k : ℕ} (hk : 2≤k) :
    ((2*k+(k+1)^2/(cutoff (k^2)+1):ℕ):ℝ) ≤ 6*(k:ℝ)^(4/3:ℝ) := by
  have hr : 1≤(k:ℝ) := by exact_mod_cast (by omega : 1≤k)
  have hp := zero_lt_one.trans_le hr
  have hz : (k:ℝ)^(2/3:ℝ) < (cutoff (k^2)+1:ℕ) := by
    have h := Nat.lt_floor_add_one (((k^2:ℕ):ℝ)^(1/3:ℝ))
    change (((k^2:ℕ):ℝ)^(1/3:ℝ)) < (cutoff (k^2):ℝ)+1 at h
    rw [Nat.cast_pow,←Real.rpow_natCast_mul hp.le] at h
    convert h using 1 <;> push_cast <;> norm_num
  have hden := Real.rpow_pos_of_pos hp (2/3:ℝ)
  have hnum : ((k+1:ℕ):ℝ)^2 ≤ 4*(k:ℝ)^2 := by
    push_cast
    nlinarith only [sq_nonneg ((k:ℝ)-1),hr]
  have hdiv : (((k+1)^2/(cutoff (k^2)+1):ℕ):ℝ) ≤ 4*(k:ℝ)^(4/3:ℝ) := calc
    _ ≤ ((k+1:ℕ):ℝ)^2/((cutoff (k^2)+1:ℕ):ℝ) := by
      rw [←Nat.cast_pow]
      exact Nat.cast_div_le
    _ ≤ 4*(k:ℝ)^2/(k:ℝ)^(2/3:ℝ) := div_le_div₀ (by positivity) hnum hden hz.le
    _ = _ := by
      rw [show (4/3:ℝ)=2-2/3 by norm_num,Real.rpow_sub hp,Real.rpow_two]
      ring
  have hkpow : (k:ℝ)≤(k:ℝ)^(4/3:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1:ℝ)≤4/3)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hkpow,hdiv]

private theorem anchor_difference {k m n : ℕ} (hk : 2≤k) (hm : m∈squareTargets k) (hn : n∈squareTargets k)
    (w : ℕ) : |((sumFiber (keptSet m w) n).card:ℝ)-((sumFiber (keptSet n w) n).card:ℝ)| ≤
      12*(k:ℝ)^(4/3:ℝ) := by
  let A := (sumFiber (keptSet m w) n).card
  let B := (sumFiber (keptSet n w) n).card
  let d := 2*k+(k+1)^2/(cutoff (k^2)+1)
  have hle : A≤B+2*d := (sumFiber_change _ _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (kept_sdiff_block hk hm hn w)) B)
  have hge : B≤A+2*d := (sumFiber_change _ _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (kept_sdiff_block hk hn hm w)) A)
  have hle' : (A:ℝ) ≤ B+2*(d:ℝ) := by exact_mod_cast hle
  have hge' : (B:ℝ) ≤ A+2*(d:ℝ) := by exact_mod_cast hge
  have hd : (d:ℝ)≤6*(k:ℝ)^(4/3:ℝ) := square_cutoff_change_bound hk
  change |(A:ℝ)-B|≤_
  exact abs_le.mpr ⟨by linarith only [hge',hd],by linarith only [hle',hd]⟩

/-- A single even anchor represents the moving symmetric interval on the whole square block. -/
private theorem anchor_normalized (ε : ℝ) (hε : 0<ε) : ∀ᶠ k : ℕ in atTop,
    ∀ m ∈ squareTargets k, ∀ n ∈ squareTargets k, ∀ w : ℕ,
    |((sumFiber (keptSet m w) n).card:ℝ)-((sumFiber (keptSet n w) n).card:ℝ)| /
      volume n (cutoff n) ≤ ε := by
  obtain ⟨c,hc,hv⟩ := volume_floor
  have ht : Tendsto (fun k : ℕ => (12/c)*(k:ℝ)^(-(5/12):ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/12)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa using h.const_mul (12/c)
  filter_upwards [ht.eventually_lt_const hε,eventually_ge_atTop (8:ℕ)] with k he hk
  intro m hm n hn w
  obtain ⟨hkn,_⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hn64 : 64≤n := (Nat.pow_le_pow_left hk 2).trans hkn
  have hpr : 0<(k:ℝ) := by positivity
  have hV : c*(k:ℝ)^(7/4:ℝ)≤volume n (cutoff n) := by
    have hr := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(k:ℝ)^2)
      (show (k:ℝ)^2≤(n:ℝ) by exact_mod_cast hkn) (by norm_num : (0:ℝ)≤7/8)
    rw [←Real.rpow_natCast_mul hpr.le] at hr
    norm_num at hr
    exact (mul_le_mul_of_nonneg_left hr hc.le).trans (hv n hn64 (mem_filter.mp hn).2)
  calc _ ≤ (12*(k:ℝ)^(4/3:ℝ))/(c*(k:ℝ)^(7/4:ℝ)) :=
         div_le_div₀ (by positivity) (anchor_difference (by omega) hm hn w) (by positivity) hV
       _ = (12/c)*(k:ℝ)^(-(5/12):ℝ) := by
         rw [show (-(5/12):ℝ)=4/3-7/4 by norm_num,Real.rpow_sub hpr]
         ring
       _ ≤ ε := he.le

private noncomputable def lowRatio (k m n : ℕ) (s : ℝ) : ℂ :=
  maskedCoeff (highRegion k)ᶜ (fun θ => (retainedPoly m (powerFloor k s) θ)^2) n /
    (volume n (cutoff n):ℂ)

private theorem anchor_split_bound (k m n : ℕ) (hn : n∈squareTargets k) (s : ℝ) :
    ‖(diagonalRatio n:ℂ)-lowRatio k m n s‖ ≤
      (discardedPairs s n).card/volume n (cutoff n) +
      |((sumFiber (keptSet m (powerFloor k s)) n).card:ℝ)-
        ((sumFiber (keptSet n (powerFloor k s)) n).card:ℝ)|/volume n (cutoff n) +
      ‖maskedCoeff (highRegion k) (fun θ => (retainedPoly m (powerFloor k s) θ)^2) n‖/volume n (cutoff n) := by
  let w := powerFloor k s
  let V := volume n (cutoff n)
  let A := (sumFiber (keptSet m w) n).card
  let B := (sumFiber (keptSet n w) n).card
  let D := (discardedPairs s n).card
  let E₁ := maskedCoeff (highRegion k) (fun θ => (retainedPoly m w θ)^2) n
  let E₂ := maskedCoeff (highRegion k)ᶜ (fun θ => (retainedPoly m w θ)^2) n
  have hV : 0≤V := FareyBrun.mainTerm_nonneg _ _
  have he : E₂=(A:ℂ)-E₁ := by
    have h := retained_partition k m w n
    change E₁+E₂=(A:ℂ) at h
    rw [←h]
    ring
  have hr : (retainedPairs s n).card=B := by rw [retained_fiber,←(mem_squareTargets.mp hn).1]
  have hd := card_sdiff_add_card_eq_card (filter_subset _ _ : retainedPairs s n ⊆ exactPairs n)
  change D+(retainedPairs s n).card=(exactPairs n).card at hd
  rw [hr] at hd
  have htot : ((diagonalRatio n:ℝ):ℂ)-lowRatio k m n s =
      (D:ℂ)/(V:ℂ)+(((B:ℝ)-(A:ℝ):ℝ):ℂ)/(V:ℂ)+E₁/(V:ℂ) := by
    change (((((exactPairs n).card:ℝ)/V:ℝ):ℂ))-E₂/(V:ℂ)=_
    rw [←hd,he]
    push_cast
    ring
  rw [htot]
  change ‖(D:ℂ)/(V:ℂ)+(((B:ℝ)-(A:ℝ):ℝ):ℂ)/(V:ℂ)+E₁/(V:ℂ)‖ ≤
    (D:ℝ)/V+|(A:ℝ)-(B:ℝ)|/V+‖E₁‖/V
  calc _ ≤ (‖(D:ℂ)/(V:ℂ)‖+‖(((B:ℝ)-(A:ℝ):ℝ):ℂ)/(V:ℂ)‖)+‖E₁/(V:ℂ)‖ :=
         (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
       _ = _ := by simp only [norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hV,
         abs_sub_comm (B:ℝ) (A:ℝ)]

private theorem discarded_decreasing {s t : ℝ} (hst : s≤t) {k n : ℕ} (hk : 1≤k) (hn : n∈squareTargets k) :
    discardedPairs t n ⊆ discardedPairs s n := by
  have h₀ : 1≤(n.sqrt:ℝ) := by rw [←(mem_squareTargets.mp hn).1]; exact_mod_cast hk
  have hfloor : powerFloor n.sqrt s ≤ powerFloor n.sqrt t := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h₀ hst)
  have hsub : retainedPairs s n ⊆ retainedPairs t n := by
    intro uv hu
    obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨he,h₁.imp_right (fun h => h.trans hfloor),h₂.imp_right (fun h => h.trans hfloor)⟩
  exact sdiff_subset_sdiff_right _ hsub

/-- The normalized exact count is approximated in square mean by the actual small-denominator
Fourier coefficient, with one fixed polynomial on each square block. -/
private theorem low_approximates_diagonal (ε : ℝ) (hε : 0<ε) : ∃ s₀ : ℝ, 2/3<s₀ ∧ s₀<1 ∧
    ∀ s : ℝ, s₀ ≤ s → s<1 → ∀ᶠ k : ℕ in atTop, ∀ m ∈ squareTargets k,
      (∑ n ∈ squareTargets k, ‖(diagonalRatio n:ℂ)-lowRatio k m n s‖^2) ≤ ε*(squareTargets k).card := by
  let δ := ε/9
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨s₀,hs₀,hs₁,hdiscard⟩ := balanced_pairs_square_negligible δ hd
  refine ⟨s₀,hs₀,hs₁,?_⟩
  intro s hs hs'
  have hsu : 0<s := by linarith
  filter_upwards [hdiscard,anchor_normalized (Real.sqrt δ) (Real.sqrt_pos.mpr hd),
    retained_high_negligible hsu hs' δ hd,eventually_ge_atTop (1:ℕ)] with k hD ha hh hk
  intro m hm
  let F (n : ℕ) := ‖maskedCoeff (highRegion k) (fun θ => (retainedPoly m (powerFloor k s) θ)^2) n‖/
    volume n (cutoff n)
  let d (n : ℕ) : ℝ := (discardedPairs s₀ n).card/volume n (cutoff n)
  have hpt n (hn : n∈squareTargets k) : ‖(diagonalRatio n:ℂ)-lowRatio k m n s‖^2 ≤
      3*((d n)^2+δ+(F n)^2) := by
    have hV : 0≤volume n (cutoff n) := FareyBrun.mainTerm_nonneg _ _
    have hdis : (discardedPairs s n).card/volume n (cutoff n) ≤ d n :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (discarded_decreasing hs hk hn)) hV
    have hb := (anchor_split_bound k m n hn s).trans
      (add_le_add (add_le_add hdis (ha m hm n hn (powerFloor k s))) le_rfl)
    change ‖(diagonalRatio n:ℂ)-lowRatio k m n s‖ ≤ d n+Real.sqrt δ+F n at hb
    apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    nlinarith only [sq_nonneg (d n-Real.sqrt δ),sq_nonneg (d n-F n),sq_nonneg (Real.sqrt δ-F n),Real.sq_sqrt hd.le]
  calc _ ≤ ∑ n ∈ squareTargets k,3*((d n)^2+δ+(F n)^2) := sum_le_sum hpt
       _ = 3*((∑ n ∈ squareTargets k,(d n)^2)+(squareTargets k).card*δ+(∑ n ∈ squareTargets k,(F n)^2)) := by
         rw [←mul_sum]
         simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
       _ ≤ 3*((δ*(squareTargets k).card)+(squareTargets k).card*δ+δ*(squareTargets k).card) :=
         mul_le_mul_of_nonneg_left (add_le_add (add_le_add hD le_rfl) (hh m hm)) (by norm_num)
       _ = _ := by dsimp only [δ]; ring

private theorem square_triangle (D : Finset ℕ) (x y z : ℕ → ℂ) :
    (∑ n ∈ D,‖x n-z n‖^2) ≤ 2*((∑ n ∈ D,‖x n-y n‖^2)+(∑ n ∈ D,‖y n-z n‖^2)) := by
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro n _
  have h := norm_add_le (x n-y n) (y n-z n)
  rw [sub_add_sub_cancel] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith only [sq_nonneg (‖x n-y n‖-‖y n-z n‖)])

private def lowSquareCondition : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ s₀ : ℝ, 2/3<s₀ ∧ s₀<1 ∧ ∀ s : ℝ, s₀ ≤ s → s<1 →
    ∀ᶠ k : ℕ in atTop, ∀ m ∈ squareTargets k,
      (∑ n ∈ squareTargets k, ‖lowRatio k m n s-((buchstab^2:ℝ):ℂ)‖^2) ≤ ε*(squareTargets k).card

/-- The claimed variance is equivalent to the central-value estimate on the remaining Fourier cells. -/
private theorem frozen_iff_low_square : frozenStatement ↔ lowSquareCondition := by
  rw [frozen_iff_diagonal_centered,square_test]
  let d (n : ℕ) : ℂ := diagonalRatio n
  let b (_ : ℕ) : ℂ := (buchstab^2:ℝ)
  have heq (n : ℕ) : ‖d n-b n‖^2 = (diagonalRatio n-buchstab^2)^2 := by
    change ‖(diagonalRatio n:ℂ)-((buchstab^2:ℝ):ℂ)‖^2=_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  constructor
  · intro hf ε hε
    let δ := ε/4
    have hd : 0<δ := by dsimp [δ]; positivity
    obtain ⟨N,hN⟩ := hf δ hd
    obtain ⟨s₀,hslo,hshi,hclose⟩ := low_approximates_diagonal δ hd
    refine ⟨s₀,hslo,hshi,?_⟩
    intro s hs hs'
    filter_upwards [hclose s hs hs',eventually_ge_atTop N] with k hc hk
    intro m hm
    let f (n : ℕ) := lowRatio k m n s
    have h₁ : (∑ n ∈ squareTargets k,‖f n-d n‖^2) ≤ δ*(squareTargets k).card := by
      simpa only [f,d,norm_sub_rev (lowRatio k m _ s) _] using hc m hm
    have h₂ := hN k hk
    have h := square_triangle (squareTargets k) f d b
    simp_rw [heq] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)).trans_eq (by dsimp only [δ]; ring))
  · intro hlow ε hε
    let δ := ε/4
    have hd : 0<δ := by dsimp [δ]; positivity
    obtain ⟨s₀,_,hsa,hclose⟩ := low_approximates_diagonal δ hd
    obtain ⟨s₁,_,hsb,hmain⟩ := hlow δ hd
    let s := max s₀ s₁
    have hsu : s<1 := max_lt hsa hsb
    apply eventually_atTop.mp
    filter_upwards [hclose s (le_max_left _ _) hsu,hmain s (le_max_right _ _) hsu,
      eventually_ge_atTop (1:ℕ)] with k hc hM hk
    have hcard := targets_card_lower (k^2) (2*k)
    rw [targets_square] at hcard
    obtain ⟨m,hm⟩ := card_pos.mp (show 0<(squareTargets k).card by omega)
    let f (n : ℕ) := lowRatio k m n s
    have h := square_triangle (squareTargets k) d f b
    simp_rw [heq] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hc m hm) (hM m hm)) (by norm_num)).trans_eq
      (by dsimp only [δ]; ring))

private noncomputable def mellinPoly (N : ℕ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ Icc 1 N,c n/(n:ℂ)^((t:ℂ)*Complex.I)

private theorem mellin_poly_mean (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 1≤T) :
    (∫ t in -T..T, ‖mellinPoly N c t‖^2) ≤
      8*Real.pi*(Real.pi+1)*(T+N)*(∑ n ∈ Icc 1 N,‖c n‖^2) := by
  have h₁ : ShortAP.primitiveChars 1 = {1} := by
    ext χ
    have hχ : χ=1 := Subsingleton.elim _ _
    subst χ
    simp [ShortAP.primitiveChars,DirichletCharacter.isPrimitive_one_level_one]
    exact Subsingleton.elim _ _
  have h := ShortAP.hybrid_character_mean_square N 1 T (by decide) hT c
  have he n : (1:DirichletCharacter ℂ 1) (n:ZMod 1) = 1 := MulChar.one_apply (isUnit_of_subsingleton _)
  simpa only [Icc_self,sum_singleton,h₁,he,mul_one,Nat.cast_one,one_pow,one_mul,mellinPoly] using h

private theorem mellin_factor_cont (n : ℕ) (hn : 0<n) (c : ℂ) :
    Continuous (fun t : ℝ => c/(n:ℂ)^((t:ℂ)*Complex.I)) := by
  have hn' : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hp : Continuous (fun t : ℝ => (n:ℂ)^((t:ℂ)*Complex.I)) :=
    (Complex.continuous_ofReal.mul (continuous_const (y:=Complex.I))).const_cpow (Or.inl hn')
  exact continuous_const.div hp (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hn'))

private noncomputable def mellinPrimes {q : ℕ} (χ : DirichletCharacter ℂ q) (P Q : ℕ) (t : ℝ) :=
  ∑ p ∈ (Ioc P Q).filter Nat.Prime,twistedUnit χ t p

private theorem masked_product_mean (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (W : Set ℝ) (hW : MeasurableSet W) {T R : ℝ} (hT : 0≤T) (h : ∀ t ∈ Set.Icc (-T) T, t∈W → ‖F t‖≤R) :
    (∫ t in -T..T,W.indicator (fun u => ‖F u*G u‖^2) t) ≤ R^2*(∫ t in -T..T,‖G t‖^2) := by
  have hfull := ((hF.mul hG).norm.pow 2).intervalIntegrable (μ:=MeasureTheory.volume) (-T) T
  have hi : IntervalIntegrable (W.indicator (fun t => ‖F t*G t‖^2)) MeasureTheory.volume (-T) T :=
    ⟨hfull.1.indicator hW,hfull.2.indicator hW⟩
  have hr : IntervalIntegrable (fun t => R^2*‖G t‖^2) MeasureTheory.volume (-T) T :=
    ((continuous_const (y:=R^2)).mul (hG.norm.pow 2)).intervalIntegrable (-T) T
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith) hi hr
  intro t ht
  by_cases hw : t∈W
  · rw [Set.indicator_of_mem hw,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h t ht hw) 2) (sq_nonneg _)
  · rw [Set.indicator_of_notMem hw]
    positivity

/-- On medium Mellin frequencies a genuine short prime factor supplies the logarithmic saving.
The long factor may have arbitrary complex coefficients. -/
private theorem mellin_product_energy (A K : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ P : ℕ in atTop, ∀ Q : ℕ, P≤Q → Q≤2*P → ∀ (q : ℕ) [NeZero q],
    (q:ℝ)≤(Real.log P)^K → ∀ (χ : DirichletCharacter ℂ q) (N : ℕ) (c : ℕ → ℂ),
    ∀ T : ℝ, 1≤T → T≤(P:ℝ)^2/2 →
    (∫ t in -T..T, {u : ℝ | 2*(Real.log (4*P))^(2*A+12)≤|u|}.indicator
      (fun u => ‖mellinPrimes χ P Q u*mellinPoly N c u‖^2) t) ≤
      (C*P/(Real.log P)^A)^2*(8*Real.pi*(Real.pi+1)*(T+N)*(∑ n ∈ Icc 1 N,‖c n‖^2)) := by
  obtain ⟨C,hC,hs⟩ := twisted_dyadic_prime_saving A K
  refine ⟨C,hC,?_⟩
  filter_upwards [hs] with P hP
  intro Q hQ hQ' q _ hq χ N c T hT hT'
  let W := {u : ℝ | 2*(Real.log (4*P))^(2*A+12)≤|u|}
  let R := C*P/(Real.log P)^A
  have hW : MeasurableSet W := isClosed_le continuous_const continuous_abs |>.measurableSet
  have hS : Continuous (mellinPrimes χ P Q) :=
    continuous_finsetSum _ (fun p hp => mellin_factor_cont p (mem_filter.mp hp).2.pos _)
  have hL : Continuous (mellinPoly N c) :=
    continuous_finsetSum _ (fun n hn => mellin_factor_cont n (mem_Icc.mp hn).1 _)
  have hpt (t : ℝ) (ht : t∈Set.Icc (-T) T) (hw : t∈W) : ‖mellinPrimes χ P Q t‖≤R := by
    have ht' := (abs_le.mpr ht).trans hT'
    have h := hP Q hQ hQ' q hq χ t hw ht' (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)
    simpa only [mellinPrimes,Complex.ofReal_one,one_mul] using h
  have h := masked_product_mean (mellinPrimes χ P Q) (mellinPoly N c) hS hL W hW (zero_le_one.trans hT) hpt
  exact h.trans (mul_le_mul_of_nonneg_left (mellin_poly_mean N c hT) (sq_nonneg R))

private def primeRectangle (P Q L M : ℕ) :=
  (((Ioc P Q).filter Nat.Prime) ×ˢ ((Ioc L M).filter Nat.Prime)).image (fun v => v.1*v.2)

private theorem twist_multiplicative {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (u v : ℕ) :
    twistedUnit χ t (u*v)=twistedUnit χ t u*twistedUnit χ t v := by
  simp only [twistedUnit,Nat.cast_mul,map_mul,Complex.natCast_mul_natCast_cpow,mul_div_mul_comm]

private theorem ordered_prime_products (P Q L M : ℕ) (hQL : Q≤L) (f : ℕ → ℂ) :
    (∑ n ∈ primeRectangle P Q L M,f n)=
      ∑ p ∈ (Ioc P Q).filter Nat.Prime,∑ l ∈ (Ioc L M).filter Nat.Prime,f (p*l) := by
  let S := (Ioc P Q).filter Nat.Prime
  let T := (Ioc L M).filter Nat.Prime
  have hmin (v : ℕ × ℕ) (hv : v∈S ×ˢ T) : (v.1*v.2).minFac=v.1 := by
    obtain ⟨hp,hl⟩ := mem_product.mp hv
    exact least_ordered_factor (mem_filter.mp hp).2 (mem_filter.mp hl).2
      (((mem_Ioc.mp (mem_filter.mp hp).1).2.trans hQL).trans_lt (mem_Ioc.mp (mem_filter.mp hl).1).1)
  have hinj (x : ℕ × ℕ) (hx : x∈S ×ˢ T) (y : ℕ × ℕ) (hy : y∈S ×ˢ T)
      (he : x.1*x.2=y.1*y.2) : x=y := by
    have hfst := (hmin x hx).symm.trans ((congrArg Nat.minFac he).trans (hmin y hy))
    have hp := (mem_filter.mp (mem_product.mp hy).1).2
    rw [hfst] at he
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hp.pos he)
  change (∑ n ∈ (S ×ˢ T).image (fun v => v.1*v.2),f n)=_
  rw [sum_image hinj,Finset.sum_product]

private theorem rectangle_factorization {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (P Q L M : ℕ)
    (hQL : Q≤L) : (∑ n ∈ primeRectangle P Q L M,twistedUnit χ t n) =
      mellinPrimes χ P Q t*mellinPrimes χ L M t := by
  rw [ordered_prime_products P Q L M hQL]
  simp_rw [twist_multiplicative]
  exact (sum_mul_sum _ _ _ _).symm

private theorem mellin_band_as_poly {q : ℕ} (χ : DirichletCharacter ℂ q) (L M : ℕ) (t : ℝ) :
    mellinPrimes χ L M t = mellinPoly M (fun n => if n∈(Ioc L M).filter Nat.Prime then χ (n:ZMod q) else 0) t := by
  let T := (Ioc L M).filter Nat.Prime
  have hsubset : T ⊆ Icc 1 M := fun n hn => mem_Icc.mpr ⟨(mem_filter.mp hn).2.pos,
    (mem_Ioc.mp (mem_filter.mp hn).1).2⟩
  have hset : (Icc 1 M).filter (·∈T)=T := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨hsubset h,h⟩⟩
  change (∑ n ∈ T,twistedUnit χ t n) =
    ∑ n ∈ Icc 1 M,(if n∈T then χ (n:ZMod q) else 0)/(n:ℂ)^((t:ℂ)*Complex.I)
  simp_rw [ite_div,zero_div]
  rw [←sum_filter,hset]
  rfl

private theorem mellin_rectangle_energy (A K : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ P : ℕ in atTop, ∀ Q L M : ℕ, P≤Q → Q≤2*P → Q≤L → ∀ (q : ℕ) [NeZero q],
    (q:ℝ)≤(Real.log P)^K → ∀ (χ : DirichletCharacter ℂ q) (T : ℝ), 1≤T → T≤(P:ℝ)^2/2 →
    (∫ t in -T..T, {u : ℝ | 2*(Real.log (4*P))^(2*A+12)≤|u|}.indicator
      (fun u => ‖∑ n ∈ primeRectangle P Q L M,twistedUnit χ u n‖^2) t) ≤
      (C*P/(Real.log P)^A)^2*(8*Real.pi*(Real.pi+1)*(T+M)*M) := by
  obtain ⟨C,hC,hs⟩ := mellin_product_energy A K
  refine ⟨C,hC,?_⟩
  filter_upwards [hs] with P hP
  intro Q L M hPQ hQ hQL q _ hq χ T hT hT'
  let c (n : ℕ) := if n∈(Ioc L M).filter Nat.Prime then χ (n:ZMod q) else 0
  have hnorm : (∑ n ∈ Icc 1 M,‖c n‖^2)≤(M:ℝ) := calc
    _ ≤ ∑ n ∈ Icc 1 M,(1:ℝ) := by
      apply sum_le_sum
      intro n _
      have h : ‖c n‖≤1 := by dsimp only [c]; split_ifs <;> simp [χ.norm_le_one]
      simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by simp
  simp_rw [rectangle_factorization χ _ P Q L M hQL,mellin_band_as_poly χ L M]
  have h := hP Q hPQ hQ q hq χ M c T hT hT'
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (by positivity)) (sq_nonneg _))

private theorem low_cell_approximant {k j : ℕ} (hk : 0<k) (hj : j<k) (hj' : j∉highIndices k)
    (hR : 0<approximationBound (k^2)) :
    ∃ q a : ℕ, 0<q ∧ q≤denominatorCutoff (k^2) ∧ a≤q ∧ a.Coprime q ∧
      ∀ t ∈ Set.Icc ((j:ℝ)/k) (((j:ℝ)+1)/k),
      |t-(a:ℝ)/q| ≤ 1/((q:ℝ)*(approximationBound (k^2):ℝ))+1/k := by
  have hp : 0<(k:ℝ) := by exact_mod_cast hk
  have hα : (j:ℝ)/k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hj.le)⟩
  obtain ⟨q,a,hq,hqR,ha,hc,happ⟩ := endpoint_approximant _ hR _ hα
  have hqD : q≤denominatorCutoff (k^2) := by
    by_contra! h
    exact hj' (mem_filter.mpr ⟨mem_range.mpr hj,a,q,h,hqR,hc,happ⟩)
  refine ⟨q,a,hq,hqD,ha,hc,?_⟩
  intro t ht
  have hdiff : |t-(j:ℝ)/k|≤1/k := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rw [add_div] at ht
    linarith only [ht.2]
  calc _ ≤ |t-(j:ℝ)/k|+|(j:ℝ)/k-(a:ℝ)/q| := abs_sub_le _ _ _
       _ ≤ _ := (add_le_add hdiff happ).trans_eq (add_comm ..)

private noncomputable def localMellinSum (S : Finset ℕ) (c : ℕ → ℂ) (y T : ℝ) :=
  ∑ n ∈ S.filter (fun n : ℕ => y<(n:ℝ) ∧ (n:ℝ)≤y*Real.exp (1/T)),c n

private theorem mellin_window_bound (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 1≤T) :
    2*Real.pi*(∫ y in Set.Ioi (0:ℝ),y⁻¹*‖localMellinSum (Icc 1 N) c y T‖^2) ≤
      9*(∫ t : ℝ,(‖mellinPoly N c t‖/(T+|t|))^2) := by
  have hs (n : ℕ) (hn : n∈Icc 1 N) : 0<n := (mem_Icc.mp hn).1
  have h := ShortAP.multiplicative_window_frequency_bound (Icc 1 N) hs c hT
  let F (t : ℝ) (n : ℕ) := Complex.exp (((-t*Real.log n:ℝ):ℂ)*Complex.I)*c n
  change _ ≤ 9*(∫ t : ℝ,(‖∑ n ∈ Icc 1 N,F t n‖/(T+|t|))^2) at h
  have he t : mellinPoly N c t = ∑ n ∈ Icc 1 N,F t n := by
    apply sum_congr rfl
    intro n hn
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (hs n hn).ne'),div_eq_mul_inv,←Complex.exp_neg,mul_comm]
    unfold F
    congr 2
    push_cast
    ring
  simp_rw [he]
  exact h

/-- Physical short-window discrepancies for the actual semiprime rectangle against any comparison sequence. -/
private theorem rectangle_window_transfer {q : ℕ} (χ : DirichletCharacter ℂ q) (P Q L M N : ℕ)
    (hQL : Q≤L) (hN : Q*M≤N) (b : ℕ → ℂ) {T : ℝ} (hT : 1≤T) :
    2*Real.pi*(∫ y in Set.Ioi (0:ℝ),y⁻¹*‖localMellinSum (primeRectangle P Q L M)
      (fun n => χ (n:ZMod q)) y T-localMellinSum (Icc 1 N) b y T‖^2) ≤
      9*(∫ t : ℝ,(‖mellinPrimes χ P Q t*mellinPrimes χ L M t-mellinPoly N b t‖/(T+|t|))^2) := by
  let S := primeRectangle P Q L M
  let a (n : ℕ) := if n∈S then χ (n:ZMod q) else 0
  let c (n : ℕ) := a n-b n
  have hsub : S ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨⟨p,l⟩,hpl,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,hl⟩ := mem_product.mp hpl
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_filter.mp hp).2.pos (mem_filter.mp hl).2.pos,
      (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hp).1).2 (mem_Ioc.mp (mem_filter.mp hl).1).2).trans hN⟩
  have hset : (Icc 1 N).filter (·∈S)=S := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  have hphysical y : localMellinSum (Icc 1 N) c y T =
      localMellinSum S (fun n => χ (n:ZMod q)) y T-localMellinSum (Icc 1 N) b y T := by
    unfold localMellinSum
    simp only [c,a,sum_sub_distrib,←sum_filter]
    congr 2
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsub h.1,h.2⟩,h.1⟩⟩
  have hfreq t : mellinPoly N c t=mellinPrimes χ P Q t*mellinPrimes χ L M t-mellinPoly N b t := by
    rw [←rectangle_factorization χ t P Q L M hQL]
    simp only [mellinPoly,c,a,sub_div,sum_sub_distrib,ite_div,zero_div,←sum_filter,hset,twistedUnit]
    rfl
  have h := mellin_window_bound N c hT
  simp_rw [hphysical,hfreq] at h
  exact h

private theorem dyadic_kernel_arithmetic {R D N : ℝ} (hR : 0<R) (hD : 0≤D) (hN : 0≤N) (j : ℕ) :
    D*((2:ℝ)^(j+1)*R+N)/((2:ℝ)^j*R)^2 ≤ D*(2*R+N)/R^2*(1/2:ℝ)^j := by
  let v := (2:ℝ)^j
  have hv : 1≤v := one_le_pow₀ (by norm_num)
  have hvp := zero_lt_one.trans_le hv
  have hn : N≤N*v := le_mul_of_one_le_right hN hv
  have hi : (1/2:ℝ)^j = 1/v := by rw [one_div_pow]
  rw [hi,pow_succ]
  change D*(v*2*R+N)/(v*R)^2 ≤ _
  calc _ ≤ D*(v*(2*R+N))/(v*R)^2 := by
         apply div_le_div_of_nonneg_right _ (sq_nonneg _)
         apply mul_le_mul_of_nonneg_left _ hD
         nlinarith only [hn]
       _ = _ := by field_simp

/-- A linear mean-square estimate on the frequency variable gives an integrable quadratic tail. -/
private theorem positive_tail_from_mean (f g : ℝ → ℝ) {R D N : ℝ} (hR : 0<R) (hD : 0≤D) (hN : 0≤N)
    (hf : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b) (hp : ∀ t,0≤f t)
    (hg : MeasureTheory.Integrable g) (hdom : ∀ t, R≤t → g t≤f t/t^2)
    (hmean : ∀ u, R≤u → (∫ t in R..u,f t)≤D*(u+N)) :
    (∫ t in Set.Ioi R,g t) ≤ 2*(D*(2*R+N)/R^2) := by
  let y (j : ℕ) := (2:ℝ)^j*R
  let K := D*(2*R+N)/R^2
  have hK : 0≤K := by dsimp [K]; positivity
  have hRj j : R≤y j := le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
  have hstep j : y j≤y (j+1) := by
    dsimp only [y]
    apply mul_le_mul_of_nonneg_right _ hR.le
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have hslab j : (∫ t in y j..y (j+1),g t) ≤ K*(1/2:ℝ)^j := by
    let y₀ := y j
    let y₁ := y (j+1)
    have hy : 0<y₀ := hR.trans_le (hRj j)
    have hin : IntervalIntegrable (fun x => f x/y₀^2) MeasureTheory.volume y₀ y₁ := (hf y₀ y₁).div_const _
    have hpt t (ht : t∈Set.Icc y₀ y₁) : g t ≤ f t/y₀^2 :=
      (hdom t ((hRj j).trans ht.1)).trans (div_le_div_of_nonneg_left (hp t) (sq_pos_of_pos hy)
        (pow_le_pow_left₀ hy.le ht.1 2))
    have hmono := intervalIntegral.integral_mono_on (hstep j) hg.intervalIntegrable hin hpt
    rw [intervalIntegral.integral_div] at hmono
    have hpart : (∫ t in y₀..y₁,f t) ≤ ∫ t in R..y₁,f t :=
      intervalIntegral.integral_mono_interval (hRj j) (hstep j) le_rfl (Filter.Eventually.of_forall hp) (hf ..)
    exact hmono.trans ((div_le_div_of_nonneg_right (hpart.trans (hmean _ (hRj _))) (sq_nonneg y₀)).trans
      (dyadic_kernel_arithmetic hR hD hN j))
  have hlim : Tendsto y atTop atTop := Tendsto.atTop_mul_const hR
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  apply le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi R hg.integrableOn hlim)
  filter_upwards [] with j
  have he := intervalIntegral.sum_integral_adjacent_intervals (a:=y) (n:=j) (fun _ _ => hg.intervalIntegrable)
  have hz : y 0=R := by simp [y]
  rw [hz] at he
  rw [←he]
  calc _ ≤ ∑ i ∈ range j,K*(1/2:ℝ)^i := sum_le_sum (fun i _ => hslab i)
       _ = K*(∑ i ∈ range j,(1/2:ℝ)^i) := (mul_sum ..).symm
       _ ≤ K*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le j) hK
       _ = _ := mul_comm ..

private noncomputable def kernelEnergy (F : ℝ → ℂ) (T t : ℝ) := (‖F t‖/(T+|t|))^2

private theorem kernel_energy_integrable (F : ℝ → ℂ) (hF : Continuous F) {B T : ℝ}
    (hB : ∀ t, ‖F t‖≤B) (hT : 1≤T) : MeasureTheory.Integrable (kernelEnergy F T) := by
  have hp := zero_lt_one.trans_le hT
  have hc : Continuous (kernelEnergy F T) :=
    (hF.norm.div (continuous_const.add continuous_abs) (fun t => (add_pos_of_pos_of_nonneg hp (abs_nonneg t)).ne')).pow 2
  apply (integrable_inv_one_add_sq.const_mul (B^2)).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [kernelEnergy,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),div_pow,←div_eq_mul_inv]
  have hden : 1+t^2 ≤ (T+|t|)^2 := calc
    _ ≤ (1+|t|)^2 := by nlinarith only [abs_nonneg t,sq_abs t]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (add_le_add hT le_rfl) 2
  exact div_le_div₀ (sq_nonneg B) (pow_le_pow_left₀ (norm_nonneg _) (hB t) 2) (by positivity) hden

private theorem two_sided_kernel_tail (f g : ℝ → ℝ) {R D N : ℝ} (hR : 0<R) (hD : 0≤D) (hN : 0≤N)
    (hf : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b) (hp : ∀ t,0≤f t)
    (hg : MeasureTheory.Integrable g) (hdom : ∀ t, R≤|t| → g t≤f t/t^2)
    (hmean : ∀ u, R≤u → (∫ t in -u..u,f t)≤D*(u+N)) :
    (∫ t in {v : ℝ | R < |v|},g t) ≤ 4*(D*(2*R+N)/R^2) := by
  let B := D*(2*R+N)/R^2
  have htail : (∫ t in Set.Ioi R,g t)≤2*B := by
    apply positive_tail_from_mean f g hR hD hN hf hp hg
    · intro t ht
      exact hdom t (by rw [abs_of_pos (hR.trans_le ht)]; exact ht)
    · intro u hu
      exact (intervalIntegral.integral_mono_interval (by linarith : -u≤R) hu le_rfl
        (Filter.Eventually.of_forall hp) (hf ..)).trans (hmean u hu)
  have hneg : (∫ t in Set.Ioi R,g (-t))≤2*B := by
    apply positive_tail_from_mean (fun x => f (-x)) (fun x => g (-x)) hR hD hN
      (fun a b => by simpa only [neg_neg] using (IntervalIntegrable.iff_comp_neg).mp (hf (-a) (-b)))
      (fun t => hp (-t)) hg.comp_neg
    · intro t ht
      have h := hdom (-t) (by rw [abs_neg,abs_of_pos (hR.trans_le ht)]; exact ht)
      simpa only [neg_sq] using h
    · intro u hu
      rw [intervalIntegral.integral_comp_neg]
      exact (intervalIntegral.integral_mono_interval le_rfl (neg_le_neg hu) (by linarith : -R≤u)
        (Filter.Eventually.of_forall hp) (hf ..)).trans (hmean u hu)
  rw [integral_comp_neg_Ioi] at hneg
  have hs : {v : ℝ | R < |v|}=Set.Iio (-R) ∪ Set.Ioi R := by
    ext t
    change R < |t| ↔ t < -R ∨ R<t
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
      constructor
      · exact Or.inr
      · rintro (h|h) <;> linarith
    · rw [abs_of_nonpos ht]
      constructor
      · intro h; exact Or.inl (by linarith)
      · rintro (h|h) <;> linarith
  have hdj : Disjoint (Set.Iio (-R)) (Set.Ioi R) := Set.disjoint_left.mpr (fun _ ht ht' => by
    have h₁ := Set.mem_Iio.mp ht
    have h₂ := Set.mem_Ioi.mp ht'
    linarith)
  rw [hs,MeasureTheory.setIntegral_union hdj measurableSet_Ioi hg.integrableOn hg.integrableOn]
  rw [MeasureTheory.integral_Iic_eq_integral_Iio] at hneg
  exact (add_le_add hneg htail).trans_eq (by ring)

private theorem mellin_poly_continuous (N : ℕ) (c : ℕ → ℂ) : Continuous (mellinPoly N c) :=
  continuous_finsetSum _ (fun n hn => mellin_factor_cont n (mem_Icc.mp hn).1 _)

private theorem mellin_poly_bounded (N : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ‖mellinPoly N c t‖≤∑ n ∈ Icc 1 N,‖c n‖ := by
  apply (norm_sum_le ..).trans_eq
  apply sum_congr rfl
  intro n hn
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n from (mem_Icc.mp hn).1)
  rw [norm_div,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp

/-- Far Mellin frequencies, with the full infinite kernel and arbitrary Dirichlet coefficients. -/
private theorem mellin_poly_tail (N : ℕ) (c : ℕ → ℂ) {T R : ℝ} (hT : 1≤T) (hR : 1≤R) :
    (∫ t in {t : ℝ | R < |t|},kernelEnergy (mellinPoly N c) T t) ≤
      4*((8*Real.pi*(Real.pi+1)*(∑ n ∈ Icc 1 N,‖c n‖^2))*(2*R+N)/R^2) := by
  let F := mellinPoly N c
  let f (t : ℝ) := ‖F t‖^2
  have hp := mellin_poly_continuous N c
  have he := kernel_energy_integrable F hp (mellin_poly_bounded N c) hT
  apply two_sided_kernel_tail f (kernelEnergy F T) (zero_lt_one.trans_le hR) (by positivity) (by positivity)
    (fun a b => (hp.norm.pow 2).intervalIntegrable a b) (fun _ => sq_nonneg _) he
  · intro t ht
    have ha := zero_lt_one.trans_le (hR.trans ht)
    have hden := pow_le_pow_left₀ ha.le (show |t|≤T+|t| by linarith) 2
    rw [sq_abs] at hden
    have htp : 0<t^2 := by rw [←sq_abs]; positivity
    rw [kernelEnergy,div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) htp hden
  · intro u hu
    exact (mellin_poly_mean N c (hR.trans hu)).trans_eq (by ring)

private theorem cutoff_integral_constancy (f : ℝ → ℝ)
    (hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b)
    {R u : ℝ} (hR : 0≤R) (hu : R≤u) (hs : ∀ t, R≤|t| → f t=0) :
    (∫ t in -u..u,f t) = ∫ t in -R..R,f t := by
  have hl : (∫ t in -u..(-R),f t)=0 := by
    rw [←intervalIntegral.integral_zero (a:= -u) (b:= -R) (μ:=MeasureTheory.volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (neg_le_neg hu)] at ht
    exact hs t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  have hr : (∫ t in R..u,f t)=0 := by
    rw [←intervalIntegral.integral_zero (a:=R) (b:=u) (μ:=MeasureTheory.volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu] at ht
    exact hs t (by rw [abs_of_nonneg (hR.trans ht.1)]; exact ht.1)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi (-u) (-R)) (hi (-R) u),
    ←intervalIntegral.integral_add_adjacent_intervals (hi (-R) R) (hi R u),hl,hr,zero_add,add_zero]

private theorem kernel_total_from_mean (f g : ℝ → ℝ) {T D N : ℝ} (hT : 0<T) (hD : 0≤D) (hN : 0≤N)
    (hf : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b) (hp : ∀ t,0≤f t)
    (hg : MeasureTheory.Integrable g) (hdom : ∀ t, g t≤f t/(T+|t|)^2)
    (hmean : ∀ u, T≤u → (∫ t in -u..u,f t)≤D*(u+N)) :
    (∫ t : ℝ,g t) ≤ D*(9*T+5*N)/T^2 := by
  have htail := two_sided_kernel_tail f g hT hD hN hf hp hg (fun t ht => by
    have ha := hT.trans_le ht
    have hden := pow_le_pow_left₀ ha.le (show |t|≤T+|t| by linarith) 2
    have htp : 0<t^2 := by rw [←sq_abs]; positivity
    rw [sq_abs] at hden
    exact (hdom t).trans (div_le_div_of_nonneg_left (hp t) htp hden)) hmean
  have hmid : (∫ t in -T..T,g t) ≤ D*(T+N)/T^2 := by
    have hpt t : g t≤f t/T^2 := (hdom t).trans
      (div_le_div_of_nonneg_left (hp t) (sq_pos_of_pos hT)
        (pow_le_pow_left₀ hT.le (le_add_of_nonneg_right (abs_nonneg t)) 2))
    have h := intervalIntegral.integral_mono (by linarith : -T≤T) hg.intervalIntegrable ((hf _ _).div_const _) hpt
    rw [intervalIntegral.integral_div] at h
    exact h.trans (div_le_div_of_nonneg_right (hmean T le_rfl) (sq_nonneg _))
  have hcut : (Set.Icc (-T) T)ᶜ={v : ℝ | T < |v|} := by ext t; simp only [Set.mem_compl_iff,Set.mem_Icc,Set.mem_ofPred_eq,←abs_le,not_le]
  have hjoin := MeasureTheory.integral_add_compl (s:=Set.Icc (-T) T) measurableSet_Icc hg
  rw [hcut,MeasureTheory.integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -T≤T)] at hjoin
  rw [←hjoin]
  exact (add_le_add hmid htail).trans_eq (by ring)

private theorem medium_kernel_from_mean (F : ℝ → ℂ) (hF : Continuous F) {B T U D N : ℝ}
    (hB : ∀ t,‖F t‖≤B) (hT : 1≤T) (hU : T≤U) (hD : 0≤D) (hN : 0≤N)
    (W : Set ℝ) (hW : MeasurableSet W) (hmean : ∀ v, T≤v → v≤U →
      (∫ t in -v..v,W.indicator (fun u => ‖F u‖^2) t)≤D*(v+N)) :
    (∫ t in W ∩ {t : ℝ | |t|<U},kernelEnergy F T t)≤D*(9*T+5*N)/T^2 := by
  let S := W ∩ {t : ℝ | |t|<U}
  have hS : MeasurableSet S := hW.inter (isOpen_lt continuous_abs continuous_const).measurableSet
  let f := S.indicator (fun t => ‖F t‖^2)
  let g := S.indicator (kernelEnergy F T)
  have hfi (s : Set ℝ) (hs : MeasurableSet s) (a b : ℝ) : IntervalIntegrable (s.indicator (fun t => ‖F t‖^2))
      MeasureTheory.volume a b := by
    have h := (hF.norm.pow 2).intervalIntegrable (μ:=MeasureTheory.volume) a b
    exact ⟨h.1.indicator hs,h.2.indicator hs⟩
  have hp t : 0≤f t := by by_cases h : t∈S <;> simp [f,h]
  have hcompare v (hv : T≤v) (hv' : v≤U) : (∫ t in -v..v,f t)≤D*(v+N) := by
    apply LE.le.trans _ (hmean v hv hv')
    apply intervalIntegral.integral_mono (by linarith) (hfi S hS ..) (hfi W hW ..)
    intro t
    by_cases h : t∈S
    · simp only [Set.indicator_of_mem h,Set.indicator_of_mem h.1,le_refl]
    · rw [Set.indicator_of_notMem h]
      by_cases h' : t∈W <;> simp [h']
  have hsupp t (ht : U≤|t|) : f t=0 := Set.indicator_of_notMem (fun h : t∈S => (not_lt.mpr ht) h.2) _
  have hmean' v (hv : T≤v) : (∫ t in -v..v,f t)≤D*(v+N) := by
    rcases le_total v U with h|h
    · exact hcompare v hv h
    · rw [cutoff_integral_constancy f (hfi S hS) (zero_le_one.trans (hT.trans hU)) h hsupp]
      exact (hcompare U hU le_rfl).trans (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) hD)
  have hgi : MeasureTheory.Integrable g := (kernel_energy_integrable F hF hB hT).indicator hS
  have hdom t : g t≤f t/(T+|t|)^2 := by
    by_cases h : t∈S <;> simp [g,f,kernelEnergy,h,div_pow]
  rw [←MeasureTheory.integral_indicator hS]
  exact kernel_total_from_mean f g (zero_lt_one.trans_le hT) hD hN (hfi S hS) hp hgi hdom hmean'

private theorem rectangle_positive (P Q L M n : ℕ) (hn : n∈primeRectangle P Q L M) : 0<n := by
  obtain ⟨⟨p,l⟩,hpl,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hl⟩ := mem_product.mp hpl
  exact Nat.mul_pos (mem_filter.mp hp).2.pos (mem_filter.mp hl).2.pos

/-- The entire intermediate-frequency portion of the multiplicative-window kernel for a prime rectangle. -/
private theorem rectangle_medium_kernel (A K : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ P : ℕ in atTop, ∀ Q L M : ℕ, P≤Q → Q≤2*P → Q≤L → ∀ (q : ℕ) [NeZero q],
    (q:ℝ)≤(Real.log P)^K → ∀ (χ : DirichletCharacter ℂ q) (T : ℝ), 1≤T → T≤(P:ℝ)^2/2 →
    (∫ t in {u : ℝ | 2*(Real.log (4*P))^(2*A+12)≤|u|} ∩ {u : ℝ | |u|<(P:ℝ)^2/2},
      kernelEnergy (fun u => ∑ n ∈ primeRectangle P Q L M,twistedUnit χ u n) T t) ≤
      ((C*P/(Real.log P)^A)^2*(8*Real.pi*(Real.pi+1))*M)*(9*T+5*M)/T^2 := by
  obtain ⟨C,hC,hs⟩ := mellin_rectangle_energy A K
  refine ⟨C,hC,?_⟩
  filter_upwards [hs] with P hP
  intro Q L M hPQ hQ hQL q _ hq χ T hT hU
  let S := primeRectangle P Q L M
  let F (u : ℝ) := ∑ n ∈ S,twistedUnit χ u n
  have hF : Continuous F := continuous_finsetSum _ (fun n hn => mellin_factor_cont n (rectangle_positive _ _ _ _ n hn) _)
  have hB t : ‖F t‖≤(S.card:ℝ) := calc
    _ ≤ ∑ n ∈ S,‖twistedUnit χ t n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S,(1:ℝ) := sum_le_sum (fun n hn => twisted_unit_bound χ t (rectangle_positive _ _ _ _ n hn))
    _ = _ := by simp
  apply medium_kernel_from_mean F hF hB hT hU (by positivity) (by positivity) _
    (isClosed_le continuous_const continuous_abs).measurableSet
  intro v hv hv'
  exact (hP Q L M hPQ hQ hQL q hq χ v (hT.trans hv) hv').trans_eq (by ring)

private theorem character_mangoldt_main (A K : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log n)^K → ∀ χ : DirichletCharacter ℂ q,
    ‖primeCharacterError n χ‖≤C*n/(Real.log n)^A := by
  obtain ⟨C,hC,x₀,_,hs⟩ := siegelWalfisz ((A+1:ℕ):ℝ) ((K+1:ℕ):ℝ) (by positivity) (by positivity)
  use C+2
  refine ⟨by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x₀,eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_log_rpow_le_rpow ((K+1+A:ℕ):ℝ) (by norm_num : (0:ℝ)<1))]
    with n hn hn2 hL hg
  let L := Real.log n
  change 1≤L at hL
  have hLp := zero_lt_one.trans_le hL
  intro q _ hq χ
  have hq0 := NeZero.pos q
  have hc : (χ.conductor:ℝ)≤q := by exact_mod_cast Nat.le_of_dvd hq0 χ.conductor_dvd_level
  have hcq : (χ.conductor:ℝ)≤(Real.log n)^((K+1:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    exact hc.trans (hq.trans (pow_le_pow_right₀ hL (Nat.le_succ _)))
  have h₁ := hs n hn χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero) hcq χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have hpow : L^(-((A+1:ℕ):ℝ)) ≤ 1/L^A := by
    rw [Real.rpow_neg hLp.le,Real.rpow_natCast,←one_div]
    exact one_div_le_one_div_of_le (pow_pos hLp _) (pow_le_pow_right₀ hL (Nat.le_succ _))
  have hsmall : ‖primeCharacterError n χ.primitiveCharacter‖≤ C*n/L^A :=
    h₁.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))
  have h₂ := primeCharacterError_le_primitive (n:ℝ) hq0 χ
  rw [Nat.floor_natCast] at h₂
  have hnat : (Nat.log 2 n:ℝ)≤2*L := by
    have h := Real.natLog_le_logb n 2
    simp only [Nat.cast_ofNat,Real.logb] at h
    have hl2 := Real.log_two_gt_d9
    apply h.trans ((div_le_iff₀ (by linarith : 0<Real.log 2)).mpr ?_)
    nlinarith only [mul_nonneg hLp.le (show 0≤2*Real.log 2-1 by linarith)]
  have hlogq : Real.log q≤L^K := (Real.log_le_self (Nat.cast_nonneg q)).trans hq
  have hfrac : L^(K+1)≤(n:ℝ)/L^A := by
    apply (le_div_iff₀ (pow_pos hLp A)).mpr
    rw [←pow_add]
    simpa only [L,Real.rpow_natCast,Real.rpow_one] using hg
  have htail : (Nat.log 2 n:ℝ)*Real.log q≤ 2*n/L^A := calc
    _ ≤ (2*L)*L^K := mul_le_mul hnat hlogq (Real.log_nonneg (by exact_mod_cast hq0)) (by positivity)
    _ = 2*L^(K+1) := by rw [pow_succ]; ring
    _ ≤ 2*((n:ℝ)/L^A) := mul_le_mul_of_nonneg_left hfrac (by norm_num)
    _ = _ := by ring
  exact h₂.trans ((add_le_add hsmall htail).trans_eq (by dsimp only [L]; ring))

private theorem unshifted_prime_main (A K : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log n)^K → ∀ χ : DirichletCharacter ℂ q,
    ‖(∑ j ∈ Ioc 0 n,primeTwist χ 0 j)-characterMain χ*(n:ℂ)‖≤ C*n/(Real.log n)^A := by
  obtain ⟨C,hC,hs⟩ := character_mangoldt_main A K
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_log_rpow_le_rpow ((A+1:ℕ):ℝ) (by norm_num : (0:ℝ)<1/2))]
    with n hmain hn hlog
  have hnr : (1:ℝ)<n := by exact_mod_cast hn
  have hLp := Real.log_pos hnr
  have hlog' : (Real.log n)^(A+1) ≤ Real.sqrt n := by simpa only [Real.rpow_natCast,Real.sqrt_eq_rpow] using hlog
  have herr : 2*Real.sqrt n*Real.log n ≤ 2*(n:ℝ)/(Real.log n)^A := by
    apply (le_div_iff₀ (pow_pos hLp _)).mpr
    calc _ = (2*Real.sqrt n)*(Real.log n)^(A+1) := by rw [pow_succ]; ring
         _ ≤ (2*Real.sqrt n)*Real.sqrt n := mul_le_mul_of_nonneg_left hlog' (by positivity)
         _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg n)]
  intro q _ hq χ
  let F := ∑ j ∈ Ioc 0 n,primeTwist χ 0 j
  let G := ∑ j ∈ Ioc 0 n,twistedPrimeCoeff χ 0 j
  let M := characterMain χ*(n:ℂ)
  have hid : G-M = primeCharacterError n χ := by
    simp only [G,M,characterMain,primeCharacterError,primeCharacterPrefix,twistedPrimeCoeff,primeCoefficients,
      Nat.floor_natCast,Complex.ofReal_zero,zero_mul,Complex.cpow_zero,div_one]
    split_ifs <;> simp
  have h₁ := prime_power_twist_error χ 0 hnr.le
  rw [Nat.floor_natCast,norm_sub_rev] at h₁
  have hFG : ‖F-G‖≤2*n/(Real.log n)^A := h₁.trans herr
  have hE : ‖G-M‖≤C*n/(Real.log n)^A := hid ▸ hmain q hq χ
  have h := norm_add_le (F-G) (G-M)
  rw [sub_add_sub_cancel] at h
  exact h.trans ((add_le_add hFG hE).trans_eq (by ring))

private noncomputable def oscillation (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

private noncomputable def timePhase (t : ℝ) (n : ℕ) := oscillation (-t*Real.log n)

private theorem oscillation_lipschitz (x y : ℝ) : ‖oscillation x-oscillation y‖≤|x-y| := by
  have hadd : oscillation x = oscillation y*oscillation (x-y) := by
    unfold oscillation
    rw [←Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  have he : oscillation x-oscillation y=oscillation y*(oscillation (x-y)-1) := by
    rw [hadd]
    ring
  rw [he,norm_mul,show ‖oscillation y‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  simpa only [oscillation,mul_comm Complex.I,Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y))

private theorem phase_increment (t : ℝ) {n : ℕ} (hn : 0<n) :
    ‖timePhase t (n+1)-timePhase t n‖ ≤ |t|/(n:ℝ) := by
  have hr : 0<(n:ℝ) := by exact_mod_cast hn
  have hstep : (n:ℝ)≤(n+1:ℕ) := by exact_mod_cast Nat.le_succ n
  have hlog : 0≤Real.log (n+1:ℕ)-Real.log n := sub_nonneg.mpr (Real.log_le_log hr hstep)
  have hdelta : Real.log (n+1:ℕ)-Real.log n ≤ 1/(n:ℝ) := by
    rw [←Real.log_div (hr.trans_le hstep).ne' hr.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos (hr.trans_le hstep) hr)).trans_eq (by push_cast; field_simp; ring)
  have he : -t*Real.log (n+1:ℕ)- -t*Real.log n = -t*(Real.log (n+1:ℕ)-Real.log n) := by ring
  have h := oscillation_lipschitz (-t*Real.log (n+1:ℕ)) (-t*Real.log n)
  rw [he,abs_mul,abs_neg,abs_of_nonneg hlog] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hdelta (abs_nonneg t)).trans_eq (by ring))

private theorem phase_band_abel (t : ℝ) (f : ℕ → ℂ) {P Q : ℕ} {M : ℝ}
    (hP : 0<P) (hPQ : P≤Q) (hQ : Q≤2*P) (hM : 0≤M)
    (h : ∀ j, P≤j → j≤Q → ‖∑ i ∈ range (j+1),f i‖≤M) :
    ‖∑ i ∈ Ioc P Q,timePhase t i*f i‖ ≤ (2+|t|)*M := by
  rcases eq_or_lt_of_le hPQ with he|hlt
  · subst Q
    simp only [Ioc_self,sum_empty,norm_zero]
    positivity
  let V j := ∑ i ∈ range (j+1),f i
  have hpre (k : ℕ) (hk : k∈Ioc P (Q-1)) :
      ‖(timePhase t (k+1)-timePhase t k)*V k‖ ≤ (|t|/P)*M := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hk
    have hr : 0<(P:ℝ) := by exact_mod_cast hP
    have hd := (phase_increment t (hP.trans hlo)).trans
      (div_le_div_of_nonneg_left (abs_nonneg t) hr (by exact_mod_cast hlo.le))
    rw [norm_mul]
    exact mul_le_mul hd (h k hlo.le (by omega)) (norm_nonneg _) (by positivity)
  have hv : ‖∑ i ∈ Ioc P (Q-1),(timePhase t (i+1)-timePhase t i)*V i‖ ≤ |t| * M := calc
    _ ≤ ∑ i ∈ Ioc P (Q-1),‖(timePhase t (i+1)-timePhase t i)*V i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Ioc P (Q-1),(|t|/P)*M := sum_le_sum hpre
    _ = ((Q-1-P:ℕ):ℝ)*((|t|/P)*M) := by simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    _ ≤ (P:ℝ)*((|t|/P)*M) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : Q-1-P≤P)) (by positivity)
    _ = _ := by
      have hp : (P:ℝ)≠0 := by exact_mod_cast hP.ne'
      field_simp
  have hnorm (i : ℕ) : ‖timePhase t i‖=1 := Complex.norm_exp_ofReal_mul_I _
  have he := Finset.sum_Ioc_by_parts (timePhase t) f hlt
  simp only [smul_eq_mul] at he
  change _=(timePhase t Q*V Q-timePhase t (P+1)*V P)-_ at he
  rw [he]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) hv).trans
  rw [norm_mul,norm_mul,hnorm,hnorm,one_mul,one_mul]
  nlinarith only [h Q hPQ le_rfl,h P le_rfl hPQ]

private theorem twist_as_phase {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 0<n) :
    twistedUnit χ t n = timePhase t n*χ (n:ZMod q) := by
  rw [twistedUnit,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),div_eq_mul_inv,←Complex.exp_neg,mul_comm]
  unfold timePhase oscillation
  congr 2
  push_cast
  ring

private noncomputable def centeredInteger {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  if n=0 then 0 else primeTwist χ 0 n-characterMain χ

private theorem centered_integer_mass {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (∑ i ∈ range (n+1),centeredInteger χ i)=(∑ i ∈ Ioc 0 n,primeTwist χ 0 i)-characterMain χ*(n:ℂ) := by
  rw [Nat.range_succ_eq_Icc_zero,←Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [centeredInteger,ite_true,zero_add]
  have he : (∑ i ∈ Ioc 0 n,if i=0 then 0 else primeTwist χ 0 i-characterMain χ) =
      ∑ i ∈ Ioc 0 n,(primeTwist χ 0 i-characterMain χ) := by
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_right (mem_Ioc.mp hi).1.ne']
  rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_comm (n:ℂ)]

private noncomputable def smoothPrimes (P Q : ℕ) (t : ℝ) :=
  ∑ n ∈ Ioc P Q,timePhase t n/(Real.log n:ℂ)

/-- In the low Mellin range, a character-twisted prime factor is given by its principal smooth model. -/
private theorem mellin_low_prime_model (A K B : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ P : ℕ in atTop, ∀ Q : ℕ, P≤Q → Q≤2*P → ∀ (q : ℕ) [NeZero q],
    (q:ℝ)≤(Real.log P)^K → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t|≤(Real.log P)^B →
    ‖mellinPrimes χ P Q t-characterMain χ*smoothPrimes P Q t‖ ≤ C*P/(Real.log P)^A := by
  let S := A+B
  obtain ⟨C,hC,hs⟩ := unshifted_prime_main S K
  obtain ⟨P₀,hs⟩ := eventually_atTop.mp hs
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop P₀,eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with P h₀ hP hL
  let L := Real.log P
  change 1≤L at hL
  have hLp := zero_lt_one.trans_le hL
  have hPN : 0<P := by omega
  have hpr : 0<(P:ℝ) := by exact_mod_cast hPN
  intro Q hPQ hQ q _ hq χ t ht
  by_cases he : Q=P
  · subst Q
    simp [mellinPrimes,smoothPrimes]
    positivity
  have hPQ' : P+1≤Q := by omega
  let E := 2*C*(P:ℝ)/L^S
  let F (i : ℕ) := timePhase t i*centeredInteger χ i
  let w (i : ℕ) := 1/Real.log i
  have hseg j (hj : P≤j) (hj' : j≤Q) : ‖∑ i ∈ range (j+1),centeredInteger χ i‖≤E := by
    have hy : (P:ℝ)≤j := by exact_mod_cast hj
    have hy2 : (j:ℝ)≤2*(P:ℝ) := by exact_mod_cast hj'.trans hQ
    have hlog := Real.log_le_log hpr hy
    have hq' := hq.trans (pow_le_pow_left₀ hLp.le hlog K)
    rw [centered_integer_mass]
    exact (hs j (h₀.trans hj) q hq' χ).trans
      ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy2 hC.le) (pow_pos hLp S)
        (pow_le_pow_left₀ hLp.le hlog S)).trans_eq (by dsimp only [E]; ring))
  have hset (j : ℕ) : Icc (P+1) j = Ioc P j := by ext i; simp only [mem_Icc,mem_Ioc]; omega
  have hsaving : (2+|t|)*E ≤ 6*C*P/L^A := by
    have hw : 1≤L^B := one_le_pow₀ hL
    have hpow : 2+|t|≤3*L^B := by change |t|≤L^B at ht; linarith only [ht,hw]
    calc _ ≤ (3*L^B)*E := mul_le_mul_of_nonneg_right hpow (by dsimp only [E]; positivity)
         _ = (6*C*P)*L^B/L^S := by dsimp only [E]; ring
         _ ≤ _ := absorb_log_power hL (by positivity) (by dsimp only [S]; omega)
  have hpart j (hj : j∈Icc (P+1) Q) : ‖∑ i ∈ Icc (P+1) j,F i‖ ≤ 6*C*P/L^A := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp hj
    rw [hset]
    exact (phase_band_abel t _ hPN (by omega : P≤j) (hr.trans hQ) (by dsimp only [E]; positivity)
      (fun i hi hi' => hseg i hi (hi'.trans hr))).trans hsaving
  have hm i (hi : P ≤ i) : L≤Real.log i := Real.log_le_log hpr (by exact_mod_cast hi)
  have hwp i (hi : i∈Icc (P+1) Q) : 0≤w i := one_div_nonneg.mpr
    (hLp.le.trans (hm i (Nat.le_succ P |>.trans (mem_Icc.mp hi).1)))
  have hwdec i (hi : i∈Ico (P+1) Q) : w (i+1)≤w i := by
    have hi' : P ≤ i := (Nat.le_succ P).trans (mem_Ico.mp hi).1
    exact one_div_le_one_div_of_le (hLp.trans_le (hm i hi'))
      (Real.log_le_log (by exact_mod_cast hPN.trans_le hi') (by exact_mod_cast Nat.le_succ i))
  have hab := abel_band_bound hPQ' w F hwp hwdec hpart
  have hrep : (∑ i ∈ Icc (P+1) Q,(w i:ℂ)*F i) =
      mellinPrimes χ P Q t-characterMain χ*smoothPrimes P Q t := by
    rw [hset,mellinPrimes,smoothPrimes,sum_filter,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := hPN.trans (mem_Ioc.mp hi).1
    have hlog := hLp.trans_le (hm i (mem_Ioc.mp hi).1.le)
    have hlogC : (Real.log i:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hlog.ne'
    have hlogC' : Complex.log (i:ℂ)≠0 := by simpa using hlogC
    by_cases hp : i.Prime <;>
      simp [F,w,centeredInteger,hi'.ne',primeTwist,twistedUnit,GoldbachMajorArc.primeWeight,hp,
        show χ (i:ZMod q)/(i:ℂ)^((t:ℂ)*Complex.I)=timePhase t i*χ (i:ZMod q) from twist_as_phase χ t hi'] <;>
      field_simp [hlogC']
  rw [←hrep]
  exact hab.trans (mul_le_of_le_one_left (by positivity) ((div_le_one (hLp.trans_le (hm _ (Nat.le_succ P)))).mpr
    (hL.trans (hm _ (Nat.le_succ P)))))

private theorem mellin_prime_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) (P Q : ℕ) (t : ℝ) :
    ‖mellinPrimes χ P Q t‖≤(Q:ℝ) := calc
  _ ≤ ∑ p ∈ (Ioc P Q).filter Nat.Prime,‖twistedUnit χ t p‖ := norm_sum_le _ _
  _ ≤ ∑ _p ∈ (Ioc P Q).filter Nat.Prime,(1:ℝ) :=
    sum_le_sum (fun p hp => twisted_unit_bound χ t (mem_filter.mp hp).2.pos)
  _ = (((Ioc P Q).filter Nat.Prime).card:ℝ) := by simp
  _ ≤ ((Ioc P Q).card:ℝ) := by exact_mod_cast card_filter_le _ _
  _ ≤ _ := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le Q P

private theorem smooth_prime_trivial {P Q : ℕ} (hP : 0<P) (hL : 1≤Real.log P) (t : ℝ) :
    ‖smoothPrimes P Q t‖ ≤ (Q:ℝ) := calc
  _ ≤ ∑ n ∈ Ioc P Q,‖timePhase t n/(Real.log n:ℂ)‖ := norm_sum_le _ _
  _ ≤ ∑ _n ∈ Ioc P Q,(1:ℝ) := by
    apply sum_le_sum
    intro n hn
    have hlog : 1≤Real.log n := hL.trans (Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast (mem_Ioc.mp hn).1.le))
    rw [norm_div,show ‖timePhase t n‖=1 from Complex.norm_exp_ofReal_mul_I _,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans hlog)]
    exact (div_le_one (zero_lt_one.trans_le hlog)).mpr hlog
  _ = ((Q-P:ℕ):ℝ) := by simp
  _ ≤ _ := by exact_mod_cast Nat.sub_le Q P

private theorem mellin_low_rectangle_model (A K B : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℕ in atTop,
    ∀ Q L M : ℕ, P≤Q → Q≤2*P → Q≤L → L≤M → M≤2*L → ∀ (q : ℕ) [NeZero q],
    (q:ℝ)≤(Real.log P)^K → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t|≤(Real.log P)^B →
    ‖(∑ n ∈ primeRectangle P Q L M,twistedUnit χ t n) -
      characterMain χ*smoothPrimes P Q t*smoothPrimes L M t‖ ≤ C*P*L/(Real.log P)^A := by
  obtain ⟨C,hC,hs⟩ := mellin_low_prime_model A K B
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.mp hs
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop P₀,eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with P h₀ hP hlog
  change 1≤Real.log P at hlog
  have hLp := zero_lt_one.trans_le hlog
  intro Q L M hPQ hQ hQL hLM hM q _ hq χ t ht
  have hPL := hPQ.trans hQL
  have hlogs := Real.log_le_log (by exact_mod_cast hP) (show (P:ℝ)≤L by exact_mod_cast hPL)
  have hqL := hq.trans (pow_le_pow_left₀ hLp.le hlogs K)
  have htL := ht.trans (pow_le_pow_left₀ hLp.le hlogs B)
  let d := characterMain χ
  let f := mellinPrimes χ P Q t
  let g := mellinPrimes χ L M t
  let a := smoothPrimes P Q t
  let b := smoothPrimes L M t
  have e₁ : ‖f-d*a‖≤C*P/(Real.log P)^A := hP₀ P h₀ Q hPQ hQ q hq χ t ht
  have e₂ : ‖g-d*b‖≤C*L/(Real.log P)^A :=
    (hP₀ L (h₀.trans hPL) M hLM hM q hqL χ t htL).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hLp _) (pow_le_pow_left₀ hLp.le hlogs _))
  have hg : ‖g‖≤2*(L:ℝ) := (mellin_prime_trivial χ L M t).trans (by exact_mod_cast hM)
  have ha : ‖d*a‖≤2*(P:ℝ) := by
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (characterMain_norm_le χ)).trans
      (smooth_prime_trivial hP hlog t)).trans (by exact_mod_cast hQ)
  have hd : d*d=d := by dsimp [d,characterMain]; split_ifs <;> simp
  have he : f*g-d*a*b=(f-d*a)*g+(d*a)*(g-d*b) := by linear_combination (a*b)*hd
  rw [rectangle_factorization χ t P Q L M hQL]
  change ‖f*g-d*a*b‖≤_
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul e₁ hg (norm_nonneg _) (by positivity))
    (mul_le_mul ha e₂ (norm_nonneg _) (by positivity))).trans_eq (by ring)

private noncomputable def smoothWeight (n : ℕ) : ℂ := 1/(Real.log n:ℂ)

private noncomputable def modelRectangle (P Q L M : ℕ) :=
  bilinearCoefficient (Ioc P Q) (Ioc L M) smoothWeight smoothWeight

private theorem phase_as_inverse (t : ℝ) {n : ℕ} (hn : 0<n) :
    timePhase t n=((n:ℂ)^((t:ℂ)*Complex.I))⁻¹ := by
  have h := twist_as_phase (1:DirichletCharacter ℂ 1) t hn
  rw [twistedUnit,MulChar.one_apply (isUnit_of_subsingleton _),one_div,mul_one] at h
  exact h.symm

private theorem smooth_model_factorization (P Q L M N : ℕ) (hN : Q*M≤N) (t : ℝ) :
    mellinPoly N (modelRectangle P Q L M) t = smoothPrimes P Q t*smoothPrimes L M t := by
  let e (n : ℕ) := ((n:ℂ)^((t:ℂ)*Complex.I))⁻¹
  have hid : mellinPoly N (modelRectangle P Q L M) t =
      ∑ n ∈ Icc 1 N,modelRectangle P Q L M n*e n := by simp only [mellinPoly,e,div_eq_mul_inv]
  rw [hid,modelRectangle,bilinearCoefficient_sum,smoothPrimes,smoothPrimes,sum_mul_sum]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro l hl
  have hp₀ := (Nat.zero_le P).trans_lt (mem_Ioc.mp hp).1
  have hl₀ := (Nat.zero_le L).trans_lt (mem_Ioc.mp hl).1
  have hr : p*l∈Icc 1 N := mem_Icc.mpr ⟨Nat.mul_pos hp₀ hl₀,
    (Nat.mul_le_mul (mem_Ioc.mp hp).2 (mem_Ioc.mp hl).2).trans hN⟩
  rw [ite_eq_left hr,phase_as_inverse t hp₀,phase_as_inverse t hl₀]
  simp only [e,smoothWeight,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,mul_inv_rev,div_eq_mul_inv]
  ring

private theorem smooth_weight_le {P n : ℕ} (hP : 0<P) (hL : 1≤Real.log P) (hn : P≤n) :
    ‖smoothWeight n‖≤1 := by
  have h : 1≤Real.log n := hL.trans (Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast hn))
  rw [smoothWeight,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h)]
  exact (div_le_one (zero_lt_one.trans_le h)).mpr h

private theorem smooth_model_divisor {P Q L M : ℕ} (hP : 0<P) (hL : 1≤Real.log P) (hPL : P≤L)
    {n : ℕ} (hn : 0<n) : ‖modelRectangle P Q L M n‖ ≤ ((ArithmeticFunction.zeta^2) n:ℝ) := by
  let S := ((Ioc P Q) ×ˢ (Ioc L M)).filter (fun uv => uv.1*uv.2=n)
  have hsub : S ⊆ n.divisorsAntidiagonal := fun uv huv => Nat.mem_divisorsAntidiagonal.mpr
    ⟨(mem_filter.mp huv).2,hn.ne'⟩
  have he : modelRectangle P Q L M n = ∑ uv ∈ S,smoothWeight uv.1*smoothWeight uv.2 := by
    rw [modelRectangle,bilinearCoefficient]
    dsimp only [S]
    rw [sum_filter,Finset.sum_product]
  have hz : (ArithmeticFunction.zeta^2) n=n.divisorsAntidiagonal.card := by
    rw [sq,ArithmeticFunction.mul_apply]
    calc _ = ∑ _uv ∈ n.divisorsAntidiagonal,(1:ℕ) := by
           apply sum_congr rfl
           intro uv huv
           have hh := (Nat.mem_divisorsAntidiagonal.mp huv).1
           have h₁ : uv.1≠0 := by intro h; rw [h,zero_mul] at hh; omega
           have h₂ : uv.2≠0 := by intro h; rw [h,mul_zero] at hh; omega
           simp [ArithmeticFunction.zeta_apply,h₁,h₂]
         _ = _ := by simp
  rw [he,hz]
  calc _ ≤ ∑ uv ∈ S,‖smoothWeight uv.1*smoothWeight uv.2‖ := norm_sum_le _ _
       _ ≤ ∑ _uv ∈ S,(1:ℝ) := by
         apply sum_le_sum
         intro uv huv
         obtain ⟨hp,hl⟩ := mem_product.mp (mem_filter.mp huv).1
         rw [norm_mul]
         exact (mul_le_of_le_one_right (norm_nonneg _) (smooth_weight_le hP hL (hPL.trans (mem_Ioc.mp hl).1.le))).trans
           (smooth_weight_le hP hL (mem_Ioc.mp hp).1.le)
       _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast card_le_card hsub

private theorem smooth_model_energy {P Q L M : ℕ} (hP : 0<P) (hlog : 1≤Real.log P) (hPL : P≤L) (N : ℕ) :
    (∑ n ∈ Icc 1 N,‖modelRectangle P Q L M n‖^2) ≤ (N:ℝ)*(1+Real.log N)^4 := by
  let c := modelRectangle P Q L M
  have ha n (hn : n∈Icc 1 N) : ‖c n‖ ≤ ((ArithmeticFunction.zeta^2) n:ℝ)*(Real.log n)^(0:ℝ) := by
    rw [Real.rpow_zero,mul_one]
    exact smooth_model_divisor hP hlog hPL (mem_Icc.mp hn).1
  have h := ShortAPDivisor.critical_divisor_energy N 2 0 le_rfl c ha
  simp only [Real.rpow_zero,one_pow,one_mul] at h
  calc (∑ n ∈ Icc 1 N,‖c n‖^2) ≤ ∑ n ∈ Icc 1 N,(N:ℝ)*(‖c n‖^2/n) := by
         apply sum_le_sum
         intro n hn
         have hnr : 0<(n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
         calc _ = (n:ℝ)*(‖c n‖^2/n) := by field_simp
              _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hn).2) (by positivity)
       _ = (N:ℝ)*(∑ n ∈ Icc 1 N,‖c n‖^2/n) := (mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

private theorem rectangle_subset (P Q L M N : ℕ) (hN : Q*M≤N) : primeRectangle P Q L M ⊆ Icc 1 N := by
  intro n hn
  have hn' := rectangle_positive P Q L M n hn
  obtain ⟨⟨p,l⟩,hpl,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hl⟩ := mem_product.mp hpl
  exact mem_Icc.mpr ⟨hn',(Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hp).1).2 (mem_Ioc.mp (mem_filter.mp hl).1).2).trans hN⟩

private noncomputable def rectangleResidual {q : ℕ} (χ : DirichletCharacter ℂ q) (P Q L M n : ℕ) :=
  (if n∈primeRectangle P Q L M then χ (n:ZMod q) else 0)-characterMain χ*modelRectangle P Q L M n

private theorem rectangle_residual_polynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (P Q L M N : ℕ)
    (hN : Q*M≤N) (t : ℝ) :
    mellinPoly N (rectangleResidual χ P Q L M) t =
      (∑ n ∈ primeRectangle P Q L M,twistedUnit χ t n)-characterMain χ*smoothPrimes P Q t*smoothPrimes L M t := by
  let S := primeRectangle P Q L M
  have hs : (Icc 1 N).filter (·∈S)=S := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨rectangle_subset P Q L M N hN h,h⟩⟩
  have he (n : ℕ) : rectangleResidual χ P Q L M n/(n:ℂ)^((t:ℂ)*Complex.I) =
      (if n∈S then twistedUnit χ t n else 0)-characterMain χ*(modelRectangle P Q L M n/(n:ℂ)^((t:ℂ)*Complex.I)) := by
    simp only [rectangleResidual,sub_div,ite_div,zero_div,twistedUnit,mul_div_assoc,S]
  change (∑ n ∈ Icc 1 N,rectangleResidual χ P Q L M n/_)=_
  simp_rw [he]
  rw [sum_sub_distrib,←sum_filter,hs,←mul_sum]
  have hp := smooth_model_factorization P Q L M N hN t
  change _-characterMain χ*mellinPoly N (modelRectangle P Q L M) t=_
  rw [hp]
  ring

private theorem rectangle_residual_energy {q : ℕ} (χ : DirichletCharacter ℂ q) {P Q L M : ℕ}
    (hP : 0<P) (hlog : 1≤Real.log P) (hPL : P≤L) (N : ℕ) :
    (∑ n ∈ Icc 1 N,‖rectangleResidual χ P Q L M n‖^2) ≤ 2*N*(1+(1+Real.log N)^4) := by
  let b := modelRectangle P Q L M
  have hpt n : ‖rectangleResidual χ P Q L M n‖≤1+‖b n‖ := by
    unfold rectangleResidual
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · split_ifs <;> simp [χ.norm_le_one]
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (characterMain_norm_le χ)
  calc _ ≤ ∑ n ∈ Icc 1 N,2*(1+‖b n‖^2) := by
         apply sum_le_sum
         intro n _
         exact (pow_le_pow_left₀ (norm_nonneg _) (hpt n) 2).trans (by nlinarith only [sq_nonneg (1-‖b n‖)])
       _ = 2*((N:ℝ)+(∑ n ∈ Icc 1 N,‖b n‖^2)) := by rw [←mul_sum,sum_add_distrib]; simp
       _ ≤ 2*((N:ℝ)+N*(1+Real.log N)^4) := mul_le_mul_of_nonneg_left
         (add_le_add le_rfl (smooth_model_energy hP hlog hPL N)) (by norm_num)
       _ = _ := by ring

private theorem oscillation_add (x y : ℝ) : oscillation (x+y)=oscillation x*oscillation y := by
  unfold oscillation
  rw [←Complex.exp_add,Complex.ofReal_add,add_mul]

private theorem oscillation_separated (x : ℝ) (hx : |x|≤1) : |x|/2 ≤ ‖1-oscillation x‖ := by
  rw [norm_sub_rev,oscillation,mul_comm (x:ℂ) Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hs := Real.mul_le_sin (show 0≤|x|/2 by positivity)
    (show |x|/2≤Real.pi/2 by linarith [Real.pi_gt_three])
  have hsin : Real.sin (|x|/2)≤|Real.sin (x/2)| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_nonpos h,neg_div,Real.sin_neg]; exact neg_le_abs _
  have hp : (1/2:ℝ) ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hprod := mul_le_mul_of_nonneg_right hp (show 0≤|x|/2 by positivity)
  linarith only [hprod,hs,hsin]

private noncomputable def logStep (n : ℕ) := Real.log (1+1/(n:ℝ))

private theorem log_step_bounds {n : ℕ} (hn : 0<n) :
    1/((n:ℝ)+1) ≤ logStep n ∧ logStep n ≤ 1/(n:ℝ) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have hpos : 0<1+1/(n:ℝ) := by positivity
  have hlow := Real.one_sub_inv_le_log_of_pos hpos
  have hhi := Real.log_le_sub_one_of_pos hpos
  have he : 1-(1+1/(n:ℝ))⁻¹=1/((n:ℝ)+1) := by field_simp; ring
  rw [he] at hlow
  exact ⟨hlow,by dsimp only [logStep]; linarith only [hhi]⟩

private theorem log_step_antitone {n m : ℕ} (hn : 0<n) (hm : n ≤ m) : logStep m≤logStep n := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have hpr : 0<(m:ℝ) := by exact_mod_cast hn.trans_le hm
  exact Real.log_le_log (by positivity : (0:ℝ)<1+1/(m:ℝ))
    (add_le_add le_rfl (one_div_le_one_div_of_le hp (by exact_mod_cast hm)))

private theorem phase_step_rec (t : ℝ) {n : ℕ} (hn : 0<n) :
    timePhase t (n+1)=timePhase t n*oscillation (-t*logStep n) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have he : Real.log (n+1:ℕ) = Real.log n+logStep n := by
    rw [logStep,←Real.log_mul hp.ne' (by positivity : (1+1/(n:ℝ))≠0)]
    congr 1
    push_cast
    field_simp
  rw [timePhase,timePhase,he,mul_add,oscillation_add]

private theorem oscillatory_weighted_telescope (e w : ℕ → ℂ) {a b : ℕ} (hab : a≤b) :
    (∑ j ∈ Icc a b,w j*(e j-e (j+1))) = w a*e a-w b*e (b+1)+
      ∑ j ∈ Ico a b,(w (j+1)-w j)*e (j+1) := by
  induction b,hab using Nat.le_induction with
  | base => simp [mul_sub]
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_Ico_succ_top hab,ih]
    ring

private noncomputable def phaseDenominator (t : ℝ) (j : ℕ) := 1-oscillation (-t*logStep j)

private theorem phase_denominator_lower {t : ℝ} {P j : ℕ} (hP : 0<P) (hj : P≤j) (hj' : j≤2*P)
    (ht : |t|≤P) : |t|/(6*(P:ℝ))≤‖phaseDenominator t j‖ := by
  have hpr : 0<(P:ℝ) := by exact_mod_cast hP
  have hjr : 0<(j:ℝ) := by exact_mod_cast hP.trans_le hj
  obtain ⟨hl,hu⟩ := log_step_bounds (hP.trans_le hj)
  have hd : 0≤logStep j := (by positivity : 0≤1/((j:ℝ)+1)).trans hl
  have hsmall : |-t*logStep j|≤1 := by
    rw [abs_mul,abs_neg,abs_of_nonneg hd]
    have h₁ := mul_le_mul ht hu hd hpr.le
    rw [mul_one_div] at h₁
    exact h₁.trans ((div_le_one hjr).mpr (by exact_mod_cast hj))
  have hlarge : 1/(3*(P:ℝ)) ≤ logStep j := by
    have hsize : (j:ℝ)≤2*P := by exact_mod_cast hj'
    have hone : 1≤(P:ℝ) := by exact_mod_cast hP
    exact (one_div_le_one_div_of_le (by positivity) (by linarith : (j:ℝ)+1≤3*P)).trans hl
  have h := oscillation_separated (-t*logStep j) hsmall
  rw [abs_mul,abs_neg,abs_of_nonneg hd] at h
  have hprod := mul_le_mul_of_nonneg_left hlarge (abs_nonneg t)
  change _≤‖1-oscillation (-t*logStep j)‖
  calc _ = (|t| * (1/(3*(P:ℝ))))/2 := by ring
       _ ≤ (|t| * logStep j)/2 := by linarith only [hprod]
       _ ≤ _ := h

private theorem phase_inverse_variation (t : ℝ) {j : ℕ} {η : ℝ} (hj : 0<j) (hη : 0<η)
    (h₁ : η≤‖phaseDenominator t j‖) (h₂ : η≤‖phaseDenominator t (j+1)‖) :
    ‖(phaseDenominator t (j+1))⁻¹-(phaseDenominator t j)⁻¹‖ ≤
      (|t|/η^2)*(logStep j-logStep (j+1)) := by
  have hnp := norm_pos_iff.mp (hη.trans_le h₁)
  have hns := norm_pos_iff.mp (hη.trans_le h₂)
  rw [inv_sub_inv hns hnp,norm_div,norm_mul]
  have hδ := sub_nonneg.mpr (log_step_antitone hj (Nat.le_succ j))
  have he : phaseDenominator t j-phaseDenominator t (j+1)=
      oscillation (-t*logStep (j+1))-oscillation (-t*logStep j) := by unfold phaseDenominator; ring
  have hf := oscillation_lipschitz (-t*logStep (j+1)) (-t*logStep j)
  rw [show -t*logStep (j+1)- -t*logStep j=t*(logStep j-logStep (j+1)) by ring,abs_mul,abs_of_nonneg hδ] at hf
  have hd : η^2≤‖phaseDenominator t (j+1)‖*‖phaseDenominator t j‖ := by
    rw [sq]
    exact mul_le_mul h₂ h₁ hη.le (norm_nonneg _)
  rw [he]
  exact (div_le_div₀ (mul_nonneg (abs_nonneg t) hδ) hf (sq_pos_of_pos hη) hd).trans_eq (by ring)

/-- First derivative estimate for the slowly varying imaginary-power phase, uniform up to height P. -/
private theorem integer_phase_band {P Q : ℕ} (hP : 0<P) (hPQ : P≤Q) (hQ : Q≤2*P)
    {t : ℝ} (ht : t≠0) (ht' : |t|≤P) : ‖∑ j ∈ Ioc P Q,timePhase t j‖ ≤ 48*P/|t| := by
  have hpr : 0<(P:ℝ) := by exact_mod_cast hP
  have htpos := abs_pos.mpr ht
  rcases eq_or_lt_of_le hPQ with he|hlt
  · subst Q
    simp only [Ioc_self,sum_empty,norm_zero]
    positivity
  let a := P+1
  let η := |t|/(6*(P:ℝ))
  let w j := (phaseDenominator t j)⁻¹
  let e := timePhase t
  have hη : 0<η := by dsimp only [η]; positivity
  have hab : a≤Q := hlt
  have hden {j : ℕ} (hj : a≤j) (hj' : j≤Q) : η≤‖phaseDenominator t j‖ :=
    phase_denominator_lower hP ((Nat.le_succ P).trans hj) (hj'.trans hQ) ht'
  have hw {j : ℕ} (hj : a≤j) (hj' : j≤Q) : ‖w j‖≤1/η := by
    rw [show ‖w j‖=1/‖phaseDenominator t j‖ by rw [one_div]; exact norm_inv _]
    exact one_div_le_one_div_of_le hη (hden hj hj')
  have he (j : ℕ) : ‖e j‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hrec j (hj : j∈Icc a Q) : w j*(e j-e (j+1))=e j := by
    have hd := norm_pos_iff.mp (hη.trans_le (hden (mem_Icc.mp hj).1 (mem_Icc.mp hj).2))
    have hpj := hP.trans_le ((Nat.le_succ _).trans (mem_Icc.mp hj).1)
    have hdiff : e j-e (j+1)=e j*phaseDenominator t j := by
      rw [show e (j+1)=e j*oscillation (-t*logStep j) from phase_step_rec t hpj]
      dsimp only [phaseDenominator]
      ring
    rw [hdiff]
    change (phaseDenominator t j)⁻¹*(e j*phaseDenominator t j)=_
    field_simp
  have hvar j (hj : j∈Ico a Q) : ‖(w (j+1)-w j)*e (j+1)‖≤(|t|/η^2)*(logStep j-logStep (j+1)) := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hj
    rw [norm_mul,he,mul_one]
    exact phase_inverse_variation t (hP.trans_le ((Nat.le_succ _).trans hl)) hη (hden hl hr.le)
      (hden (hl.trans (Nat.le_succ j)) hr)
  have htel : (∑ j ∈ Ico a Q,(logStep j-logStep (j+1)))=logStep a-logStep Q := by
    simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun i => -logStep i) hab
  have ha' := (log_step_bounds (hP.trans_le (Nat.le_succ P))).2
  have hposQ : 0≤logStep Q := (by positivity : 0≤1/((Q:ℝ)+1)).trans (log_step_bounds (hP.trans hlt)).1
  have hlow : logStep a-logStep Q ≤ 1/(P:ℝ) :=
    (sub_le_self _ hposQ).trans (ha'.trans (one_div_le_one_div_of_le hpr (by exact_mod_cast Nat.le_succ P)))
  have hv : ‖∑ j ∈ Ico a Q,(w (j+1)-w j)*e (j+1)‖≤(|t|/η^2)*(1/P) := calc
    _ ≤ ∑ j ∈ Ico a Q,‖(w (j+1)-w j)*e (j+1)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Ico a Q,(|t|/η^2)*(logStep j-logStep (j+1)) := sum_le_sum hvar
    _ = (|t|/η^2)*(logStep a-logStep Q) := by rw [←mul_sum,htel]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hset : Ioc P Q=Icc a Q := by ext i; simp only [mem_Icc,mem_Ioc,a]; omega
  change ‖∑ j ∈ Ioc P Q,e j‖≤_
  rw [hset,←sum_congr rfl hrec,oscillatory_weighted_telescope e w hab]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) hv).trans
  rw [norm_mul,norm_mul,he,he,mul_one,mul_one]
  calc _ ≤ (1/η+1/η)+(|t|/η^2)*(1/P) := add_le_add (add_le_add (hw le_rfl hab) (hw hab le_rfl)) le_rfl
       _ = _ := by dsimp only [η]; field_simp; ring

private theorem smooth_phase_saving {P Q : ℕ} (hP : 0<P) (hlog : 1≤Real.log P) (hPQ : P≤Q)
    (hQ : Q≤2*P) {t : ℝ} (ht : t≠0) (ht' : |t|≤P) : ‖smoothPrimes P Q t‖≤48*P/|t| := by
  rcases eq_or_lt_of_le hPQ with he|hlt
  · subst Q
    simp only [smoothPrimes,Ioc_self,sum_empty,norm_zero]
    positivity
  let w (j : ℕ) := 1/Real.log j
  have hset j : Icc (P+1) j=Ioc P j := by ext i; simp only [mem_Icc,mem_Ioc]; omega
  have hpr : 0<(P:ℝ) := by exact_mod_cast hP
  have hL j (hj : P≤j) : 1≤Real.log j := hlog.trans (Real.log_le_log hpr (by exact_mod_cast hj))
  have hpos j (hj : j∈Icc (P+1) Q) : 0≤w j := one_div_nonneg.mpr
    (zero_le_one.trans (hL j ((Nat.le_succ P).trans (mem_Icc.mp hj).1)))
  have hdec j (hj : j∈Ico (P+1) Q) : w (j+1)≤w j := by
    have hjp := (Nat.le_succ P).trans (mem_Ico.mp hj).1
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le (hL j hjp))
      (Real.log_le_log (by exact_mod_cast hP.trans_le hjp) (by exact_mod_cast Nat.le_succ j))
  have hpt j (hj : j∈Icc (P+1) Q) : ‖∑ i ∈ Icc (P+1) j,timePhase t i‖≤48*P/|t| := by
    rw [hset]
    exact integer_phase_band hP ((Nat.le_succ P).trans (mem_Icc.mp hj).1) ((mem_Icc.mp hj).2.trans hQ) ht ht'
  have hab := abel_band_bound hlt w (timePhase t) hpos hdec hpt
  have he : (∑ j ∈ Icc (P+1) Q,(w j:ℂ)*timePhase t j)=smoothPrimes P Q t := by
    rw [hset,smoothPrimes]
    apply sum_congr rfl
    intro j _
    rw [show (w j:ℂ)=1/(Real.log j:ℂ) by simp [w]]
    ring
  rw [←he]
  exact hab.trans (mul_le_of_le_one_left (by positivity) ((div_le_one (zero_lt_one.trans_le
    (hL _ (Nat.le_succ P)))).mpr (hL _ (Nat.le_succ P))))

private theorem kernel_inverse_on_set (F : ℝ → ℂ) (hF : Continuous F) {H B T Z : ℝ}
    (hH : ∀ t,‖F t‖≤H) (hB : 0≤B) (hT : 1≤T) (hZ : 0<Z) (S : Set ℝ) (hS : MeasurableSet S)
    (h : ∀ t∈S, Z≤|t| ∧ ‖F t‖≤B/|t|) :
    (∫ t in S,kernelEnergy F T t)≤32*(B/T)^2/Z := by
  let g := S.indicator (kernelEnergy F T)
  let c := (B/T)^2
  have hc : 0≤c := sq_nonneg _
  have hp := zero_lt_one.trans_le hT
  have hg : MeasureTheory.Integrable g := (kernel_energy_integrable F hF hH hT).indicator hS
  have hdom t (_ : Z/2≤|t|) : g t≤c/t^2 := by
    by_cases ht : t∈S
    · obtain ⟨htz,hf⟩ := h t ht
      rw [show g t=kernelEnergy F T t from Set.indicator_of_mem ht _,kernelEnergy]
      have hb := div_le_div₀ (div_nonneg hB (abs_nonneg t)) hf hp (le_add_of_nonneg_right (abs_nonneg t))
      calc _ ≤ ((B/|t|)/T)^2 := pow_le_pow_left₀ (by positivity) hb 2
           _ = _ := by dsimp only [c]; rw [div_pow,div_pow,sq_abs]; ring
    · rw [show g t=0 from Set.indicator_of_notMem ht _]
      positivity
  have hm u (_ : Z/2≤u) : (∫ _t in -u..u,c) ≤ 2*c*(u+0) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact le_of_eq (by ring)
  have he := two_sided_kernel_tail (fun _ => c) g (show 0<Z/2 by positivity) (show 0≤2*c by positivity)
    (le_refl (0:ℝ)) (fun _ _ => intervalIntegrable_const) (fun _ => hc) hg hdom hm
  have hsub : S ⊆ {t : ℝ | Z/2 < |t|} := fun t ht => by
    have hh := (h t ht).1
    change Z/2 < |t|
    linarith
  change (∫ t in {t : ℝ | Z/2 < |t|},S.indicator (kernelEnergy F T) t) ≤ _ at he
  rw [MeasureTheory.integral_indicator hS,MeasureTheory.Measure.restrict_restrict hS,
    Set.inter_eq_left.mpr hsub] at he
  exact he.trans_eq (by dsimp only [c]; field_simp; ring)

private theorem smooth_prime_continuous (P Q : ℕ) : Continuous (smoothPrimes P Q) := by
  unfold smoothPrimes timePhase oscillation
  fun_prop

private theorem model_middle_kernel {q : ℕ} (χ : DirichletCharacter ℂ q) {P Q L M : ℕ}
    (hP : 0<P) (hlog : 1≤Real.log P) (hQ : Q≤2*P) (hPL : P≤L) (hLM : L≤M) (hM : M≤2*L)
    {T Z U : ℝ} (hT : 1≤T) (hZ : 0<Z) (hU : U≤L) :
    (∫ t in {u : ℝ | Z≤|u|} ∩ {u : ℝ | |u|<U},
      kernelEnergy (fun u => characterMain χ*smoothPrimes P Q u*smoothPrimes L M u) T t) ≤
      32*(96*(P:ℝ)*L/T)^2/Z := by
  have hL := hP.trans_le hPL
  have hlog' : 1≤Real.log L := hlog.trans (Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast hPL))
  have hshort (t : ℝ) : ‖characterMain χ*smoothPrimes P Q t‖≤2*P := by
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (characterMain_norm_le χ)).trans
      (smooth_prime_trivial hP hlog t)).trans (by exact_mod_cast hQ)
  have hcont := ((continuous_const (y:=characterMain χ)).mul (smooth_prime_continuous P Q)).mul (smooth_prime_continuous L M)
  refine kernel_inverse_on_set (fun u => characterMain χ*smoothPrimes P Q u*smoothPrimes L M u)
    hcont (H:=2*(P:ℝ)*M) ?_ (by positivity) hT hZ _
    ((isClosed_le continuous_const continuous_abs).measurableSet.inter (isOpen_lt continuous_abs continuous_const).measurableSet) ?_
  · intro t
    rw [norm_mul]
    exact mul_le_mul (hshort t) (smooth_prime_trivial hL hlog' t) (norm_nonneg _) (by positivity)
  · intro t ht
    refine ⟨ht.1,?_⟩
    have hb := smooth_phase_saving hL hlog' hLM hM (abs_pos.mp (hZ.trans_le ht.1)) (ht.2.le.trans hU)
    rw [norm_mul]
    exact (mul_le_mul (hshort t) hb (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem central_kernel_bound (F : ℝ → ℂ) (hF : Continuous F) {H B T Z : ℝ} (hH : ∀ t,‖F t‖≤H)
    (hB : 0≤B) (hT : 1≤T) (hZ : 0≤Z) (h : ∀ t,|t|≤Z → ‖F t‖≤B) :
    (∫ t in Set.Icc (-Z) Z,kernelEnergy F T t) ≤ 2*Z*(B/T)^2 := by
  have hgi := (kernel_energy_integrable F hF hH hT).integrableOn (s:=Set.Icc (-Z) Z)
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (B/T)^2) (Set.Icc (-Z) Z) :=
    MeasureTheory.integrableOn_const measure_Icc_lt_top.ne
  calc _ ≤ ∫ _t in Set.Icc (-Z) Z,(B/T)^2 := by
         apply MeasureTheory.setIntegral_mono_on hgi hconst measurableSet_Icc
         intro t ht
         apply pow_le_pow_left₀ (by positivity : 0≤‖F t‖/(T+|t|))
         exact div_le_div₀ hB (h t (abs_le.mpr ht)) (zero_lt_one.trans_le hT) (le_add_of_nonneg_right (abs_nonneg t))
       _ = _ := by
         rw [MeasureTheory.integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -Z≤Z),
           intervalIntegral.integral_const,smul_eq_mul]
         ring

private theorem kernel_difference (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    {H J T : ℝ} (hH : ∀ t,‖F t‖≤H) (hJ : ∀ t,‖G t‖≤J) (hT : 1≤T) (S : Set ℝ) :
    (∫ t in S,kernelEnergy (fun u => F u-G u) T t) ≤
      2*((∫ t in S,kernelEnergy F T t)+(∫ t in S,kernelEnergy G T t)) := by
  have hF' := kernel_energy_integrable F hF hH hT
  have hG' := kernel_energy_integrable G hG hJ hT
  have hs := kernel_energy_integrable (fun u => F u-G u) (hF.sub hG)
    (fun u => (norm_sub_le _ _).trans (add_le_add (hH u) (hJ u))) hT
  rw [←MeasureTheory.integral_add hF'.integrableOn hG'.integrableOn,←MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono hs.integrableOn ((hF'.integrableOn.add hG'.integrableOn).const_mul 2)
  intro u
  let v := T+|u|
  have hv : 0<v := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hT) (abs_nonneg _)
  have hb : ‖F u-G u‖/v ≤ ‖F u‖/v+‖G u‖/v := by rw [←add_div]; exact div_le_div_of_nonneg_right (norm_sub_le _ _) hv.le
  change (‖F u-G u‖/v)^2≤2*((‖F u‖/v)^2+(‖G u‖/v)^2)
  exact (pow_le_pow_left₀ (by positivity) hb 2).trans (by nlinarith only [sq_nonneg (‖F u‖/v-‖G u‖/v)])

private theorem integral_three_cover (g : ℝ → ℝ) (hg : MeasureTheory.Integrable g) (hp : ∀ t,0≤g t)
    (A B C : Set ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (h : ∀ t, t∈A ∨ t∈B ∨ t∈C) :
    (∫ t : ℝ,g t) ≤ (∫ t in A,g t)+(∫ t in B,g t)+(∫ t in C,g t) := by
  rw [←MeasureTheory.integral_indicator ha,←MeasureTheory.integral_indicator hb,←MeasureTheory.integral_indicator hc,
    ←MeasureTheory.integral_add (hg.indicator ha) (hg.indicator hb)]
  change (∫ t : ℝ,g t) ≤ (∫ t : ℝ,(A.indicator g+B.indicator g) t)+(∫ t : ℝ,C.indicator g t)
  rw [←MeasureTheory.integral_add ((hg.indicator ha).add (hg.indicator hb)) (hg.indicator hc)]
  apply MeasureTheory.integral_mono hg (((hg.indicator ha).add (hg.indicator hb)).add (hg.indicator hc))
  intro t
  have hpos (s : Set ℝ) : 0 ≤ s.indicator g t := by by_cases ht : t∈s <;> simp [ht,hp]
  change g t ≤ A.indicator g t+B.indicator g t+C.indicator g t
  rcases h t with ht|ht|ht
  · rw [Set.indicator_of_mem ht]; linarith only [hpos B,hpos C]
  · rw [Set.indicator_of_mem ht]; linarith only [hpos A,hpos C]
  · rw [Set.indicator_of_mem ht]; linarith only [hpos A,hpos B]

private noncomputable def mellinThreshold (P A : ℕ) := 2*(Real.log (4*P))^(2*A+12)

private theorem mellin_threshold_range (A : ℕ) : ∀ᶠ P : ℕ in atTop, 1 ≤ mellinThreshold P A ∧
    mellinThreshold P A ≤ (Real.log P)^((2*A+12)+2) := by
  let J := 2*A+12
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (4:ℕ),ht.eventually_ge_atTop (2:ℝ),ht.eventually_ge_atTop ((2:ℝ)^J)]
    with P hP hL hsize
  change 2≤Real.log P at hL
  change (2:ℝ)^J≤Real.log P at hsize
  have hpr : 0<(P:ℝ) := by exact_mod_cast (by omega : 0<P)
  have hl : 1≤Real.log (4*P) := (by linarith only [hL] : 1≤Real.log P).trans
    (Real.log_le_log hpr (by linarith))
  have hu : Real.log (4*P)≤2*Real.log P := by
    rw [Real.log_mul (by norm_num) hpr.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<4) (by exact_mod_cast hP : (4:ℝ)≤P)]
  change 1≤2*(Real.log (4*P))^J ∧ 2*(Real.log (4*P))^J≤(Real.log P)^(J+2)
  refine ⟨by linarith only [one_le_pow₀ hl (n:=J)],?_⟩
  have hlog : 0≤Real.log P := by linarith only [hL]
  calc _ ≤ 2*(2*Real.log P)^J := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hl) hu J) (by norm_num)
       _ = (2*2^J)*(Real.log P)^J := by rw [mul_pow]; ring
       _ ≤ (Real.log P*Real.log P)*(Real.log P)^J := mul_le_mul_of_nonneg_right
         (mul_le_mul hL hsize (by positivity) hlog) (pow_nonneg hlog J)
       _ = _ := by rw [pow_add]; ring

private noncomputable def kernelBudget (A P L M N : ℕ) (C₁ C₂ T U : ℝ) :=
  let Z := mellinThreshold P A
  let H := 8*Real.pi*(Real.pi+1)
  2*Z*(C₁*P*L/(Real.log P)^(2*A+20)/T)^2 +
    2*((((C₂*P/(Real.log P)^A)^2*H)*M)*(9*T+5*M)/T^2+32*(96*(P:ℝ)*L/T)^2/Z) +
    4*((H*(2*N*(1+(1+Real.log N)^4)))*(2*(U/2)+N)/(U/2)^2)

/-- A quantitative full-frequency comparison for a sharp multiplicative window. The model is an
ordinary integer product convolution and the comparison is uniform for polylogarithmic conductors. -/
private theorem rectangle_window_error (A K : ℕ) : ∃ C₁ C₂ : ℝ, 0<C₁ ∧ 0<C₂ ∧ ∀ᶠ P : ℕ in atTop,
    ∀ Q L M N : ℕ, P≤Q → Q≤2*P → Q≤L → L≤M → M≤2*L → Q*M≤N →
    ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log P)^K → ∀ (χ : DirichletCharacter ℂ q) (T U : ℝ),
    2≤T → T≤U → U≤(P:ℝ)^2/2 → U≤L →
    2*Real.pi*(∫ y in Set.Ioi (0:ℝ),y⁻¹*‖localMellinSum (Icc 1 N) (rectangleResidual χ P Q L M) y T‖^2) ≤
      9*kernelBudget A P L M N C₁ C₂ T U := by
  obtain ⟨C₁,hC₁,hlo⟩ := mellin_low_rectangle_model (2*A+20) K ((2*A+12)+2)
  obtain ⟨C₂,hC₂,hmid⟩ := rectangle_medium_kernel A K
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  filter_upwards [hlo,hmid,mellin_threshold_range A,eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with P hl hm hz hP hlog
  intro Q L M N hPQ hQ hQL hLM hM hN q _ hq χ T U hT hTU hU hUL
  have hp : 0<P := hP
  change 1≤Real.log P at hlog
  let Z := mellinThreshold P A
  let S := primeRectangle P Q L M
  let F (t : ℝ) := ∑ n ∈ S,twistedUnit χ t n
  let G (t : ℝ) := characterMain χ*smoothPrimes P Q t*smoothPrimes L M t
  let c := rectangleResidual χ P Q L M
  let H := mellinPoly N c
  let W := {t : ℝ | Z≤|t|} ∩ {t : ℝ | |t|<U}
  let E := 8*Real.pi*(Real.pi+1)
  have hT' : 1≤T := by linarith
  have hZ : 0<Z := zero_lt_one.trans_le hz.1
  have hW : MeasurableSet W := (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hhe t : H t=F t-G t := rectangle_residual_polynomial χ P Q L M N hN t
  have hH := mellin_poly_continuous N c
  have hB := mellin_poly_bounded N c
  have hkernel := kernel_energy_integrable H hH hB hT'
  have hlow := central_kernel_bound H hH hB (B:=C₁*P*L/(Real.log P)^(2*A+20)) (by positivity) hT' hZ.le
    (fun t ht => by rw [hhe]; exact hl Q L M hPQ hQ hQL hLM hM q hq χ t (ht.trans hz.2))
  have hFc : Continuous F := continuous_finsetSum _ (fun n hn => mellin_factor_cont n (rectangle_positive _ _ _ _ n hn) _)
  have hFb t : ‖F t‖≤(S.card:ℝ) := (norm_sum_le ..).trans ((sum_le_sum (fun n hn => twisted_unit_bound χ t
    (rectangle_positive P Q L M n hn))).trans_eq (by simp [S]))
  have hGc : Continuous G := ((continuous_const (y:=characterMain χ)).mul (smooth_prime_continuous P Q)).mul
    (smooth_prime_continuous L M)
  have hlogs : 1≤Real.log L := hlog.trans (Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast hPQ.trans hQL))
  have hGb t : ‖G t‖≤(Q:ℝ)*M := by
    simp only [G,norm_mul]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (characterMain_norm_le χ)).trans
      (smooth_prime_trivial hP hlog t)) (smooth_prime_trivial (hp.trans_le (hPQ.trans hQL)) hlogs t)
      (norm_nonneg _) (Nat.cast_nonneg _)
  have hFmid := hm Q L M hPQ hQ hQL q hq χ T hT' (hTU.trans hU)
  have hsub : W ⊆ {v : ℝ | Z≤|v|} ∩ {v : ℝ | |v|<(P:ℝ)^2/2} := fun _ ht => ⟨ht.1,ht.2.trans_le hU⟩
  have hFmid' := (MeasureTheory.setIntegral_mono_set (kernel_energy_integrable F hFc hFb hT').integrableOn
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hsub.eventuallySubset).trans hFmid
  have hGmid := model_middle_kernel χ hP hlog hQ (hPQ.trans hQL) hLM hM hT' hZ hUL
  have hm₀ := kernel_difference F G hFc hGc hFb hGb hT' W
  have hm₁ := hm₀.trans (mul_le_mul_of_nonneg_left (add_le_add hFmid' hGmid) (by norm_num))
  have hident : (fun u => F u-G u)=H := funext (fun t => (hhe t).symm)
  rw [hident] at hm₁
  have hR : 1≤U/2 := by linarith
  have hfar := mellin_poly_tail N c hT' hR
  have he := rectangle_residual_energy χ (P:=P) (Q:=Q) (L:=L) (M:=M) hP hlog (hPQ.trans hQL) N
  have hv : 0≤2*(U/2)+(N:ℝ) := by have hnr := Nat.cast_nonneg (α:=ℝ) N; linarith
  have hfar' : (∫ t in {u : ℝ | U/2 < |u|},kernelEnergy H T t)≤
      4*((E*(2*N*(1+(1+Real.log N)^4)))*(2*(U/2)+N)/(U/2)^2) := by
    apply hfar.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by positivity)) hv) (sq_nonneg _)
  have hc := integral_three_cover (kernelEnergy H T) hkernel (fun _ => sq_nonneg _)
    (Set.Icc (-Z) Z) W {u : ℝ | U/2 < |u|} measurableSet_Icc hW
    (isOpen_lt continuous_const continuous_abs).measurableSet (fun t => by
      by_cases htz : |t|≤Z
      · exact Or.inl (abs_le.mp htz)
      · by_cases htu : |t|<U
        · exact Or.inr (Or.inl ⟨(lt_of_not_ge htz).le,htu⟩)
        · exact Or.inr (Or.inr (by change U/2 < |t|; linarith only [le_of_not_gt htu,hR])))
  have hfinal := hc.trans (add_le_add (add_le_add hlow hm₁) hfar')
  exact (mellin_window_bound N c hT').trans (mul_le_mul_of_nonneg_left hfinal (by norm_num))

private noncomputable def savingConstant (C₁ C₂ : ℝ) :=
  let E := 8*Real.pi*(Real.pi+1)
  2*C₁^2+2*(38*C₂^2*E+32*96^2)+4*(E*(2*4*1297)*8*4)

private theorem rectangle_budget_bound (A P L M : ℕ) (C₁ C₂ T U : ℝ)
    (hP : 4≤P) (hPL : P≤L) (hM : M≤2*L) (hsize : L≤P^3)
    (hC : 0<C₁) (hC' : 0<C₂) (hL : 1≤Real.log P) (hT : 0<T) (hTL : T≤L) (hUL : U≤L)
    (hsep : T*(Real.log P)^(A+2)≤U)
    (hZ : mellinThreshold P A≤(Real.log P)^((2*A+12)+2)) :
    kernelBudget A P L M (4*P*L) C₁ C₂ T U ≤ savingConstant C₁ C₂*((P:ℝ)*L/(T*(Real.log P)^A))^2 := by
  let g := Real.log P
  let d := g^A
  let V := g^(A+20)
  let Z := mellinThreshold P A
  let E := 8*Real.pi*(Real.pi+1)
  let N : ℝ := 4*(P:ℝ)*L
  let B := (P:ℝ)*L/(T*d)
  have hg : 1≤g := hL
  have hg' := zero_lt_one.trans_le hg
  have hd : 0<d := pow_pos hg' A
  have hV : 0<V := pow_pos hg' (A+20)
  have hpr : 0<(P:ℝ) := by exact_mod_cast (by omega : 0<P)
  have hlr : 0<(L:ℝ) := by exact_mod_cast (by omega : 0<L)
  have hgr := Real.log_le_log hpr (show (P:ℝ)≤4*P by linarith)
  have hZlo : d^2≤Z := by
    have hlo : g^(A*2)≤g^(2*A+12) := pow_le_pow_right₀ hg (by omega)
    have hhi := pow_le_pow_left₀ hg'.le hgr (2*A+12)
    change d^2 ≤ 2*(Real.log (4*P))^(2*A+12)
    rw [show d^2=g^(A*2) by rw [pow_mul]]
    linarith only [hlo,hhi,pow_nonneg (hg'.le.trans hgr) (2*A+12)]
  have hZhi : Z≤V^2 := by
    change Z≤(g^(A+20))^2
    rw [←pow_mul]
    exact hZ.trans (pow_le_pow_right₀ hg (by omega))
  have hden : g^(2*A+20)=d*V := by
    rw [show 2*A+20=A+(A+20) by omega,pow_add]
  have hE : 0<E := by dsimp [E]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hU : 0<U := (mul_pos hT (pow_pos hg' _)).trans_le hsep
  have h1 : 2*Z*(C₁*P*L/g^(2*A+20)/T)^2 ≤ (2*C₁^2)*B^2 := calc
    _ ≤ 2*V^2*(C₁*P*L/g^(2*A+20)/T)^2 := by gcongr
    _ = _ := by rw [hden]; dsimp only [B]; field_simp
  have hMr : (M:ℝ)≤2*L := by exact_mod_cast hM
  have hM' : 9*T+5*M≤19*L := by linarith only [hTL,hMr]
  have h2 : (((C₂*P/d)^2*E)*M)*(9*T+5*M)/T^2 ≤ (38*C₂^2*E)*B^2 := calc
    _ ≤ (((C₂*P/d)^2*E)*(2*L))*(19*L)/T^2 := by gcongr
    _ = _ := by dsimp only [B]; field_simp; ring
  have h3 : 32*(96*(P:ℝ)*L/T)^2/Z ≤ (32*96^2)*B^2 := calc
    _ ≤ 32*(96*(P:ℝ)*L/T)^2/d^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hd) hZlo
    _ = _ := by dsimp only [B]; field_simp
  have hN0 : 1≤N := by
    have hp : (1:ℝ)≤P := by exact_mod_cast (by omega : 1≤P)
    have hl : (1:ℝ)≤L := by exact_mod_cast (by omega : 1≤L)
    dsimp only [N]
    nlinarith only [hp,hl,mul_le_mul hp hl zero_le_one hpr.le]
  have hLN : (L:ℝ)≤N := by
    change (L:ℝ)≤4*P*L
    have ho : (4:ℝ)≤P := by exact_mod_cast hP
    exact le_mul_of_one_le_left hlr.le (by linarith only [ho])
  have hlogN : Real.log N≤5*g := by
    have h₀ := Real.log_le_log (by norm_num : (0:ℝ)<4) (by exact_mod_cast hP : (4:ℝ)≤P)
    have h₁ := Real.log_le_log hlr (by exact_mod_cast hsize : (L:ℝ)≤(P:ℝ)^3)
    rw [Real.log_pow] at h₁
    norm_num only [Nat.cast_ofNat] at h₁
    dsimp only [N,g]
    rw [Real.log_mul (by positivity) hlr.ne',Real.log_mul (by norm_num) hpr.ne']
    linarith only [h₀,h₁]
  have hlog4 : 1+(1+Real.log N)^4≤1297*g^4 := by
    have hl : 0≤1+Real.log N := by linarith only [Real.log_nonneg hN0]
    have hh := pow_le_pow_left₀ hl (show 1+Real.log N≤6*g by linarith only [hlogN,hg]) 4
    nlinarith only [hh,one_le_pow₀ hg (n:=4)]
  have hNU : 2*(U/2)+N≤2*N := by linarith only [hUL,hLN]
  have hterm : (P:ℝ)*L*g^2/U≤B := by
    apply (div_le_div_iff₀ hU (mul_pos hT hd)).mpr
    have hi := mul_le_mul_of_nonneg_left hsep (mul_nonneg hpr.le hlr.le)
    change T*g^(A+2)≤U at hsep
    change (P:ℝ)*L*(T*g^(A+2))≤(P:ℝ)*L*U at hi
    rw [pow_add] at hi
    dsimp only [d]
    linarith only [hi]
  have h4 : 4*((E*(2*N*(1+(1+Real.log N)^4)))*(2*(U/2)+N)/(U/2)^2) ≤
      (4*(E*(2*4*1297)*8*4))*B^2 := calc
    _ ≤ 4*((E*(2*N*(1297*g^4)))*(2*N)/(U/2)^2) := by gcongr
    _ = (4*(E*(2*4*1297)*8*4))*((P:ℝ)*L*g^2/U)^2 := by dsimp only [N]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hterm 2) (by positivity)
  unfold kernelBudget savingConstant
  push_cast
  exact (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by norm_num))) h4).trans_eq (by ring)

/-- Arbitrary logarithmic savings for the actual sharp-window discrepancy, including the
principal character. The distance to the two upper frequency limits is explicit. -/
private theorem rectangle_short_window_saving (A K : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℕ in atTop,
    ∀ Q L M : ℕ, P≤Q → Q≤2*P → Q≤L → L≤M → M≤2*L → L≤P^3 →
    ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log P)^K → ∀ (χ : DirichletCharacter ℂ q) (T : ℝ),
    2≤T → T*(Real.log P)^(A+2) ≤ min ((P:ℝ)^2/2) (L:ℝ) →
    2*Real.pi*(∫ y in Set.Ioi (0:ℝ),y⁻¹*‖localMellinSum (Icc 1 (4*P*L))
      (rectangleResidual χ P Q L M) y T‖^2) ≤ C*((P:ℝ)*L/(T*(Real.log P)^A))^2 := by
  obtain ⟨C₁,C₂,hC₁,hC₂,h⟩ := rectangle_window_error A K
  refine ⟨9*savingConstant C₁ C₂,by dsimp [savingConstant]; positivity,?_⟩
  filter_upwards [h,mellin_threshold_range A,eventually_ge_atTop (4:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with P hh hz hP hlog
  change 1≤Real.log P at hlog
  intro Q L M hPQ hQ hQL hLM hM hsize q _ hq χ T hT hu
  let U := T*(Real.log P)^(A+2)
  have htu : T≤U := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlog)
  have hN : Q*M≤4*P*L := (Nat.mul_le_mul hQ hM).trans_eq (by ring)
  obtain ⟨hup,hul⟩ := le_min_iff.mp hu
  have hraw := hh Q L M (4*P*L) hPQ hQ hQL hLM hM hN q hq χ T U hT htu hup hul
  have hb := rectangle_budget_bound A P L M C₁ C₂ T U hP (hPQ.trans hQL) hM hsize hC₁ hC₂
    hlog (by linarith) (htu.trans hul) hul le_rfl hz.2
  exact hraw.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

private noncomputable def segmentSum (S : Finset ℕ) (c : ℕ → ℂ) (u v : ℝ) :=
  ∑ n ∈ S.filter (fun n : ℕ => u<(n:ℝ) ∧ (n:ℝ)≤v),c n

private theorem segment_sum_adjacent (S : Finset ℕ) (c : ℕ → ℂ) {u v w : ℝ}
    (hu : u≤v) (hv : v≤w) : segmentSum S c u v+segmentSum S c v w=segmentSum S c u w := by
  classical
  unfold segmentSum
  simp only [sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  by_cases h₁ : u<(n:ℝ)
  · by_cases h₂ : v<(n:ℝ)
    · simp [h₁,h₂,not_le.mpr h₂]
    · have hh := le_of_not_gt h₂
      simp [h₁,h₂,hh,hh.trans hv]
  · have h₂ : ¬v<(n:ℝ) := fun h => h₁ (hu.trans_lt h)
    simp [h₁,h₂]

private theorem segment_sum_norm (S : Finset ℕ) (c : ℕ → ℂ) (u v w : ℝ) (hvw : v≤w) :
    ‖segmentSum S c u v‖ ≤ ∑ n ∈ S.filter (fun n : ℕ => u<(n:ℝ) ∧ (n:ℝ)≤w),‖c n‖ := by
  apply (norm_sum_le ..).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
  intro n hn
  obtain ⟨hs,hu,hv⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hs,hu,hv.trans hvw⟩

private theorem grid_sum_telescope (S : Finset ℕ) (c : ℕ → ℂ) (v : ℕ → ℝ) (hv : Monotone v) (j : ℕ) :
    (∑ i ∈ range j,segmentSum S c (v i) (v (i+1)))=segmentSum S c (v 0) (v j) := by
  induction j with
  | zero =>
    have he : S.filter (fun n : ℕ => v 0<(n:ℝ) ∧ (n:ℝ)≤v 0)=∅ :=
      filter_eq_empty_iff.mpr (fun n _ h => h.1.not_ge h.2)
    simp [segmentSum,he]
  | succ j ih => exact (sum_range_succ _ _).trans (by rw [ih]; exact segment_sum_adjacent S c (hv (Nat.zero_le j)) (hv (Nat.le_succ j)))

private theorem grid_partial_square (S : Finset ℕ) (c : ℕ → ℂ) (v : ℕ → ℝ) (hv : Monotone v)
    {w : ℝ} {J : ℕ} (hu : v 0≤w) (hw : w<v J) :
    ‖segmentSum S c (v 0) w‖^2 ≤
      2*(J:ℝ)*(∑ i ∈ range J,‖segmentSum S c (v i) (v (i+1))‖^2)+
      2*(∑ i ∈ range J,(∑ n ∈ S.filter (fun n : ℕ => v i<(n:ℝ) ∧ (n:ℝ)≤v (i+1)),‖c n‖)^2) := by
  classical
  have hex : ∃ i : ℕ,w<v i := ⟨J,hw⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (n:=Nat.find hex) (by
    intro h
    have hh := Nat.find_spec hex
    rw [h] at hh
    exact (not_lt.mpr hu) hh)
  have hjJ : j<J := by have h := Nat.find_min' hex hw; omega
  have hwj : v j≤w := le_of_not_gt (Nat.find_min hex (show j<Nat.find hex by omega))
  have hwj' : w≤v (j+1) := by change w≤v j.succ; rw [←hj]; exact (Nat.find_spec hex).le
  let f i := segmentSum S c (v i) (v (i+1))
  let b i := ∑ n ∈ S.filter (fun n : ℕ => v i<(n:ℝ) ∧ (n:ℝ)≤v (i+1)),‖c n‖
  have hf : ‖∑ i ∈ range j,f i‖^2≤(J:ℝ)*(∑ i ∈ range J,‖f i‖^2) := by
    have hi := GoldbachBeaumontSharpBoxes.norm_finset_sum_sq (range j) f
    simp only [card_range] at hi
    exact hi.trans (mul_le_mul (by exact_mod_cast hjJ.le)
      (sum_le_sum_of_subset_of_nonneg (range_mono hjJ.le) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have hb : ‖segmentSum S c (v j) w‖^2≤ ∑ i ∈ range J,(b i)^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (segment_sum_norm S c (v j) w (v (j+1)) hwj') 2).trans
      (single_le_sum (fun i (_ : i∈range J) => sq_nonneg (b i)) (mem_range.mpr hjJ))
  rw [←segment_sum_adjacent S c (hv (Nat.zero_le j)) hwj,←grid_sum_telescope S c v hv j]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (∑ i ∈ range j,f i) (segmentSum S c (v j) w)) 2
  exact hn.trans (by nlinarith only [hf,hb,sq_nonneg (‖∑ i ∈ range j,f i‖-‖segmentSum S c (v j) w‖)])

private noncomputable def movingLog {E : Type*} [AddCommMonoid E] (S : Finset ℕ)
    (a : ℕ → ℝ) (c : ℕ → E) (T u : ℝ) :=
  ∑ n ∈ S.filter (fun n => u<a n ∧ a n≤u+1/T),c n

private theorem moving_log_indicators {E : Type*} [AddCommMonoid E] (S : Finset ℕ)
    (a : ℕ → ℝ) (c : ℕ → E) (T : ℝ) :
    movingLog S a c T = fun u => ∑ n ∈ S,(Set.Ico (a n-1/T) (a n)).indicator (fun _ : ℝ => c n) u := by
  funext u
  simp only [movingLog,sum_filter]
  apply sum_congr rfl
  intro n _
  have he : u<a n ∧ a n≤u+1/T ↔ u∈Set.Ico (a n-1/T) (a n) := by
    change _ ↔ a n-1/T≤u ∧ u<a n
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith only [h,h']
  by_cases h : u∈Set.Ico (a n-1/T) (a n)
  · rw [ite_eq_left (he.mpr h),Set.indicator_of_mem h]
  · rw [ite_eq_right (fun h' => h (he.mp h')),Set.indicator_of_notMem h]

private theorem moving_log_two {E : Type*} [NormedAddCommGroup E] (S : Finset ℕ) (a : ℕ → ℝ)
    (c : ℕ → E) (T : ℝ) : MeasureTheory.MemLp (movingLog S a c T) 2 MeasureTheory.volume := by
  rw [moving_log_indicators]
  exact MeasureTheory.memLp_finsetSum S fun n _ =>
    MeasureTheory.memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet (c n) (.inr measure_Ico_lt_top.ne)

private theorem moving_log_mass (S : Finset ℕ) (a w : ℕ → ℝ) {T : ℝ} (hT : 0<T) :
    (∫ u : ℝ,movingLog S a w T u) = (1/T)*∑ n ∈ S,w n := by
  rw [moving_log_indicators,MeasureTheory.integral_finsetSum,Finset.mul_sum]
  · apply sum_congr rfl
    intro n _
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico_of_le
      (show a n-1/T≤a n by linarith only [one_div_pos.mpr hT]),smul_eq_mul]
    ring
  · intro n _
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Ico).2
      (MeasureTheory.integrableOn_const measure_Ico_lt_top.ne)

private theorem log_card_bound (N : ℕ) {T : ℝ} (hT : 0<T) (u : ℝ) :
    (((Icc 1 N).filter (fun n : ℕ => u<Real.log n ∧ Real.log n≤u+1/T)).card:ℝ) ≤ N/T+1 := by
  let s := (Icc 1 N).filter (fun n : ℕ => u<Real.log n ∧ Real.log n≤u+1/T)
  by_cases hs : s.Nonempty
  · let l := s.min' hs
    let r := s.max' hs
    have hl := mem_filter.mp (s.min'_mem hs)
    have hr := mem_filter.mp (s.max'_mem hs)
    have h₁ : u<Real.log l := hl.2.1
    have h₂ : Real.log r≤u+1/T := hr.2.2
    have hpos : 0<(l:ℝ) := by exact_mod_cast (mem_Icc.mp hl.1).1
    have hpos' : 0<(r:ℝ) := by exact_mod_cast (mem_Icc.mp hr.1).1
    have hcap : (r:ℝ)≤N := by exact_mod_cast (mem_Icc.mp hr.1).2
    have hd := ShortAP.log_window_diameter hT hpos hpos' hcap (by linarith only [h₁,h₂])
    have hsub : s ⊆ Icc l r := fun n hn => mem_Icc.mpr ⟨s.min'_le _ hn,s.le_max' _ hn⟩
    have hlr : l≤r := s.min'_le _ (s.max'_mem hs)
    change (s.card:ℝ)≤_
    calc _ ≤ ((Icc l r).card:ℝ) := by exact_mod_cast card_le_card hsub
         _ = (r:ℝ)-l+1 := by rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]; ring
         _ ≤ _ := by linarith only [hd]
  · change (s.card:ℝ)≤_
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
    positivity

private theorem absolute_log_mean (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0<T) :
    (∫ u : ℝ,(movingLog (Icc 1 N) (fun n => Real.log n) (fun n => ‖c n‖) T u)^2) ≤
      ((N:ℝ)/T+1)/T * ∑ n ∈ Icc 1 N,‖c n‖^2 := by
  let S := Icc 1 N
  let a (n : ℕ) := Real.log n
  let D := (N:ℝ)/T+1
  have hi : MeasureTheory.Integrable (movingLog S a (fun n => ‖c n‖^2) T) := by
    rw [moving_log_indicators]
    exact MeasureTheory.integrable_finsetSum _ (fun n _ =>
      (MeasureTheory.integrable_indicator_iff measurableSet_Ico).2 (MeasureTheory.integrableOn_const measure_Ico_lt_top.ne))
  have hh := (moving_log_two S a (fun n => ‖c n‖) T).integrable_sq
  calc _ ≤ ∫ u : ℝ,D*movingLog S a (fun n => ‖c n‖^2) T u := by
         apply MeasureTheory.integral_mono hh (hi.const_mul D)
         intro u
         let B := S.filter (fun n => u<a n ∧ a n≤u+1/T)
         have hsq := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun n => ‖c n‖)
         simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hsq
         exact hsq.trans (mul_le_mul_of_nonneg_right (log_card_bound N hT u) (sum_nonneg (fun _ _ => sq_nonneg _)))
       _ = _ := by rw [MeasureTheory.integral_const_mul,moving_log_mass S a _ hT]; dsimp only [D]; ring

private theorem moving_log_mellin (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0<T) :
    2*Real.pi*(∫ u : ℝ,‖movingLog (Icc 1 N) (fun n => Real.log n) c T u‖^2) =
    2*Real.pi*(∫ y in Set.Ioi (0:ℝ),y⁻¹*‖localMellinSum (Icc 1 N) c y T‖^2) :=
  (ShortAP.window_plancherel (Icc 1 N) (fun n => Real.log n) c hT).trans
    (ShortAP.multiplicative_window_plancherel (Icc 1 N) (fun _ hn => (mem_Icc.mp hn).1) c hT).symm

private noncomputable def gridMajorant (N J : ℕ) (c : ℕ → ℂ) (T u : ℝ) :=
  let a (n : ℕ) := Real.log n
  2*(J:ℝ)*(∑ i ∈ range J,‖movingLog (Icc 1 N) a c T (u+i/T)‖^2)+
    2*(∑ i ∈ range J,(movingLog (Icc 1 N) a (fun n => ‖c n‖) T (u+i/T))^2)

private theorem angular_grid_bound (N J : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0<T) (u w : ℝ)
    (hl : Real.exp u≤w) (hw : w<Real.exp (u+J/T)) :
    ‖segmentSum (Icc 1 N) c (Real.exp u) w‖^2≤gridMajorant N J c T u := by
  let v (i : ℕ) := Real.exp (u+i/T)
  let S := Icc 1 N
  let a (n : ℕ) := Real.log n
  have hmono : Monotone v := fun _ _ hij => Real.exp_le_exp.mpr
    (add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast hij) hT.le) _)
  have h₀ : v 0=Real.exp u := by simp [v]
  have hs i : S.filter (fun n : ℕ => v i<(n:ℝ) ∧ (n:ℝ)≤v (i+1))=
      S.filter (fun n => u+i/T<a n ∧ a n≤(u+i/T)+1/T) := by
    apply filter_congr
    intro n hn
    have hp : 0<(n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    dsimp only [v,a]
    rw [←Real.log_lt_log_iff (Real.exp_pos _) hp,←Real.log_le_log_iff hp (Real.exp_pos _),
      Real.log_exp,Real.log_exp,Nat.cast_add,Nat.cast_one,add_div,←add_assoc]
  have h := grid_partial_square S c v hmono (w:=w) (J:=J) (h₀.symm ▸ hl) hw
  rw [h₀] at h
  simp only [segmentSum,hs] at h
  exact h

private theorem sum_translated_integral (f : ℝ → ℝ) (hf : MeasureTheory.Integrable f)
    (J : ℕ) (b : ℕ → ℝ) :
    MeasureTheory.Integrable (fun u : ℝ => ∑ i ∈ range J,f (u+b i)) ∧
    (∫ u : ℝ,∑ i ∈ range J,f (u+b i))=(J:ℝ)*∫ u : ℝ,f u := by
  have h i : MeasureTheory.Integrable (fun u : ℝ => f (u+b i)) :=
    (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (b i)).integrable_comp_of_integrable hf
  refine ⟨MeasureTheory.integrable_finsetSum _ (fun i _ => h i),?_⟩
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => h i)]
  simp [MeasureTheory.integral_add_right_eq_self]

private theorem grid_majorant_mean (N J : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 0<T) :
    MeasureTheory.Integrable (gridMajorant N J c T) ∧ (∫ u : ℝ,gridMajorant N J c T u) ≤
    2*(J:ℝ)^2*(∫ u : ℝ,‖movingLog (Icc 1 N) (fun n => Real.log n) c T u‖^2) +
    2*J*(((N:ℝ)/T+1)/T)*(∑ n ∈ Icc 1 N,‖c n‖^2) := by
  let S := Icc 1 N
  let a (n : ℕ) := Real.log n
  let f u := ‖movingLog S a c T u‖^2
  let g u := (movingLog S a (fun n => ‖c n‖) T u)^2
  obtain ⟨hF,hf⟩ := sum_translated_integral f (moving_log_two S a c T).norm.integrable_sq J (fun i => (i:ℝ)/T)
  obtain ⟨hG,hg⟩ := sum_translated_integral g (moving_log_two S a (fun n => ‖c n‖) T).integrable_sq J (fun i => (i:ℝ)/T)
  have ha := absolute_log_mean N c hT
  refine ⟨(hF.const_mul (2*J)).add (hG.const_mul 2),?_⟩
  unfold gridMajorant
  rw [MeasureTheory.integral_add (hF.const_mul (2*J)) (hG.const_mul 2),
    MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul]
  change (2*J)*(∫ u : ℝ,∑ i ∈ range J,f (u+i/T))+2*(∫ u : ℝ,∑ i ∈ range J,g (u+i/T))≤_
  rw [hf,hg]
  change (∫ u : ℝ,g u)≤_ at ha
  calc _ ≤ (2*J)*((J:ℝ)*∫ u : ℝ,f u)+2*(J*(((N:ℝ)/T+1)/T*(∑ n ∈ S,‖c n‖^2))) := by gcongr
       _ = _ := by dsimp only [f,a,S]; ring

private noncomputable def clippedRange (N : ℕ) (a b : ℝ) :=
  (Icc 1 N).filter (fun n : ℕ => a<(n:ℝ) ∧ (n:ℝ)≤b)

private theorem clipped_segment (N : ℕ) (c : ℕ → ℂ) (a b y w : ℝ) (hab : a≤b) :
    segmentSum (clippedRange N a b) c y w =
    segmentSum (Icc 1 N) c y (max y (min w b))-segmentSum (Icc 1 N) c y (max y (min w a)) := by
  simp only [segmentSum,clippedRange,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hy : y<(n:ℝ)
  · have he (e : ℝ) : (n:ℝ) ≤ max y (min w e) ↔ (n:ℝ)≤w ∧ (n:ℝ)≤e := by
      rw [le_max_iff,le_min_iff,or_iff_right (not_le.mpr hy)]
    by_cases hw : (n:ℝ)≤w
    · by_cases h : a<(n:ℝ)
      · simp [he,hy,hw,h,not_le.mpr h]
      · have ha := le_of_not_gt h
        simp [he,hy,hw,h,ha,ha.trans hab]
    · simp [he,hy,hw]
  · simp [hy]

private theorem clipped_window_zero (N : ℕ) (c : ℕ → ℂ) (a b y h : ℝ)
    (hgap : y+h≤a ∨ (N:ℝ)≤y) : segmentSum (clippedRange N a b) c y (y+h)=0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨hn',hl,hh⟩ := mem_filter.mp hn
  obtain ⟨hs,ha,_⟩ := mem_filter.mp hn'
  rcases hgap with he|he
  · exact False.elim ((not_lt.mpr (hh.trans he)) ha)
  · have hnN : (n:ℝ)≤N := by exact_mod_cast (mem_Icc.mp hs).2
    exact False.elim ((not_lt.mpr (hnN.trans he)) hl)

private theorem clipped_grid_bound (N J : ℕ) (c : ℕ → ℂ) {T a b h : ℝ} (hT : 0<T) (hab : a≤b)
    (hh : 0≤h) (u : ℝ) (hw : Real.exp u+h<Real.exp (u+J/T)) :
    ‖segmentSum (clippedRange N a b) c (Real.exp u) (Real.exp u+h)‖^2≤4*gridMajorant N J c T u := by
  let S := Icc 1 N
  let y := Real.exp u
  let f e := segmentSum S c y (max y (min (y+h) e))
  have hp e : ‖f e‖^2≤gridMajorant N J c T u := angular_grid_bound N J c hT u _
    (le_max_left ..) ((max_le (le_add_of_nonneg_right hh) (min_le_left ..)).trans_lt hw)
  rw [clipped_segment N c a b _ _ hab]
  change ‖f b-f a‖^2≤_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith only [hp a,hp b,sq_nonneg (‖f b‖-‖f a‖)])

private theorem clipped_additive_energy (N J : ℕ) (c : ℕ → ℂ) {T a b h : ℝ}
    (hT : 0<T) (hab : a≤b) (hh : 0<h) (ha : 2*h≤a) (hcover : h<(a/2)*(J/T)) :
    (∫ y : ℝ,‖segmentSum (clippedRange N a b) c y (y+h)‖^2) ≤
      4*N*(∫ u : ℝ,gridMajorant N J c T u) := by
  let f y := ‖segmentSum (clippedRange N a b) c y (y+h)‖^2
  have ho : (∫ y in Set.Ioi (0:ℝ),f y)=∫ y : ℝ,f y :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have hy' : y≤0 := le_of_not_gt hy
      simp only [f,clipped_window_zero N c a b y h (Or.inl (by linarith only [hy',ha,hh])),norm_zero,zero_pow (by decide : 2≠0)])
  have hi := (grid_majorant_mean N J c hT).1
  have hmajor u : 0≤gridMajorant N J c T u := by unfold gridMajorant; positivity
  change (∫ y : ℝ,f y)≤_
  rw [←ho,←MeasureTheory.integral_comp_exp,←MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun u => show 0≤Real.exp u • f (Real.exp u) by rw [smul_eq_mul]; positivity))
    (hi.const_mul (4*N))
  filter_upwards with u
  rw [smul_eq_mul]
  let y := Real.exp u
  by_cases hgap : y+h≤a ∨ (N:ℝ)≤y
  · change y*(‖segmentSum (clippedRange N a b) c y (y+h)‖^2)≤(4*N)*gridMajorant N J c T u
    rw [clipped_window_zero N c a b y h hgap,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
    exact mul_nonneg (by positivity) (hmajor u)
  · push Not at hgap
    have hhalf : a/2≤y := by linarith only [hgap.1,ha]
    have hstep : h<y*((J:ℝ)/T) := hcover.trans_le (mul_le_mul_of_nonneg_right hhalf (by positivity))
    have hexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((J:ℝ)/T)) (Real.exp_pos u).le
    have hw : Real.exp u+h<Real.exp (u+J/T) := by
      rw [Real.exp_add]
      dsimp only [y] at hstep
      linarith only [hexp,hstep]
    have hpt := clipped_grid_bound N J c hT hab hh.le u hw
    exact (mul_le_mul hgap.2.le hpt (sq_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)

private theorem additive_fourier_cutoff (S : Finset ℕ) (c : ℕ → ℂ) {H : ℝ} (hH : 0<H) :
    (∫ t in -H..H,‖∑ n ∈ S,oscillation (-t*n)*c n‖^2) ≤
      8*Real.pi*H^2*(∫ y : ℝ,‖segmentSum S c y (y+1/H)‖^2) := by
  apply (ShortAP.finite_fourier_cutoff S (fun n => (n:ℝ)) c hH).trans_eq
  congr 1
  apply MeasureTheory.integral_congr_ae
  have hs : ∀ᵐ y : ℝ, ∀ n ∈ S,y∈Set.Ico ((n:ℝ)-1/H) n ↔ y∈Set.Ioc ((n:ℝ)-1/H) n :=
    (Filter.eventually_all_finset S).2 fun _ _ => MeasureTheory.Ico_ae_eq_Ioc
  filter_upwards [hs] with y hy
  congr 2
  change (∑ n ∈ S,(Set.Ioc ((n:ℝ)-1/H) n).indicator (fun _ : ℝ => c n) y) = segmentSum S c y (y+1/H)
  rw [segmentSum,sum_filter]
  apply sum_congr rfl
  intro n hn
  have he : y<(n:ℝ) ∧ (n:ℝ)≤y+1/H ↔ y∈Set.Ioc ((n:ℝ)-1/H) n := by
    rw [←hy n hn,Set.mem_Ico]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith only [h,h']
  simp only [Set.indicator_apply,he]

private theorem packet_scalar {N T H J B C d : ℝ} (hN : 0<N) (hT : 0<T) (hH : 0<H)
    (hJ : 0<J) (hB : 0≤B) (hC : 0≤C) (hd : 1≤d) (hTN : T≤N)
    (hscale : J*N*H≤256*T) (hroom : d*B≤J) :
    H^2*(2*J^2*(C*(N/(T*d))^2)+2*J*((N/T+1)/T)*(N*B)) ≤
      (2*C+4)*256^2/d := by
  let v := J*N*H/T
  have hv : 0≤v := by dsimp only [v]; positivity
  have hu : v≤256 := (div_le_iff₀ hT).mpr hscale
  have hsq := pow_le_pow_left₀ hv hu 2
  have hdp := zero_lt_one.trans_le hd
  have hpart : H^2*(2*J^2*(C*(N/(T*d))^2))≤2*C*256^2/d := calc
    _ = (2*C)*v^2/d^2 := by dsimp only [v]; ring
    _ ≤ (2*C)*256^2/d^2 := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hdp (by nlinarith only [hd,sq_nonneg (d-1)])
  have hcnt : N/T+1≤2*(N/T) := by linarith only [(one_le_div hT).mpr hTN]
  have hb : B/J≤1/d := (div_le_div_iff₀ hJ hdp).mpr (by simpa only [one_mul,mul_comm B] using hroom)
  have hlast : H^2*(2*J*((N/T+1)/T)*(N*B))≤4*256^2/d := calc
    _ ≤ H^2*(2*J*((2*(N/T))/T)*(N*B)) := by gcongr
    _ = 4*v^2*(B/J) := by dsimp only [v]; field_simp; ring
    _ ≤ 4*256^2*(1/d) := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hb (by positivity) (by norm_num)
    _ = _ := by ring
  rw [mul_add]
  exact (add_le_add hpart hlast).trans_eq (by ring)

private theorem packet_from_log (N J : ℕ) (c : ℕ → ℂ) {a b H T d B C : ℝ}
    (hN : 0<N) (hJ : 0<J) (hT : 0<T) (hH : 0<H) (hd : 1≤d) (hB : 0≤B) (hC : 0≤C)
    (hab : a≤b) (ha : 2*(1/H)≤a) (hcover : 1/H<a/2*(J/T))
    (hTN : T≤N) (hscale : (J:ℝ)*N*H≤256*T) (hroom : d*B≤J)
    (hlog : (∫ u : ℝ,‖movingLog (Icc 1 N) (fun n => Real.log n) c T u‖^2)≤C*((N:ℝ)/(T*d))^2)
    (hcoeff : (∑ n ∈ Icc 1 N,‖c n‖^2)≤N*B) :
    (∫ t in -H..H,‖∑ n ∈ clippedRange N a b,oscillation (-t*n)*c n‖^2) ≤
      32*Real.pi*((2*C+4)*256^2)*N/d := by
  have hi := clipped_additive_energy N J c hT hab (one_div_pos.mpr hH) ha hcover
  have hg := (grid_majorant_mean N J c hT).2
  have hb := hg.trans (add_le_add (mul_le_mul_of_nonneg_left hlog (by positivity))
    (mul_le_mul_of_nonneg_left hcoeff (by positivity)))
  have hf := additive_fourier_cutoff (clippedRange N a b) c hH
  have hp := packet_scalar (by exact_mod_cast hN) hT hH (by exact_mod_cast hJ) hB hC hd hTN hscale hroom
  apply (hf.trans (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hb (by positivity))) (by positivity))).trans
  calc _ = (32*Real.pi*N)*(H^2*(2*(J:ℝ)^2*(C*((N:ℝ)/(T*d))^2)+2*J*(((N:ℝ)/T+1)/T)*(N*B))) := by ring
       _ ≤ (32*Real.pi*N)*((2*C+4)*256^2/d) := mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by ring

private noncomputable def meshHeight (N J : ℕ) (H : ℝ) := (J:ℝ)*N*H/256

/-- Small additive-frequency packets of the actual prime product, with both physical endpoints
arbitrary within the given central band. -/
private theorem rectangle_additive_packet (A K : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℕ in atTop,
    ∀ Q L M : ℕ, P≤Q → Q≤2*P → Q≤L → L≤M → M≤2*L → L≤P^3 →
    ∀ (q : ℕ) [NeZero q], (q:ℝ)≤(Real.log P)^K → ∀ (χ : DirichletCharacter ℂ q) (a b H : ℝ) (J : ℕ),
    let N := 4*P*L
    let T := meshHeight N J H
    0<H → 0<J → a≤b → (N:ℝ)≤64*a → 2*(1/H)≤a → 2≤T →
    (Real.log P)^A*(2*(1+(1+Real.log N)^4))≤J → T*(Real.log P)^(A+2) ≤ min ((P:ℝ)^2/2) (L:ℝ) →
    (∫ t in -H..H,‖∑ n ∈ clippedRange N a b,oscillation (-t*n)*rectangleResidual χ P Q L M n‖^2) ≤
      C*N/(Real.log P)^A := by
  obtain ⟨C,hC,h⟩ := rectangle_short_window_saving A K
  refine ⟨32*Real.pi*((2*C+4)*256^2),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with P hh hP hL
  change 1≤Real.log P at hL
  intro Q L M hPQ hQ hQL hLM hM hsize q _ hq χ a b H J N T hH hJ hab ha ha' hT hroom hu
  let c := rectangleResidual χ P Q L M
  let d := (Real.log P)^A
  let B := 2*(1+(1+Real.log N)^4)
  have hp : 0<P := hP
  have hl := hp.trans_le (hPQ.trans hQL)
  have hn : 0<N := by dsimp only [N]; positivity
  have hnr : 0<(N:ℝ) := by exact_mod_cast hn
  have hjr : 0<(J:ℝ) := by exact_mod_cast hJ
  have ht : 0<T := by linarith
  have hd : 1≤d := one_le_pow₀ hL
  have hdp := zero_lt_one.trans_le hd
  have hcap := (le_min_iff.mp hu).2
  have hlN : (L:ℝ)≤N := by
    exact_mod_cast (show L≤N by dsimp only [N]; exact Nat.le_mul_of_pos_left _ (by positivity))
  have hTN : T≤N := (le_mul_of_one_le_right ht.le (one_le_pow₀ hL (n:=A+2))).trans (hcap.trans hlN)
  have he : (J:ℝ)*N*H=256*T := by dsimp only [T,meshHeight]; ring
  have hcov : 1/H<a/2*(J/T) := by
    apply (div_lt_iff₀ hH).mpr
    rw [show a/2*((J:ℝ)/T)*H=(a*J*H)/(2*T) by ring]
    apply (lt_div_iff₀ (by positivity : 0<2*T)).mpr
    have hap : 0<a := by linarith only [hnr,ha]
    have hs : (J:ℝ)*N*H≤(J:ℝ)*(64*a)*H := by gcongr
    nlinarith only [he,hs,mul_pos (mul_pos hap hjr) hH]
  have henergy := rectangle_residual_energy χ (P:=P) (Q:=Q) (L:=L) (M:=M) hp hL (hPQ.trans hQL) N
  have hcoef : (∑ n ∈ Icc 1 N,‖c n‖^2)≤N*B := henergy.trans_eq (by dsimp only [B]; ring)
  have hwin := hh Q L M hPQ hQ hQL hLM hM hsize q hq χ T hT hu
  rw [←moving_log_mellin N c ht] at hwin
  have hlogs : (∫ u : ℝ,‖movingLog (Icc 1 N) (fun n => Real.log n) c T u‖^2)≤C*((N:ℝ)/(T*d))^2 := by
    have hnlog : 0≤∫ u : ℝ,‖movingLog (Icc 1 N) (fun n => Real.log n) c T u‖^2 := MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have hc := (le_mul_of_one_le_left hnlog (by linarith only [Real.pi_gt_three] : 1≤2*Real.pi)).trans hwin
    have hprod : (P:ℝ)*L≤N := by dsimp only [N]; push_cast; nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) P) (Nat.cast_nonneg (α:=ℝ) L)]
    exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hprod (mul_pos ht hdp).le) 2) hC.le)
  have hb₀ : 0≤B := by dsimp only [B]; positivity
  exact packet_from_log N J c hn hJ ht hH hd hb₀ hC.le hab ha' hcov hTN he.le hroom hlogs hcoef

private theorem unit_sum_total {q : ℕ} [NeZero q] (v : ZMod q → ℂ) :
    (∑ r : ZMod q,if IsUnit r then v r else 0)=∑ u : (ZMod q)ˣ,v u := by
  classical
  rw [←sum_filter]
  have he : univ.filter (IsUnit : ZMod q → Prop)=
      (univ : Finset (ZMod q)ˣ).map ⟨(↑),Units.val_injective⟩ := by ext r; simp [IsUnit]
  rw [he,sum_map]
  rfl

private theorem character_average {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℂ) :
    (M/(q.totient:ℂ))*(∑ u : (ZMod q)ˣ,χ u)=characterMain χ*M := by
  classical
  have hh : (∑ u : (ZMod q)ˣ,χ u)=∑ r : ZMod q,χ r := by
    rw [←unit_sum_total]
    apply sum_congr rfl
    intro r _
    by_cases h : IsUnit r <;> simp [h,MulChar.map_nonunit]
  rw [hh]
  by_cases hχ : χ=1
  · subst χ
    rw [MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient,div_mul_cancel₀ _ (by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne')]
    simp [characterMain]
  · simp [characterMain,hχ,MulChar.sum_eq_zero_of_ne_one hχ]

private noncomputable def unitResidual {q : ℕ} [NeZero q] (S : Finset ℕ) (w : ℕ → ℂ)
    (M : ℂ) (r : ZMod q) :=
  (∑ n ∈ S.filter (fun n : ℕ => (n:ZMod q)=r),w n)-if IsUnit r then M/q.totient else 0

private theorem residual_transform {q : ℕ} [NeZero q] (S : Finset ℕ) (w : ℕ → ℂ) (M : ℂ) (v : ZMod q → ℂ) :
    (∑ r : ZMod q,unitResidual S w M r*v r) =
      (∑ n ∈ S,w n*v (n:ZMod q))-(M/(q.totient:ℂ))*(∑ u : (ZMod q)ˣ,v u) := by
  classical
  unfold unitResidual
  simp_rw [sub_mul,sum_sub_distrib]
  congr 1
  · simp_rw [sum_mul]
    have he (r : ZMod q) : (∑ n ∈ S.filter (fun n : ℕ => (n:ZMod q)=r),w n*v r)=
        ∑ n ∈ S.filter (fun n : ℕ => (n:ZMod q)=r),w n*v (n:ZMod q) :=
      sum_congr rfl (fun n hn => by rw [(mem_filter.mp hn).2])
    simp_rw [he]
    exact sum_fiberwise S (fun n : ℕ => (n:ZMod q)) _
  · rw [←unit_sum_total,mul_sum]
    apply sum_congr rfl
    intro r _
    by_cases hr : IsUnit r <;> simp [hr]

private theorem unit_spectrum_bound {q : ℕ} [NeZero q] (S : Finset ℕ) (w : ℕ → ℂ) (M : ℂ)
    (hu : ∀ n ∈ S, ¬IsUnit (n:ZMod q) → w n=0) (a : ZMod q) :
    ‖(∑ n ∈ S,w n*ZMod.stdAddChar (a*(n:ZMod q)))-GoldbachGRHWindow.additiveModel q a*M‖^2 ≤
      ((q:ℝ)/q.totient)*∑ χ : DirichletCharacter ℂ q,‖(∑ n ∈ S,w n*χ (n:ZMod q))-characterMain χ*M‖^2 := by
  classical
  let f := unitResidual (q:=q) S w M
  have hz r (hr : ¬IsUnit r) : f r=0 := by
    unfold f unitResidual
    rw [ite_eq_right hr,sub_zero]
    apply sum_eq_zero
    intro n hn
    obtain ⟨hs,he⟩ := mem_filter.mp hn
    exact hu n hs (he.symm ▸ hr)
  have heq : (∑ r ∈ univ.filter (IsUnit : ZMod q → Prop),‖f r‖^2)=∑ r : ZMod q,‖f r‖^2 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro r _
    by_cases h : IsUnit r <;> simp [h,hz]
  have hχ (χ : DirichletCharacter ℂ q) := (residual_transform S w M (fun r => χ r)).trans
    (congrArg (fun z => (∑ n ∈ S,w n*χ (n:ZMod q))-z) (character_average χ M))
  have hA := (residual_transform S w M (fun r => ZMod.stdAddChar (a*r))).trans
    (show _=(∑ n ∈ S,w n*ZMod.stdAddChar (a*(n:ZMod q)))-GoldbachGRHWindow.additiveModel q a*M by
      unfold GoldbachGRHWindow.additiveModel
      ring)
  have hmain := GoldbachGRHWindow.multiplicative_energy f
  rw [heq] at hmain
  change (∑ χ : DirichletCharacter ℂ q,‖∑ r : ZMod q,unitResidual S w M r*χ r‖^2)=_ at hmain
  simp_rw [hχ] at hmain
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [←hA,hmain]
  calc _ ≤ ∑ b : ZMod q,‖∑ r : ZMod q,f r*ZMod.stdAddChar (b*r)‖^2 :=
         single_le_sum (fun _ _ => sq_nonneg _) (mem_univ a)
       _ = _ := (GoldbachGRHWindow.additive_energy f).trans (by field_simp)

private theorem rectangle_unit {P Q L M q n : ℕ} [NeZero q] (hqP : q≤P) (hPL : P≤L)
    (hn : n∈primeRectangle P Q L M) : IsUnit (n:ZMod q) := by
  obtain ⟨⟨p,l⟩,h,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hl⟩ := mem_product.mp h
  obtain ⟨h₁,hp⟩ := mem_filter.mp hp
  obtain ⟨h₂,hl⟩ := mem_filter.mp hl
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  exact Nat.Coprime.mul_left ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos q)
    (hqP.trans_lt (mem_Ioc.mp h₁).1))) ((hl.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos q)
    ((hqP.trans hPL).trans_lt (mem_Ioc.mp h₂).1)))

private noncomputable def additiveResidual {q : ℕ} [NeZero q] (a : ZMod q) (P Q L M n : ℕ) :=
  (if n∈primeRectangle P Q L M then ZMod.stdAddChar (a*(n:ZMod q)) else 0)-
    GoldbachGRHWindow.additiveModel q a*modelRectangle P Q L M n

private theorem packet_unit_transfer {P Q L M q : ℕ} [NeZero q] (hqP : q≤P) (hPL : P≤L)
    (a : ZMod q) (S : Finset ℕ) (t : ℝ) :
    ‖∑ n ∈ S,oscillation (-t*n)*additiveResidual a P Q L M n‖^2 ≤ ((q:ℝ)/q.totient)*
      ∑ χ : DirichletCharacter ℂ q,‖∑ n ∈ S,oscillation (-t*n)*rectangleResidual χ P Q L M n‖^2 := by
  let e (n : ℕ) := oscillation (-t*n)
  let b := modelRectangle P Q L M
  let R := primeRectangle P Q L M
  let w n := if n∈R then e n else 0
  let m := ∑ n ∈ S,e n*b n
  have hu n (_ : n∈S) (h : ¬IsUnit (n:ZMod q)) : w n=0 :=
    ite_eq_right (fun h' => h (rectangle_unit hqP hPL h'))
  have dist (f : ℕ → ℂ) (z : ℂ) :
      (∑ n ∈ S,e n*((if n∈R then f n else 0)-z*b n))=(∑ n ∈ S,w n*f n)-z*m := by
    simp only [m,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    by_cases hn : n∈R <;> simp [w,hn] <;> ring
  have da := dist (fun n => ZMod.stdAddChar (a*(n:ZMod q))) (GoldbachGRHWindow.additiveModel q a)
  have dc (χ : DirichletCharacter ℂ q) := dist (fun n => χ (n:ZMod q)) (characterMain χ)
  change (∑ n ∈ S,e n*additiveResidual a P Q L M n)=_ at da
  change ∀ χ : DirichletCharacter ℂ q,(∑ n ∈ S,e n*rectangleResidual χ P Q L M n)=_ at dc
  change ‖∑ n ∈ S,e n*additiveResidual a P Q L M n‖^2≤(q:ℝ)/q.totient*∑ χ : DirichletCharacter ℂ q,‖∑ n ∈ S,e n*rectangleResidual χ P Q L M n‖^2
  simp_rw [da,dc]
  exact unit_spectrum_bound S w m hu a

private noncomputable def angularPoly (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ S,oscillation (-t*n)*c n

private theorem angular_continuous (S : Finset ℕ) (c : ℕ → ℂ) : Continuous (angularPoly S c) := by
  unfold angularPoly oscillation
  fun_prop

private theorem packet_characters_mean {P Q L M q : ℕ} [NeZero q] (hqP : q≤P) (hPL : P≤L)
    (a : ZMod q) (S : Finset ℕ) {H D : ℝ} (hH : 0≤H)
    (hc : ∀ χ : DirichletCharacter ℂ q,(∫ t in -H..H,‖angularPoly S (rectangleResidual χ P Q L M) t‖^2)≤D) :
    (∫ t in -H..H,‖angularPoly S (additiveResidual a P Q L M) t‖^2)≤q*D := by
  let F (χ : DirichletCharacter ℂ q) t := ‖angularPoly S (rectangleResidual χ P Q L M) t‖^2
  let f t := ‖angularPoly S (additiveResidual a P Q L M) t‖^2
  have hf : Continuous f := (angular_continuous S _).norm.pow 2
  have hF (χ : DirichletCharacter ℂ q) : Continuous (F χ) := (angular_continuous S _).norm.pow 2
  let v := (q:ℝ)/q.totient
  have hcont : Continuous (fun t : ℝ => v*∑ χ,F χ t) := continuous_const.mul (continuous_finsetSum _ fun χ _ => hF χ)
  have hcmp : (∫ t in -H..H,f t) ≤ ∫ t in -H..H,v*∑ χ,F χ t :=
    intervalIntegral.integral_mono (by linarith) (hf.intervalIntegrable ..) (hcont.intervalIntegrable ..)
      (packet_unit_transfer hqP hPL a S)
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    rw [←Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun χ _ => (hF χ).intervalIntegrable ..)] at hcmp
  apply hcmp.trans
  calc _ ≤ v*∑ _χ : DirichletCharacter ℂ q,D := mul_le_mul_of_nonneg_left
         (sum_le_sum (fun χ _ => hc χ)) (by dsimp [v]; positivity)
       _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,hcard,v]; field_simp

private noncomputable def circlePoly (S : Finset ℕ) (c : ℕ → ℂ) (β : ℝ) := ∑ n ∈ S,E (β*n)*c n

private theorem circle_continuous (S : Finset ℕ) (c : ℕ → ℂ) : Continuous (circlePoly S c) := by
  unfold circlePoly E
  fun_prop

private theorem circle_angular (S : Finset ℕ) (c : ℕ → ℂ) (β : ℝ) :
    circlePoly S c β=angularPoly S c (-(2*Real.pi)*β) := by
  apply sum_congr rfl
  intro n _
  unfold E oscillation
  congr 3
  push_cast
  ring

private theorem circle_packet_change (S : Finset ℕ) (c : ℕ → ℂ) (δ : ℝ) :
    (∫ β in -δ..δ,‖circlePoly S c β‖^2) =
      (2*Real.pi)⁻¹*(∫ t in -(2*Real.pi*δ)..(2*Real.pi*δ),‖angularPoly S c t‖^2) := by
  let f t := ‖angularPoly S c t‖^2
  have he (β : ℝ) : ‖circlePoly S c β‖^2=f ((-(2*Real.pi))*β) := congrArg (fun z : ℂ => ‖z‖^2) (circle_angular S c β)
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left f (neg_ne_zero.mpr (by positivity : 2*Real.pi≠0)),smul_eq_mul,
    neg_mul_neg,neg_mul,inv_neg,intervalIntegral.integral_symm (a:=2*Real.pi*δ)]
  ring

private theorem rectangle_rational_packet (A K : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℕ in atTop,
    ∀ Q L M : ℕ, P≤Q → Q≤2*P → Q≤L → L≤M → M≤2*L → L≤P^3 →
    ∀ (q : ℕ) [NeZero q], q≤P → (q:ℝ)≤(Real.log P)^K → ∀ (r : ZMod q) (a b δ : ℝ) (J : ℕ),
    let N := 4*P*L
    let H := 2*Real.pi*δ
    let T := meshHeight N J H
    0<δ → 0<J → a≤b → (N:ℝ)≤64*a → 2*(1/H)≤a → 2≤T →
    (Real.log P)^(A+K)*(2*(1+(1+Real.log N)^4))≤J →
    T*(Real.log P)^((A+K)+2) ≤ min ((P:ℝ)^2/2) (L:ℝ) →
    (∫ β in -δ..δ,‖circlePoly (clippedRange N a b) (additiveResidual r P Q L M) β‖^2) ≤
      C*N/(Real.log P)^A := by
  obtain ⟨C,hC,h⟩ := rectangle_additive_packet (A+K) K
  refine ⟨(2*Real.pi)⁻¹*C,by positivity,?_⟩
  filter_upwards [h,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with P hh hlog
  change 1≤Real.log P at hlog
  intro Q L M hPQ hQ hQL hLM hM hsize q _ hqP hq r a b δ J N H T hδ hJ hab ha hwin hT hJ' hsep
  have hg : 0<Real.log P := zero_lt_one.trans_le hlog
  have hH : 0<H := by dsimp only [H]; positivity
  have hc := packet_characters_mean hqP (hPQ.trans hQL) r (clippedRange N a b) hH.le (fun χ =>
    hh Q L M hPQ hQ hQL hLM hM hsize q hq χ a b H J hH hJ hab ha hwin hT hJ' hsep)
  rw [circle_packet_change]
  have hq' := mul_le_mul_of_nonneg_right hq (show 0≤C*N/(Real.log P)^(A+K) by positivity)
  apply (mul_le_mul_of_nonneg_left (hc.trans hq') (show 0≤(2*Real.pi)⁻¹ by positivity)).trans_eq
  rw [pow_add]
  field_simp

private noncomputable def bandEnvelope (X : ℕ) (β : ℝ) :=
  if β=0 then (X:ℝ) else min (X:ℝ) (2/|β|)

private theorem band_envelope_nonnegative (X : ℕ) (β : ℝ) : 0≤bandEnvelope X β := by
  unfold bandEnvelope
  split_ifs <;> positivity

private theorem small_phase_cap {p X : ℕ} (hp : 0<p) (β : ℝ) (hs : |2*Real.pi*(β*p)|≤1) :
    cap (X/p) (β*p) ≤ bandEnvelope X β/(p:ℝ) := by
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp
  have hcnt : ((X/p:ℕ):ℝ)≤(X:ℝ)/p := by
    apply (le_div_iff₀ hpr).mpr
    exact_mod_cast Nat.div_mul_le_self X p
  by_cases hb : β=0
  · subst β
    simpa [cap,bandEnvelope,E] using hcnt
  have hx : 0 < |β*p| := abs_pos.mpr (mul_ne_zero hb hpr.ne')
  have hsep := oscillation_separated (2*Real.pi*(β*p)) hs
  change |2*Real.pi*(β*p)|/2 ≤ ‖1-E (β*p)‖ at hsep
  rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at hsep
  have hin : |β*p|≤‖1-E (β*p)‖ := (le_mul_of_one_le_left hx.le (by linarith only [Real.pi_gt_three] : 1≤Real.pi)).trans
    (by linarith only [hsep] : Real.pi*|β*p|≤_)
  have hnon : E (β*p)≠1 := by intro he; rw [he,sub_self,norm_zero] at hin; exact hx.not_ge hin
  rw [cap,ite_eq_right hnon,bandEnvelope,ite_eq_right hb,←min_div_div_right hpr.le]
  apply min_le_min hcnt
  exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hx hin).trans_eq (by rw [abs_mul,abs_of_pos hpr]; ring)

private theorem reciprocal_weight_norm {z n : ℕ} (hz : 0<z) (hg : 0<Real.log z) (hn : z≤n) :
    ‖smoothWeight n‖≤1/Real.log z := by
  have h : Real.log z≤Real.log n := Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast hn)
  change ‖(1:ℂ)/(Real.log n:ℂ)‖≤_
  simp only [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hg.trans_le h)]
  exact one_div_le_one_div_of_le hg h

private theorem weighted_linear_band {X z p l u : ℕ} (hp : 0<p) (hz : 0<z) (hg : 0<Real.log z)
    (hl : z≤l) (hu : u≤X/p) (β : ℝ) (hs : |2*Real.pi*(β*p)|≤1) :
    ‖∑ j ∈ Ioc l u,smoothWeight j*E (β*(p*j))‖≤(1/Real.log z)*(bandEnvelope X β/p) := by
  by_cases hlu : l<u
  · let f (j : ℕ) := E (β*((p:ℝ)*j))
    let w (j : ℕ) := 1/Real.log j
    have hpos (j : ℕ) (hj : z≤j) : 0<Real.log j := hg.trans_le (Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast hj))
    have hji {j} (hj : l+1≤j) := hl.trans ((Nat.le_succ l).trans hj)
    have he : Ioc l u=Icc (l+1) u := by ext j; simp only [mem_Ioc,mem_Icc]; omega
    have hbasic j (hj : j∈Icc (l+1) u) : ‖∑ n ∈ Icc (l+1) j,f n‖≤cap (X/p) (β*p) := by
      have hjl := (mem_Icc.mp hj).1
      have hupper := (mem_Icc.mp hj).2.trans hu
      have hset : Icc (l+1) j=Ico (l+1) (l+1+(j-l)) := by ext n; simp only [mem_Icc,mem_Ico]; omega
      rw [hset]
      have hh := sum_Ico_E_le_cap (l+1) (j-l) (X/p) (β*p) (by omega)
      convert hh using 3 with n
      dsimp only [f]
      congr 1
      ring
    have hw j (hj : j∈Icc (l+1) u) : 0≤w j := one_div_nonneg.mpr (hpos j (hji (mem_Icc.mp hj).1)).le
    have hdec j (hj : j∈Ico (l+1) u) : w (j+1)≤w j :=
      one_div_le_one_div_of_le (hpos j (hji (mem_Ico.mp hj).1))
        (Real.log_le_log (by exact_mod_cast hz.trans_le (hji (mem_Ico.mp hj).1)) (by exact_mod_cast Nat.le_succ j))
    have hab := abel_band_bound hlu w f hw hdec hbasic
    have hrep : (∑ j ∈ Ioc l u,smoothWeight j*E (β*(p*j)))=∑ j ∈ Icc (l+1) u,(w j:ℂ)*f j := by
      rw [he]
      apply sum_congr rfl
      intro j _
      simp [w,f,smoothWeight]
    rw [hrep]
    apply hab.trans
    exact mul_le_mul (one_div_le_one_div_of_le hg (Real.log_le_log (by exact_mod_cast hz)
      (by exact_mod_cast hl.trans (Nat.le_succ l)))) (small_phase_cap hp β hs)
      (cap_nonneg ..) (one_div_nonneg.mpr hg.le)
  · have he : Ioc l u=∅ := Ioc_eq_empty_of_le (le_of_not_gt hlu)
    rw [he,sum_empty,norm_zero]
    exact mul_nonneg (one_div_nonneg.mpr hg.le) (div_nonneg (band_envelope_nonnegative X β) (Nat.cast_nonneg _))

private noncomputable def semiprimeModel (z w A B : ℕ) (β : ℝ) :=
  ∑ p ∈ Ioc z w,smoothWeight p*(∑ l ∈ Ioc (max w (A/p)) (B/p),smoothWeight l*E (β*(p*l)))

private theorem smooth_semiprime_envelope {z w A B : ℕ} (hz : 0<z) (hg : 0<Real.log z) (hzw : z≤w)
    (β : ℝ) (hs : |2*Real.pi*β| *w≤1) :
    ‖semiprimeModel z w A B β‖ ≤ ((1+Real.log w)/(Real.log z)^2)*bandEnvelope B β := by
  let D := bandEnvelope B β
  have hD : 0≤D := band_envelope_nonnegative B β
  have hmain p (hp : p∈Ioc z w) : ‖smoothWeight p*(∑ l ∈ Ioc (max w (A/p)) (B/p),smoothWeight l*E (β*(p*l)))‖ ≤
      (D/(Real.log z)^2)*(1/(p:ℝ)) := by
    have hl := (mem_Ioc.mp hp).1
    have hpr := hz.trans hl
    have hsmall : |2*Real.pi*(β*p)|≤1 := by
      rw [←mul_assoc,abs_mul (2*Real.pi*β) (p:ℝ),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Ioc.mp hp).2) (abs_nonneg _)).trans hs
    rw [norm_mul]
    have hw := weighted_linear_band (X:=B) (l:=max w (A/p)) hpr hz hg (hzw.trans (le_max_left ..)) le_rfl β hsmall
    exact (mul_le_mul (reciprocal_weight_norm hz hg hl.le) hw (norm_nonneg _)
      (one_div_nonneg.mpr hg.le)).trans_eq (by dsimp only [D]; ring)
  have hsub : Ioc z w ⊆ Icc 1 w := fun _ hn => mem_Icc.mpr ⟨hz.trans (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩
  have hsum : (∑ p ∈ Ioc z w,1/(p:ℝ))≤1+Real.log w := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using harmonic_le_one_add_log w
  apply (norm_sum_le ..).trans
  apply (sum_le_sum hmain).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hD (sq_nonneg _))).trans_eq (by dsimp only [D]; ring)

private noncomputable def productBand (P Q L M A B : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ p ∈ Ioc P Q,∑ l ∈ Ioc L M,if p*l∈Ioc A B then f p l else 0

private theorem product_band_sub (P Q L M A B : ℕ) (f g : ℕ → ℕ → ℂ) (z : ℂ) :
    productBand P Q L M A B (fun p l => f p l-z*g p l)=
      productBand P Q L M A B f-z*productBand P Q L M A B g := by
  unfold productBand
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  by_cases h : p*l∈Ioc A B <;> simp [h]

private theorem rational_modulation {q : ℕ} [NeZero q] (r n : ℕ) (β : ℝ) :
    E (β*n)*ZMod.stdAddChar ((r:ZMod q)*(n:ZMod q))=E (((r:ℝ)/q+β)*n) := by
  rw [GoldbachGRHWindow.stdAddChar_nat_pair]
  change E (β*n)*E ((r:ℝ)*n/q)=_
  rw [←E_add]
  congr 1
  ring

private theorem clipped_rectangle_product {P Q L M N : ℕ} (hN : Q*M≤N) (A B p l : ℕ)
    (hp : p∈Ioc P Q) (hl : l∈Ioc L M) :
    p*l∈clippedRange N A B ↔ p*l∈Ioc A B := by
  have hpos := Nat.mul_pos ((Nat.zero_le P).trans_lt (mem_Ioc.mp hp).1) ((Nat.zero_le L).trans_lt (mem_Ioc.mp hl).1)
  have htop := (Nat.mul_le_mul (mem_Ioc.mp hp).2 (mem_Ioc.mp hl).2).trans hN
  simp only [clippedRange,mem_filter,mem_Icc,mem_Ioc,Nat.cast_lt,Nat.cast_le]
  exact ⟨And.right,fun h => ⟨⟨hpos,htop⟩,h⟩⟩

private theorem clipped_prime_box {P Q L M N : ℕ} (hQL : Q≤L) (hN : Q*M≤N) (A B : ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ clippedRange N A B,if n∈primeRectangle P Q L M then w n else 0)=
    productBand P Q L M A B (fun p l => if p.Prime ∧ l.Prime then w (p*l) else 0) := by
  let S := clippedRange N A B
  let R := primeRectangle P Q L M
  have he : S.filter (·∈R)=R.filter (·∈S) := by ext n; simp [and_comm]
  change (∑ n ∈ S,if n∈R then w n else 0)=_
  rw [←sum_filter,he,sum_filter,ordered_prime_products P Q L M hQL]
  unfold productBand
  simp only [sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hp' : p.Prime
  · rw [ite_eq_left hp']
    apply sum_congr rfl
    intro l hl
    have hm := clipped_rectangle_product hN A B p l hp hl
    change p*l∈S ↔ p*l∈Ioc A B at hm
    by_cases hl' : l.Prime <;> simp [hp',hl',hm]
  · simp [hp']

private theorem clipped_model_box {P Q L M N : ℕ} (hN : Q*M≤N) (A B : ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ clippedRange N A B,modelRectangle P Q L M n*w n)=
    productBand P Q L M A B (fun p l => smoothWeight p*smoothWeight l*w (p*l)) := by
  rw [modelRectangle,bilinearCoefficient_sum]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro l hl
  simp only [clipped_rectangle_product hN A B p l hp hl]

private noncomputable def semiprimeEntry {q : ℕ} [NeZero q] (r : ℕ) (β : ℝ) (p l : ℕ) :=
  (if p.Prime ∧ l.Prime then E (((r:ℝ)/q+β)*(p*l)) else 0)-
    GoldbachMajorArc.unitMean q r*(smoothWeight p*smoothWeight l*E (β*(p*l)))

private theorem additive_box_identity {q P Q L M N : ℕ} [NeZero q] (r A B : ℕ) (β : ℝ)
    (hQL : Q≤L) (hN : Q*M≤N) :
    circlePoly (clippedRange N A B) (additiveResidual (r:ZMod q) P Q L M) β =
      productBand P Q L M A B (semiprimeEntry (q:=q) r β) := by
  let S := clippedRange N A B
  let R := primeRectangle P Q L M
  let b := modelRectangle P Q L M
  let μ := GoldbachMajorArc.unitMean q r
  let e (n : ℕ) := E (β*n)
  let v (n : ℕ) := E (((r:ℝ)/q+β)*n)
  have he n : e n*additiveResidual (r:ZMod q) P Q L M n =
      (if n∈R then v n else 0)-μ*(b n*e n) := by
    unfold additiveResidual
    rw [BeaumontSmallModuliBand.additiveModel_eq_unitMean]
    change e n*((if n∈R then _ else 0)-μ*b n)=_
    by_cases hn : n∈R
    · rw [ite_eq_left hn,ite_eq_left hn,mul_sub,show e n*ZMod.stdAddChar ((r:ZMod q)*(n:ZMod q))=v n from rational_modulation r n β]
      ring
    · simp only [ite_eq_right hn,zero_sub]; ring
  change (∑ n ∈ S,e n*additiveResidual (r:ZMod q) P Q L M n)=_
  simp_rw [he]
  rw [sum_sub_distrib,←mul_sum]
  change (∑ n ∈ clippedRange N A B,if n∈primeRectangle P Q L M then v n else 0)-
    μ*(∑ n ∈ clippedRange N A B,modelRectangle P Q L M n*e n)=_
  rw [clipped_prime_box hQL hN A B v,clipped_model_box hN A B e,←product_band_sub]
  apply congrArg (productBand P Q L M A B)
  funext p l
  simp only [v,e,μ,semiprimeEntry,Nat.cast_mul]

private theorem natural_interval_join {a b d : ℕ} (hab : a≤b) (hbd : b≤d) (f : ℕ → ℂ) :
    (∑ n ∈ Ioc a b,f n)+(∑ n ∈ Ioc b d,f n)=∑ n ∈ Ioc a d,f n := by
  have hdis : Disjoint (Ioc a b) (Ioc b d) := disjoint_left.mpr (fun _ h h' => (mem_Ioc.mp h').1.not_ge (mem_Ioc.mp h).2)
  rw [←sum_union hdis]
  congr 1
  ext n
  simp only [mem_union,mem_Ioc]
  omega

private theorem consecutive_interval_sum (v : ℕ → ℕ) (hv : Monotone v) (f : ℕ → ℂ) (J : ℕ) :
    (∑ j ∈ range J,∑ n ∈ Ioc (v j) (v (j+1)),f n) = ∑ n ∈ Ioc (v 0) (v J),f n := by
  induction J with
  | zero => simp
  | succ j ih => rw [sum_range_succ,ih,natural_interval_join (hv (Nat.zero_le j)) (hv (Nat.le_succ j))]

private noncomputable def factorStrip (P Q w A B : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ p ∈ Ioc P Q,∑ l ∈ Ioc (max w (A/p)) (B/p),f p l

private theorem strip_single_box {P Q w A B d e : ℕ} (hp : 0<P)
    (hwd : w≤d) (hda : d*Q≤A) (hbe : B≤e*P) (f : ℕ → ℕ → ℂ) :
    factorStrip P Q w A B f=productBand P Q d e A B f := by
  unfold factorStrip productBand
  apply sum_congr rfl
  intro p h
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
  have hpos := hp.trans h₁
  have hl : d≤A/p := (Nat.le_div_iff_mul_le hpos).mpr ((Nat.mul_le_mul_left d h₂).trans hda)
  have hb : B/p≤e := by
    exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self B p).trans (hbe.trans (Nat.mul_le_mul_left e h₁.le))) hpos
  rw [max_eq_right (hwd.trans hl),←sum_filter]
  congr 1
  ext l
  simp only [mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hpos,Nat.le_div_iff_mul_le hpos]
  constructor
  · rintro ⟨ha,hb'⟩
    have hd := hl.trans_lt ((Nat.div_lt_iff_lt_mul hpos).mpr ha)
    have he := ((Nat.le_div_iff_mul_le hpos).mpr hb').trans hb
    exact ⟨⟨hd,he⟩,by simpa only [Nat.mul_comm l p] using ha,by simpa only [Nat.mul_comm l p] using hb'⟩
  · rintro ⟨_,ha,hb'⟩
    exact ⟨by simpa only [Nat.mul_comm l p] using ha,by simpa only [Nat.mul_comm l p] using hb'⟩

private def shortEdge (z w j : ℕ) := min w (z*2^j)

private theorem short_edge_geometry {z w : ℕ} (hw : z≤w) :
    Monotone (shortEdge z w) ∧ shortEdge z w 0=z ∧ ∀ i : ℕ,
      z ≤ shortEdge z w i ∧ shortEdge z w i≤w ∧ shortEdge z w (i+1)≤2*shortEdge z w i := by
  have hm : Monotone (shortEdge z w) := fun i j hij =>
    min_le_min le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij))
  refine ⟨hm,by simp [shortEdge,min_eq_right hw],?_⟩
  intro i
  have h₁ := hm (Nat.zero_le i)
  rw [show shortEdge z w 0=z by simp [shortEdge,min_eq_right hw]] at h₁
  refine ⟨h₁,min_le_left ..,?_⟩
  unfold shortEdge
  by_cases h : w≤z*2^i
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (by omega)
  · rw [min_eq_right (le_of_not_ge h),pow_succ]
    exact (min_le_right ..).trans_eq (by ring)

private def longEdge (A Q j : ℕ) := (A/Q)*2^j

private theorem three_long_boxes {P Q w A B : ℕ} (hp : 0<P) (hPQ : P≤Q) (hQ : Q≤2*P)
    (hqw : Q≤w) (hw : 3≤w) (hA : w^2≤A) (hB : B≤3*A) (f : ℕ → ℕ → ℂ) :
    factorStrip P Q w A B f =
      ∑ j ∈ range 3,productBand P Q (longEdge A Q j) (2*longEdge A Q j) A B f := by
  let d := A/Q
  have hqp := hp.trans_le hPQ
  have hd : w≤d := (Nat.le_div_iff_mul_le hqp).mpr (by
    simpa only [sq] using (Nat.mul_le_mul_left w hqw).trans (show w*w≤A by simpa only [sq] using hA))
  have hlow : d*Q≤A := Nat.div_mul_le_self A Q
  have hhi : A<(d+1)*Q := (Nat.div_lt_iff_lt_mul hqp).mp (Nat.lt_succ_self d)
  have hval : 6*(d+1)≤8*d := by omega
  have hfull : B≤(8*d)*P := calc
    _ ≤ 3*((d+1)*Q) := hB.trans (Nat.mul_le_mul_left 3 hhi.le)
    _ ≤ 3*((d+1)*(2*P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ)
    _ = (6*(d+1))*P := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hval
  rw [strip_single_box hp hd hlow hfull]
  unfold productBand
  rw [sum_comm (s:=range 3)]
  apply sum_congr rfl
  intro p _
  let v j := longEdge A Q j
  have hm : Monotone v := fun i j hij => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)
  have hnext j : 2*longEdge A Q j=longEdge A Q (j+1) := by dsimp only [longEdge]; rw [pow_succ]; ring
  simp_rw [hnext]
  have h := consecutive_interval_sum v hm (fun l => if p*l∈Ioc A B then f p l else 0) 3
  simpa only [v,longEdge,pow_zero,mul_one,show (2:ℕ)^3=8 by decide,Nat.mul_comm (A/Q) 8,d] using h.symm

private theorem dyadic_strip_exact {z w A B J : ℕ} (hz : 0<z) (hzw : z≤w) (hw : 3≤w)
    (hA : w^2≤A) (hB : B≤3*A) (hJ : w≤z*2^J) (f : ℕ → ℕ → ℂ) :
    factorStrip z w w A B f = ∑ i ∈ range J,∑ j ∈ range 3,
      let P := shortEdge z w i
      let Q := shortEdge z w (i+1)
      let L := longEdge A Q j
      productBand P Q L (2*L) A B f := by
  obtain ⟨hm,h₀,hg⟩ := short_edge_geometry hzw
  have ht : shortEdge z w J=w := min_eq_left hJ
  have he := consecutive_interval_sum (shortEdge z w) hm (fun p => ∑ l ∈ Ioc (max w (A/p)) (B/p),f p l) J
  rw [h₀,ht] at he
  change (∑ p ∈ Ioc z w,∑ l ∈ Ioc (max w (A/p)) (B/p),f p l)=_
  rw [←he]
  exact sum_congr rfl (fun i _ => three_long_boxes (hz.trans_le (hg i).1) (hm (Nat.le_succ i))
    (hg i).2.2 (hg (i+1)).2.1 hw hA hB f)

private theorem split_product_big_box (z w B n : ℕ) (hn : n≤B) :
    splitProduct z w n ↔ n∈primeRectangle z w w B := by
  constructor
  · rintro ⟨⟨hp,hz,hw⟩,hl,hw'⟩
    exact mem_image.mpr ⟨⟨n.minFac,n/n.minFac⟩,mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hw⟩,hp⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hw',(Nat.div_le_self ..).trans hn⟩,hl⟩⟩,Nat.mul_div_cancel' (Nat.minFac_dvd n)⟩
  · intro h
    obtain ⟨⟨p,l⟩,hpl,rfl⟩ := mem_image.mp h
    obtain ⟨⟨hp,hp'⟩,hl,hpr⟩ := (mem_product.mp hpl).imp mem_filter.mp mem_filter.mp
    have he := least_ordered_factor hp' hpr ((mem_Ioc.mp hp).2.trans_lt (mem_Ioc.mp hl).1)
    simp only [splitProduct,shortPrime,longPrime,he,Nat.mul_div_cancel_left _ hp'.pos]
    exact ⟨⟨hp',(mem_Ioc.mp hp).1,(mem_Ioc.mp hp).2⟩,hpr,(mem_Ioc.mp hl).1⟩

private noncomputable def splitSpectrum (z w A B : ℕ) (θ : ℝ) :=
  ∑ n ∈ Ioc A B,if splitProduct z w n then E (θ*n) else 0

private theorem strip_prime_spectrum {z w A B : ℕ} (hz : 0<z) (hzw : z≤w) (hA : w^2≤A) (θ : ℝ) :
    splitSpectrum z w A B θ=factorStrip z w w A B (fun p l => if p.Prime ∧ l.Prime then E (θ*(p*l)) else 0) := by
  have hs : clippedRange (w*B) (A:ℝ) B=Ioc A B := by
    ext n
    simp only [clippedRange,mem_filter,mem_Icc,mem_Ioc,Nat.cast_lt,Nat.cast_le]
    constructor
    · exact And.right
    · intro hn
      exact ⟨⟨(Nat.zero_le A).trans_lt hn.1,hn.2.trans (Nat.le_mul_of_pos_left _ (hz.trans_le hzw))⟩,hn⟩
  have hb := clipped_prime_box (P:=z) (Q:=w) (M:=B) (le_refl w) (le_refl (w*B)) A B (fun n => E (θ*n))
  rw [hs] at hb
  have he := strip_single_box (Q:=w) (e:=B) hz (le_refl w) (by simpa only [sq] using hA)
    (show B≤B*z from Nat.le_mul_of_pos_right _ hz) (fun p l => if p.Prime ∧ l.Prime then E (θ*(p*l)) else 0)
  simp only [Nat.cast_mul] at hb
  rw [he,←hb]
  apply sum_congr rfl
  intro n hn
  simp only [split_product_big_box z w B n (mem_Ioc.mp hn).2]

private theorem strip_model_spectrum (z w A B : ℕ) (β : ℝ) :
    semiprimeModel z w A B β=factorStrip z w w A B (fun p l => smoothWeight p*smoothWeight l*E (β*(p*l))) := by
  unfold semiprimeModel factorStrip
  simp_rw [mul_sum,mul_assoc]

private theorem central_split_spectrum {k n w : ℕ} (hk : 6≤k) (hn : n∈squareTargets k)
    (hw : 3*w^2<k^2) (θ : ℝ) :
    centralSemiprimePoly n w θ=splitSpectrum (cutoff n) w ((n+2)/3-1) (2*n/3) θ := by
  have hb := (mem_Ico.mp (mem_filter.mp hn).1).1
  have hk' : k≤k^2 := Nat.le_self_pow (by decide : 2≠0) _
  have he : center n=Ioc ((n+2)/3-1) (2*n/3) := by
    ext u
    simp only [center,mem_Icc,mem_Ioc]
    omega
  unfold centralSemiprimePoly centralRough splitSpectrum
  rw [filter_filter,sum_filter,←he]
  apply sum_congr rfl
  intro u hu
  simp only [central_split_iff hk hn hw hu]

private noncomputable def stripBox {q : ℕ} [NeZero q] (r : ℕ) (z w A B i j : ℕ) (β : ℝ) :=
  let P := shortEdge z w i
  let Q := shortEdge z w (i+1)
  let L := longEdge A Q j
  circlePoly (clippedRange (4*P*L) A B) (additiveResidual (r:ZMod q) P Q L (2*L)) β

private theorem strip_box_identity {z w A B J q : ℕ} [NeZero q] (hz : 0<z) (hzw : z≤w) (hw : 3≤w)
    (hA : w^2≤A) (hB : B≤3*A) (hJ : w≤z*2^J) (r : ℕ) (β : ℝ) :
    splitSpectrum z w A B ((r:ℝ)/q+β)-GoldbachMajorArc.unitMean q r*semiprimeModel z w A B β =
      ∑ i ∈ range J,∑ j ∈ range 3,stripBox (q:=q) r z w A B i j β := by
  rw [strip_prime_spectrum hz hzw hA,strip_model_spectrum]
  let v (p l : ℕ) := if p.Prime ∧ l.Prime then E (((r:ℝ)/q+β)*(p*l)) else 0
  let g (p l : ℕ) := smoothWeight p*smoothWeight l*E (β*(p*l))
  let μ := GoldbachMajorArc.unitMean q r
  have hd : factorStrip z w w A B v-μ*factorStrip z w w A B g=factorStrip z w w A B (semiprimeEntry (q:=q) r β) := by
    simp only [factorStrip,mul_sum,←sum_sub_distrib]
    rfl
  change factorStrip z w w A B v-μ*factorStrip z w w A B g=_
  rw [hd,dyadic_strip_exact hz hzw hw hA hB hJ]
  obtain ⟨_,_,hg⟩ := short_edge_geometry hzw
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  let P := shortEdge z w i
  let Q := shortEdge z w (i+1)
  let L := longEdge A Q j
  have hQ : Q≤2*P := (hg i).2.2
  have hQw : Q≤w := (hg (i+1)).2.1
  have hww : w*Q≤A := (Nat.mul_le_mul_left w hQw).trans (by simpa only [sq] using hA)
  have hd : w≤A/Q := (Nat.le_div_iff_mul_le (hz.trans_le (hg (i+1)).1)).mpr hww
  have hl : A/Q≤L := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0<2) _)
  have hn : Q*(2*L)≤4*P*L := (Nat.mul_le_mul_right (2*L) hQ).trans_eq (by ring)
  exact (additive_box_identity r A B β (hQw.trans (hd.trans hl)) hn).symm

private theorem strip_packet_assembly {z w A B J q : ℕ} [NeZero q] (hz : 0<z) (hzw : z≤w) (hw : 3≤w)
    (hA : w^2≤A) (hB : B≤3*A) (hJ : w≤z*2^J) (r : ℕ) {δ K : ℝ} (hδ : 0≤δ)
    (hbox : ∀ i ∈ range J,∀ j ∈ range 3,(∫ β in -δ..δ,‖stripBox (q:=q) r z w A B i j β‖^2)≤K) :
    (∫ β in -δ..δ,‖splitSpectrum z w A B ((r:ℝ)/q+β)-GoldbachMajorArc.unitMean q r*semiprimeModel z w A B β‖^2) ≤
      (3*(J:ℝ))^2*K := by
  let S := range J ×ˢ range 3
  let f (u : ℕ × ℕ) := stripBox (q:=q) r z w A B u.1 u.2
  have he β : splitSpectrum z w A B ((r:ℝ)/q+β)-GoldbachMajorArc.unitMean q r*semiprimeModel z w A B β =
      ∑ u ∈ S,f u β := by
    rw [strip_box_identity (q:=q) hz hzw hw hA hB hJ r β]
    dsimp only [S]
    rw [Finset.sum_product]
  have hcont (u : ℕ × ℕ) : Continuous (f u) := circle_continuous _ _
  simp_rw [he]
  have hi := GoldbachBeaumontSharpBoxes.integral_finset_sum_sq S f hcont (-δ) δ (by linarith only [hδ])
  have hc : (S.card:ℝ)=3*J := by simp [S,mul_comm]
  apply hi.trans
  calc _ ≤ (S.card:ℝ)*∑ _u ∈ S,K := mul_le_mul_of_nonneg_left
             (sum_le_sum (fun u hu => hbox u.1 (mem_product.mp hu).1 u.2 (mem_product.mp hu).2)) (Nat.cast_nonneg _)
       _ = _ := by rw [sum_const,nsmul_eq_mul,hc]; ring

private theorem square_grid_room (C : ℝ) (hC : 0≤C) (D : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ k : ℕ in atTop,C*(logScale (k^2):ℝ)^D≤(k:ℝ)^a := by
  filter_upwards [square_to_top.eventually (eventually_mul_logScale_power_le_rpow C hC D (a/2)
    (by positivity))] with k hh
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg (α:=ℝ) k)] at hh
  norm_num only [Nat.cast_ofNat] at hh
  rwa [show 2*(a/2)=a by ring] at hh

private theorem square_cutoff_lower : ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,(k:ℝ)^(3/5:ℝ)≤cutoff n := by
  have htop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [htop.eventually_ge_atTop 8,eventually_ge_atTop (2:ℕ)] with k hlarge hk
  change 8≤(k:ℝ)^(1/5:ℝ) at hlarge
  intro n hn
  have hkn := (mem_Ico.mp (mem_filter.mp hn).1).1
  have hcube := (cube_straddles_cutoff n).2
  have hz : 0<cutoff n := by
    by_contra! he
    rw [show cutoff n=0 by omega] at hcube
    simp only [zero_add,one_pow] at hcube
    have htwo := Nat.pow_le_pow_left hk 2
    omega
  have hkr : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hid : ((k:ℝ)^(3/5:ℝ))^3*(k:ℝ)^(1/5:ℝ)=(k:ℝ)^2 := by
    rw [←Real.rpow_mul_natCast hkr.le,←Real.rpow_add hkr]
    norm_num
  have hratio : (2*((k:ℝ)^(3/5:ℝ)))^3 ≤ (k:ℝ)^2 := calc
    _ = ((k:ℝ)^(3/5:ℝ))^3*8 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlarge (by positivity)).trans_eq hid
  have hz' : (1:ℝ)≤cutoff n := by exact_mod_cast hz
  have hkn' : (k:ℝ)^2≤(n:ℝ) := by exact_mod_cast hkn
  have hcube' : (n:ℝ)<((cutoff n:ℝ)+1)^3 := by exact_mod_cast hcube
  by_contra! h
  have hlt : (cutoff n:ℝ)+1<2*((k:ℝ)^(3/5:ℝ)) := by linarith only [h,hz']
  exact (not_lt.mpr (hratio.trans hkn')) (hcube'.trans (pow_lt_pow_left₀ hlt (by positivity) (by decide)))

private theorem square_packet_room (D : ℕ) {s : ℝ} (hs : s<1) : ∀ᶠ k : ℕ in atTop,
    ∀ n ∈ squareTargets k, let g : ℝ := logScale (k^2)
    let z := cutoff n
    128*(k:ℝ)*g^D≤(z:ℝ)^2 ∧ 128*g^D*(powerFloor k s:ℝ)≤k ∧ g≤(Real.log z)^2 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [square_cutoff_lower,square_grid_room 128 (by norm_num) D (by norm_num : (0:ℝ)<1/5),
    square_grid_room 128 (by norm_num) D (sub_pos.mpr hs),ht.eventually_ge_atTop 32,
    eventually_ge_atTop (2:ℕ)] with k hcut hsmall hlong hlog hk
  change 32≤Real.log k at hlog
  intro n hn
  let g : ℝ := logScale (k^2)
  let z := cutoff n
  have hkr : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hh := hcut n hn
  have hz₀ : 0<(z:ℝ) := (Real.rpow_pos_of_pos hkr _).trans_le hh
  have hsquare : (k:ℝ)*(k:ℝ)^(1/5:ℝ)≤(z:ℝ)^2 := by
    have hb := pow_le_pow_left₀ (Real.rpow_nonneg hkr.le _) hh 2
    rw [←Real.rpow_mul_natCast hkr.le] at hb
    calc _ = (k:ℝ)^(1+(1/5:ℝ)) := by rw [Real.rpow_add hkr,Real.rpow_one]
         _ ≤ _ := by norm_num at hb ⊢; exact hb
  have hf : (powerFloor k s:ℝ)≤(k:ℝ)^s := Nat.floor_le (Real.rpow_nonneg hkr.le _)
  have hid : (k:ℝ)^(1-s)*(k:ℝ)^s=(k:ℝ) := by rw [←Real.rpow_add hkr]; simp
  have hsize := Nat.pow_le_pow_left hk 2
  have hg := logScale_le_four_log (X:=k^2) (by omega)
  rw [Nat.cast_pow,Real.log_pow] at hg
  norm_num only [Nat.cast_ofNat] at hg
  have hzlog := Real.log_le_log (Real.rpow_pos_of_pos hkr _) hh
  rw [Real.log_rpow hkr] at hzlog
  have hcom : 0≤Real.log z-16 := by change 0≤Real.log (cutoff n)-16; linarith only [hzlog,hlog]
  refine ⟨?_,?_,?_⟩
  · exact (show 128*(k:ℝ)*g^D=(k:ℝ)*(128*g^D) by ring).le.trans
      ((mul_le_mul_of_nonneg_left hsmall hkr.le).trans hsquare)
  · exact (mul_le_mul hlong hf (Nat.cast_nonneg _) (Real.rpow_nonneg hkr.le _)).trans_eq hid
  · change 0≤Real.log (cutoff n)-16 at hcom
    nlinarith only [hg,hzlog,hlog,mul_nonneg hcom (show 0≤Real.log (cutoff n) by linarith only [hcom])]

private theorem strip_box_dimensions {z w A i j : ℕ} (hz : 0<z) (hzw : z≤w) (hA : w^2≤A)
    (hfour : 4*A≤z^4) (hj : j<3) :
    let P := shortEdge z w i
    let Q := shortEdge z w (i+1)
    let L := longEdge A Q j
    z≤P ∧ P≤Q ∧ Q≤2*P ∧ Q≤w ∧ Q≤L ∧ L≤P^3 ∧ A≤4*P*L ∧ 4*P*L≤16*A := by
  intro P Q L
  obtain ⟨hm,_,hg⟩ := short_edge_geometry hzw
  have hPQ : P≤Q := hm (Nat.le_succ i)
  have hQw : Q≤w := (hg (i+1)).2.1
  have hP : 0<P := hz.trans_le (hg i).1
  have hQ := hP.trans_le hPQ
  let d := A/Q
  have hd : w≤d := (Nat.le_div_iff_mul_le hQ).mpr ((Nat.mul_le_mul_left w hQw).trans (by simpa only [sq] using hA))
  have hd₁ : 1≤d := (hz.trans_le hzw).trans_le hd
  have hdq : d*Q≤A := Nat.div_mul_le_self A Q
  have ha : A≤2*d*Q := ((Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self d)).le.trans
    (Nat.mul_le_mul_right _ (by omega))
  have hl : d≤L := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0<2) j)
  have h₂ : 2^j≤4 := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j≤2)).trans_eq (by decide)
  have hL : L≤4*d := (Nat.mul_le_mul_left d h₂).trans_eq (Nat.mul_comm ..)
  have hPL : L*P≤4*A := (Nat.mul_le_mul hL hPQ).trans ((show 4*d*Q=4*(d*Q) by ring).le.trans (Nat.mul_le_mul_left 4 hdq))
  have hq₂ : Q≤2*P := (hg i).2.2
  have hl' : L≤P^3 := Nat.le_of_mul_le_mul_right
    (hPL.trans (hfour.trans ((Nat.pow_le_pow_left (hg i).1 4).trans_eq (by ring : P^4=P^3*P)))) hP
  refine ⟨(hg i).1,hPQ,hq₂,hQw,hQw.trans (hd.trans hl),hl',?_,?_⟩
  · exact ha.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl) hq₂).trans_eq (by ring))
  · exact (show 4*P*L=4*(L*P) by ring).le.trans ((Nat.mul_le_mul_left 4 hPL).trans_eq (by ring))

private def meshPower (e R : ℕ) := (e+7)+R+(e+2)

private noncomputable def packetRadius (k R : ℕ) := (logScale (k^2):ℝ)^R/k

private theorem lower_mesh_parameters {k A N J H : ℝ} (hk : 2048≤k) (hA : k^2/4≤A)
    (hap : A≤N) (hj : 1≤J) (hh : 0<H) (hw : 1/k≤H) :
    2*(1/H)≤A ∧ 2≤J*N*H/256 := by
  have hkp : 0<k := by linarith only [hk]
  have hrec := (div_le_iff₀ hkp).mp hw
  have hin : 1/H≤k := (div_le_iff₀ hh).mpr (by linarith only [hrec])
  have h₀ : 512*k≤A := by nlinarith only [hA,mul_nonneg hkp.le (sub_nonneg.mpr hk)]
  have hN : 0≤N := (mul_nonneg (by norm_num) hkp.le).trans (h₀.trans hap)
  refine ⟨by linarith only [hin,h₀,hkp],?_⟩
  have hN' : 512≤N/k := (le_div_iff₀ hkp).mpr (h₀.trans hap)
  have hstep := mul_le_mul (le_mul_of_one_le_left hN hj) hw (one_div_nonneg.mpr hkp.le) (mul_nonneg (zero_le_one.trans hj) hN)
  rw [mul_one_div] at hstep
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<256)).mpr ((by norm_num : (2:ℝ)*256≤512).trans (hN'.trans hstep))

private theorem packet_mesh_conditions (e R P L N A k g : ℕ) (hN : N=4*P*L)
    (hg : 2≤g) (hk : 2048≤k) (hPA : A≤N) (hNA : N≤16*A)
    (hA : (k:ℝ)^2/4≤A) (ha : (A:ℝ)≤2*(k:ℝ)^2)
    (hp : 0<P) (hl : 0<L) (hlogP : 0≤Real.log P) (hgP : Real.log P≤g)
    (hgN : 1+Real.log N≤g)
    (hroom₁ : 128*(k:ℝ)*(g:ℝ)^(meshPower e R)≤(P:ℝ)^2)
    (hroom₂ : 128*(g:ℝ)^(meshPower e R)*P≤k) :
    let J := g^(e+7)
    let H := 2*Real.pi*((g:ℝ)^R/k)
    let T := meshHeight N J H
    0<J ∧ 2*(1/H)≤A ∧ 2≤T ∧ (Real.log P)^e*(2*(1+(1+Real.log N)^4))≤J ∧
      T*(Real.log P)^(e+2) ≤ min ((P:ℝ)^2/2) (L:ℝ) := by
  intro J H T
  have hg₁ : 1≤(g:ℝ) := by exact_mod_cast (by omega : 1≤g)
  have hgp := zero_lt_one.trans_le hg₁
  have hk' : (2048:ℝ)≤k := by exact_mod_cast hk
  have hkp : 0<(k:ℝ) := by linarith only [hk']
  have hp' : 0<(P:ℝ) := by exact_mod_cast hp
  have hl' : 0<(L:ℝ) := by exact_mod_cast hl
  have hj : 0<J := pow_pos (by omega : 0<g) _
  have hj₁ : (1:ℝ)≤J := by exact_mod_cast hj
  have hh : 0<H := by dsimp only [H]; positivity
  have hnr : (N:ℝ)=4*(P:ℝ)*L := by exact_mod_cast hN
  have hNr : 0<(N:ℝ) := by rw [hnr]; positivity
  have hNA' : (N:ℝ)≤16*A := by exact_mod_cast hNA
  have hNcap : (N:ℝ)≤32*(k:ℝ)^2 := by linarith only [hNA',ha]
  have hap : (A:ℝ)≤N := by exact_mod_cast hPA
  have hhL : 1/(k:ℝ)≤H := by
    change _≤2*Real.pi*((g:ℝ)^R/k)
    calc _ ≤ (g:ℝ)^R/k := div_le_div_of_nonneg_right (one_le_pow₀ hg₁) hkp.le
         _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith only [Real.pi_gt_three])
  have hbase := lower_mesh_parameters (k:=(k:ℝ)) (A:=(A:ℝ)) (N:=(N:ℝ)) (J:=(J:ℝ)) (H:=H) hk' hA hap hj₁ hh hhL
  have hpow : (Real.log P)^e*(2*(1+(1+Real.log N)^4))≤(g:ℝ)^(e+7) := by
    have hnat : 0<N := by rw [hN]; positivity
    have hnlog := Real.log_nonneg (by exact_mod_cast hnat : (1:ℝ)≤N)
    have hn' : 0≤1+Real.log N := by linarith only [hnlog]
    have hh₄ := pow_le_pow_left₀ hn' hgN 4
    have hg₂ : (2:ℝ)≤g := by exact_mod_cast hg
    have hg₄ := one_le_pow₀ hg₁ (n:=4)
    have hg₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hg₂ 3
    have hlast : 2*(1+(1+Real.log N)^4)≤(g:ℝ)^7 := calc
      _ ≤ 4*(g:ℝ)^4 := by linarith only [hh₄,hg₄]
      _ ≤ (g:ℝ)^3*(g:ℝ)^4 := mul_le_mul_of_nonneg_right (by norm_num at hg₃; linarith) (by positivity)
      _ = _ := by ring
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hlogP hgP e) hlast (by positivity) (by positivity)
  have hTop : T*(Real.log P)^(e+2) ≤ (N:ℝ)*(g:ℝ)^(meshPower e R)/k := by
    have hcoef : 2*Real.pi/256≤1 := by linarith only [Real.pi_lt_four]
    have hT' : T≤(g:ℝ)^(e+7)*N*(g:ℝ)^R/k := by
      dsimp only [T,meshHeight,J,H]
      push_cast
      calc _ = (2*Real.pi/256)*((g:ℝ)^(e+7)*N*(g:ℝ)^R/k) := by ring
           _ ≤ _ := mul_le_of_le_one_left (by positivity) hcoef
    apply (mul_le_mul hT' (pow_le_pow_left₀ hlogP hgP (e+2)) (pow_nonneg hlogP _) (by positivity)).trans_eq
    simp only [meshPower,pow_add]
    ring
  refine ⟨hj,hbase.1,hbase.2,?_,le_min (hTop.trans ?_) (hTop.trans ?_)⟩
  · simpa only [J,Nat.cast_pow] using hpow
  · apply (div_le_iff₀ hkp).mpr
    have hs := mul_le_mul_of_nonneg_right hNcap (pow_nonneg hgp.le (meshPower e R))
    have h₂ := mul_le_mul_of_nonneg_right hroom₁ hkp.le
    nlinarith only [hs,h₂,mul_nonneg (sq_nonneg (k:ℝ)) (pow_nonneg hgp.le (meshPower e R))]
  · apply (div_le_iff₀ hkp).mpr
    rw [hnr]
    have hs := mul_le_mul_of_nonneg_right hroom₂ hl'.le
    nlinarith only [hs,mul_nonneg (mul_nonneg (pow_nonneg hgp.le (meshPower e R)) hp'.le) hl'.le]

private theorem square_strip_parameters (V : ℕ) {s : ℝ} (hs : 2/3<s) (hs' : s<1) :
    ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,
    let z := cutoff n
    let w := powerFloor k s
    let A := (n+2)/3-1
    let B := 2*n/3
    max 3 V≤z ∧ z≤w ∧ w≤k ∧ w^2≤A ∧ A≤B ∧ B≤3*A ∧ k^2≤4*A ∧ A≤2*k^2 := by
  have hgap := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hgap.eventually_ge_atTop 2,split_geometry (by linarith : 0<s) hs',
    square_to_top.eventually (cutoff_atTop.eventually_ge_atTop (max 3 V)),eventually_ge_atTop (6:ℕ)]
    with k hgap hsplit hstart hk
  change 2≤(k:ℝ)^(s-2/3) at hgap
  intro n hn z w A B
  have he := (mem_squareTargets.mp hn).1
  have hlow := (block_cutoff n).1
  change cutoff (n.sqrt^2)≤z at hlow
  rw [←he] at hlow
  obtain ⟨hkn,hnk⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hK := Nat.pow_le_pow_left hk 2
  have kn : n≤4*k^2 := by
    have h : k+1≤2*k := by omega
    exact hnk.le.trans ((Nat.pow_le_pow_left h 2).trans_eq (by ring))
  have hkr : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hreal : (n:ℝ)≤4*(k:ℝ)^2 := by exact_mod_cast kn
  have hz₃ : (z:ℝ)^3≤n := by exact_mod_cast (cube_straddles_cutoff n).1
  have hpow : (2*((k:ℝ)^(2/3:ℝ)))^3=8*(k:ℝ)^2 := by
    rw [mul_pow,←Real.rpow_mul_natCast hkr.le]
    norm_num
  have hzu : (z:ℝ)≤2*(k:ℝ)^(2/3:ℝ) := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (by positivity) (by decide : 3≠0)
    rw [hpow] at hlt
    nlinarith only [hlt,hreal,hz₃,sq_nonneg (k:ℝ)]
  have hzw : z≤w := by
    apply Nat.le_floor
    have hprod : (k:ℝ)^(s-2/3)*(k:ℝ)^(2/3:ℝ)=(k:ℝ)^s := by rw [←Real.rpow_add hkr,sub_add_cancel]
    exact hzu.trans ((mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hkr.le _)).trans_eq hprod)
  have hwk := hsplit.1.trans (Nat.div_le_self ..)
  rw [square_window_eq] at hwk
  have hwA := hsplit.2
  change 3*w^2<k^2 at hwA
  refine ⟨hstart.trans hlow,hzw,hwk,?_,?_,?_,?_,?_⟩ <;> dsimp only [A,B] <;> omega

private theorem box_log_geometry {g P N k A z : ℕ} (hk : 2048≤k) (hg : 32≤g)
    (hgk : g=logScale (k^2)) (hp : 1≤z) (hP : z≤P) (hN : P≤N)
    (hNA : N≤16*A) (ha : A≤2*k^2) (hgb : (g:ℝ)≤(Real.log z)^2) :
    0≤Real.log P ∧ Real.log P≤g ∧ 1+Real.log N≤g ∧ (g:ℝ)≤(Real.log P)^2 := by
  have hk0 : 0<k^2 := pow_pos (by omega) _
  have hm := natural_log_margin hk0 (hgk ▸ hg)
  have hz' : 0<(z:ℝ) := by exact_mod_cast hp
  have hpr : 0<(P:ℝ) := by exact_mod_cast hp.trans hP
  have hnr : 0<(N:ℝ) := by exact_mod_cast (hp.trans hP).trans hN
  have hNscale : N≤64*scale (k^2) := hNA.trans ((Nat.mul_le_mul_left 16 ha).trans (by dsimp only [scale]; omega))
  have h₀ := Real.log_nonneg (by exact_mod_cast hp : (1:ℝ)≤z)
  have h₁ : Real.log z≤Real.log P := Real.log_le_log hz' (by exact_mod_cast hP)
  have h₂ : Real.log P≤Real.log N := Real.log_le_log hpr (by exact_mod_cast hN)
  have h₃ : Real.log N≤Real.log (64*(scale (k^2):ℝ)) := Real.log_le_log hnr (by exact_mod_cast hNscale)
  rw [←hgk] at hm
  exact ⟨h₀.trans h₁,by linarith only [h₂,h₃,hm],by linarith only [h₃,hm],hgb.trans (pow_le_pow_left₀ h₀ h₁ 2)⟩

private theorem fourth_power_room {k z A W : ℝ} (hk : 0≤k) (hW : 1≤W) (hA : A≤2*k^2)
    (h : 128*k*W≤z^2) : 4*A≤z^4 := by
  have hj := (le_mul_of_one_le_right (mul_nonneg (by norm_num) hk) hW).trans h
  have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤128) hk) hj 2
  nlinarith only [hs,hA,sq_nonneg k]

private theorem strip_size_saving (C g k : ℝ) (D : ℕ) (hC : 0≤C) (hg : 1≤g) :
    (3*(g+1))^2*(32*C*k^2/g^(D+2))≤1152*C*k^2/g^D := by
  have hgp := zero_lt_one.trans_le hg
  calc _ ≤ (3*(2*g))^2*(32*C*k^2/g^(D+2)) := by
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         exact pow_le_pow_left₀ (by positivity) (by linarith only [hg]) 2
       _ = _ := by rw [pow_add]; field_simp; ring

/-- On every square block the whole retained semiprime polynomial has one common unweighted
integer model on small rational packets. Its error has arbitrary fixed logarithmic savings. -/
private theorem square_semiprime_packets (D R : ℕ) {s : ℝ} (hs : 2/3<s) (hs' : s<1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,∀ (q : ℕ) [NeZero q],
      q≤denominatorCutoff (k^2) → ∀ r : ℕ,
      let w := powerFloor k s
      let δ := packetRadius k R
      (∫ β in -δ..δ,‖centralSemiprimePoly n w ((r:ℝ)/q+β)-GoldbachMajorArc.unitMean q r*
        semiprimeModel (cutoff n) w ((n+2)/3-1) (2*n/3) β‖^2) ≤ C*(k:ℝ)^2/(logScale (k^2):ℝ)^D := by
  let b := 2*(D+2)
  let e := b+2000
  obtain ⟨C,hC,hmajor⟩ := rectangle_rational_packet b 2000
  obtain ⟨V,hV⟩ := eventually_atTop.mp hmajor
  refine ⟨1152*C,by positivity,?_⟩
  filter_upwards [square_strip_parameters V hs hs',square_packet_room (meshPower e R) hs',square_cutoff_lower,
    square_grid_room 1 (by norm_num) 1000 (by norm_num : (0:ℝ)<3/5),
    split_geometry (by linarith : 0<s) hs',square_to_top.eventually (logScale_tendsto.eventually_ge_atTop 32),
    eventually_ge_atTop (2048:ℕ)] with k hpar hroom hcut hqsize hsplit hg hk
  intro n hn q _ hq r w δ
  let g := logScale (k^2)
  let z := cutoff n
  let A := (n+2)/3-1
  let B := 2*n/3
  obtain ⟨hzV,hzw,hwk,hwA,hAB,hBA,hkA,hAk⟩ := hpar n hn
  change max 3 V≤z at hzV
  change z≤w at hzw
  change w^2≤A at hwA
  have hz : 0<z := by omega
  have h₃ : 3≤w := by omega
  have hgp : 1≤(g:ℝ) := by exact_mod_cast (show 1≤g by change 32≤g at hg; omega)
  have hgw : 1≤(g:ℝ)^(meshPower e R) := one_le_pow₀ hgp
  have hδ : 0<δ := by change 0<(g:ℝ)^R/k; positivity
  obtain ⟨hr₁,hr₂,hzg⟩ := hroom n hn
  have hAr : (A:ℝ)≤2*(k:ℝ)^2 := by exact_mod_cast hAk
  have hlow : (k:ℝ)^2/4≤A := (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by
    simpa only [mul_comm (A:ℝ) 4] using (show (k:ℝ)^2≤4*A by exact_mod_cast hkA))
  have hfour : 4*A≤z^4 := by exact_mod_cast fourth_power_room (Nat.cast_nonneg k) hgw hAr hr₁
  have hqg : (q:ℝ)≤(g:ℝ)^1000 := by
    exact (Nat.cast_le.mpr hq).trans_eq (Nat.cast_pow g 1000)
  have hzq : q≤z := by
    have hb := hcut n hn
    rw [one_mul] at hqsize
    exact_mod_cast hqg.trans (hqsize.trans hb)
  have hlen : w≤z*2^(g+1) := by
    have hg' : 3*k^2+2<2^(g+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hk' : k≤k^2 := Nat.le_self_pow (by decide : 2≠0) _
    exact hwk.trans (hk'.trans ((by omega : k^2≤2^(g+1)).trans (Nat.le_mul_of_pos_left _ hz)))
  let K := 32*C*(k:ℝ)^2/(g:ℝ)^(D+2)
  have hbox (i : ℕ) (_ : i∈range (g+1)) (j : ℕ) (hj : j∈range 3) :
      (∫ β in -δ..δ,‖stripBox (q:=q) r z w A B i j β‖^2)≤K := by
    let P := shortEdge z w i
    let Q := shortEdge z w (i+1)
    let L := longEdge A Q j
    let N := 4*P*L
    obtain ⟨hzP,hPQ,hQ,hQw,hQL,hsize,hAN,hNA⟩ := strip_box_dimensions (i:=i) hz hzw hwA hfour (mem_range.mp hj)
    change z≤P at hzP
    have hp := hz.trans_le hzP
    have hl : 0<L := hp.trans_le (hPQ.trans hQL)
    have hPN : P≤N := by
      change P≤4*P*L
      calc P ≤ 4*P := Nat.le_mul_of_pos_left _ (by decide)
           _ ≤ _ := Nat.le_mul_of_pos_right _ hl
    obtain ⟨hg₀,hgP,hgN,hg₂⟩ := box_log_geometry (g:=g) hk hg rfl hz hzP hPN hNA hAk hzg
    have hrP : 128*(k:ℝ)*(g:ℝ)^(meshPower e R)≤(P:ℝ)^2 := hr₁.trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hzP) 2)
    have hrW : 128*(g:ℝ)^(meshPower e R)*P≤k := (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hPQ.trans hQw : (P:ℝ)≤w) (by positivity)).trans hr₂
    obtain ⟨hJ,ha',hT,hbuf,hsep⟩ := packet_mesh_conditions e R P L N A k g rfl
      (by change 32≤g at hg; omega) hk hAN hNA hlow hAr hp hl hg₀ hgP hgN hrP hrW
    have hcond : (q:ℝ)≤(Real.log P)^2000 := by
      have he := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) g) hg₂ 1000
      rw [←pow_mul] at he
      exact hqg.trans he
    have hV' : V≤P := ((le_max_right 3 V).trans hzV).trans hzP
    have hN64 : (N:ℝ)≤64*A := by exact_mod_cast (hNA.trans (by omega : 16*A≤64*A))
    have haB : (A:ℝ)≤B := by exact_mod_cast hAB
    have hraw := hV P hV' Q L (2*L) hPQ hQ hQL (by omega) le_rfl hsize q (hzq.trans hzP) hcond
      (r:ZMod q) A B δ (g^(e+7)) hδ hJ haB hN64 ha' hT hbuf hsep
    have hden : (g:ℝ)^(D+2)≤(Real.log P)^b := by
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) g) hg₂ (D+2)
      rw [←pow_mul] at hh
      exact hh
    have hN' : (N:ℝ)≤32*(k:ℝ)^2 := by
      have hh : (N:ℝ)≤16*A := by exact_mod_cast hNA
      linarith only [hh,hAr]
    apply hraw.trans
    exact (div_le_div₀ (by positivity : 0≤C*(32*(k:ℝ)^2)) (mul_le_mul_of_nonneg_left hN' hC.le)
      (pow_pos (zero_lt_one.trans_le hgp) _) hden).trans_eq (by dsimp only [K]; ring)
  have hh := strip_packet_assembly (q:=q) hz hzw h₃ hwA hBA hlen r hδ.le hbox
  have he (β : ℝ) := central_split_spectrum (w:=w) (by omega : 6≤k) hn hsplit.2 ((r:ℝ)/q+β)
  calc _ = ∫ β in -δ..δ,‖splitSpectrum z w A B ((r:ℝ)/q+β)-GoldbachMajorArc.unitMean q r*semiprimeModel z w A B β‖^2 := by
         apply intervalIntegral.integral_congr
         intro β _
         exact congrArg (fun v : ℂ => ‖v-GoldbachMajorArc.unitMean q r*semiprimeModel z w A B β‖^2) (he β)
       _ ≤ _ := hh.trans (by simpa only [Nat.cast_add,Nat.cast_one,K] using strip_size_saving C g k D hC.le hgp)

private noncomputable def primeModel (A B : ℕ) (β : ℝ) := circlePoly (Icc A B) smoothWeight β

private theorem kernel_integer_band {A j : ℕ} (hA : 0<A) (hj : A≤j) (β : ℝ) :
    BulkCircle.U (A-1) (j-A) β=∑ n ∈ Icc A j,E (β*n) := by
  unfold BulkCircle.U GoldbachMajorArc.kernel
  rw [show A-1+(j-A)+1=j by omega,←sum_sdiff_eq_sub (range_mono (by omega : A-1+1≤j+1)),band_as_diff A j hA]
  apply sum_congr rfl
  intro n _
  rw [mul_comm (n:ℝ) β]
  rfl

private theorem weighted_band_sum (A B : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Icc A B,(primeBandWeight B j:ℂ)*∑ n ∈ Icc A j,f n)=∑ n ∈ Icc A B,smoothWeight n*f n := by
  let S := Icc A B
  have hpre j (hj : j∈S) : (∑ n ∈ Icc A j,f n)=∑ n ∈ S,if n≤j then f n else 0 := by
    rw [←sum_filter]
    congr 1
    ext n
    simp only [S,mem_filter,mem_Icc]
    have hu := (mem_Icc.mp hj).2
    omega
  calc _ = ∑ j ∈ S,∑ n ∈ S,(primeBandWeight B j:ℂ)*(if n≤j then f n else 0) := by
         apply sum_congr rfl
         intro j hj
         rw [hpre j hj,mul_sum]
       _ = ∑ n ∈ S,∑ j ∈ S,(primeBandWeight B j:ℂ)*(if n≤j then f n else 0) := sum_comm
       _ = _ := by
         apply sum_congr rfl
         intro n hn
         simp_rw [mul_ite,mul_zero]
         rw [←sum_filter,←sum_mul]
         have hs : S.filter (fun j => n≤j)=Icc n B := by
           ext j
           have hl := (mem_Icc.mp hn).1
           simp only [S,mem_filter,mem_Icc]
           omega
         rw [hs,←Complex.ofReal_sum,primeBandWeight_sum (mem_Icc.mp hn).2]
         simp [smoothWeight]

private theorem prime_model_abel {A B : ℕ} (hA : 0<A) (β : ℝ) :
    primeModel A B β=∑ j ∈ Icc A B,(primeBandWeight B j:ℂ)*BulkCircle.U (A-1) (j-A) β := by
  have he := weighted_band_sum A B (fun n => E (β*n))
  unfold primeModel circlePoly
  simp_rw [mul_comm (E _) (smoothWeight _)]
  rw [←he]
  apply sum_congr rfl
  intro j hj
  rw [kernel_integer_band hA (mem_Icc.mp hj).1]

private noncomputable def primePacket (q r A B : ℕ) (β : ℝ) :=
  primePolynomial A B ((r:ℝ)/q+β)-GoldbachMajorArc.unitMean q r*primeModel A B β

private noncomputable def logPacket (q r A j : ℕ) (β : ℝ) :=
  BulkCircle.S (A-1) (j-A) ((r:ℝ)/q+β)-GoldbachMajorArc.unitMean q r*BulkCircle.U (A-1) (j-A) β

private theorem log_packet_continuous (q r A j : ℕ) : Continuous (logPacket q r A j) := by
  unfold logPacket BulkCircle.U BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.kernel GoldbachMajorArc.phase
  fun_prop

private theorem prime_packet_abel {A B : ℕ} (hA : 2≤A) (q r : ℕ) (β : ℝ) :
    primePacket q r A B β=∑ j ∈ Icc A B,(primeBandWeight B j:ℂ)*logPacket q r A j β := by
  unfold primePacket
  rw [primeBand_abel hA,prime_model_abel (by omega : 0<A),mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold logPacket
  ring

private theorem positive_energy_mix {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℂ)
    (hw : ∀ j ∈ S,0≤w j) (hc : ∀ j,Continuous (f j)) {δ : ℝ} (hδ : 0≤δ) :
    (∫ β in -δ..δ,‖∑ j ∈ S,(w j:ℂ)*f j β‖^2) ≤
      (∑ j ∈ S,w j)*∑ j ∈ S,w j*∫ β in -δ..δ,‖f j β‖^2 := by
  let W := ∑ j ∈ S,w j
  let F (j : ι) (β : ℝ) := w j*‖f j β‖^2
  have hl : Continuous (fun β => ∑ j ∈ S,(w j:ℂ)*f j β) := continuous_finsetSum S fun j _ => continuous_const.mul (hc j)
  have hr j : Continuous (F j) := continuous_const.mul ((hc j).norm.pow 2)
  have h : (∫ β in -δ..δ,‖∑ j ∈ S,(w j:ℂ)*f j β‖^2)≤∫ β in -δ..δ,W*∑ j ∈ S,F j β :=
    intervalIntegral.integral_mono (μ:=MeasureTheory.volume) (by linarith only [hδ] : -δ≤δ)
      ((hl.norm.pow 2).intervalIntegrable (-δ) δ)
      ((continuous_const.mul (continuous_finsetSum S (fun j _ => hr j))).intervalIntegrable (-δ) δ)
      (fun β => positive_sum_square S w (fun j => f j β) hw)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j _ => (hr j).intervalIntegrable ..)] at h
  apply h.trans_eq
  apply congrArg (fun v : ℝ => W*v)
  apply sum_congr rfl
  intro j _
  exact intervalIntegral.integral_const_mul _ _

private def rationalRows (Q : ℕ) : Finset (Σ _ : ℕ,ℕ) := (Icc 1 Q).sigma (fun q => range q)

private theorem total_log_packet {A j : ℕ} (Q : ℕ) (δ : ℝ) :
    (∑ u ∈ rationalRows Q,∫ β in -δ..δ,‖logPacket u.1 u.2 A j β‖^2) =
      BeaumontSmallModuliBand.totalBandError (A-1) (j-A) Q δ := by
  classical
  unfold rationalRows BeaumontSmallModuliBand.totalBandError
  rw [sum_sigma]
  apply sum_congr rfl
  intro q hq
  let _ : NeZero q := ⟨(show 0<q from (mem_Icc.mp hq).1).ne'⟩
  rw [BeaumontSmallModuliBand.denominatorBandError,dite_eq_right (NeZero.ne q)]
  apply sum_bij (s:=range q) (t:=(univ : Finset (ZMod q))) (fun (r : ℕ) _ => (r:ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro r hr s hs he
    have he' := congrArg ZMod.val he
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hr),Nat.mod_eq_of_lt (mem_range.mp hs)] using he'
  · intro a _
    exact ⟨a.val,mem_range.mpr (ZMod.val_lt _),ZMod.natCast_zmod_val a⟩
  · intro r _
    apply intervalIntegral.integral_congr
    intro β _
    exact congrArg (fun v : ℂ => ‖v‖^2) (BeaumontSmallModuliBand.band_error_eq q r (A-1) (j-A) β).symm

private theorem total_prime_packet {A B : ℕ} (hA : 2≤A) (hAB : A≤B) (Q : ℕ) {δ K : ℝ} (hδ : 0≤δ)
    (h : ∀ j ∈ Icc A B,BeaumontSmallModuliBand.totalBandError (A-1) (j-A) Q δ≤K) :
    (∑ u ∈ rationalRows Q,∫ β in -δ..δ,‖primePacket u.1 u.2 A B β‖^2) ≤ (1/Real.log A)^2*K := by
  let S := Icc A B
  let U := rationalRows Q
  let w := primeBandWeight B
  let g (j : ℕ) (u : Σ _ : ℕ,ℕ) := ∫ β in -δ..δ,‖logPacket u.1 u.2 A j β‖^2
  have hw : ∀ j ∈ S,0≤w j := fun _ hj => primeBandWeight_nonneg hA hj
  have hW : 0≤∑ j ∈ S,w j := sum_nonneg hw
  have hmix (u : Σ _ : ℕ,ℕ) : (∫ β in -δ..δ,‖primePacket u.1 u.2 A B β‖^2) ≤
      (∑ j ∈ S,w j)*∑ j ∈ S,w j*g j u := by
    simp_rw [prime_packet_abel hA]
    exact positive_energy_mix S w (logPacket u.1 u.2 A) hw (log_packet_continuous u.1 u.2 A) hδ
  calc _ ≤ ∑ u ∈ U,(∑ j ∈ S,w j)*∑ j ∈ S,w j*g j u := sum_le_sum (fun u _ => hmix u)
       _ = (∑ j ∈ S,w j)*∑ j ∈ S,w j*∑ u ∈ U,g j u := by
         rw [←mul_sum,sum_comm (s:=U) (t:=S)]
         simp only [mul_sum]
       _ ≤ (∑ j ∈ S,w j)*∑ j ∈ S,w j*K := mul_le_mul_of_nonneg_left (sum_le_sum (fun j hj =>
         mul_le_mul_of_nonneg_left ((total_log_packet Q δ).le.trans (h j hj)) (hw j hj))) hW
       _ = _ := by rw [←sum_mul]; simp only [S,w,primeBandWeight_sum hAB]; ring

private theorem prime_square_endpoints {k n : ℕ} (hk : 10≤k) (hn : n∈squareTargets k) :
    let A := (n+2)/3
    let B := 2*n/3
    2≤A ∧ A≤B ∧ scale (k^2)≤10*(A-1) ∧ B ≤ scale (k^2) := by
  intro A B
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have ht := Nat.pow_le_pow_left hk 2
  have hu' : n≤4*k^2 := hu.le.trans ((Nat.pow_le_pow_left (show k+1≤2*k by omega) 2).trans_eq (by ring))
  dsimp only [A,B,scale]
  omega

private theorem square_prime_packets : ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,
    let δ := BeaumontLowScales.packetRadius (k^2)
    (∑ u ∈ rationalRows (denominatorCutoff (k^2)),∫ β in -δ..δ,
      ‖primePacket u.1 u.2 ((n+2)/3) (2*n/3) β‖^2)≤3145728*(k:ℝ)^2/(logScale (k^2):ℝ)^6 := by
  filter_upwards [square_to_top.eventually BeaumontLowScales.eventually_prefix_error,
    square_to_top.eventually (logScale_tendsto.eventually_ge_atTop 32),eventually_ge_atTop (10:ℕ)]
    with k herr hg hk
  intro n hn δ
  let X := k^2
  let g : ℝ := logScale X
  let A := (n+2)/3
  let B := 2*n/3
  have hX : 100≤X := Nat.pow_le_pow_left hk 2
  obtain ⟨hA,hAB,hlo,hhi⟩ := prime_square_endpoints hk hn
  have hp : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos X
  have hδ : 0≤δ := by dsimp only [δ,BeaumontLowScales.packetRadius]; positivity
  have hlow : scale X≤10*A := hlo.trans (Nat.mul_le_mul_left 10 (Nat.sub_le A 1))
  have hLg := (BeaumontLowScales.prefix_log_bounds (n:=A) hX hg hlow (hAB.trans hhi)).1
  have hLa : 0<Real.log A := Real.log_pos (by exact_mod_cast (show 1<A from hA))
  have hinv : 1/Real.log A≤8/g := (div_le_div_iff₀ hLa hp).mpr (by linarith only [hLg])
  let K := 49152*(k:ℝ)^2/g^4
  have h (j : ℕ) (hj : j∈Icc A B) : BeaumontSmallModuliBand.totalBandError (A-1) (j-A)
      (denominatorCutoff X) δ≤K := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    have h₁ := herr j (hlow.trans (Nat.mul_le_mul_left 10 hl)) (hu.trans hhi)
    have h₂ := herr (A-1) hlo ((Nat.sub_le A 1).trans (hAB.trans hhi))
    have hs := BeaumontSmallModuliBand.totalBandError_le (A-1) (j-A) (denominatorCutoff X) δ hδ
    rw [show A-1+(j-A)+1=j by change 2≤A at hA; omega] at hs
    apply hs.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤2))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤2))).trans_eq
    simp only [K,g,X,scale,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    ring
  apply (total_prime_packet hA hAB _ hδ h).trans
  calc _ ≤ (8/g)^2*K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (one_div_nonneg.mpr hLa.le) hinv 2)
         (by dsimp only [K]; positivity)
       _ = _ := by change _=3145728*(k:ℝ)^2/g^6; dsimp only [K]; ring

private theorem radius_from_floor {k R v g : ℝ} (hkp : 0<k) (hg' : 2≤g) (hpow : 1≤v)
    (hl : k/(2*v)≤R) : 0<1/R+1/k ∧ 1/R+1/k≤v*g^2/k := by
  have hp : 0<2*v := by linarith only [hpow]
  have hRp : 0<R := (div_pos hkp hp).trans_le hl
  have hrinv : 1/R≤2*v/k := (div_le_div_iff₀ hRp hkp).mpr (by
    rw [one_mul,mul_comm (2*v) R]; exact (div_le_iff₀ hp).mp hl)
  have hok := div_le_div_of_nonneg_right hpow hkp.le
  refine ⟨by positivity,?_⟩
  calc _ ≤ 2*v/k+v/k := add_le_add hrinv hok
       _ = v*3/k := by ring
       _ ≤ v*g^2/k := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by nlinarith only [hg',sq_nonneg (g-2)]) (by positivity)) hkp.le

private theorem square_radius_bound : ∀ᶠ k : ℕ in atTop,
    0<BeaumontLowScales.packetRadius (k^2) ∧ BeaumontLowScales.packetRadius (k^2)≤packetRadius k 2002 := by
  filter_upwards [square_to_top.eventually BeaumontHighScales.eventually_residual_geometry,
    square_to_top.eventually (logScale_tendsto.eventually_ge_atTop 2),eventually_ge_atTop (1:ℕ)] with k h hg hk
  let g : ℝ := logScale (k^2)
  have hr := h.2.2.2.1
  rw [square_window_eq] at hr
  have hkp : 0<(k:ℝ) := by exact_mod_cast hk
  have hg' : 2≤g := by dsimp only [g]; exact_mod_cast hg
  have hpow := one_le_pow₀ (show 1≤g by linarith only [hg']) (n:=2000)
  have he := radius_from_floor (v:=g^2000) hkp hg' hpow hr
  unfold BeaumontLowScales.packetRadius packetRadius
  rw [square_window_eq]
  exact ⟨he.1,he.2.trans_eq (congrArg (fun x : ℝ => x/k) (pow_add g 2000 2).symm)⟩

private noncomputable def retainedModel (n w : ℕ) (β : ℝ) :=
  primeModel ((n+2)/3) (2*n/3) β + semiprimeModel (cutoff n) w ((n+2)/3-1) (2*n/3) β

private noncomputable def semiPacket (n w q r : ℕ) (β : ℝ) :=
  centralSemiprimePoly n w ((r:ℝ)/q+β)-GoldbachMajorArc.unitMean q r*semiprimeModel (cutoff n) w ((n+2)/3-1) (2*n/3) β

private noncomputable def roughPacket (n w q r : ℕ) (β : ℝ) :=
  retainedPoly n w ((r:ℝ)/q+β)-GoldbachMajorArc.unitMean q r*retainedModel n w β

private theorem rational_rows_card (Q : ℕ) : (rationalRows Q).card≤Q^2 := calc
  _ = ∑ q ∈ Icc 1 Q,q := by simp [rationalRows,card_sigma]
  _ ≤ ∑ _q ∈ Icc 1 Q,Q := sum_le_sum fun _ h => (mem_Icc.mp h).2
  _ = _ := by simp [sq]

private theorem semi_packet_continuous (n w q r : ℕ) : Continuous (semiPacket n w q r) := by
  unfold semiPacket centralSemiprimePoly semiprimeModel E
  fun_prop

private theorem prime_packet_continuous (q r A B : ℕ) : Continuous (primePacket q r A B) := by
  have h : Continuous (primePolynomial A B) := by unfold primePolynomial E; fun_prop
  exact (h.comp (continuous_const.add continuous_id)).sub (continuous_const.mul (circle_continuous ..))

private theorem packet_energy_restrict (f : ℝ→ℂ) (hf : Continuous f) {δ ε : ℝ} (hδ : 0≤δ) (he : δ≤ε) :
    (∫ β in -δ..δ,‖f β‖^2)≤∫ β in -ε..ε,‖f β‖^2 :=
  intervalIntegral.integral_mono_interval (neg_le_neg he) (by linarith only [hδ]) he
    (Eventually.of_forall fun _ => sq_nonneg _) ((hf.norm.pow 2).intervalIntegrable ..)

private theorem multiply_packet_count (g C k : ℝ) (D d : ℕ) (hg : 0<g) :
    g^D*(C*k^2/g^(D+d))=C*k^2/g^d := by
  rw [pow_add]; field_simp

private theorem square_rough_packets {s : ℝ} (hs : 2/3<s) (hs' : s<1) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,
      let δ := BeaumontLowScales.packetRadius (k^2)
      (∑ u ∈ rationalRows (denominatorCutoff (k^2)),∫ β in -δ..δ,‖roughPacket n (powerFloor k s) u.1 u.2 β‖^2)
        ≤ C*(k:ℝ)^2/(logScale (k^2):ℝ)^6 := by
  obtain ⟨C,hC,hsemi⟩ := square_semiprime_packets (2000+6) 2002 hs hs'
  refine ⟨2*(3145728+C),by positivity,?_⟩
  filter_upwards [hsemi,square_prime_packets,square_radius_bound] with k hsplit hprime hr
  intro n hn δ
  let w := powerFloor k s
  let g : ℝ := logScale (k^2)
  let Q := denominatorCutoff (k^2)
  let A := (n+2)/3
  let B := 2*n/3
  let U := rationalRows Q
  let K := C*(k:ℝ)^2/g^(2000+6)
  have hgp : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos (k^2)
  have hd : -δ≤δ := by have hp : 0<δ := hr.1; linarith only [hp]
  have hK : 0≤K := by dsimp only [K,g]; positivity
  have hb (u : Σ _ : ℕ,ℕ) (hu : u∈U) : (∫ β in -δ..δ,‖semiPacket n w u.1 u.2 β‖^2)≤K := by
    have hu' : u.1∈Icc 1 Q := (mem_sigma.mp hu).1
    let _ : NeZero u.1 := ⟨(show 0<u.1 from (mem_Icc.mp hu').1).ne'⟩
    exact (packet_energy_restrict _ (semi_packet_continuous ..) hr.1.le hr.2).trans
      (hsplit n hn u.1 (mem_Icc.mp hu').2 u.2)
  have hcard : (U.card:ℝ)≤g^2000 := by
    have hh : (U.card:ℝ)≤(Q:ℝ)^2 := by exact_mod_cast rational_rows_card Q
    apply hh.trans_eq
    change ((logScale (k^2)^1000:ℕ):ℝ)^2=g^2000
    rw [Nat.cast_pow,←pow_mul]
  have hse : (∑ u ∈ U,∫ β in -δ..δ,‖semiPacket n w u.1 u.2 β‖^2)≤C*(k:ℝ)^2/g^6 := calc
    _ ≤ ∑ _u ∈ U,K := sum_le_sum hb
    _ = (U.card:ℝ)*K := by simp
    _ ≤ g^2000*K := mul_le_mul_of_nonneg_right hcard hK
    _ = _ := multiply_packet_count g C k 2000 6 hgp
  have hadd (u : Σ _ : ℕ,ℕ) (β : ℝ) : roughPacket n w u.1 u.2 β =
      primePacket u.1 u.2 A B β+semiPacket n w u.1 u.2 β := by
    unfold roughPacket primePacket semiPacket retainedModel
    rw [retained_poly_decomposition]
    dsimp only [A,B]
    ring
  change (∑ u ∈ U,∫ β in -δ..δ,‖roughPacket n w u.1 u.2 β‖^2)≤_
  simp_rw [hadd]
  calc _ ≤ ∑ u ∈ U,2*((∫ β in -δ..δ,‖primePacket u.1 u.2 A B β‖^2)+(∫ β in -δ..δ,‖semiPacket n w u.1 u.2 β‖^2)) :=
         sum_le_sum fun u _ => energy_add_cell _ _ (prime_packet_continuous ..) (semi_packet_continuous ..)
            _ _ hd
       _ = 2*((∑ u ∈ U,∫ β in -δ..δ,‖primePacket u.1 u.2 A B β‖^2)+(∑ u ∈ U,∫ β in -δ..δ,‖semiPacket n w u.1 u.2 β‖^2)) := by
         rw [←mul_sum,sum_add_distrib]
       _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hprime n hn) hse) (by norm_num : (0:ℝ)≤2)
       _ = _ := by change _=2*(3145728+C)*(k:ℝ)^2/g^6; ring

private theorem prime_model_envelope {A B z : ℕ} (hz : 0<z) (hlog : 0<Real.log z)
    (hzA : z≤A-1) (β : ℝ) (hs : |2*Real.pi*β|≤1) : ‖primeModel A B β‖≤(1/Real.log z)*bandEnvelope B β := by
  have hA : 0<A := by omega
  have he : Icc A B=Ioc (A-1) B := by ext j; simp only [mem_Icc,mem_Ioc]; omega
  have h := weighted_linear_band (X:=B) (z:=z) (p:=1) (u:=B) (by decide) hz hlog hzA
    (by simp) β (by simpa only [Nat.cast_one,mul_one] using hs)
  unfold primeModel circlePoly
  rw [he]
  simpa only [Nat.cast_one,one_mul,div_one,mul_comm (smoothWeight _) (E _)] using h

private theorem square_model_logs {s : ℝ} (hs : 2/3<s) (hs' : s<1) : ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,
    let g : ℝ := logScale (k^2)
    let z := cutoff n
    let w := powerFloor k s
    1≤g ∧ 0<z ∧ 0<Real.log z ∧ z≤w ∧ w≤(n+2)/3-1 ∧ g≤16*Real.log z ∧ Real.log w≤g := by
  filter_upwards [square_strip_parameters 3 hs hs',square_cutoff_lower,eventually_ge_atTop (10:ℕ),
    square_to_top.eventually (logScale_tendsto.eventually_ge_atTop 32)] with k hstrip hcut hk hg
  intro n hn g z w
  obtain ⟨h₃,hzw,_,hwA,_,_,_,_⟩ := hstrip n hn
  have hz : 3≤z := h₃
  have hlog := Real.log_pos (show (1:ℝ)<z by exact_mod_cast (show 1<z by omega))
  have hwA' := (Nat.le_self_pow (by decide : 2≠0) w).trans hwA
  obtain ⟨_,hAB,hlo,hhi⟩ := prime_square_endpoints hk hn
  have hX : 100≤k^2 := Nat.pow_le_pow_left hk 2
  have hkp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hgk := logScale_le_four_log (X:=k^2) (by omega)
  rw [Nat.cast_pow,Real.log_pow] at hgk
  norm_num only [Nat.cast_ofNat] at hgk
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hkp _) (hcut n hn)
  rw [Real.log_rpow hkp] at hl
  have hA := BeaumontLowScales.prefix_log_bounds (n:=(n+2)/3) hX hg (hlo.trans (Nat.mul_le_mul_left 10 (Nat.sub_le _ 1))) (hAB.trans hhi)
  have hwl := Real.log_le_log (show 0<(w:ℝ) by exact_mod_cast (show 0<w by change z≤w at hzw; omega))
    (show (w:ℝ)≤(↑((n+2)/3:ℕ):ℝ) by exact_mod_cast hwA'.trans (Nat.sub_le _ _))
  exact ⟨by dsimp only [g]; exact_mod_cast (show 1≤logScale (k^2) from logScale_pos _),by omega,hlog,hzw,hwA',by
    change (logScale (k^2):ℝ)≤16*Real.log (cutoff n); linarith only [hgk,hl],hwl.trans hA.2⟩

private theorem model_log_bound {g L W : ℝ} (hg : 1≤g) (hL : 0<L) (hsmall : g≤16*L) (hW : W≤g) :
    1/L+(1+W)/L^2≤528/g := by
  have hgp := zero_lt_one.trans_le hg
  have hinv : 1/L≤16/g := (div_le_div_iff₀ hL hgp).mpr (by linarith only [hsmall])
  have hsq := pow_le_pow_left₀ (one_div_nonneg.mpr hL.le) hinv 2
  calc _ ≤ 16/g+(2*g)*(16/g)^2 := add_le_add hinv (by
          rw [div_pow,one_pow] at hsq
          rw [div_eq_mul_one_div]
          exact mul_le_mul (by linarith only [hg,hW]) hsq (by positivity) (by positivity))
       _ = _ := by field_simp; ring

private theorem square_model_envelope {s : ℝ} (hs : 2/3<s) (hs' : s<1) : ∀ᶠ k : ℕ in atTop,
    ∀ n ∈ squareTargets k,∀ β : ℝ, |β|≤BeaumontLowScales.packetRadius (k^2) →
      ‖retainedModel n (powerFloor k s) β‖≤(528/(logScale (k^2):ℝ))*bandEnvelope (2*n/3) β := by
  filter_upwards [square_model_logs hs hs',square_radius_bound,square_packet_room 2002 hs',eventually_ge_atTop (1:ℕ)]
    with k hpar hr hroom hk
  intro n hn β hb
  let z := cutoff n
  let w := powerFloor k s
  let g : ℝ := logScale (k^2)
  obtain ⟨hg,hz,hL,hzw,hwA,hlo,hup⟩ := hpar n hn
  have hkp : 0<(k:ℝ) := by exact_mod_cast hk
  have hw : (1:ℝ)≤w := by exact_mod_cast hz.trans_le hzw
  have hb' : |β|≤g^2002/k := hb.trans hr.2
  have hw' : 128*g^2002*(w:ℝ)≤k := (hroom n hn).2.1
  have hphase : |2*Real.pi*β| * (w:ℝ)≤1 := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    calc _ ≤ (128:ℝ)*(g^2002/k)*w := mul_le_mul_of_nonneg_right (mul_le_mul
             (by linarith only [Real.pi_lt_four]) hb' (abs_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
         _ = (128*g^2002*w)/k := by ring
         _ ≤ 1 := (div_le_one hkp).mpr hw'
  have hphase₁ := (le_mul_of_one_le_right (abs_nonneg (2*Real.pi*β)) hw).trans hphase
  have h₁ := prime_model_envelope (B:=2*n/3) hz hL (hzw.trans hwA) β hphase₁
  have h₂ := smooth_semiprime_envelope (A:=(n+2)/3-1) (B:=2*n/3) hz hL hzw β hphase
  apply (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans _)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (model_log_bound hg hL hlo hup) (band_envelope_nonnegative ..)

private noncomputable def rationalSum (n Q : ℕ) := ∑ q ∈ Icc 1 Q,GoldbachMajorArc.coefficient q n

private noncomputable def primeSubsets (Q : ℕ) := (primesTo Q).powerset.filter (fun t => (∏ p ∈ t,p)≤Q)

private theorem prime_factor_increment {p : ℕ} (hp : p.Prime) (n : ℕ) :
    GoldbachMajorArc.localCoefficient p n=localFactor n p-1 := by
  have hp' : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hz : (p:ℝ)-1≠0 := by linarith only [hp']
  unfold GoldbachMajorArc.localCoefficient localFactor
  split_ifs <;> field_simp <;> ring

private theorem nonsquarefree_coefficient {q : ℕ} (hq : 0<q) (hs : ¬Squarefree q) (n : ℕ) :
    GoldbachMajorArc.coefficient q n=0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p i hp hi =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    cases j with
    | zero => exact (hs (by simpa using hp.squarefree)).elim
    | succ j => exact GoldbachMajorArc.coefficient_higher_power hp j n
  | coprime u v hu hv hc ih₁ ih₂ =>
    rw [GoldbachMajorArc.coefficient_mul (by omega) (by omega) hc]
    by_cases h : Squarefree u
    · rw [ih₂ (by omega) (fun hv' => hs ((Nat.squarefree_mul hc).mpr ⟨h,hv'⟩)),mul_zero]
    · rw [ih₁ (by omega) h,zero_mul]

private theorem squarefree_coefficient (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S,p.Prime) :
    GoldbachMajorArc.coefficient (∏ p ∈ S,p) n=((∏ p ∈ S,(localFactor n p-1):ℝ):ℂ) := by
  induction S using Finset.induction_on with
  | empty => simp [GoldbachMajorArc.coefficient_one]
  | @insert p S hp ih =>
    have hp' := hS p (mem_insert_self _ _)
    have hs (r : ℕ) (hr : r∈S) := hS r (mem_insert_of_mem hr)
    have hc := Nat.coprime_prod_right_iff.mpr (fun r hr =>
      (Nat.coprime_primes hp' (hs r hr)).mpr (fun e => hp (e ▸ hr)))
    rw [prod_insert hp,prod_insert hp,GoldbachMajorArc.coefficient_mul hp'.pos (prod_pos fun r hr => (hs r hr).pos) hc,
      GoldbachMajorArc.coefficient_prime hp',prime_factor_increment hp',ih hs,Complex.ofReal_mul]

private theorem rational_sum_expansion (n Q : ℕ) :
    rationalSum n Q=((∑ t ∈ primeSubsets Q,∏ p ∈ t,(localFactor n p-1):ℝ):ℂ) := by
  rw [Complex.ofReal_sum]
  symm
  apply sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t,p)
  · intro t ht _
    obtain ⟨ht',hle⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (mem_filter.mp (mem_powerset.mp ht' hp)).2.pos,hle⟩
  · intro t ht _ u hu _ he
    have hT := mem_powerset.mp (mem_filter.mp ht).1
    have hU := mem_powerset.mp (mem_filter.mp hu).1
    exact (Nat.primeFactors_prod fun p hp => (mem_filter.mp (hT hp)).2).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod fun p hp => (mem_filter.mp (hU hp)).2))
  · intro q hq hnz
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hq
    have hsf : Squarefree q := by by_contra h; exact hnz (nonsquarefree_coefficient hlo h n)
    have he := Nat.prod_primeFactors_of_squarefree hsf
    have hs : q.primeFactors⊆primesTo Q := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,(Nat.le_of_mem_primeFactors hp).trans hhi⟩,hpr⟩
    have hc := squarefree_coefficient n q.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
    rw [he] at hc
    exact ⟨q.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr hs,he.le.trans hhi⟩,fun h => hnz (hc.trans h),he⟩
  · intro t ht _
    exact (squarefree_coefficient n t fun p hp => (mem_filter.mp (mem_powerset.mp (mem_filter.mp ht).1 hp)).2).symm

private theorem primes_inclusion {y Q : ℕ} (hy : y≤Q) : primesTo y⊆primesTo Q := by
  intro p hp
  obtain ⟨hI,hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1,(mem_Icc.mp hI).2.trans hy⟩,hp⟩

private theorem primorial_contains_powerset {y Q : ℕ} (hy : y≤Q) (hQ : primorial y≤Q) :
    (primesTo y).powerset⊆primeSubsets Q := by
  intro S hS
  have hs := mem_powerset.mp hS
  have hd : (∏ p ∈ S,p) ∣ primorial y := by
    rw [←Nat.prod_primeFactors_of_squarefree (squarefree_primorial y),primorial_factors]
    exact prod_dvd_prod_of_subset S (primesTo y) id hs
  exact mem_filter.mpr ⟨mem_powerset.mpr (hs.trans (primes_inclusion hy)),(Nat.le_of_dvd (primorial_pos _) hd).trans hQ⟩

private theorem powerset_error {P Y : Finset ℕ} {S : Finset (Finset ℕ)}
    (hY : Y.powerset⊆S) (hS : S⊆P.powerset) (f : ℕ→ℝ) :
    |(∑ t ∈ S,∏ p ∈ t,f p)-(∏ p ∈ P,(1+f p))|≤
    (∏ p ∈ P,(1+|f p|))-(∏ p ∈ Y,(1+|f p|)) := by
  rw [abs_sub_comm,prod_one_add,←sum_sdiff_eq_sub hS]
  calc _ ≤ ∑ t ∈ P.powerset \ S,|∏ p ∈ t,f p| := Finset.abs_sum_le_sum_abs _ _
       _ = ∑ t ∈ P.powerset \ S,∏ p ∈ t,|f p| := sum_congr rfl fun _ _ => abs_prod _ _
       _ ≤ ∑ t ∈ P.powerset \ Y.powerset,∏ p ∈ t,|f p| :=
         sum_le_sum_of_subset_of_nonneg (fun _ ht => mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1,fun h => (mem_sdiff.mp ht).2 (hY h)⟩)
           (fun _ _ _ => prod_nonneg fun _ _ => abs_nonneg _)
       _ = _ := by rw [sum_sdiff_eq_sub (hY.trans hS),prod_one_add,prod_one_add]

private theorem small_euler_absolute {n : ℕ} (hn : Even n) (y : ℕ) :
    (∏ p ∈ primesTo y,(1+|localFactor n p-1|))≤4*finiteEuler n y := by
  let P := primesTo y
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬p ∣ n)
  have hgood p (hp : p∈G) : 0≤localFactor n p-1 := by
    obtain ⟨hP,hd⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hP).2
    rw [←prime_factor_increment hpr,GoldbachMajorArc.localCoefficient,ite_eq_left hd]
    have : (1:ℝ)<p := by exact_mod_cast hpr.one_lt
    positivity
  have hbad p (hp : p∈B) : p.Prime ∧ 2<p := by
    obtain ⟨hP,hd⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hP).2
    exact ⟨hpr,lt_of_le_of_ne hpr.two_le (fun he => hd (he ▸ even_iff_two_dvd.mp hn))⟩
  have hbpos : 0<∏ p ∈ B,p := prod_pos fun p hp => (hbad p hp).1.pos
  have hb' := Conjectures.Goldbach.CosetEulerLower n (∏ p ∈ B,p) hn hbpos
  have hb'' := Conjectures.Goldbach.CosetNormalizedEuler n (∏ p ∈ B,p) hbpos
  have hl : 1/2≤∏ p ∈ B,localFactor n p := by
    have hh := hb'.trans hb''.le
    rwa [Nat.primeFactors_prod (fun p hp => (hbad p hp).1)] at hh
  have ho : (∏ p ∈ B,(1+|localFactor n p-1|))≤5/3 := by
    apply le_trans _ (GoldbachMajorArc.product_bad_factors hbad)
    apply le_of_eq; apply prod_congr rfl
    intro p hp
    rw [←prime_factor_increment (hbad p hp).1,GoldbachMajorArc.localCoefficient,ite_eq_right (mem_filter.mp hp).2,
      abs_neg,abs_of_nonneg (by positivity)]
    rfl
  have hg : (∏ p ∈ G,(1+|localFactor n p-1|))=∏ p ∈ G,localFactor n p := prod_congr rfl fun p hp => by
    rw [abs_of_nonneg (hgood p hp)]; ring
  have hz : 0≤∏ p ∈ G,localFactor n p := prod_nonneg fun p hp => by linarith only [hgood p hp]
  have ha := prod_filter_mul_prod_filter_not P (fun p => p ∣ n) (fun p => 1+|localFactor n p-1|)
  have hs := prod_filter_mul_prod_filter_not P (fun p => p ∣ n) (localFactor n)
  change (∏ p ∈ P,_)≤4*∏ p ∈ P,_
  rw [←ha,←hs]
  change (∏ p ∈ G,(1+|localFactor n p-1|))*(∏ p ∈ B,_)≤4*((∏ p ∈ G,localFactor n p)*(∏ p ∈ B,_))
  rw [hg]
  exact (mul_le_mul_of_nonneg_left (show (∏ p ∈ B,(1+|localFactor n p-1|))≤4*∏ p ∈ B,localFactor n p by
    linarith only [ho,hl]) hz).trans_eq (by ring)

/-- Every discarded squarefree denominator has a prime outside the fixed primorial. The error
relative to the entire sieve Euler product is controlled by the same tail as the volume. -/
private theorem rational_euler_error {n y Q : ℕ} (hn : Even n) (hy : y≤Q) (hP : primorial y≤Q) (hz : Q≤cutoff n) :
    ‖rationalSum n Q-(finiteEuler n (cutoff n):ℂ)‖ ≤
      4*finiteEuler n (cutoff n)*(Real.exp (factorDrift n y)-1) := by
  let Y := primesTo y
  let P := primesTo (cutoff n)
  let f p := localFactor n p-1
  let v p := 1+|f p|
  have hsub : Y⊆P := primes_inclusion (hy.trans hz)
  have hS : primeSubsets Q⊆P.powerset := fun _ ht =>
    mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp ht).1).trans (primes_inclusion hz))
  have he := powerset_error (primorial_contains_powerset hy hP) hS f
  have hf p : 1+f p=localFactor n p := by dsimp only [f]; ring
  simp_rw [hf] at he
  rw [rational_sum_expansion,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply he.trans
  have hv₀ p : 0≤v p := by dsimp only [v]; positivity
  have hv₁ p : 1≤v p := le_add_of_nonneg_right (abs_nonneg _)
  have hT : P \ Y=tailPrimes n y := by
    apply Finset.ext
    intro p
    apply (Finset.mem_sdiff (a:=p) (s:=P) (t:=Y)).trans
    constructor
    · rintro ⟨hp,hy'⟩
      apply mem_filter.mpr
      refine ⟨hp,lt_of_not_ge fun h => hy' ?_⟩
      have hprime := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le,h⟩,hprime⟩
    · intro hp
      obtain ⟨hp,hle⟩ := mem_filter.mp hp
      exact ⟨hp,fun h => hle.not_ge (mem_Icc.mp (mem_filter.mp h).1).2⟩
  have hj : (∏ p ∈ P \ Y,v p)≤Real.exp (factorDrift n y) := by
    rw [hT]
    exact Real.prod_one_add_le_exp_sum _ (fun p => abs_nonneg (f p))
  have hp := prod_le_prod_of_subset_of_one_le₀ (f:=v) hsub (fun p _ => hv₀ p) (fun p _ _ => hv₁ p)
  have hc : (∏ p ∈ Y,v p)≤4*finiteEuler n (cutoff n) := hp.trans (small_euler_absolute hn _)
  have ht : 0≤(∏ p ∈ P \ Y,v p)-1 := sub_nonneg.mpr (one_le_prod₀ (fun p _ => hv₁ p))
  have hfull := prod_sdiff (f:=v) hsub
  change (∏ p ∈ P,v p)-(∏ p ∈ Y,v p)≤_
  rw [←hfull]
  calc _ = (∏ p ∈ Y,v p)*((∏ p ∈ P \ Y,v p)-1) := by ring
       _ ≤ _ := mul_le_mul hc (sub_le_sub_right hj 1) ht (by linarith only [finiteEuler_lower n (cutoff n) hn])

private theorem square_rational_euler (δ η : ℝ) (hδ : 0<δ) (hη : 0<η) : ∀ᶠ k : ℕ in atTop,
    (((squareTargets k).filter (fun n => δ*finiteEuler n (cutoff n)<
      ‖rationalSum n (denominatorCutoff (k^2))-(finiteEuler n (cutoff n):ℂ)‖)).card:ℝ)≤η*(squareTargets k).card := by
  let t := Real.log (1+δ/4)
  have ht : 0<t := Real.log_pos (by linarith only [hδ])
  obtain ⟨y,hy⟩ := exists_nat_gt (6/(η*t))
  have hyr : 0<(y:ℝ) := (by positivity : 0<6/(η*t)).trans hy
  have hy' : 0<y := Nat.cast_pos.mp hyr
  have hcost : 6/(y:ℝ)≤η*t := (div_le_iff₀ hyr).mpr ((mul_comm (η*t) y ▸ ((div_lt_iff₀ (mul_pos hη ht)).mp hy).le))
  filter_upwards [square_cutoff_lower,square_grid_room 1 (by norm_num) 1000 (by norm_num : (0:ℝ)<3/5),
    square_to_top.eventually (logScale_tendsto.eventually_ge_atTop (max y (primorial y))),eventually_ge_atTop (1:ℕ)]
    with k hcut hsize hg hk
  let D := squareTargets k
  let Q := denominatorCutoff (k^2)
  let bad := D.filter (fun n => δ*finiteEuler n (cutoff n)<‖rationalSum n Q-(finiteEuler n (cutoff n):ℂ)‖)
  have hQ : max y (primorial y)≤Q := hg.trans (Nat.le_self_pow (by decide : 1000≠0) _)
  have hQ' : (Q:ℝ)≤(k:ℝ)^(3/5:ℝ) := by
    change ((logScale (k^2)^1000:ℕ):ℝ)≤_
    rw [Nat.cast_pow]; simpa only [one_mul] using hsize
  have hpt (n : ℕ) (hn : n∈bad) : t≤factorDrift n y := by
    obtain ⟨hD,hbad⟩ := mem_filter.mp hn
    have he := (mem_filter.mp hD).2
    have h := rational_euler_error he ((le_max_left ..).trans hQ) ((le_max_right ..).trans hQ)
      (by exact_mod_cast hQ'.trans (hcut n hD))
    by_contra! hsmall
    have hlow : Real.exp (factorDrift n y)-1≤δ/4 := by
      have hh := Real.exp_le_exp.mpr hsmall.le
      rw [Real.exp_log (by linarith only [hδ] : 0<1+δ/4)] at hh
      linarith only [hh]
    exact hbad.not_ge (h.trans ((mul_le_mul_of_nonneg_left hlow
      (by linarith only [finiteEuler_lower n (cutoff n) he])).trans_eq (by ring)))
  have hsum := (sum_le_sum hpt).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun n _ _ => sum_nonneg fun p _ => abs_nonneg (localFactor n p-1)))
  have htop := window_factor_drift (k^2) (2*k) y (by positivity) (by omega)
    (by rw [mul_pow]; omega) hy'
  rw [targets_square] at htop
  have hc := hsum.trans (htop.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _)))
  rw [sum_const,nsmul_eq_mul] at hc
  change (bad.card:ℝ)≤η*(D.card:ℝ)
  apply le_of_mul_le_mul_right _ ht
  exact hc.trans_eq (by dsimp only [D]; ring)

private def reducedRows (Q : ℕ) : Finset (Σ _ : ℕ,ℕ) :=
  (Icc 1 Q).sigma (fun q => (range (q+1)).filter (fun r => r.Coprime q))

private noncomputable def fractionValue (u : Σ _ : ℕ,ℕ) : ℝ := (u.2:ℝ)/u.1

private theorem reduced_row_iff {Q : ℕ} {u : Σ _ : ℕ,ℕ} :
    u∈reducedRows Q ↔ 0<u.1 ∧ u.1≤Q ∧ u.2≤u.1 ∧ u.2.Coprime u.1 := by
  simp only [reducedRows,mem_sigma,mem_Icc,mem_filter,mem_range,Nat.lt_succ_iff]
  tauto

private theorem equal_reduced_fractions {a b q r : ℕ} (hq : 0<q) (ha : a.Coprime q) (hb : b.Coprime r)
    (h : a*r=b*q) : q=r ∧ a=b := by
  have hqr : q∣r := ha.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left q b)
  have hrq : r∣q := hb.symm.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hq h⟩

private theorem fraction_gap {a b q r : ℕ} (hq : 0<q) (hr : 0<r) (h : a*r≠b*q) :
    1/((q:ℝ)*r)≤|(a:ℝ)/q-b/r| := by
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  rw [show (a:ℝ)/q-b/r=((a:ℝ)*r-b*q)/(q*r) by field_simp,abs_div,abs_of_pos (mul_pos hq' hr')]
  apply div_le_div_of_nonneg_right _ (mul_nonneg hq'.le hr'.le)
  rcases lt_or_gt_of_ne h with h|h
  · have h' : (a:ℝ)*r+1≤b*q := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [h',neg_le_abs ((a:ℝ)*r-b*q)]
  · have h' : (b:ℝ)*q+1≤a*r := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [h',le_abs_self ((a:ℝ)*r-b*q)]

private theorem narrow_separation {q r Q R k : ℝ} (hq : 0<q) (hr : 0<r) (hk : 0<k)
    (hQ : q≤Q) (hR : r≤R) (hQR : 4*Q*R≤k) (hRQ : 2*Q≤R) :
    1/(2*k)+1/k+1/(r*R) < 1/(q*r) := by
  have hp := hr.trans_le hR
  have hm := mul_le_mul hQ hR hr.le (hq.trans_le hQ).le
  have hx : q*r/k≤1/4 := (div_le_iff₀ hk).mpr (by linarith only [hm,hQR])
  have hy : q/R≤1/2 := (div_le_iff₀ hp).mpr (by linarith only [hQ,hRQ])
  apply (lt_div_iff₀ (mul_pos hq hr)).mpr
  calc _ = (3/2)*(q*r/k)+q/R := by field_simp; ring
       _ < _ := by linarith only [hx,hy]

private noncomputable def narrowRadius (k : ℕ) : ℝ := 1/(2*k)

private theorem narrow_outside_high {k q a : ℕ} (hk : 0<k) (hq : 0<q) (hc : a.Coprime q)
    (hQ : q≤denominatorCutoff (k^2)) (hgeom : 4*denominatorCutoff (k^2)*approximationBound (k^2)≤k)
    (hR : 2*denominatorCutoff (k^2)≤approximationBound (k^2)) {θ : ℝ}
    (hθ : |θ-(a:ℝ)/q|≤narrowRadius k) : θ∉highRegion k := by
  intro h
  obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨hj,ht⟩ := Set.mem_iUnion.mp h
  obtain ⟨_,b,r,hrQ,hrR,hb,hj⟩ := mem_filter.mp hj
  have hr : 0<r := lt_trans (hq.trans_le hQ) hrQ
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hθj : |θ-(j:ℝ)/k|≤1/k := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    have h := ht.2.le
    rw [add_div] at h
    linarith only [h]
  have hgap := fraction_gap hq hr (fun he => (hQ.trans_lt hrQ).ne (equal_reduced_fractions hq hc hb he).1)
  have hx := abs_sub_le ((a:ℝ)/q) θ ((b:ℝ)/r)
  rw [abs_sub_comm ((a:ℝ)/q) θ] at hx
  have hy := abs_sub_le θ ((j:ℝ)/k) ((b:ℝ)/r)
  have hsmall := narrow_separation (q:=(q:ℝ)) (r:=(r:ℝ)) (Q:=(denominatorCutoff (k^2):ℝ))
    (R:=(approximationBound (k^2):ℝ)) (k:=(k:ℝ)) (by exact_mod_cast hq) (by exact_mod_cast hr) hk'
    (by exact_mod_cast hQ) (by exact_mod_cast hrR) (by exact_mod_cast hgeom) (by exact_mod_cast hR)
  change |θ-(a:ℝ)/q|≤1/(2*k) at hθ
  linarith only [hgap,hx,hy,hθ,hθj,hj,hsmall]

private theorem narrow_unique {Q k : ℕ} (hk : Q^2<k) {u v : Σ _ : ℕ,ℕ}
    (hu : u∈reducedRows Q) (hv : v∈reducedRows Q) {θ : ℝ}
    (hθu : |θ-fractionValue u|≤narrowRadius k) (hθv : |θ-fractionValue v|≤narrowRadius k) : u=v := by
  obtain ⟨q,a⟩ := u
  obtain ⟨r,b⟩ := v
  obtain ⟨hq,hqQ,_,ha⟩ := reduced_row_iff.mp hu
  obtain ⟨hr,hrQ,_,hb⟩ := reduced_row_iff.mp hv
  change 0<q at hq
  change 0<r at hr
  by_contra hne
  have hc : a*r≠b*q := by
    intro he
    obtain ⟨rfl,rfl⟩ := equal_reduced_fractions hq ha hb he
    exact hne rfl
  have hsep := fraction_gap hq hr hc
  have hm : q*r<k := (Nat.mul_le_mul hqQ hrQ).trans_lt (by simpa only [sq] using hk)
  have hr' : 0<(q:ℝ)*r := by exact_mod_cast Nat.mul_pos hq hr
  have hgap := one_div_lt_one_div_of_lt hr' (by exact_mod_cast hm : (q:ℝ)*r<k)
  have hx := abs_sub_le ((a:ℝ)/q) θ ((b:ℝ)/r)
  rw [abs_sub_comm ((a:ℝ)/q) θ] at hx
  change |θ-(a:ℝ)/q|≤1/(2*k) at hθu
  change |θ-(b:ℝ)/r|≤1/(2*k) at hθv
  have he : 1/(2*(k:ℝ))+1/(2*k)=1/k := by ring
  linarith only [hgap,hsep,hx,hθu,hθv,he]

private noncomputable def cellEndpoints (k : ℕ) := (range (k+1)).image (fun j : ℕ => (j:ℝ)/k)

private theorem low_covered {k : ℕ} (hk : 0<k) (hR : 0<approximationBound (k^2)) {θ : ℝ}
    (ht : θ∈Set.Icc 0 1) (hgrid : θ∉cellEndpoints k) (hlo : θ∉highRegion k) :
    ∃ u ∈ reducedRows (denominatorCutoff (k^2)), |θ-fractionValue u|≤BeaumontLowScales.packetRadius (k^2) := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hθ : θ<1 := lt_of_le_of_ne ht.2 (fun he => hgrid (mem_image.mpr
    ⟨k,mem_range.mpr (by omega),by rw [he,div_self hk'.ne']⟩))
  let j := ⌊θ*k⌋₊
  have hθk := mul_nonneg ht.1 hk'.le
  have hj : j<k := (Nat.floor_lt hθk).mpr ((mul_lt_mul_of_pos_right hθ hk').trans_eq (one_mul _))
  have hl : (j:ℝ)/k≤θ := (div_le_iff₀ hk').mpr (Nat.floor_le hθk)
  have hu : θ<((j:ℝ)+1)/k := (lt_div_iff₀ hk').mpr (Nat.lt_floor_add_one _)
  have hl' := lt_of_le_of_ne hl (fun he => hgrid (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩))
  have hnot : j∉highIndices k := fun h => hlo (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨h,⟨hl',hu⟩⟩⟩)
  obtain ⟨q,a,hq,hqQ,ha,hc,hβ⟩ := low_cell_approximant hk hj hnot hR
  refine ⟨⟨q,a⟩,reduced_row_iff.mpr ⟨hq,hqQ,ha,hc⟩,(hβ θ ⟨hl,hu.le⟩).trans ?_⟩
  unfold BeaumontLowScales.packetRadius
  rw [square_window_eq]
  apply add_le_add _ le_rfl
  exact one_div_le_one_div_of_le (by exact_mod_cast hR)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (show 1≤q from hq)))

private theorem square_arc_geometry : ∀ᶠ k : ℕ in atTop,
    let Q := denominatorCutoff (k^2)
    let R := approximationBound (k^2)
    0<k ∧ 0<Q ∧ Q^2<k ∧ 2*Q≤R ∧ 4*Q*R≤k := by
  filter_upwards [square_to_top.eventually BeaumontHighScales.eventually_grouping_geometry,eventually_ge_atTop (1:ℕ)]
    with k hh hk
  let Q := denominatorCutoff (k^2)
  let R := approximationBound (k^2)
  have hQ : 0<Q := pow_pos (logScale_pos _) _
  have hqr : 2*Q≤R := hh.2.2.2.2
  have hgeom := hh.2.2.2.1
  rw [square_window_eq] at hgeom
  have hg : 4*Q*R≤k := hgeom
  have hQ' := Nat.mul_le_mul_left (4*Q) hqr
  have hq0 := Nat.mul_pos hQ hQ
  exact ⟨hk,hQ,by nlinarith only [hQ',hg,hq0],hqr,hg⟩

private noncomputable def packetMask {V : Type*} [Zero V] (c h : ℝ) (F : ℝ→V) : ℝ→V :=
  (Set.Icc (c-h) (c+h)).indicator (fun θ => F (θ-c))

private theorem mask_mem {c h θ : ℝ} : θ∈Set.Icc (c-h) (c+h) ↔ |θ-c|≤h := by
  change _ ∧ _ ↔ _
  rw [abs_le]
  constructor <;> rintro ⟨hl,hu⟩ <;> exact ⟨by linarith,by linarith⟩

private theorem mask_nonneg (c h : ℝ) (F : ℝ→ℝ) (hF : ∀ β,0≤F β) (θ : ℝ) : 0≤packetMask c h F θ := by
  exact Set.indicator_nonneg (fun t _ => hF (t-c)) θ

private theorem mask_integrable {V : Type*} [NormedAddCommGroup V] (c h a b : ℝ) {F : ℝ→V} (hF : Continuous F) :
    IntervalIntegrable (packetMask c h F) MeasureTheory.volume a b := by
  have hi := (hF.comp (continuous_id.sub (continuous_const (y:=c)))).intervalIntegrable (μ:=MeasureTheory.volume) a b
  exact ⟨hi.1.indicator measurableSet_Icc,hi.2.indicator measurableSet_Icc⟩

private theorem mask_integral_bound (c h : ℝ) (hh : 0≤h) (F : ℝ→ℝ) (hc : Continuous F) (hp : ∀ t,0≤F t) :
    (∫ θ in (0:ℝ)..1,packetMask c h F θ)≤∫ β in -h..h,F β := by
  let A := Set.Icc (c-h) (c+h)
  let f := fun θ => F (θ-c)
  have hi : MeasureTheory.IntegrableOn f A MeasureTheory.volume :=
    (hc.comp (continuous_id.sub continuous_const)).integrableOn_Icc
  have hsub : A∩Set.Icc 0 1⊆A := Set.inter_subset_left
  have hm := MeasureTheory.setIntegral_mono_set hi (Eventually.of_forall fun θ => hp (θ-c)) hsub.eventuallySubset
  rw [intervalIntegral.integral_of_le zero_le_one,←MeasureTheory.integral_Icc_eq_integral_Ioc,
    packetMask,MeasureTheory.integral_indicator measurableSet_Icc,MeasureTheory.Measure.restrict_restrict measurableSet_Icc]
  apply hm.trans_eq
  calc _ = ∫ θ in (c-h)..(c+h),f θ := by
         rw [intervalIntegral.integral_of_le (show c-h≤c+h by linarith only [hh]),←MeasureTheory.integral_Icc_eq_integral_Ioc]
       _ = _ := by
         dsimp only [f]
         rw [intervalIntegral.integral_comp_sub_right,show c-h-c = -h by ring,add_sub_cancel_left]

private theorem reduced_row_sum {Q : ℕ} (hQ : 0<Q) (f : (Σ _ : ℕ,ℕ)→ℝ) (hf : ∀ u,0≤f u)
    (hends : f ⟨1,1⟩=f ⟨1,0⟩) :
    (∑ u ∈ reducedRows Q,f u)≤2*∑ u ∈ rationalRows Q,f u := by
  let S := rationalRows Q
  have hsub : reducedRows Q⊆insert ⟨1,1⟩ S := by
    rintro ⟨q,r⟩ hu
    obtain ⟨hq,hqQ,hr,hc⟩ := reduced_row_iff.mp hu
    change r≤q at hr
    rcases lt_or_eq_of_le hr with h|h
    · exact mem_insert_of_mem (mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,hqQ⟩,mem_range.mpr h⟩)
    · subst r
      have hq1 : q=1 := by simpa [Nat.Coprime] using hc
      subst q; exact mem_insert_self _ _
  have hlast : (⟨1,1⟩ : Σ _ : ℕ,ℕ)∉S := fun h => (Nat.lt_irrefl 1) (mem_range.mp (mem_sigma.mp h).2)
  have hfirst : (⟨1,0⟩ : Σ _ : ℕ,ℕ)∈S := mem_sigma.mpr ⟨mem_Icc.mpr ⟨le_rfl,hQ⟩,mem_range.mpr (by decide)⟩
  have hone := single_le_sum (f:=f) (fun u _ => hf u) hfirst
  have h := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hf u)
  rw [sum_insert hlast,hends] at h
  exact h.trans (by dsimp only [S] at hone ⊢; linarith only [hone])

private theorem retained_shift_one (n w : ℕ) (β : ℝ) : retainedPoly n w (1+β)=retainedPoly n w β := by
  unfold retainedPoly
  apply sum_congr rfl
  intro j _
  have he : E (j:ℝ)=1 := by
    unfold E
    convert Complex.exp_nat_mul_two_pi_mul_I j using 2
    push_cast
    ring
  rw [add_mul,one_mul,E_add,he,one_mul]

private theorem endpoint_packet (n w : ℕ) (β : ℝ) : roughPacket n w 1 1 β=roughPacket n w 1 0 β := by
  have hunit (a : ℕ) : GoldbachMajorArc.unitMean 1 a=1 := by
    rw [GoldbachMajorArc.unitMean_eq_ram (by simp),GoldbachMajorArc.ram_one]; simp
  unfold roughPacket
  simp only [Nat.cast_one,Nat.cast_zero,div_one,zero_add,hunit,retained_shift_one]

private theorem rough_packet_continuous (n w q r : ℕ) : Continuous (roughPacket n w q r) := by
  have he : roughPacket n w q r = fun β => primePacket q r ((n+2)/3) (2*n/3) β+semiPacket n w q r β := by
    funext β
    unfold roughPacket primePacket semiPacket retainedModel
    rw [retained_poly_decomposition]; ring
  rw [he]
  exact (prime_packet_continuous ..).add (semi_packet_continuous ..)

private theorem square_reduced_packets {s : ℝ} (hs : 2/3<s) (hs' : s<1) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,
      let δ := BeaumontLowScales.packetRadius (k^2)
      (∑ u ∈ reducedRows (denominatorCutoff (k^2)),∫ β in -δ..δ,‖roughPacket n (powerFloor k s) u.1 u.2 β‖^2)
        ≤ C*(k:ℝ)^2/(logScale (k^2):ℝ)^6 := by
  obtain ⟨C,hC,he⟩ := square_rough_packets hs hs'
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [he,square_arc_geometry,square_radius_bound] with k hk hg hδ
  intro n hn δ
  let f (u : Σ _ : ℕ,ℕ) := ∫ β in -δ..δ,‖roughPacket n (powerFloor k s) u.1 u.2 β‖^2
  have hf (u) : 0≤f u := intervalIntegral.integral_nonneg (by have h : 0<δ := hδ.1; linarith only [h]) (fun β _ => sq_nonneg _)
  have hends : f ⟨1,1⟩=f ⟨1,0⟩ := by
    apply intervalIntegral.integral_congr; intro β _
    exact congrArg (fun z : ℂ => ‖z‖^2) (endpoint_packet n (powerFloor k s) β)
  exact (reduced_row_sum hg.2.1 f hf hends).trans ((mul_le_mul_of_nonneg_left (hk n hn) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

private theorem narrow_model_tail {s : ℝ} (hs : 2/3<s) (hs' : s<1) : ∀ᶠ k : ℕ in atTop,
    ∀ n ∈ squareTargets k,∀ β : ℝ,narrowRadius k < |β| → |β|≤BeaumontLowScales.packetRadius (k^2) →
       ‖retainedModel n (powerFloor k s) β‖≤2112*(k:ℝ) := by
  filter_upwards [square_model_envelope hs hs',eventually_ge_atTop (1:ℕ)] with k h hk
  intro n hn β hβ hδ
  have hp : 0<(k:ℝ) := by exact_mod_cast hk
  have hg := (show 1≤logScale (k^2) from logScale_pos _)
  have hg' : (1:ℝ)≤logScale (k^2) := by exact_mod_cast hg
  have h0 : 0 < |β| := (by dsimp only [narrowRadius]; positivity : 0<narrowRadius k).trans hβ
  have hin := (div_lt_iff₀ (by positivity : (0:ℝ)<2*k)).mp hβ
  have he : bandEnvelope (2*n/3) β≤4*(k:ℝ) := by
    rw [bandEnvelope,ite_eq_right (abs_pos.mp h0)]
    apply (min_le_right ..).trans
    exact (div_le_iff₀ h0).mpr (by linarith only [hin])
  apply (h n hn β hδ).trans
  exact (mul_le_mul (div_le_self (by norm_num) hg') he (band_envelope_nonnegative ..) (by norm_num)).trans_eq (by ring)

private noncomputable def rowMean (u : Σ _ : ℕ,ℕ) := GoldbachMajorArc.unitMean u.1 u.2

private noncomputable def narrowSquare (Q : ℕ) (h : ℝ) (G : ℝ→ℂ) (θ : ℝ) :=
  ∑ u ∈ reducedRows Q,packetMask (fractionValue u) h (fun β => (rowMean u*G β)^2) θ

private noncomputable def rowBound (m w : ℕ) (M : ℝ) (u : Σ _ : ℕ,ℕ) (β : ℝ) :=
  2*(‖roughPacket m w u.1 u.2 β‖^2+M^2)

private noncomputable def packetBound (Q m w : ℕ) (δ M θ : ℝ) :=
  ∑ u ∈ reducedRows Q,packetMask (fractionValue u) δ (rowBound m w M u) θ

private theorem row_bound_continuous (m w : ℕ) (M : ℝ) (u : Σ _ : ℕ,ℕ) : Continuous (rowBound m w M u) :=
  continuous_const.mul (((rough_packet_continuous ..).norm.pow 2).add continuous_const)

private theorem row_bound_nonneg (m w : ℕ) (M : ℝ) (u : Σ _ : ℕ,ℕ) (β : ℝ) :
    0≤rowBound m w M u β := by unfold rowBound; positivity

private theorem bound_nonneg (Q m w : ℕ) (δ M θ : ℝ) : 0≤packetBound Q m w δ M θ :=
  sum_nonneg fun u _ => mask_nonneg _ _ _ (row_bound_nonneg m w M u) θ

private theorem bound_at_center {Q m w : ℕ} {δ M θ : ℝ} {u : Σ _ : ℕ,ℕ} (hu : u∈reducedRows Q)
    (ht : |θ-fractionValue u|≤δ) : rowBound m w M u (θ-fractionValue u)≤packetBound Q m w δ M θ := by
  have h := single_le_sum (f:=fun u => packetMask (fractionValue u) δ (rowBound m w M u) θ)
    (fun u _ => mask_nonneg _ _ _ (row_bound_nonneg m w M u) θ) hu
  change (Set.Icc _ _).indicator _ θ≤_ at h
  rw [Set.indicator_of_mem (mask_mem.mpr ht)] at h
  exact h

private theorem narrow_square_at {Q k : ℕ} (hk : Q^2<k) (G : ℝ→ℂ) {u : Σ _ : ℕ,ℕ}
    (hu : u∈reducedRows Q) {θ : ℝ} (ht : |θ-fractionValue u|≤narrowRadius k) :
    narrowSquare Q (narrowRadius k) G θ=(rowMean u*G (θ-fractionValue u))^2 := by
  unfold narrowSquare
  rw [sum_eq_single_of_mem u hu]
  · exact Set.indicator_of_mem (mask_mem.mpr ht) _
  · intro v hv hne
    exact Set.indicator_of_notMem (fun h => hne (narrow_unique hk hv hu (mask_mem.mp h) ht)) _

private theorem narrow_square_off {Q : ℕ} {h θ : ℝ} (G : ℝ→ℂ)
    (hoff : ∀ u ∈ reducedRows Q,¬ |θ-fractionValue u|≤h) : narrowSquare Q h G θ=0 :=
  sum_eq_zero fun u hu => Set.indicator_of_notMem (fun hmem => hoff u hu (mask_mem.mp hmem)) _

private theorem model_continuous (m w : ℕ) : Continuous (retainedModel m w) := by
  have h₁ : Continuous (primeModel ((m+2)/3) (2*m/3)) := circle_continuous ..
  have h₂ : Continuous (semiprimeModel (cutoff m) w ((m+2)/3-1) (2*m/3)) := by
    unfold semiprimeModel E
    fun_prop
  exact h₁.add h₂

private theorem square_difference_bound (z v : ℂ) {τ : ℝ} (hτ : 0<τ) :
    ‖z^2-v^2‖≤τ*‖z‖^2+(1+1/τ)*‖z-v‖^2 := by
  let e := z-v
  have he : z^2-v^2=2*z*e-e^2 := by dsimp only [e]; ring
  have hm : 2*‖z‖*‖e‖≤τ*‖z‖^2+‖e‖^2/τ := by
    apply le_of_mul_le_mul_right _ hτ
    rw [add_mul,div_mul_cancel₀ _ hτ.ne']
    nlinarith only [sq_nonneg (τ*‖z‖-‖e‖)]
  rw [he]
  calc _ ≤ ‖2*z*e‖+‖e^2‖ := norm_sub_le _ _
       _ = 2*‖z‖*‖e‖+‖e‖^2 := by simp only [norm_mul,norm_pow,Complex.norm_ofNat]
       _ ≤ (τ*‖z‖^2+‖e‖^2/τ)+‖e‖^2 := add_le_add_left hm _
       _ = _ := by change _=τ*‖z‖^2+(1+1/τ)*‖e‖^2; ring

private theorem band_radius_contains (k : ℕ) :
    narrowRadius k≤BeaumontLowScales.packetRadius (k^2) := by
  unfold narrowRadius BeaumontLowScales.packetRadius
  rw [square_window_eq]
  have hrec : 1/(2*(k:ℝ))≤1/k := by
    by_cases h : k=0
    · rw [h,Nat.cast_zero,mul_zero]
    have hp : 0<(k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact one_div_le_one_div_of_le hp (by linarith only [hp] : (k:ℝ)≤2*k)
  exact hrec.trans (le_add_of_nonneg_left (one_div_nonneg.mpr (Nat.cast_nonneg _)))

private theorem square_packet_pointwise {k m w : ℕ} {M τ θ : ℝ} (hτ : 0<τ)
    (hk : 0<k) (hQ : 0<denominatorCutoff (k^2)) (hQk : denominatorCutoff (k^2)^2<k)
    (hR : 2*denominatorCutoff (k^2)≤approximationBound (k^2))
    (hQR : 4*denominatorCutoff (k^2)*approximationBound (k^2)≤k)
    (ht : θ∈Set.Icc 0 1) (hgrid : θ∉cellEndpoints k)
    (henv : ∀ β : ℝ,narrowRadius k < |β| → |β|≤BeaumontLowScales.packetRadius (k^2) → ‖retainedModel m w β‖≤M) :
    let Q := denominatorCutoff (k^2)
    let δ := BeaumontLowScales.packetRadius (k^2)
    let F := retainedPoly m w
    let G := retainedModel m w
    ‖(highRegion k)ᶜ.indicator (fun t => F t^2) θ - narrowSquare Q (narrowRadius k) G θ‖ ≤
      τ*‖F θ‖^2+(1+1/τ)*packetBound Q m w δ M θ := by
  intro Q δ F G
  let B := packetBound Q m w δ M θ
  have hB : 0≤B := bound_nonneg ..
  have hS : 0≤1+1/τ := by positivity
  have hF : 0≤τ*‖F θ‖^2 := mul_nonneg hτ.le (sq_nonneg _)
  have he (u : Σ _ : ℕ,ℕ) : roughPacket m w u.1 u.2 (θ-fractionValue u)=F θ-rowMean u*G (θ-fractionValue u) := by
    unfold roughPacket fractionValue
    rw [add_sub_cancel]
    rfl
  by_cases hs : ∃ u ∈ reducedRows Q, |θ-fractionValue u|≤narrowRadius k
  · obtain ⟨u,hu,hh⟩ := hs
    obtain ⟨hq,hqQ,_,hc⟩ := reduced_row_iff.mp hu
    have hlo := narrow_outside_high hk hq hc hqQ hQR hR hh
    rw [Set.indicator_of_mem (show θ∈(highRegion k)ᶜ from hlo),narrow_square_at hQk G hu hh]
    have hbudget := bound_at_center (m:=m) (w:=w) (M:=M) hu (hh.trans (band_radius_contains k))
    change 2*(‖roughPacket m w u.1 u.2 (θ-fractionValue u)‖^2+M^2)≤B at hbudget
    rw [he] at hbudget
    exact (square_difference_bound _ _ hτ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by linarith only [hbudget,sq_nonneg M,sq_nonneg ‖F θ-rowMean u*G (θ-fractionValue u)‖]) hS))
  · have hoff : ∀ u ∈ reducedRows Q,¬ |θ-fractionValue u|≤narrowRadius k := fun u hu h => hs ⟨u,hu,h⟩
    rw [narrow_square_off G hoff,sub_zero]
    by_cases hm : θ∈(highRegion k)ᶜ
    · rw [Set.indicator_of_mem hm,norm_pow]
      obtain ⟨u,hu,hh⟩ := low_covered hk (by change 0<Q at hQ; change 2*Q≤approximationBound (k^2) at hR; omega) ht hgrid hm
      let v := rowMean u*G (θ-fractionValue u)
      have hv : ‖v‖≤M := (norm_mul ..).le.trans ((mul_le_of_le_one_left (norm_nonneg _)
        (BulkCircle.unitMean_norm u.1 u.2 (reduced_row_iff.mp hu).1)).trans (henv _ (lt_of_not_ge (hoff u hu)) hh))
      have hs₁ := norm_add_le (F θ-v) v
      rw [sub_add_cancel] at hs₁
      have hs₂ := pow_le_pow_left₀ (norm_nonneg _) (hs₁.trans (add_le_add le_rfl hv)) 2
      have hb := bound_at_center (m:=m) (w:=w) (M:=M) hu hh
      change 2*(‖roughPacket m w u.1 u.2 (θ-fractionValue u)‖^2+M^2)≤B at hb
      rw [he] at hb
      change 2*(‖F θ-v‖^2+M^2)≤B at hb
      have hm : ‖F θ‖^2≤B := by nlinarith only [hs₂,hb,sq_nonneg (‖F θ-v‖-M)]
      exact hm.trans ((le_mul_of_one_le_left hB (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_left hF))
    · rw [Set.indicator_of_notMem hm,norm_zero]
      exact add_nonneg hF (mul_nonneg hS hB)

private theorem bound_integrable (Q m w : ℕ) (δ M : ℝ) :
    IntervalIntegrable (packetBound Q m w δ M) MeasureTheory.volume 0 1 := by
  have hi u := mask_integrable (fractionValue u) δ 0 1 (row_bound_continuous m w M u)
  exact ⟨MeasureTheory.integrable_finsetSum _ (fun u _ => (hi u).1),MeasureTheory.integrable_finsetSum _ (fun u _ => (hi u).2)⟩

private theorem sum_bound_integral (Q m w : ℕ) (δ M : ℝ) (hδ : 0≤δ) :
    (∫ θ in (0:ℝ)..1,packetBound Q m w δ M θ)≤
      2*(∑ u ∈ reducedRows Q,∫ β in -δ..δ,‖roughPacket m w u.1 u.2 β‖^2)+4*((reducedRows Q).card:ℝ)*δ*M^2 := by
  let S := reducedRows Q
  let g (u : Σ _ : ℕ,ℕ) := ∫ β in -δ..δ,‖roughPacket m w u.1 u.2 β‖^2
  have hi u := mask_integrable (fractionValue u) δ 0 1 (row_bound_continuous m w M u)
  have he u : (∫ β in -δ..δ,rowBound m w M u β)=2*g u+4*δ*M^2 := by
    have hi' : IntervalIntegrable (fun β => ‖roughPacket m w u.1 u.2 β‖^2) MeasureTheory.volume (-δ) δ :=
      (((rough_packet_continuous m w u.1 u.2).norm.pow 2).intervalIntegrable ..)
    unfold rowBound
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi' (g:=fun _ => M^2) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul]
    dsimp only [g]; ring
  unfold packetBound
  rw [intervalIntegral.integral_finsetSum (fun u _ => hi u)]
  calc _ ≤ ∑ u ∈ S,∫ β in -δ..δ,rowBound m w M u β := sum_le_sum fun u _ =>
         mask_integral_bound _ _ hδ _ (row_bound_continuous ..) (row_bound_nonneg m w M u)
       _ = _ := by simp_rw [he]; rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]; dsimp only [S,g]; ring

private theorem reduced_card_bound {Q : ℕ} (hQ : 0<Q) : ((reducedRows Q).card:ℝ)≤2*(Q:ℝ)^2 := by
  have h := reduced_row_sum hQ (fun _ => 1) (fun _ => zero_le_one) rfl
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast rational_rows_card Q) (by norm_num))

private theorem packet_tail_cost {g k b d C : ℝ} {e f : ℕ} (hg : 0<g) (hk : 0<k) (hd : 0≤d)
    (hb : b≤2*g^e) (hw : d≤g^f/k) (hroom : g^(e+f+6)≤k) :
    4*b*d*(C*k)^2 ≤ 8*C^2*k^2/g^6 := by
  have h := mul_le_mul hb hw hd (by positivity)
  apply (le_div_iff₀ (pow_pos hg 6)).mpr
  calc _ ≤ 4*((2*g^e)*(g^f/k))*(C*k)^2*g^6 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            linarith only [h]
       _ = 8*C^2*k*g^(e+f+6) := by rw [pow_add,pow_add]; field_simp; ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left hroom (by positivity : 0≤8*C^2*k)).trans_eq (by ring)

private theorem square_bound_integral {s : ℝ} (hs : 2/3<s) (hs' : s<1) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ k : ℕ in atTop,∀ m ∈ squareTargets k,
      (∫ θ in (0:ℝ)..1,packetBound (denominatorCutoff (k^2)) m (powerFloor k s)
        (BeaumontLowScales.packetRadius (k^2)) (2112*k) θ)≤C*(k:ℝ)^2/(logScale (k^2):ℝ)^6 := by
  obtain ⟨C,hC,hmain⟩ := square_reduced_packets hs hs'
  refine ⟨2*C+8*2112^2,by positivity,?_⟩
  filter_upwards [hmain,square_arc_geometry,square_radius_bound,square_grid_room 1 (by norm_num) (2000+2002+6)
    (zero_lt_one : (0:ℝ)<1)] with k hmain hgeo hr hroom
  intro m hm
  let Q := denominatorCutoff (k^2)
  let g : ℝ := logScale (k^2)
  let δ := BeaumontLowScales.packetRadius (k^2)
  have hk : 0<(k:ℝ) := by exact_mod_cast hgeo.1
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have hc : ((reducedRows Q).card:ℝ)≤2*g^2000 := by
    apply (reduced_card_bound hgeo.2.1).trans_eq
    change 2*((logScale (k^2)^1000:ℕ):ℝ)^2=_
    rw [Nat.cast_pow,←pow_mul]
  have hcost := packet_tail_cost (e:=2000) (f:=2002) (C:=2112) hg hk hr.1.le hc hr.2
    (by simpa only [one_mul,Real.rpow_one,g] using hroom)
  apply (sum_bound_integral Q m (powerFloor k s) δ (2112*k) hr.1.le).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (hmain m hm) (by norm_num : (0:ℝ)≤2)) hcost).trans_eq (by dsimp only [g]; ring)

private noncomputable def narrowCoefficient (Q : ℕ) (h : ℝ) (G : ℝ→ℂ) (n : ℕ) :=
  ∫ θ in (0:ℝ)..1,narrowSquare Q h G θ*(starRingEnd ℂ) (wave n θ)

private theorem retained_unmasked_energy {m k : ℕ} (hk : 6≤k) (hm : m∈squareTargets k) (w : ℕ) :
    (∫ t in (0:ℝ)..1,‖retainedPoly m w t‖^2)≤2*(k:ℝ)^2 := by
  have hgeom : 2*(k+1)^2≤3*k^2 := by nlinarith only [Nat.mul_le_mul_left k hk,hk]
  have hmax := (mem_Ico.mp (mem_filter.mp hm).1).2
  apply (set_poly_global (k^2) _ (by
    intro u hu
    have huu : u∈center m := (mem_filter.mp (mem_filter.mp hu).1).1
    have hub := (mem_Icc.mp huu).2
    exact mem_range.mpr (by omega))).trans
  rw [Nat.cast_pow]
  have hx : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  linarith only [one_le_pow₀ hx (n:=2)]

private theorem weighted_square_gap (W : Set ℝ) (hW : MeasurableSet W) (F N : ℝ→ℂ) (hF : Continuous F)
    (hN : IntervalIntegrable N MeasureTheory.volume 0 1) (n : ℕ) (B : ℝ→ℝ)
    (hB : IntervalIntegrable B MeasureTheory.volume 0 1) (T : Finset ℝ)
    (hp : ∀ θ ∈ Set.Icc 0 1,θ∉T → ‖W.indicator (fun t => F t^2) θ-N θ‖≤B θ) :
    ‖maskedCoeff W (fun t => F t^2) n-(∫ θ in (0:ℝ)..1,N θ*(starRingEnd ℂ) (wave n θ))‖≤∫ θ in (0:ℝ)..1,B θ := by
  let z θ := (starRingEnd ℂ) (wave n θ)
  have hz : Continuous z := by unfold z GoldbachBeaumontSampling.wave; fun_prop
  let J θ := F θ^2*z θ
  have hi := ((hF.pow 2).mul hz).intervalIntegrable (μ:=MeasureTheory.volume) 0 1
  have hJ : IntervalIntegrable (W.indicator J) MeasureTheory.volume 0 1 := ⟨hi.1.indicator hW,hi.2.indicator hW⟩
  change ‖(∫ θ in (0:ℝ)..1,W.indicator J θ)-(∫ θ in (0:ℝ)..1,N θ*z θ)‖≤_
  rw [←intervalIntegral.integral_sub hJ (hN.mul_continuousOn hz.continuousOn)]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ hB
  filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.mp (T.measure_zero MeasureTheory.volume)] with θ hT
  intro hθ
  have hh : W.indicator J θ-N θ*z θ=(W.indicator (fun t => F t^2) θ-N θ)*z θ := by
    by_cases hw : θ∈W <;> simp [hw,J,sub_mul]
  rw [hh,norm_mul,show ‖z θ‖=1 by dsimp only [z]; rw [Complex.norm_conj,wave_norm],mul_one]
  exact hp θ ⟨hθ.1.le,hθ.2⟩ hT

private theorem narrow_integrable (Q : ℕ) (h : ℝ) {G : ℝ→ℂ} (hG : Continuous G) :
    IntervalIntegrable (narrowSquare Q h G) MeasureTheory.volume 0 1 := by
  have hi u := mask_integrable (fractionValue u) h 0 1 ((continuous_const (y:=rowMean u) |>.mul hG).pow 2)
  exact ⟨MeasureTheory.integrable_finsetSum _ (fun u _ => (hi u).1),MeasureTheory.integrable_finsetSum _ (fun u _ => (hi u).2)⟩

private theorem logarithmic_square_gap {g k C : ℝ} (hg : 1≤g) (hC : 0≤C) :
    (1/g^3)*(2*k^2)+(1+1/(1/g^3))*(C*k^2/g^6)≤(2+2*C)*k^2/g^3 := by
  have hp := zero_lt_one.trans_le hg
  have h₁ : 1+1/(1/g^3)≤2*g^3 := by rw [one_div_one_div]; linarith only [one_le_pow₀ hg (n:=3)]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ (by positivity : 0≤C*k^2/g^6))).trans_eq
  field_simp

private theorem low_narrow_comparison {s : ℝ} (hs : 2/3<s) (hs' : s<1) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ k : ℕ in atTop,∀ m ∈ squareTargets k,∀ n : ℕ,
      let Q := denominatorCutoff (k^2)
      let w := powerFloor k s
      ‖maskedCoeff (highRegion k)ᶜ (fun θ => (retainedPoly m w θ)^2) n-
        narrowCoefficient Q (narrowRadius k) (retainedModel m w) n‖≤C*(k:ℝ)^2/(logScale (k^2):ℝ)^3 := by
  obtain ⟨C,hC,hint⟩ := square_bound_integral hs hs'
  refine ⟨2+2*C,by positivity,?_⟩
  filter_upwards [hint,square_arc_geometry,narrow_model_tail hs hs',eventually_ge_atTop (6:ℕ)] with k hb hgeo htail hk
  intro m hm n Q w
  let g : ℝ := logScale (k^2)
  let τ := 1/g^3
  let δ := BeaumontLowScales.packetRadius (k^2)
  let A := packetBound Q m w δ (2112*k)
  let F := retainedPoly m w
  let N := narrowSquare Q (narrowRadius k) (retainedModel m w)
  have hg : 1≤g := by dsimp only [g]; exact_mod_cast (show 1≤logScale (k^2) from logScale_pos _)
  have hτ : 0<τ := by dsimp only [τ]; positivity
  have hF : Continuous F := by unfold F retainedPoly E; fun_prop
  have hFi : IntervalIntegrable (fun θ => τ*‖F θ‖^2) MeasureTheory.volume 0 1 :=
    ((hF.norm.pow 2).intervalIntegrable (μ:=MeasureTheory.volume) 0 1).const_mul τ
  have hAi : IntervalIntegrable (fun θ => (1+1/τ)*A θ) MeasureTheory.volume 0 1 :=
    (bound_integrable Q m w δ (2112*k)).const_mul (1+1/τ)
  have hN : IntervalIntegrable N MeasureTheory.volume 0 1 := narrow_integrable Q _ (model_continuous ..)
  have hpt (θ : ℝ) := square_packet_pointwise (θ:=θ) (m:=m) (w:=w) (M:=2112*k) hτ hgeo.1 hgeo.2.1 hgeo.2.2.1 hgeo.2.2.2.1 hgeo.2.2.2.2
  have h := weighted_square_gap (highRegion k)ᶜ (high_measurable k).compl F N hF hN n
    (fun θ => τ*‖F θ‖^2+(1+1/τ)*A θ) (hFi.add hAi) (cellEndpoints k) (fun θ hθ hgrid => hpt θ hθ hgrid (htail m hm))
  apply h.trans
  rw [intervalIntegral.integral_add hFi hAi,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (retained_unmasked_energy hk hm w) hτ.le)
    (mul_le_mul_of_nonneg_left (hb m hm) (by positivity : 0≤1+1/τ))).trans (logarithmic_square_gap hg hC.le)

private noncomputable def scalarKernel (G : ℝ→ℂ) (n : ℕ) (β : ℝ) := G β^2*(starRingEnd ℂ) (wave n β)

private theorem kernel_continuous {G : ℝ→ℂ} (hG : Continuous G) (n : ℕ) : Continuous (scalarKernel G n) := by
  apply (hG.pow 2).mul
  unfold GoldbachBeaumontSampling.wave; fun_prop

private noncomputable def scalarCoefficient (G : ℝ→ℂ) (h : ℝ) (n : ℕ) := ∫ β in -h..h,scalarKernel G n β

private noncomputable def rowCoefficient (q a n : ℕ) :=
  (GoldbachMajorArc.unitMean q a)^2*GoldbachMajorArc.phase (-(n:ℝ)*((a:ℝ)/q))

private theorem row_factor (G : ℝ→ℂ) (n : ℕ) (h : ℝ) (u : Σ _ : ℕ,ℕ) (θ : ℝ) :
    packetMask (fractionValue u) h (fun β => (rowMean u*G β)^2) θ*(starRingEnd ℂ) (wave n θ) =
    rowCoefficient u.1 u.2 n*packetMask (fractionValue u) h (scalarKernel G n) θ := by
  let c := fractionValue u
  by_cases ht : θ∈Set.Icc (c-h) (c+h)
  · unfold packetMask
    rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]
    dsimp only [scalarKernel]
    have he : (starRingEnd ℂ) (wave n θ)=GoldbachMajorArc.phase (-(n:ℝ)*c)*(starRingEnd ℂ) (wave n (θ-c)) := by
      rw [conj_wave,conj_wave]
      change GoldbachMajorArc.phase (-(n:ℝ)*θ)=GoldbachMajorArc.phase _*GoldbachMajorArc.phase _
      rw [←BulkCircle.phase_add]
      congr 1; ring
    rw [he,mul_pow]
    dsimp only [rowCoefficient,rowMean,c,fractionValue]
    ring
  · change θ∉Set.Icc (fractionValue u-h) (fractionValue u+h) at ht
    simp only [packetMask,Set.indicator_of_notMem ht,mul_zero,zero_mul]

private theorem clip_mask_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ→V) {h c : ℝ} (hh : 0≤h) (hc₀ : 0≤c) (hc₁ : c≤1) :
    (∫ θ in (0:ℝ)..1,packetMask c h F θ)=∫ β in (max (c-h) 0-c)..(min (c+h) 1-c),F β := by
  have ho : max (c-h) 0 ≤ min (c+h) 1 := max_le (le_min (by linarith only [hh]) (by linarith only [hh,hc₁]))
    (le_min (add_nonneg hc₀ hh) zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one,←MeasureTheory.integral_Icc_eq_integral_Ioc,packetMask,
    MeasureTheory.integral_indicator measurableSet_Icc,MeasureTheory.Measure.restrict_restrict measurableSet_Icc,
    Set.Icc_inter_Icc,←intervalIntegral.integral_comp_sub_right F c,intervalIntegral.integral_of_le ho,
    ←MeasureTheory.integral_Icc_eq_integral_Ioc]

private theorem interior_mask_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ→V) {h : ℝ} {a q : ℕ} (hh : 0≤h) (ha : 0<a) (haq : a<q) (hs : h≤1/(q:ℝ)) :
    (∫ θ in (0:ℝ)..1,packetMask ((a:ℝ)/q) h F θ)=∫ β in -h..h,F β := by
  have hq : 0<(q:ℝ) := by exact_mod_cast ha.trans haq
  have h₀ : h≤(a:ℝ)/q := hs.trans (div_le_div_of_nonneg_right (by exact_mod_cast ha) hq.le)
  have h₁ : (a:ℝ)/q+h≤1 := calc
    _ ≤ (a:ℝ)/q+1/q := add_le_add le_rfl hs
    _ ≤ _ := by rw [←add_div,div_le_one hq]; exact_mod_cast Nat.succ_le_of_lt haq
  rw [clip_mask_integral F hh (hh.trans h₀) (by linarith only [h₁,hh]),
    max_eq_left (sub_nonneg.mpr h₀),min_eq_left h₁,show (a:ℝ)/q-h-a/q = -h by ring,add_sub_cancel_left]

private theorem endpoint_row_values (n : ℕ) : rowCoefficient 1 0 n=1 ∧ rowCoefficient 1 1 n=1 := by
  have hu (a : ℕ) : GoldbachMajorArc.unitMean 1 a=1 := by
    rw [GoldbachMajorArc.unitMean_eq_ram (by simp),GoldbachMajorArc.ram_one]; simp
  have hn : GoldbachMajorArc.phase (-(n:ℝ))=1 := by
    unfold GoldbachMajorArc.phase
    convert Complex.exp_int_mul_two_pi_mul_I (-(n:ℤ)) using 2
    push_cast; ring
  constructor
  · simp [rowCoefficient,hu,GoldbachMajorArc.phase]
  · simpa only [rowCoefficient,hu,one_pow,one_mul,Nat.cast_one,div_one,mul_one] using hn

private theorem rows_integral_factor (n q : ℕ) (hq : 0<q) (F : ℝ→ℂ) (hF : Continuous F) {h : ℝ}
    (hh : 0≤h) (hs : h≤1/(q:ℝ)) :
    (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      rowCoefficient q a n*(∫ θ in (0:ℝ)..1,packetMask ((a:ℝ)/q) h F θ))=
      GoldbachMajorArc.coefficient q n*(∫ β in -h..h,F β) := by
  rcases eq_or_lt_of_le (show 1≤q from hq) with he|hbig
  · subst q
    have hset : (range (1+1)).filter (fun a => a.Coprime 1)={0,1} := by decide
    have hbound : h≤1 := by simpa using hs
    rw [hset,sum_insert (by decide : (0:ℕ)∉{1}),sum_singleton,(endpoint_row_values n).1,
      (endpoint_row_values n).2,GoldbachMajorArc.coefficient_one]
    simp only [Nat.cast_one,Nat.cast_zero,div_one,one_mul]
    rw [clip_mask_integral F hh (le_refl (0:ℝ)) zero_le_one,clip_mask_integral F hh zero_le_one (le_refl (1:ℝ))]
    rw [max_eq_right (by linarith only [hh] : (0:ℝ)-h≤0),min_eq_left (by linarith only [hbound] : 0+h≤1),
      max_eq_left (sub_nonneg.mpr hbound),min_eq_right (le_add_of_nonneg_right hh)]
    simp only [sub_self,zero_add,sub_zero,show (1:ℝ)-h-1 = -h by ring]
    rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable ..) (hF.intervalIntegrable ..)]
  · let A := (range (q+1)).filter (fun a => a.Coprime q)
    have hb (a : ℕ) (ha : a∈A) : 0<a ∧ a<q := by
      obtain ⟨h,hc⟩ := mem_filter.mp ha
      have hle := Nat.le_of_lt_succ (mem_range.mp h)
      have h₀ : a≠0 := by rintro rfl; simp [Nat.Coprime] at hc; omega
      have hq' : a≠q := by rintro rfl; simp [Nat.Coprime] at hc; omega
      omega
    have hset : A=(range q).filter (fun a => a.Coprime q) := by
      ext a
      exact ⟨fun ha => mem_filter.mpr ⟨mem_range.mpr (hb a ha).2,(mem_filter.mp ha).2⟩,
        fun ha => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp ha).1)),(mem_filter.mp ha).2⟩⟩
    calc _ = ∑ a ∈ A,rowCoefficient q a n*(∫ β in -h..h,F β) := sum_congr rfl fun a ha =>
               congrArg (fun v : ℂ => rowCoefficient q a n*v) (interior_mask_integral F hh (hb a ha).1 (hb a ha).2 hs)
         _ = _ := by rw [←sum_mul,hset]; exact congrArg (fun v : ℂ => v*_) (GoldbachMajorArc.sum_centers_eq_coefficient q n)

private theorem narrow_factorizes {k Q : ℕ} (hk : Q^2<k) (G : ℝ→ℂ) (hG : Continuous G) (n : ℕ) :
    narrowCoefficient Q (narrowRadius k) G n=rationalSum n Q*scalarCoefficient G (narrowRadius k) n := by
  let h := narrowRadius k
  let F := scalarKernel G n
  let S := reducedRows Q
  have hc : Continuous F := kernel_continuous hG n
  have hh : 0≤h := by dsimp only [h,narrowRadius]; positivity
  have he (θ : ℝ) : narrowSquare Q h G θ*(starRingEnd ℂ) (wave n θ)=
      ∑ u ∈ S,rowCoefficient u.1 u.2 n*packetMask (fractionValue u) h F θ := by
    unfold narrowSquare; rw [sum_mul]
    exact sum_congr rfl fun u _ => row_factor G n h u θ
  change (∫ θ in (0:ℝ)..1,narrowSquare Q h G θ*(starRingEnd ℂ) (wave n θ))=_
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun u _ => (mask_integrable (fractionValue u) h 0 1 hc).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  dsimp only [S,reducedRows,fractionValue]
  rw [sum_sigma,rationalSum,sum_mul]
  apply sum_congr rfl
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  have hqk : q≤k := h₂.trans ((Nat.le_self_pow (by decide : 2≠0) Q).trans hk.le)
  have hw : h≤1/(q:ℝ) := one_div_le_one_div_of_le (by exact_mod_cast (show 0<q from h₁))
    (by exact_mod_cast (show q≤2*k by omega))
  exact rows_integral_factor n q h₁ F hc hh hw

private theorem rational_sum_bound {n Q : ℕ} (he : Even n) (hQ : Q≤cutoff n) :
    ‖rationalSum n Q‖≤4*finiteEuler n (cutoff n) := by
  let f p := localFactor n p-1
  rw [rational_sum_expansion,Complex.norm_real,Real.norm_eq_abs]
  calc _ ≤ ∑ t ∈ primeSubsets Q,|∏ p ∈ t,f p| := abs_sum_le_sum_abs _ _
       _ = ∑ t ∈ primeSubsets Q,∏ p ∈ t,|f p| := sum_congr rfl fun _ _ => abs_prod _ _
       _ ≤ ∑ t ∈ (primesTo (cutoff n)).powerset,∏ p ∈ t,|f p| := sum_le_sum_of_subset_of_nonneg
             (fun _ ht => mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp ht).1).trans (primes_inclusion hQ)))
             (fun _ _ _ => prod_nonneg fun p _ => abs_nonneg (f p))
       _ ≤ _ := by rw [←prod_one_add]; exact small_euler_absolute he _

private noncomputable def relativeRational (n Q : ℕ) := rationalSum n Q/(finiteEuler n (cutoff n):ℂ)

private theorem relative_euler_deviation {n Q : ℕ} (hn : Even n) :
    ‖relativeRational n Q-1‖=‖rationalSum n Q-(finiteEuler n (cutoff n):ℂ)‖/finiteEuler n (cutoff n) := by
  have hp : 0<finiteEuler n (cutoff n) := (by norm_num : (0:ℝ)<1/2).trans_le (finiteEuler_lower n _ hn)
  rw [relativeRational,div_sub_one (Complex.ofReal_ne_zero.mpr hp.ne'),norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]

private theorem square_conductor_below_cutoff : ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,denominatorCutoff (k^2)≤cutoff n := by
  filter_upwards [square_cutoff_lower,square_grid_room 1 (by norm_num) 1000 (by norm_num : (0:ℝ)<3/5)] with k hz hg
  intro n hn
  rw [one_mul] at hg
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [denominatorCutoff,Nat.cast_pow]
  exact hg.trans (hz n hn)

private theorem relative_rational_bound {n Q : ℕ} (he : Even n) (hQ : Q≤cutoff n) : ‖relativeRational n Q‖≤4 := by
  have hp : 0<finiteEuler n (cutoff n) := (by norm_num : (0:ℝ)<1/2).trans_le (finiteEuler_lower n _ he)
  rw [relativeRational,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (rational_sum_bound he hQ)

private theorem square_relative_euler (ε : ℝ) (hε : 0<ε) : ∀ᶠ k : ℕ in atTop,
    (∑ n ∈ squareTargets k,‖relativeRational n (denominatorCutoff (k^2))-1‖^2)≤ε*(squareTargets k).card := by
  let δ := Real.sqrt (ε/2)
  let η := ε/50
  have hδ : 0<δ := Real.sqrt_pos.mpr (by positivity)
  have hη : 0<η := by dsimp only [η]; positivity
  filter_upwards [square_rational_euler δ η hδ hη,square_conductor_below_cutoff] with k he hq
  let D := squareTargets k
  let Q := denominatorCutoff (k^2)
  let bad := D.filter (fun n => δ*finiteEuler n (cutoff n)<‖rationalSum n Q-(finiteEuler n (cutoff n):ℂ)‖)
  let e (n : ℕ) := ‖relativeRational n Q-1‖
  have hb n (hn : n∈bad) : e n^2≤25 := by
    have h := (mem_filter.mp hn).1
    have he' := (mem_filter.mp h).2
    have hh := norm_sub_le (relativeRational n Q) 1
    rw [norm_one] at hh
    have hu : e n≤5 := hh.trans (by linarith only [relative_rational_bound he' (hq n h)])
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (by norm_num)
  have hsmall n (hn : n∈D \ bad) : e n^2≤δ^2 := by
    obtain ⟨hD,hnot⟩ := mem_sdiff.mp hn
    have he' := (mem_filter.mp hD).2
    have hp : 0<finiteEuler n (cutoff n) := (by norm_num : (0:ℝ)<1/2).trans_le (finiteEuler_lower n _ he')
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖relativeRational n Q-1‖≤δ
    rw [relative_euler_deviation he',div_le_iff₀ hp]
    exact le_of_not_gt (fun hh => hnot (mem_filter.mpr ⟨hD,hh⟩))
  have hcount : ((D \ bad).card:ℝ)≤D.card := by exact_mod_cast card_le_card (sdiff_subset : D \ bad⊆D)
  change (bad.card:ℝ)≤η*D.card at he
  change (∑ n ∈ D,e n^2)≤ε*D.card
  rw [←sum_sdiff (s₁:=bad) (s₂:=D) (filter_subset _ _) (f:=fun n => e n^2)]
  calc _ ≤ (∑ _n ∈ D \ bad,δ^2)+(∑ _n ∈ bad,(25:ℝ)) := add_le_add (sum_le_sum hsmall) (sum_le_sum hb)
       _ ≤ D.card*δ^2+(η*D.card)*25 := by
         simp only [sum_const,nsmul_eq_mul]
         exact add_le_add (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) (mul_le_mul_of_nonneg_right he (by norm_num))
       _ = _ := by dsimp only [δ,η]; rw [Real.sq_sqrt (by positivity)]; ring

private noncomputable def smoothScale (n : ℕ) := sieveScale n*unsievedDivisors n (cutoff n)

private theorem volume_smooth_eq (n : ℕ) (hn : 0<n) : volume n (cutoff n)=finiteEuler n (cutoff n)*smoothScale n := by
  rw [volume_euler n (cutoff n) hn]
  unfold smoothScale sieveScale finiteEuler
  ring

private noncomputable def scalarRatio (k m n : ℕ) (s : ℝ) :=
  scalarCoefficient (retainedModel m (powerFloor k s)) (narrowRadius k) n/(smoothScale n:ℂ)

private theorem low_ratio_scalar {s : ℝ} (hs : 2/3<s) (hs' : s<1) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ k : ℕ in atTop,∀ m ∈ squareTargets k,∀ n ∈ squareTargets k,
      ‖lowRatio k m n s-relativeRational n (denominatorCutoff (k^2))*scalarRatio k m n s‖≤ε := by
  obtain ⟨C,hC,hcomp⟩ := low_narrow_comparison hs hs'
  obtain ⟨c,hc,hfloor⟩ := block_volume_inverse
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (logScale_tendsto.comp square_to_top)
  filter_upwards [hcomp,hfloor,square_arc_geometry,ht.eventually_ge_atTop (C/(c*ε))] with k he hf hgeo hg
  intro m hm n hn
  let g : ℝ := logScale (k^2)
  let V := volume n (cutoff n)
  let w := powerFloor k s
  let Q := denominatorCutoff (k^2)
  let S := scalarCoefficient (retainedModel m w) (narrowRadius k) n
  let A := maskedCoeff (highRegion k)ᶜ (fun θ => retainedPoly m w θ^2) n
  have hn0 : 0<n := (pow_pos hgeo.1 2).trans_le (mem_Ico.mp (mem_filter.mp hn).1).1
  have hV : 0≤V := FareyBrun.mainTerm_nonneg _ _
  have hgp : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have hkp : 0<(k:ℝ) := by exact_mod_cast hgeo.1
  have hh := he m hm n
  change ‖A-narrowCoefficient Q (narrowRadius k) (retainedModel m w) n‖≤C*(k:ℝ)^2/g^3 at hh
  rw [narrow_factorizes hgeo.2.2.1 _ (model_continuous m w)] at hh
  have hid : lowRatio k m n s-relativeRational n Q*scalarRatio k m n s=(A-rationalSum n Q*S)/(V:ℂ) := by
    simp only [lowRatio,relativeRational,scalarRatio,A,V,w,Q,S,volume_smooth_eq n hn0,Complex.ofReal_mul,sub_div]
    ring
  rw [hid,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hV,div_eq_mul_one_div]
  apply (mul_le_mul hh (hf n hn) (one_div_nonneg.mpr hV) (by positivity)).trans
  change C*(k:ℝ)^2/g^3*(g^2/(c*(k:ℝ)^2))≤ε
  calc _ = C/(c*g) := by field_simp
       _ ≤ _ := (div_le_iff₀ (mul_pos hc hgp)).mpr (by
         have h := (div_le_iff₀ (mul_pos hc hε)).mp hg
         dsimp only [Function.comp_def] at h
         linarith only [show C≤g*(c*ε) from h])

private def scalarCondition : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ s₀ : ℝ, 2/3<s₀ ∧ s₀<1 ∧ ∀ s : ℝ, s₀ ≤ s → s<1 →
    ∀ᶠ k : ℕ in atTop, ∀ m ∈ squareTargets k, ∀ n ∈ squareTargets k,
      ‖scalarRatio k m n s-((buchstab^2:ℝ):ℂ)‖≤ε

private theorem scalar_suffices (hc : scalarCondition) : frozenStatement := by
  apply frozen_iff_low_square.mpr
  intro ε hε
  let b := buchstab^2
  let d := ε/(100*(1+b^2))
  let t := Real.sqrt d
  have hb : 0≤b := sq_nonneg _
  have hd : 0<d := by dsimp only [d]; positivity
  have ht : 0<t := Real.sqrt_pos.mpr hd
  obtain ⟨s₀,hs₀,hs₁,hs⟩ := hc t ht
  refine ⟨s₀,hs₀,hs₁,?_⟩
  intro s hss hss'
  filter_upwards [hs s hss hss',low_ratio_scalar (hs₀.trans_le hss) hss' t ht,square_relative_euler d hd,
    square_conductor_below_cutoff] with k hshape hlow he hq
  intro m hm
  let D := squareTargets k
  let r n := relativeRational n (denominatorCutoff (k^2))
  have hpt n (hn : n∈D) : ‖lowRatio k m n s-(b:ℂ)‖^2≤50*t^2+2*b^2*‖r n-1‖^2 := by
    let l := lowRatio k m n s
    let u := scalarRatio k m n s
    have hscale : ‖r n‖≤4 := relative_rational_bound (mem_filter.mp hn).2 (hq n hn)
    have hdiff : l-(b:ℂ)=(l-r n*u)+r n*(u-b)+(r n-1)*b := by ring
    have hh : ‖l-(b:ℂ)‖≤5*t+‖r n-1‖*b := calc
      _ ≤ (‖l-r n*u‖+‖r n*(u-b)‖)+‖(r n-1)*b‖ := by rw [hdiff]; exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
      _ ≤ (t+4*t)+‖r n-1‖*b := by
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
        exact add_le_add (add_le_add (hlow m hm n hn) (mul_le_mul hscale (hshape m hm n hn) (norm_nonneg _) (by norm_num))) le_rfl
      _ = _ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (by nlinarith only [sq_nonneg (5*t-‖r n-1‖*b)])
  calc _ ≤ ∑ n ∈ D,(50*t^2+2*b^2*‖r n-1‖^2) := sum_le_sum hpt
       _ = D.card*(50*d)+(2*b^2)*∑ n ∈ D,‖r n-1‖^2 := by
         rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,Real.sq_sqrt hd.le]
       _ ≤ D.card*(50*d)+2*b^2*(d*D.card) := add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))
       _ = ((50+2*b^2)*d)*D.card := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by
         dsimp only [d]
         rw [mul_div_assoc',div_le_iff₀ (by positivity : 0<100*(1+b^2))]
         nlinarith only [hε.le,mul_nonneg hε.le (sq_nonneg b)]) (Nat.cast_nonneg _)

private noncomputable def unweightedDensity : ℝ := 1+Real.log 2

private theorem density_pos : 0<unweightedDensity := by unfold unweightedDensity; positivity

private noncomputable def prefixMass (n : ℕ) (x : ℝ) :=
  ((roughUpto n ⌊x*(n:ℝ)⌋₊).card:ℝ)*(Real.log n/n)

private theorem prefix_mass_mono (n : ℕ) : Monotone (prefixMass n) := by
  intro a b hab
  have h := Nat.floor_mono (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (α:=ℝ) n))
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _))
  apply Nat.cast_le.mpr; apply card_le_card
  intro u hu
  obtain ⟨hI,hr⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1,(mem_Icc.mp hI).2.trans h⟩,hr⟩

private theorem prefix_mass_limit {x : ℝ} (hx : x∈Set.Icc 0 1) :
    Tendsto (fun n : ℕ => prefixMass n x) atTop (𝓝 (unweightedDensity*x)) := by
  rcases eq_or_lt_of_le hx.1 with he|hpos
  · subst x; simp [prefixMass,roughUpto]
  have h := rough_class_upto_limit (q:=1) 1 x hpos hx.2
  have hset n : ((roughUpto n ⌊x*(n:ℝ)⌋₊).filter (fun u : ℕ => (u:ZMod 1)=↑(1:(ZMod 1)ˣ)))=
      roughUpto n ⌊x*(n:ℝ)⌋₊ := filter_true_of_mem (fun _ _ => Subsingleton.elim ..)
  simp_rw [hset] at h
  simpa only [prefixMass,unweightedDensity,Nat.totient_one,Nat.cast_one,inv_one,one_mul,mul_comm x] using h

private theorem monotone_grid_bound (F : ℝ→ℝ) (hF : Monotone F) {d ε : ℝ} {J : ℕ}
    (hJ : 0<J) (hd : 0≤d) (he : 0≤ε) (hmesh : d/(J:ℝ)≤ε)
    (h : ∀ i ∈ range (J+1),|F ((i:ℝ)/J)-d*((i:ℝ)/J)|≤ε) {x : ℝ} (hx : x∈Set.Icc 0 1) :
    |F x-d*x|≤2*ε := by
  have hJ' : 0<(J:ℝ) := by exact_mod_cast hJ
  by_cases hx' : x=1
  · subst x
    have hh := h J (mem_range.mpr (Nat.lt_succ_self _))
    rw [div_self hJ'.ne'] at hh
    exact hh.trans (by linarith only [he])
  let i := ⌊x*J⌋₊
  have hi : i<J := (Nat.floor_lt (mul_nonneg hx.1 hJ'.le)).mpr
    ((mul_lt_mul_of_pos_right (lt_of_le_of_ne hx.2 hx') hJ').trans_eq (one_mul _))
  let l := (i:ℝ)/J
  let r := ((i+1:ℕ):ℝ)/J
  have hl : l≤x := (div_le_iff₀ hJ').mpr (Nat.floor_le (mul_nonneg hx.1 hJ'.le))
  have hr : x≤r := (le_div_iff₀ hJ').mpr (by simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (x*J)).le)
  have hdl := mul_le_mul_of_nonneg_left hl hd
  have hdr := mul_le_mul_of_nonneg_left hr hd
  have hstep : d*r=d*l+d/J := by dsimp only [r,l]; push_cast; ring
  obtain ⟨h₁,_⟩ := abs_le.mp (h i (mem_range.mpr (by omega)))
  obtain ⟨_,h₂⟩ := abs_le.mp (h (i+1) (mem_range.mpr (by omega)))
  change -ε≤F l-d*l at h₁
  change F r-d*r≤ε at h₂
  exact abs_le.mpr ⟨by linarith only [h₁,hF hl,hdr,hstep,hmesh],by linarith only [h₂,hF hr,hdl,hstep,hmesh]⟩

private theorem rough_prefix_uniform (ε : ℝ) (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,∀ j≤n,
    |((roughUpto n j).card:ℝ)*Real.log n-unweightedDensity*j|≤ε*n := by
  let d := unweightedDensity
  let t := ε/2
  have ht : 0<t := half_pos hε
  obtain ⟨J,hJ⟩ := exists_nat_gt (d/t)
  have hJ' : 0<(J:ℝ) := (div_pos density_pos ht).trans hJ
  have hmesh : d/(J:ℝ)≤t := (div_le_iff₀ hJ').mpr (by linarith only [(div_lt_iff₀ ht).mp hJ])
  have hsample (i : ℕ) (hi : i∈range (J+1)) :
      ∀ᶠ n : ℕ in atTop, |prefixMass n ((i:ℝ)/J)-d*((i:ℝ)/J)|≤t := by
    have hlim := prefix_mass_limit (x:=(i:ℝ)/J) ⟨by positivity,(div_le_one hJ').mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))⟩
    exact (Metric.tendsto_nhds.mp hlim t ht).mono fun n hn => by simpa only [Real.dist_eq] using hn.le
  filter_upwards [(eventually_all_finset _).mpr hsample,eventually_ge_atTop (1:ℕ)] with n hs hn
  intro j hj
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  let x := (j:ℝ)/n
  have hx : x∈Set.Icc 0 1 := ⟨by dsimp only [x]; positivity,(div_le_one hp).mpr (by exact_mod_cast hj)⟩
  have ha := monotone_grid_bound _ (prefix_mass_mono n) (Nat.cast_pos.mp hJ') density_pos.le ht.le hmesh hs hx
  have hf : ⌊x*(n:ℝ)⌋₊=j := by rw [show x*(n:ℝ)=(j:ℝ) from div_mul_cancel₀ _ hp.ne',Nat.floor_natCast]
  change |((roughUpto n ⌊x*(n:ℝ)⌋₊).card:ℝ)*(Real.log n/n)-d*x|≤2*t at ha
  rw [hf] at ha
  have hi : (((roughUpto n j).card:ℝ)*(Real.log n/n)-d*x)*(n:ℝ)=
      ((roughUpto n j).card:ℝ)*Real.log n-d*j := by dsimp only [x]; field_simp
  have h := congrArg abs hi
  rw [abs_mul,abs_of_pos hp] at h
  exact h.symm.le.trans ((mul_le_mul_of_nonneg_right ha hp.le).trans_eq (by dsimp only [t]; ring))

private noncomputable def bandPolynomial (S : Finset ℕ) (β : ℝ) := ∑ u ∈ S,E (β*(u:ℝ))

private theorem band_continuous (S : Finset ℕ) : Continuous (bandPolynomial S) := by
  unfold bandPolynomial E; fun_prop

private theorem band_norm_card (S : Finset ℕ) (β : ℝ) : ‖bandPolynomial S β‖≤S.card := by
  exact (norm_sum_le ..).trans_eq (by simp only [norm_E,sum_const,nsmul_eq_mul,mul_one])

private noncomputable def roughIncrement (n j : ℕ) : ℂ :=
  (if 0<j ∧ cutoff n<j.minFac then (Real.log n:ℂ) else 0)-
    (if 0<j then (unweightedDensity:ℂ) else 0)

private theorem increment_prefix (n j : ℕ) :
    (∑ i ∈ range (j+1),roughIncrement n i)=
      (((roughUpto n j).card:ℂ)*(Real.log n:ℂ)-(unweightedDensity:ℂ)*j) := by
  have h₁ : (range (j+1)).filter (fun i : ℕ => 0 < i ∧ cutoff n < i.minFac) = roughUpto n j := by
    ext i; simp only [roughUpto,mem_filter,mem_range,mem_Icc]; omega
  have h₂ : (range (j+1)).filter (fun i : ℕ => 0 < i) = Icc 1 j := by
    ext i; simp only [mem_filter,mem_range,mem_Icc]; omega
  classical
  simp only [roughIncrement,sum_sub_distrib,←sum_filter,h₁,h₂,sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp only [Nat.add_sub_cancel]; ring

private theorem band_step (β : ℝ) (j : ℕ) :
    ‖E (β*((j+1:ℕ):ℝ))-E (β*(j:ℝ))‖≤2*Real.pi*|β| := by
  apply (oscillation_lipschitz (2*Real.pi*(β*(j+1:ℕ))) (2*Real.pi*(β*j))).trans_eq
  rw [show 2*Real.pi*(β*(j+1:ℕ))-2*Real.pi*(β*j)=2*Real.pi*β by push_cast; ring,
    abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]

private theorem band_abel (β : ℝ) (f : ℕ→ℂ) {P Q n : ℕ} {M : ℝ}
    (hPQ : P<Q) (hQ : Q≤n) (hM : 0≤M)
    (h : ∀ j≤n,‖∑ i ∈ range (j+1),f i‖≤M) :
    ‖∑ i ∈ Ioc P Q,E (β*(i:ℝ))*f i‖≤(2+2*Real.pi*(|β| * n))*M := by
  let V j := ∑ i ∈ range (j+1),f i
  let e j := E (β*(j:ℕ))
  have hh j (hj : j∈Ioc P (Q-1)) : ‖(e (j+1)-e j)*V j‖≤(2*Real.pi*|β|)*M := by
    rw [norm_mul]
    exact mul_le_mul (band_step β j) (h j ((mem_Ioc.mp hj).2.trans ((Nat.sub_le ..).trans hQ)))
      (norm_nonneg _) (by positivity)
  have hv : ‖∑ j ∈ Ioc P (Q-1),(e (j+1)-e j)*V j‖≤(n:ℝ)*((2*Real.pi*|β|)*M) := calc
    _ ≤ _ := norm_sum_le ..
    _ ≤ ∑ _j ∈ Ioc P (Q-1),(2*Real.pi*|β|)*M := sum_le_sum hh
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : Q-1-P≤n)) (by positivity)
  have he := Finset.sum_Ioc_by_parts e f hPQ
  simp only [smul_eq_mul] at he
  change _ = (e Q*V Q-e (P+1)*V P)-_ at he
  change ‖∑ i ∈ Ioc P Q,e i*f i‖≤_
  rw [he]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_sub_le ..) hv).trans
  simp only [norm_mul,e,norm_E,one_mul]
  calc _ ≤ (M+M)+(n:ℝ)*((2*Real.pi*|β|)*M) := add_le_add (add_le_add (h Q hQ) (h P (hPQ.le.trans hQ))) le_rfl
       _ = _ := by ring

private noncomputable def particleDensity (n : ℕ) : ℝ := unweightedDensity/Real.log n

private noncomputable def uniformBand (n : ℕ) (β : ℝ) := (particleDensity n:ℂ)*bandPolynomial (center n) β

private theorem full_band_core (U ε : ℝ) (hU : 0≤U) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ β : ℝ, |β| * (n:ℝ)≤U →
      ‖bandPolynomial (centralRough n) β-uniformBand n β‖≤ε*n/Real.log n := by
  let t := ε/(2+2*Real.pi*U)
  have ht : 0<t := by dsimp only [t]; positivity
  filter_upwards [rough_prefix_uniform t ht,eventually_ge_atTop (6:ℕ)] with n hp hn
  intro β hb
  let A := (n+2)/3
  let B := 2*n/3
  have hAB : A-1<B := by dsimp only [A,B]; omega
  have hB : B≤n := by dsimp only [B]; omega
  have hI : Ioc (A-1) B=center n := by ext j; simp only [center,mem_Ioc,mem_Icc,A,B]; omega
  have hpre j (hj : j≤n) : ‖∑ i ∈ range (j+1),roughIncrement n i‖≤t*n := by
    rw [increment_prefix]
    have he : (((roughUpto n j).card:ℂ)*(Real.log n:ℂ)-(unweightedDensity:ℂ)*j)=
        ((((roughUpto n j).card:ℝ)*Real.log n-unweightedDensity*j:ℝ):ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact hp j hj
  have hh := band_abel β _ hAB hB (show 0≤t*n by positivity) hpre
  rw [hI] at hh
  let L := Real.log n
  have hL : 0<L := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have he : (∑ i ∈ center n,E (β*i)*roughIncrement n i)=
      (L:ℂ)*bandPolynomial (centralRough n) β-(unweightedDensity:ℂ)*bandPolynomial (center n) β := by
    simp only [bandPolynomial,centralRough,sum_filter,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := (mem_Icc.mp hi).1
    have hi0 : 0 < i := by change (n+2)/3 ≤ i at hi'; omega
    by_cases h : cutoff n < i.minFac <;> simp [roughIncrement,h,hi0,L] <;> ring
  rw [he] at hh
  have hid : (L:ℂ)*(bandPolynomial (centralRough n) β-uniformBand n β)=
      (L:ℂ)*bandPolynomial (centralRough n) β-(unweightedDensity:ℂ)*bandPolynomial (center n) β := by
    have hc : (Real.log n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hL.ne'
    simp only [uniformBand,particleDensity,Complex.ofReal_div,L]
    field_simp [hc]
  rw [←hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] at hh
  apply (le_div_iff₀ hL).mpr
  rw [mul_comm _ (Real.log n)]
  apply hh.trans
  calc _ ≤ (2+2*Real.pi*U)*(t*n) := by gcongr
       _ = _ := by dsimp only [t]; field_simp

private theorem band_movement (S T : Finset ℕ) (β : ℝ) :
    ‖bandPolynomial S β-bandPolynomial T β‖≤((S \ T).card:ℝ)+(T \ S).card := by
  have he : bandPolynomial (S \ T) β-bandPolynomial (T \ S) β=bandPolynomial S β-bandPolynomial T β :=
    sum_sdiff_sub_sum_sdiff
  rw [←he]
  exact (norm_sub_le ..).trans (add_le_add (band_norm_card ..) (band_norm_card ..))

private theorem block_band_sizes {k n : ℕ} (hk : 6≤k) (hn : n∈squareTargets k) :
    (n:ℝ)≤4*(k:ℝ)^2 ∧ 0<Real.log k ∧ Real.log k≤Real.log n ∧ (logScale (k^2):ℝ)≤8*Real.log k := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hkn := (Nat.le_self_pow (by decide : 2≠0) k).trans hl
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hksq := Nat.mul_le_mul_left k hk
  refine ⟨by exact_mod_cast (show n≤4*k^2 by nlinarith only [hr,hksq,hk]),Real.log_pos (by exact_mod_cast (by omega : 1<k)),
    Real.log_le_log hk0 (by exact_mod_cast hkn),?_⟩
  have h := logScale_le_four_log (X:=k^2) (by nlinarith only [hksq,hk])
  rw [Nat.cast_pow,Real.log_pow] at h
  exact h.trans_eq (by push_cast; ring)

private theorem retained_anchor_small (ε : ℝ) (hε : 0<ε) : ∀ᶠ k : ℕ in atTop,
    ∀ m ∈ squareTargets k,∀ n ∈ squareTargets k,∀ w : ℕ,∀ β : ℝ,
      ‖retainedPoly m w β-retainedPoly n w β‖≤ε*(k:ℝ)^2/(logScale (k^2):ℝ) := by
  filter_upwards [square_grid_room (12/ε) (by positivity) 1 (by norm_num : (0:ℝ)<2/3),
    eventually_ge_atTop (6:ℕ)] with k hr hk
  intro m hm n hn w β
  let g : ℝ := logScale (k^2)
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have hkp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hbound a b (ha : a∈squareTargets k) (hb : b∈squareTargets k) :
      ((keptSet a w \ keptSet b w).card:ℝ)≤6*(k:ℝ)^(4/3:ℝ) :=
    (show ((keptSet a w \ keptSet b w).card:ℝ)≤((2*k+(k+1)^2/(cutoff (k^2)+1):ℕ):ℝ)
      by exact_mod_cast kept_sdiff_block (by omega) ha hb w).trans (square_cutoff_change_bound (by omega))
  apply (band_movement (keptSet m w) (keptSet n w) β).trans
  apply (add_le_add (hbound m n hm hn) (hbound n m hn hm)).trans
  apply (le_div_iff₀ hg).mpr
  rw [pow_one] at hr
  have hh : (12/ε)*g≤(k:ℝ)^(2/3:ℝ) := hr
  have h₁ : 12*g≤ε*(k:ℝ)^(2/3:ℝ) := by
    have hh' : (12*g)/ε≤(k:ℝ)^(2/3:ℝ) := (by ring : 12*g/ε=(12/ε)*g) ▸ hh
    linarith only [(div_le_iff₀ hε).mp hh']
  have he : (k:ℝ)^(2/3:ℝ)*(k:ℝ)^(4/3:ℝ)=(k:ℝ)^2 := by
    rw [←Real.rpow_add hkp,show (2/3:ℝ)+4/3=2 by norm_num,Real.rpow_two]
  calc _ = (12*g)*(k:ℝ)^(4/3:ℝ) := by ring
       _ ≤ (ε*(k:ℝ)^(2/3:ℝ))*(k:ℝ)^(4/3:ℝ) := mul_le_mul_of_nonneg_right h₁ (by positivity)
       _ = _ := by rw [mul_assoc,he]

private theorem discarded_band_small (ε : ℝ) (hε : 0<ε) :
    ∃ s₀ : ℝ, 2/3<s₀ ∧ s₀<1 ∧ ∀ s : ℝ, s₀ ≤ s → s<1 →
      ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,∀ β : ℝ,
        ‖retainedPoly n (powerFloor k s) β-bandPolynomial (centralRough n) β‖≤ε*(k:ℝ)^2/(logScale (k^2):ℝ) := by
  let u := ε/16
  have hu : 0<u := by dsimp only [u]; positivity
  obtain ⟨s₀,h₀,h₁⟩ := exists_between (max_lt (by norm_num : (2:ℝ)/3<1) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)))
  refine ⟨s₀,(le_max_left ..).trans_lt h₀,h₁,?_⟩
  intro s hs hs'
  have hspos := (Real.exp_pos (-u)).trans ((le_max_right ..).trans_lt (h₀.trans_le hs))
  have hlog := Real.log_lt_log (Real.exp_pos (-u)) ((le_max_right ..).trans_lt (h₀.trans_le hs))
  rw [Real.log_exp] at hlog
  filter_upwards [(factorBand_reciprocal hspos hs'.le).eventually_lt_const (show -Real.log s<u by linarith),
    balanced_mass_bound,eventually_ge_atTop (6:ℕ)] with k hsum hmass hk
  intro n hn β
  let w := powerFloor k s
  let g : ℝ := logScale (k^2)
  let B := balancedProducts k s
  have hsub : centralRough n \ keptSet n w ⊆ B := by
    intro j hj
    obtain ⟨hI,hnot⟩ := mem_sdiff.mp hj
    exact bad_factor_in_band hk hn hI (fun h => hnot (mem_filter.mpr ⟨hI,h⟩))
  have hK : keptSet n w⊆centralRough n := filter_subset ..
  have he := band_movement (keptSet n w) (centralRough n) β
  rw [sdiff_eq_empty_iff_subset.mpr hK,card_empty,Nat.cast_zero,zero_add] at he
  apply he.trans
  apply (show ((centralRough n \ keptSet n w).card:ℝ)≤B.card by exact_mod_cast card_le_card hsub).trans
  obtain ⟨_,hL,_,hgL⟩ := block_band_sizes hk hn
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have hh := (hmass s).trans (mul_le_mul_of_nonneg_left hsum.le (by positivity))
  apply (le_div_iff₀ hg).mpr
  calc (B.card:ℝ)*g ≤ B.card*(8*Real.log k) := mul_le_mul_of_nonneg_left hgL (Nat.cast_nonneg _)
       _ = 8*((B.card:ℝ)*Real.log k) := by ring
       _ ≤ 8*(2*(k:ℝ)^2*u) := mul_le_mul_of_nonneg_left hh (by norm_num)
       _ = _ := by dsimp only [u]; ring

private theorem retained_band_core (U ε : ℝ) (hU : 0≤U) (hε : 0<ε) :
    ∃ s₀ : ℝ, 2/3<s₀ ∧ s₀<1 ∧ ∀ s : ℝ, s₀ ≤ s → s<1 →
      ∀ᶠ k : ℕ in atTop,∀ m ∈ squareTargets k,∀ n ∈ squareTargets k,∀ β : ℝ, |β|≤U/(k:ℝ)^2 →
        ‖retainedPoly m (powerFloor k s) β-uniformBand n β‖≤ε*(k:ℝ)^2/(logScale (k^2):ℝ) := by
  let t := ε/100
  have ht : 0<t := by dsimp only [t]; positivity
  obtain ⟨s₀,h₀,h₁,hkeep⟩ := discarded_band_small t ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (full_band_core (4*U) t (by positivity) ht)
  refine ⟨s₀,h₀,h₁,?_⟩
  intro s hs hs'
  filter_upwards [hkeep s hs hs',retained_anchor_small t ht,eventually_ge_atTop N,eventually_ge_atTop (6:ℕ)] with k hd ha hT hk
  intro m hm n hn β hb
  let g : ℝ := logScale (k^2)
  let X := (k:ℝ)^2
  let w := powerFloor k s
  obtain ⟨hsize,hL,hLn,hgL⟩ := block_band_sizes hk hn
  have hkp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hX : 0<X := by dsimp only [X]; positivity
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have harg : |β| * (n:ℝ)≤4*U := calc
    _ ≤ (U/X)*(4*X) := mul_le_mul hb hsize (Nat.cast_nonneg _) (by positivity)
    _ = _ := by field_simp
  have hf := hN n (hT.trans ((Nat.le_self_pow (by decide : 2≠0) k).trans (mem_Ico.mp (mem_filter.mp hn).1).1)) β harg
  have hclose : t*n/Real.log n≤32*t*X/g := by
    apply (div_le_div_iff₀ (hL.trans_le hLn) hg).mpr
    calc _ ≤ (t*(4*X))*(8*Real.log n) := mul_le_mul (mul_le_mul_of_nonneg_left hsize ht.le)
               (hgL.trans (mul_le_mul_of_nonneg_left hLn (by norm_num))) hg.le (by positivity)
         _ = _ := by ring
  have hh := norm_add_le (retainedPoly m w β-retainedPoly n w β) (retainedPoly n w β-bandPolynomial (centralRough n) β)
  rw [sub_add_sub_cancel] at hh
  have hh' := norm_add_le (retainedPoly m w β-bandPolynomial (centralRough n) β) (bandPolynomial (centralRough n) β-uniformBand n β)
  rw [sub_add_sub_cancel] at hh'
  exact hh'.trans ((add_le_add (hh.trans (add_le_add (ha m hm n hn w β) (hd n hn β))) (hf.trans hclose)).trans
    (by change t*X/g+t*X/g+32*t*X/g≤ε*X/g
        rw [show t*X/g+t*X/g+32*t*X/g=(34*t)*X/g by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [t]; linarith only [hε.le]) hX.le) hg.le))

private theorem uniform_band_continuous (n : ℕ) : Continuous (uniformBand n) :=
  continuous_const.mul (band_continuous _)

private theorem center_geometric (n : ℕ) {β : ℝ} (hβ : 0 < |β|) (hh : |β|≤1/2) :
    ‖bandPolynomial (center n) β‖≤2/|β| := by
  let A := (n+2)/3
  let B := 2*n/3
  let L := B+1-A
  have hI : center n=Ico A (A+L) := by ext j; simp only [center,mem_Icc,mem_Ico,A,B,L]; omega
  have hs := OAI.Problem337.sin_pi_mul_lower_on_middle hβ le_rfl (by linarith only [hh] : |β|≤1-|β|)
  have hsin : 2*|β|≤|Real.sin (Real.pi*β)| := by
    rcases le_total 0 β with hp|hm
    · rw [abs_of_nonneg hp] at hs ⊢; exact hs.trans (le_abs_self _)
    · rw [abs_of_nonpos hm,mul_neg Real.pi,Real.sin_neg] at hs
      rw [abs_of_nonpos hm]
      exact hs.trans (neg_le_abs ..)
  have hd : |β|≤‖1-E β‖ := by
    rw [norm_sub_rev,E,mul_comm _ Complex.I,OAI.Problem337.norm_exp_phase_sub_one]
    linarith only [hsin,hβ.le,abs_nonneg (Real.sin (Real.pi*β))]
  have hne : E β≠1 := fun h => by rw [h,sub_self,norm_zero] at hd; exact hβ.not_ge hd
  unfold bandPolynomial
  rw [hI]
  simp_rw [mul_comm β]
  apply (sum_Ico_E_le_cap A L L β le_rfl).trans
  rw [cap,ite_eq_right hne]
  exact (min_le_right ..).trans (div_le_div_of_nonneg_left (by norm_num) hβ hd)

private theorem center_fiber_card (n : ℕ) : (sumFiber (center n) n).card=(center n).card := by
  have hmem (a b : ℕ) : (a,b)∈sumFiber (center n) n ↔ (a∈center n ∧ b∈center n) ∧ a+b=n := by
    simp [sumFiber]
  apply card_bij (fun uv _ => uv.1)
  · rintro ⟨a,b⟩ h; exact ((hmem a b).mp h).1.1
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' he
    obtain ⟨_,h₁⟩ := (hmem a b).mp h
    obtain ⟨_,h₂⟩ := (hmem c d).mp h'
    change a=c at he
    exact Prod.ext he (by dsimp; omega)
  · intro a ha
    refine ⟨(a,n-a),(hmem ..).mpr ⟨⟨ha,?_⟩,?_⟩,rfl⟩ <;> simp only [center,mem_Icc] at ha ⊢ <;> omega

private theorem band_wave (S : Finset ℕ) (β : ℝ) : bandPolynomial S β=∑ j ∈ S,wave j β := by
  apply sum_congr rfl
  intro j _
  rw [GoldbachBeaumontSampling.wave_eq,mul_comm β]
  rfl

private theorem wave_period (j : ℕ) : Function.Periodic (wave j) 1 := by
  intro β
  have he : E (j:ℝ)=1 := by
    unfold E
    convert Complex.exp_nat_mul_two_pi_mul_I j using 2
    push_cast; ring
  simp only [GoldbachBeaumontSampling.wave_eq]
  change E ((j:ℝ)*(β+1))=E ((j:ℝ)*β)
  rw [mul_add,mul_one,E_add,he,mul_one]

private theorem uniform_full_coefficient (n : ℕ) :
    scalarCoefficient (uniformBand n) (1/2) n=(((particleDensity n)^2*(center n).card:ℝ):ℂ) := by
  let G := bandPolynomial (center n)
  let F := scalarKernel G n
  have hp : Function.Periodic F 1 := by
    intro β
    change G (β+1)^2*(starRingEnd ℂ) (wave n (β+1))=G β^2*(starRingEnd ℂ) (wave n β)
    have hh : G (β+1)=G β := by
      simp only [G,band_wave]; exact sum_congr rfl fun j _ => wave_period j β
    rw [hh,wave_period n β]
  have he := hp.intervalIntegral_add_eq (-(1/2)) 0
  norm_num only [zero_add,show -(1/2:ℝ)+1=1/2 by norm_num] at he
  have hh : (∫ β in (0:ℝ)..1,F β)=((center n).card:ℂ) := by
    have h := set_squared_coefficient (center n) n
    rw [center_fiber_card] at h
    simpa only [F,G,scalarKernel,band_wave,maskedCoeff,Set.indicator_univ] using h
  have hk β : scalarKernel (uniformBand n) n β=(particleDensity n:ℂ)^2*F β := by
    simp only [F,G,uniformBand,scalarKernel]; ring
  unfold scalarCoefficient
  simp_rw [hk]
  rw [intervalIntegral.integral_const_mul,he,hh]
  push_cast; rfl

private theorem positive_inverse_tail {F : ℝ→ℂ} {a b K : ℝ} (ha : 0<a) (hab : a≤b) (hK : 0≤K)
    (h : ∀ x ∈ Set.Icc a b,‖F x‖≤K/x^2) : ‖∫ x in a..b,F x‖≤K/a := by
  have hnon : (0:ℝ)∉Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact fun hx => ha.not_ge hx.1
  have hi : IntervalIntegrable (fun x : ℝ => K/x^2) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun x hx => by change x^2≠0; exact pow_ne_zero 2 (ha.trans_le hx.1).ne'))
  apply (intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall fun x hx => h x ⟨hx.1.le,hx.2⟩) hi).trans
  have hm := integral_zpow (a:=a) (b:=b) (n:=(-2:ℤ)) (Or.inr ⟨by norm_num,hnon⟩)
  have he : (fun x : ℝ => K/x^2)=fun x : ℝ => K*x^(-2:ℤ) := by funext x; simp [zpow_neg,div_eq_mul_inv]
  rw [he,intervalIntegral.integral_const_mul,hm]
  norm_num
  have hb := ha.trans_le hab
  have hp := mul_nonneg hK (inv_nonneg.mpr hb.le)
  simp only [div_eq_mul_inv,inv_neg,inv_one,mul_neg,mul_one]
  linarith only [hp]

private theorem symmetric_inverse_tail {F : ℝ→ℂ} (hF : Continuous F) {a b K : ℝ} (ha : 0<a)
    (hab : a≤b) (hK : 0≤K) (h : ∀ x : ℝ,a≤|x| → |x|≤b → ‖F x‖≤K/|x|^2) :
    ‖(∫ x in -b..b,F x)-(∫ x in -a..a,F x)‖≤2*K/a := by
  have hh (x : ℝ) (hx : x∈Set.Icc a b) : 0≤x := ha.le.trans hx.1
  have hpos := positive_inverse_tail (F:=F) ha hab hK fun x hx => by
    have hx' := abs_of_nonneg (hh x hx)
    simpa only [hx'] using h x (hx.1.trans_eq hx'.symm) (hx'.le.trans hx.2)
  have hneg := positive_inverse_tail (F:=fun x => F (-x)) ha hab hK fun x hx => by
    have hx' : |-x|=x := by rw [abs_neg,abs_of_nonneg (hh x hx)]
    simpa only [hx'] using h (-x) (hx.1.trans_eq hx'.symm) (hx'.le.trans hx.2)
  rw [intervalIntegral.integral_comp_neg] at hneg
  have hi (c d : ℝ) := hF.intervalIntegrable (μ:=MeasureTheory.volume) c d
  have he : (∫ x in -b..b,F x)-(∫ x in -a..a,F x)=(∫ x in -b..-a,F x)+(∫ x in a..b,F x) := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hi (-b) (-a)) (hi (-a) b),
      ←intervalIntegral.integral_add_adjacent_intervals (hi (-a) a) (hi a b)]
    abel
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add hneg hpos).trans_eq (by ring))

private noncomputable def tailConstant : ℝ := 1056+16*unweightedDensity

private theorem tail_constant_pos : 0<tailConstant := by
  dsimp only [tailConstant]; positivity [density_pos]

private theorem core_inside (U : ℝ) (hU : 0<U) : ∀ᶠ k : ℕ in atTop,
    0<U/(k:ℝ)^2 ∧ U/(k:ℝ)^2≤narrowRadius k ∧ narrowRadius k≤1/2 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*U),eventually_ge_atTop (1:ℕ)] with k h hk
  have hp : 0<(k:ℝ) := by exact_mod_cast hk
  have h1 : 1≤(k:ℝ) := by exact_mod_cast hk
  refine ⟨by positivity,(div_le_div_iff₀ (by positivity) (by positivity : (0:ℝ)<2*k)).mpr ?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right h hp.le]
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h1] : (2:ℝ)≤2*k)

private theorem model_band_bounds {s : ℝ} (hs : 2/3<s) (hs' : s<1) : ∀ᶠ k : ℕ in atTop,
    ∀ m ∈ squareTargets k,∀ β : ℝ, |β|≤narrowRadius k →
      ‖retainedModel m (powerFloor k s) β‖≤2112*(k:ℝ)^2/(logScale (k^2):ℝ) ∧
      (0 < |β| → ‖retainedModel m (powerFloor k s) β‖≤(tailConstant/(logScale (k^2):ℝ))/|β|) := by
  filter_upwards [square_model_envelope hs hs',eventually_ge_atTop (6:ℕ)] with k hm hk
  intro m hmem β hb
  let g : ℝ := logScale (k^2)
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have henv := hm m hmem β (hb.trans (band_radius_contains k))
  have hcap : bandEnvelope (2*m/3) β≤((2*m/3:ℕ):ℝ) := by
    unfold bandEnvelope; split_ifs <;> first | exact le_rfl | exact min_le_left ..
  have hn : ((2*m/3:ℕ):ℝ)≤(m:ℝ) := by exact_mod_cast (by omega : 2*m/3 ≤ m)
  refine ⟨henv.trans ((mul_le_mul_of_nonneg_left (hcap.trans (hn.trans (block_band_sizes hk hmem).1))
    (by positivity : 0≤528/g)).trans_eq (by ring)),?_⟩
  intro hpos
  have he : bandEnvelope (2*m/3) β≤2/|β| := by rw [bandEnvelope,ite_eq_right (abs_pos.mp hpos)]; exact min_le_right ..
  apply henv.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0≤528/g)).trans ?_)
  have hc : (1056:ℝ)≤tailConstant := by unfold tailConstant; linarith only [density_pos.le]
  calc (528/g)*(2/|β|) = (1056/g)/|β| := by ring
       _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc hg.le) hpos.le

private theorem uniform_band_tail {k n : ℕ} (hk : 6≤k) (hn : n∈squareTargets k) {β : ℝ}
    (hp : 0 < |β|) (hβ : |β|≤1/2) : ‖uniformBand n β‖≤(tailConstant/(logScale (k^2):ℝ))/|β| := by
  let g : ℝ := logScale (k^2)
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  obtain ⟨_,hL,hLn,hgL⟩ := block_band_sizes hk hn
  have hlog := hL.trans_le hLn
  have hd : particleDensity n≤8*unweightedDensity/g := (div_le_div_iff₀ hlog hg).mpr (by
    calc unweightedDensity*g ≤ unweightedDensity*(8*Real.log n) := mul_le_mul_of_nonneg_left
             (hgL.trans (mul_le_mul_of_nonneg_left hLn (by norm_num))) density_pos.le
         _ = _ := by ring)
  have hpos : 0<particleDensity n := div_pos density_pos hlog
  rw [uniformBand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  apply (mul_le_mul hd (center_geometric n hp hβ) (norm_nonneg _) (by positivity [density_pos])).trans
  calc 8*unweightedDensity/g*(2/|β|) = (16*unweightedDensity/g)/|β| := by ring
       _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by unfold tailConstant; linarith) hg.le) hp.le

private theorem scalar_kernel_norm (G : ℝ→ℂ) (n : ℕ) (β : ℝ) : ‖scalarKernel G n β‖=‖G β‖^2 := by
  rw [scalarKernel,norm_mul,Complex.norm_conj,wave_norm,mul_one,norm_pow]

private theorem scalar_tail {G : ℝ→ℂ} (hG : Continuous G) {a b K : ℝ} (ha : 0<a) (hab : a≤b)
    (h : ∀ β : ℝ,a≤|β| → |β|≤b → ‖G β‖≤K/|β|) (n : ℕ) :
    ‖scalarCoefficient G b n-scalarCoefficient G a n‖≤2*K^2/a := by
  apply symmetric_inverse_tail (kernel_continuous hG n) ha hab (sq_nonneg _)
  intro β hl hr
  rw [scalar_kernel_norm,←div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h β hl hr) 2

private theorem zero_packet_small {s : ℝ} (hs : 2/3<s) (hs' : s<1) (d : ℝ) (hd : 0<d) :
    ∀ᶠ k : ℕ in atTop,∀ m ∈ squareTargets k,∀ a : ℝ,0≤a → a≤narrowRadius k →
      (∫ β in -a..a,‖retainedPoly m (powerFloor k s) β-retainedModel m (powerFloor k s) β‖^2)
        ≤d*(k:ℝ)^2/(logScale (k^2):ℝ)^2 := by
  obtain ⟨C,hC,height⟩ := square_rough_packets hs hs'
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (logScale_tendsto.comp square_to_top)
  filter_upwards [height,square_radius_bound,ht.eventually_ge_atTop (C/d)] with k hh hr hc
  intro m hm a ha hab
  let w := powerFloor k s
  let g : ℝ := logScale (k^2)
  let δ := BeaumontLowScales.packetRadius (k^2)
  let Q := denominatorCutoff (k^2)
  let F (v : Σ _ : ℕ,ℕ) := ∫ β in -δ..δ,‖roughPacket m w v.1 v.2 β‖^2
  have hg : 1≤g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have hgp := zero_lt_one.trans_le hg
  have hδ : 0≤δ := hr.1.le
  have hzero β : roughPacket m w 1 0 β=retainedPoly m w β-retainedModel m w β := by
    have he : GoldbachMajorArc.unitMean 1 0=1 := by rw [GoldbachMajorArc.unitMean_eq_ram (by simp),GoldbachMajorArc.ram_one]; simp
    simp [roughPacket,he]
  change (∫ β in -a..a,‖retainedPoly m w β-retainedModel m w β‖^2)≤d*(k:ℝ)^2/g^2
  simp_rw [←hzero]
  apply (packet_energy_restrict _ (rough_packet_continuous m w 1 0) ha (hab.trans (band_radius_contains k))).trans
  have hp : 0<Q := pow_pos (logScale_pos _) _
  have hmem : (⟨1,0⟩ : Σ _ : ℕ,ℕ)∈rationalRows Q := by simp [rationalRows]; omega
  have hsum := Finset.single_le_sum (s:=rationalRows Q) (f:=F) (fun u _ => intervalIntegral.integral_nonneg
    (by linarith only [hδ] : -δ≤δ) (fun _ _ => sq_nonneg _)) hmem
  apply (hsum.trans (hh m hm)).trans
  have hc' : C/d≤g := hc
  have hC' : C≤d*g^4 := by
    have h := (div_le_iff₀ hd).mp (hc'.trans (le_self_pow₀ hg (by decide : 4≠0)))
    linarith only [h]
  calc C*(k:ℝ)^2/g^6 ≤ (d*g^4)*(k:ℝ)^2/g^6 := by gcongr
       _ = _ := by field_simp

private theorem scalar_core_bound (G H P : ℝ→ℂ) (hG : Continuous G) (hH : Continuous H) (hP : Continuous P)
    (n : ℕ) {a L e t : ℝ} (ha : 0≤a) (ht : 0<t)
    (hL : ∀ β : ℝ,|β|≤a → ‖G β‖≤L) (he : ∀ β : ℝ,|β|≤a → ‖P β-H β‖≤e) :
    ‖scalarCoefficient G a n-scalarCoefficient H a n‖≤
      (t*L^2+2*(1+1/t)*e^2)*(2*a)+2*(1+1/t)*(∫ β in -a..a,‖P β-G β‖^2) := by
  let D := 2*(1+1/t)
  let M := t*L^2+D*e^2
  let E₁ β := ‖P β-G β‖^2
  have hE : Continuous E₁ := (hP.sub hG).norm.pow 2
  have hD : 0<D := by dsimp only [D]; positivity
  have hb β (hβ : |β|≤a) : ‖scalarKernel G n β-scalarKernel H n β‖≤M+D*E₁ β := by
    have hdiff : ‖G β-H β‖≤‖P β-G β‖+e := by
      have h := norm_add_le (G β-P β) (P β-H β)
      rw [sub_add_sub_cancel,norm_sub_rev (G β) (P β)] at h
      exact h.trans (add_le_add le_rfl (he β hβ))
    have hsq : ‖G β-H β‖^2≤2*(E₁ β+e^2) := (pow_le_pow_left₀ (norm_nonneg _) hdiff 2).trans (by
      dsimp only [E₁]; nlinarith only [sq_nonneg (‖P β-G β‖-e)])
    rw [scalarKernel,scalarKernel,←sub_mul,norm_mul,Complex.norm_conj,wave_norm,mul_one]
    apply (square_difference_bound _ _ ht).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL β hβ) 2) ht.le)
      (mul_le_mul_of_nonneg_left hsq (by positivity : 0≤1+1/t))).trans_eq
    dsimp only [M,D]; ring
  unfold scalarCoefficient
  rw [←intervalIntegral.integral_sub ((kernel_continuous hG n).intervalIntegrable ..) ((kernel_continuous hH n).intervalIntegrable ..)]
  have hC : Continuous (fun β => D*E₁ β) := continuous_const.mul hE
  apply (intervalIntegral.norm_integral_le_of_norm_le (by linarith only [ha] : -a≤a)
    (g:=fun β => M+D*E₁ β) (Eventually.of_forall fun β hβ => hb β (abs_le.mpr ⟨hβ.1.le,hβ.2⟩))
    ((continuous_const.add hC).intervalIntegrable ..)).trans_eq
  rw [intervalIntegral.integral_add intervalIntegrable_const (hC.intervalIntegrable ..),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul]
  change (a- -a)*M+D*(∫ β in -a..a,E₁ β)=M*(2*a)+D*(∫ β in -a..a,E₁ β)
  ring

private theorem core_scale_arithmetic {X g U t : ℝ} (hX : 0<X) (hg : 0<g) (hU : 0≤U) (ht : 0<t) (ht' : t≤1) :
    (t*(2112*X/g)^2+2*(1+1/t)*(t*X/g)^2)*(2*(U/X))+2*(1+1/t)*(t^2*X/g^2)≤
      ((2*U*((2112:ℝ)^2+4)+4)*t)*X/g^2 := by
  let D := 2*(1+1/t)
  have hd : D*t^2≤4*t := calc
    _ = 2*(t*t+t) := by dsimp only [D]; field_simp
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right ht' ht.le]
  calc _ = (2*U*(t*2112^2+D*t^2)+D*t^2)*X/g^2 := by dsimp only [D]; field_simp
       _ ≤ (2*U*(t*2112^2+4*t)+4*t)*X/g^2 := by gcongr
       _ = _ := by ring

private theorem scalar_core_close (U ε : ℝ) (hU : 0<U) (hε : 0<ε) :
    ∃ s₀ : ℝ, 2/3<s₀ ∧ s₀<1 ∧ ∀ s : ℝ, s₀ ≤ s → s<1 →
      ∀ᶠ k : ℕ in atTop,∀ m ∈ squareTargets k,∀ n ∈ squareTargets k,
        let a := U/(k:ℝ)^2
        ‖scalarCoefficient (retainedModel m (powerFloor k s)) a n-scalarCoefficient (uniformBand n) a n‖≤
          ε*(k:ℝ)^2/(logScale (k^2):ℝ)^2 := by
  let C := 2*U*((2112:ℝ)^2+4)+4
  let t := min 1 (ε/C)
  have hC : 0<C := by dsimp only [C]; positivity
  have ht : 0<t := lt_min zero_lt_one (div_pos hε hC)
  have hCt : C*t≤ε := by have hh := (le_div_iff₀ hC).mp (min_le_right 1 (ε/C)); linarith only [hh]
  obtain ⟨s₀,hs₀,hs₁,hcore⟩ := retained_band_core U t hU.le ht
  refine ⟨s₀,hs₀,hs₁,?_⟩
  intro s hs hs'
  filter_upwards [hcore s hs hs',zero_packet_small (hs₀.trans_le hs) hs' (t^2) (sq_pos_of_pos ht),
    model_band_bounds (hs₀.trans_le hs) hs',core_inside U hU,eventually_ge_atTop (1:ℕ)] with k hp he hm hpar hk
  intro m hmm n hn a
  let X := (k:ℝ)^2
  let g : ℝ := logScale (k^2)
  let w := powerFloor k s
  have hX : 0<X := by dsimp only [X]; positivity
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have h := scalar_core_bound (retainedModel m w) (uniformBand n) (retainedPoly m w)
    (model_continuous ..) (uniform_band_continuous _) (band_continuous (keptSet m w)) n hpar.1.le ht
    (fun β hβ => (hm m hmm β (hβ.trans hpar.2.1)).1) (hp m hmm n hn)
  apply h.trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he m hmm a hpar.1.le hpar.2.1) (by positivity : 0≤2*(1+1/t)))).trans
  exact (core_scale_arithmetic hX hg hU.le ht (min_le_left ..)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCt hX.le) (sq_nonneg _))

private noncomputable def smoothMain (n : ℕ) : ℝ := (particleDensity n)^2*(center n).card

private theorem scalar_absolute (ε : ℝ) (hε : 0<ε) :
    ∃ s₀ : ℝ, 2/3<s₀ ∧ s₀<1 ∧ ∀ s : ℝ, s₀ ≤ s → s<1 →
      ∀ᶠ k : ℕ in atTop,∀ m ∈ squareTargets k,∀ n ∈ squareTargets k,
        ‖scalarCoefficient (retainedModel m (powerFloor k s)) (narrowRadius k) n-(smoothMain n:ℂ)‖≤
          ε*(k:ℝ)^2/(logScale (k^2):ℝ)^2 := by
  let U := 8*tailConstant^2/ε
  have hU : 0<U := by dsimp only [U]; positivity [tail_constant_pos]
  obtain ⟨s₀,h₀,h₁,hcore⟩ := scalar_core_close U (ε/2) hU (half_pos hε)
  refine ⟨s₀,h₀,h₁,?_⟩
  intro s hs hs'
  filter_upwards [hcore s hs hs',model_band_bounds (h₀.trans_le hs) hs',core_inside U hU,eventually_ge_atTop (6:ℕ)]
    with k hc hM hA hk
  intro m hm n hn
  let X := (k:ℝ)^2
  let a := U/X
  let g : ℝ := logScale (k^2)
  let K := tailConstant/g
  let G := retainedModel m (powerFloor k s)
  let H := uniformBand n
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  have hX : 0<X := by dsimp only [X]; positivity
  have hG := scalar_tail (model_continuous m (powerFloor k s)) hA.1 hA.2.1 (K:=K)
    (fun β hl hr => (hM m hm β hr).2 (hA.1.trans_le hl)) n
  have hH := scalar_tail (uniform_band_continuous n) hA.1 (hA.2.1.trans hA.2.2) (K:=K)
    (fun β hl hr => uniform_band_tail hk hn (hA.1.trans_le hl) hr) n
  have hs₁ := norm_add_le (scalarCoefficient G (narrowRadius k) n-scalarCoefficient G a n)
    (scalarCoefficient G a n-scalarCoefficient H a n)
  rw [sub_add_sub_cancel] at hs₁
  have hs₂ := norm_add_le (scalarCoefficient G (narrowRadius k) n-scalarCoefficient H a n)
    (scalarCoefficient H a n-scalarCoefficient H (1/2) n)
  rw [sub_add_sub_cancel,norm_sub_rev (scalarCoefficient H a n) (scalarCoefficient H (1/2) n)] at hs₂
  rw [show (smoothMain n:ℂ)=scalarCoefficient H (1/2) n from (uniform_full_coefficient n).symm]
  apply hs₂.trans ((add_le_add (hs₁.trans (add_le_add hG (hc m hm n hn))) hH).trans_eq ?_)
  change 2*K^2/a+(ε/2)*X/g^2+2*K^2/a=ε*X/g^2
  dsimp only [K,a,U]
  have hp := tail_constant_pos.ne'
  field_simp; ring

private theorem smooth_main_limit : Tendsto (fun n : ℕ => smoothMain n/smoothScale n) atTop (𝓝 (buchstab^2)) := by
  let b := Real.exp (-Real.eulerMascheroniConstant)/(1/3)
  have hb : 0<b := by dsimp only [b]; positivity
  have hD : Tendsto (fun n : ℕ => sieveDensity (cutoff n)*Real.log n) atTop (𝓝 b) :=
    density_power_log (a:=1/3) (by norm_num)
  have hU := unsievedDivisors_limit
  have hconst : Tendsto (fun _ : ℕ => unweightedDensity) atTop (𝓝 unweightedDensity) := tendsto_const_nhds
  have h := (((hconst.div hD hb.ne').pow 2).div hU one_ne_zero)
  have he : unweightedDensity/b=buchstab := by
    dsimp only [b,unweightedDensity,buchstab]; rw [Real.exp_neg]; field_simp
  rw [div_one,he] at h
  apply h.congr'
  filter_upwards [hD.eventually_const_lt hb,hU.eventually_const_lt zero_lt_one,eventually_ge_atTop (24:ℕ)] with n hd hu hn
  have hcnt : 0<(center n).card := by simp only [center,Nat.card_Icc]; omega
  have hcnt' : ((center n).card:ℝ)≠0 := by exact_mod_cast hcnt.ne'
  have hlog : Real.log n≠0 := (Real.log_pos (by exact_mod_cast (by omega : 1<n))).ne'
  have hden : sieveDensity (cutoff n)≠0 := left_ne_zero_of_mul hd.ne'
  change (unweightedDensity/(sieveDensity (cutoff n)*Real.log n))^2/unsievedDivisors n (cutoff n) =
    ((unweightedDensity/Real.log n)^2*(center n).card)/(((center n).card:ℝ)*(sieveDensity (cutoff n))^2*unsievedDivisors n (cutoff n))
  field_simp [hcnt',hlog,hden,hu.ne']

private theorem block_smooth_floor : ∃ c : ℝ,0<c ∧ ∀ᶠ k : ℕ in atTop,∀ n ∈ squareTargets k,
    0 < smoothScale n ∧ c*(k:ℝ)^2 ≤ smoothScale n*(logScale (k^2):ℝ)^2 := by
  let b := Real.exp (-Real.eulerMascheroniConstant)/(1/3)
  have hb : 0<b := by dsimp only [b]; positivity
  have hh := (density_power_log (a:=1/3) (by norm_num)).eventually_const_lt (show b/2<b by linarith)
  have hU := unsievedDivisors_limit.eventually_const_lt (by norm_num : (1:ℝ)/2<1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and hU)
  refine ⟨b^2/32,by positivity,?_⟩
  filter_upwards [square_to_top.eventually (logScale_tendsto.eventually_ge_atTop 32),
    eventually_ge_atTop N,eventually_ge_atTop (6:ℕ)] with k hg hT hk
  intro n hn
  let g : ℝ := logScale (k^2)
  obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hkn := (Nat.le_self_pow (by decide : 2≠0) k).trans hl
  have hnpos : 0<n := by omega
  obtain ⟨hd,hu⟩ := hN n (hT.trans hkn)
  change b/2<sieveDensity (cutoff n)*Real.log n at hd
  change (1:ℝ)/2<unsievedDivisors n (cutoff n) at hu
  have hn24 : 24≤n := (by decide : 24≤6^2).trans ((Nat.pow_le_pow_left hk 2).trans hl)
  have hcount : n≤4*(center n).card := by simp only [center,Nat.card_Icc]; omega
  have hcnt : (k:ℝ)^2/4≤(center n).card := by
    have h : (k:ℝ)^2≤4*((center n).card:ℝ) := by exact_mod_cast hl.trans hcount
    linarith only [h]
  have hmargin := natural_log_margin (show 0<k^2 by positivity) hg
  have hgeom : n ≤ scale (k^2) := by dsimp only [scale]; nlinarith only [hr,hk,Nat.mul_le_mul_left k hk]
  have hlog : Real.log n≤g := by
    have hsize : (n:ℝ) ≤ scale (k^2) := by exact_mod_cast hgeom
    have hsize' : 0≤(scale (k^2):ℝ) := Nat.cast_nonneg _
    have h := Real.log_le_log (show 0<(n:ℝ) by exact_mod_cast hnpos)
      (show (n:ℝ)≤64*(scale (k^2):ℝ) by linarith only [hsize,hsize'])
    change Real.log n≤(logScale (k^2):ℝ)
    linarith only [h,hmargin]
  have hSq := pow_le_pow_left₀ (by positivity : 0≤b/2) hd.le 2
  have hu' : 0<unsievedDivisors n (cutoff n) := (by norm_num : (0:ℝ)<1/2).trans hu
  have hden : sieveDensity (cutoff n)≠0 := left_ne_zero_of_mul ((show 0<b/2 by positivity).trans hd).ne'
  have hkp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hpos : 0<smoothScale n := mul_pos (mul_pos ((by positivity : 0<(k:ℝ)^2/4).trans_le hcnt)
    (sq_pos_of_ne_zero hden)) hu'
  refine ⟨hpos,?_⟩
  have hm := mul_le_mul (mul_le_mul hcnt hSq (sq_nonneg _) (Nat.cast_nonneg _)) hu.le
    (by norm_num : (0:ℝ)≤1/2) (by positivity)
  calc (b^2/32)*(k:ℝ)^2 ≤ smoothScale n*(Real.log n)^2 := by
         change _ ≤ ((center n).card:ℝ)*(sieveDensity (cutoff n))^2*unsievedDivisors n (cutoff n)*(Real.log n)^2
         convert hm using 1 <;> ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2) hpos.le

private theorem scalar_condition_proved : scalarCondition := by
  obtain ⟨c,hc,hfloor⟩ := block_smooth_floor
  intro ε hε
  let t := ε/2
  have ht : 0<t := half_pos hε
  obtain ⟨s₀,h₀,h₁,habs⟩ := scalar_absolute (t*c) (mul_pos ht hc)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp smooth_main_limit t ht)
  refine ⟨s₀,h₀,h₁,?_⟩
  intro s hs hs'
  filter_upwards [habs s hs hs',hfloor,eventually_ge_atTop N] with k hh hf hT
  intro m hm n hn
  let g : ℝ := logScale (k^2)
  let V := smoothScale n
  let S := scalarCoefficient (retainedModel m (powerFloor k s)) (narrowRadius k) n
  have hg : 0<g := by dsimp only [g]; exact_mod_cast logScale_pos _
  obtain ⟨hv,hfloor'⟩ := hf n hn
  have he : scalarRatio k m n s-((smoothMain n/V:ℝ):ℂ)=(S-(smoothMain n:ℂ))/(V:ℂ) := by
    simp only [scalarRatio,Complex.ofReal_div,S,V,sub_div]
  have htmp : ‖scalarRatio k m n s-((smoothMain n/V:ℝ):ℂ)‖≤t := by
    rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
    apply (div_le_iff₀ hv).mpr
    apply (hh m hm n hn).trans
    apply (div_le_iff₀ (sq_pos_of_pos hg)).mpr
    calc _ = t*(c*(k:ℝ)^2) := by ring
         _ ≤ t*(V*g^2) := mul_le_mul_of_nonneg_left hfloor' ht.le
         _ = _ := by ring
  have hlim := hN n (hT.trans ((Nat.le_self_pow (by decide : 2≠0) k).trans (mem_Ico.mp (mem_filter.mp hn).1).1))
  have hdiff : ‖((smoothMain n/V:ℝ):ℂ)-((buchstab^2:ℝ):ℂ)‖≤t := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    simpa only [Real.dist_eq,V] using hlim.le
  have h := norm_add_le (scalarRatio k m n s-((smoothMain n/V:ℝ):ℂ)) (((smoothMain n/V:ℝ):ℂ)-((buchstab^2:ℝ):ℂ))
  rw [sub_add_sub_cancel] at h
  exact h.trans ((add_le_add htmp hdiff).trans_eq (by dsimp only [t]; ring))

end FareyShortWindow

/-- The short-window variance for pairs rough to the cube root.

Community sources at revision a78b1868913f87301ed3bc6519c3083e411dd0b1 of
CGandGameEngineLearner/goldbach-proofs include the one-particle estimate
Taskcaa983ad2e4cf85fd9e7f35d, the sieve bounds FareyInitialSieveUpper,
CosetNormalizedEuler and CosetEulerLower, and the Fourier and progression
estimates BeaumontOneSidedHoleCluster, EstermannAlmostAllPolylog,
LowSkirtFromShortProgressions and ShortProgressionsMeanTheta. -/
theorem Conjectures.Goldbach.FareyShortWindowRoughVariance : (
by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let K : ℝ := (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/3)^2; ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → let D := (Finset.Icc X (X+H)).filter Even; (∑ n ∈ D, ((S n (Z₁ n):ℝ)/V n (Z₁ n)-K)^2) ≤ ε*(D.card:ℝ)
) := FareyShortWindow.scalar_suffices FareyShortWindow.scalar_condition_proved
