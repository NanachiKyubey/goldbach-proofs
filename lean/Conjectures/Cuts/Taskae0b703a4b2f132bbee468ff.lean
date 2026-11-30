import Mathlib
import Conjectures.Goldbach.DeepThreeQuartersExceptionalZeroCriterion
import Conjectures.Goldbach.DyadicCellShortPrimeFloor

section

namespace PacketPrincipal

private theorem fractionProduct (S : Finset ℕ) (hs : ∀ p ∈ S, 2≤p) :
    (∏ p ∈ S, (p:ℝ)/((p:ℝ)-1)) ≤ (S.card:ℝ)+1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha := hs a (Finset.mem_insert_self ..)
    have old (p : ℕ) (hp : p∈S) := hs p (Finset.mem_insert_of_mem hp)
    have ha' : 0 < (a:ℝ)-1 := by
      have h : (2:ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have notMem : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
    have sub : S ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨old p hp,hmax p hp⟩
    have count := Finset.card_le_card sub
    rw [Nat.card_Ico] at count
    have cr : (S.card:ℝ)+2 ≤ (a:ℝ) := by exact_mod_cast (show S.card+2≤a by omega)
    rw [Finset.prod_insert notMem,Finset.card_insert_of_notMem notMem,Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_left (ih old) (div_nonneg (Nat.cast_nonneg _) ha'.le)).trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ha').mpr
    linarith

theorem totientLogLower (q : ℕ) (hq : 0<q) :
    (q:ℝ)/(q.totient:ℝ) ≤ (Nat.log 2 q:ℝ)+1 := by
  let S := q.primeFactors
  have hs (p : ℕ) (hp : p∈S) := (Nat.prime_of_mem_primeFactors hp).two_le
  have card : S.card ≤ Nat.log 2 q := by
    apply Nat.le_log_of_pow_le (by decide)
    calc
      _ = ∏ _p ∈ S, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod hs
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hf : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have id : (q:ℝ)/(q.totient:ℝ) = ∏ p ∈ S, (p:ℝ)/((p:ℝ)-1) := by
    rw [Finset.prod_div_distrib]
    have pos : 0 < ∏ p ∈ S, ((p:ℝ)-1) := Finset.prod_pos (fun p hp => by
      have h : (2:ℝ)≤p := by exact_mod_cast hs p hp
      linarith)
    apply (div_eq_div_iff hf.ne' pos.ne').mpr
    have formula := congrArg (fun k : ℕ => (k:ℝ)) (Nat.totient_mul_prod_primeFactors q)
    simp only [Nat.cast_mul,Nat.cast_prod] at formula
    change (q:ℝ)*_ = _*(q.totient:ℝ)
    rw [mul_comm _ (q.totient:ℝ)]
    dsimp [S]
    rw [formula]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have h := hs p hp; omega),Nat.cast_one]
  rw [id]
  exact (fractionProduct S hs).trans (by exact_mod_cast (show S.card+1≤Nat.log 2 q+1 by omega))

end PacketPrincipal

end

section

namespace PacketPrincipal

open Finset
open scoped BigOperators

private theorem harmonic_pow_two (k : ℕ) :
    (∑ m ∈ Finset.range (2^k), 1/((m:ℝ)+1)) ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    have block : (∑ j ∈ Finset.range (2^k), 1/(((2^k+j:ℕ):ℝ)+1)) ≤ 1 := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (2^k), 1/((2:ℝ)^k) := by
          apply Finset.sum_le_sum
          intro j _
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) j]
        _ = _ := by simp
    push_cast at block ⊢
    linarith only [ih,block]

theorem sum_nat_inv_le_binary_log (P : ℕ) :
    (∑ q ∈ Finset.Icc 1 P, 1/(q:ℝ)) ≤ (Nat.log 2 P:ℝ)+2 := by
  let k := Nat.log 2 P
  have hidx : Finset.Icc 1 P = (Finset.range P).map (addRightEmbedding 1) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
    constructor
    · intro h
      exact ⟨q-1, by omega, by omega⟩
    · rintro ⟨j,h,rfl⟩
      omega
  have hP : P ≤ (2:ℕ)^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) P).le
  rw [hidx, sum_map]
  calc
    _ ≤ ∑ j ∈ Finset.range (2^(k+1)), 1/((j:ℝ)+1) := by
      simp only [addRightEmbedding_apply, Nat.cast_add, Nat.cast_one]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hP) (fun j _ _ => by positivity)
    _ ≤ ((k+1:ℕ):ℝ)+1 := harmonic_pow_two (k+1)
    _ = _ := by push_cast; dsimp [k]; ring

theorem conductor_harmonic_weight_le {P r : ℕ} (hr : 0 < r) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 0 < q ∧ q ≤ P ∧ r ∣ q) :
    (∑ q ∈ s, (r:ℝ)/(q:ℝ)) ≤ (Nat.log 2 P:ℝ)+2 := by
  let f : ℕ → ℕ := fun q => q / r
  have hinj : Set.InjOn f (↑s : Set ℕ) := by
    intro x hx y hy he
    have hx' := Nat.div_mul_cancel (hs x hx).2.2
    have hy' := Nat.div_mul_cancel (hs y hy).2.2
    change x/r = y/r at he
    rw [← hx', ← hy', he]
  have hsub : s.image f ⊆ Finset.Icc 1 P := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    obtain ⟨hq0,hqP,hd⟩ := hs q hq
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq0 hd) hr, (Nat.div_le_self _ _).trans hqP⟩
  calc
    _ = ∑ j ∈ s.image f, 1/(j:ℝ) := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro q hq
      obtain ⟨hq0,hqP,hd⟩ := hs q hq
      have hqr : (0:ℝ) < q := by exact_mod_cast hq0
      have hj : (0:ℝ) < f q := by
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hq0 hd) hr
      have hprod : (q:ℝ) = (f q:ℝ)*(r:ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel hd).symm
      rw [hprod]
      have hrR : (0:ℝ) < r := by exact_mod_cast hr
      field_simp
    _ ≤ ∑ j ∈ Finset.Icc 1 P, 1/(j:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    _ ≤ _ := sum_nat_inv_le_binary_log P

theorem weighted_rational_grid_le {P r : ℕ} (hr : 0 < r) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 0 < q ∧ q ≤ P ∧ r ∣ q)
    (V : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hV : ∀ q ∈ s, V q ≤ c * (q:ℝ)) :
    (∑ q ∈ s, V q * (r:ℝ) / (q.totient:ℝ)^2) ≤
      c * (((Nat.log 2 P:ℝ)+1)^2 * ((Nat.log 2 P:ℝ)+2)) := by
  let D : ℝ := (Nat.log 2 P : ℝ)+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsingle (q : ℕ) (hq : q ∈ s) :
      V q * (r:ℝ) / (q.totient:ℝ)^2 ≤ (c*D^2) * ((r:ℝ)/(q:ℝ)) := by
    obtain ⟨hq0,hqP,hd⟩ := hs q hq
    have hf : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0
    have hratio : (q:ℝ)/(q.totient:ℝ) ≤ D :=
      (totientLogLower q hq0).trans
        (add_le_add (by exact_mod_cast Nat.log_mono_right (b := 2) hqP) le_rfl)
    have hsq : ((q:ℝ)/(q.totient:ℝ))^2 ≤ D^2 := pow_le_pow_left₀ (by positivity) hratio 2
    calc
      _ ≤ (c*(q:ℝ))*(r:ℝ)/(q.totient:ℝ)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hV q hq) (Nat.cast_nonneg _))
          (sq_nonneg _)
      _ = (c*((q:ℝ)/(q.totient:ℝ))^2)*((r:ℝ)/(q:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) (by positivity)
  calc
    _ ≤ ∑ q ∈ s, (c*D^2) * ((r:ℝ)/(q:ℝ)) := sum_le_sum hsingle
    _ = (c*D^2)*(∑ q ∈ s, (r:ℝ)/(q:ℝ)) := (mul_sum ..).symm
    _ ≤ (c*D^2)*((Nat.log 2 P:ℝ)+2) :=
      mul_le_mul_of_nonneg_left (conductor_harmonic_weight_le hr s hs) (mul_nonneg hc (sq_nonneg _))
    _ = _ := by dsimp only [D]; ring

noncomputable def oddGridExponent : ℝ := 1 / (640 * Real.log 2)

noncomputable def oddGridConstant : ℝ := 8 * Real.exp (1/64)

theorem oddGridExponent_pos : 0 < oddGridExponent := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold oddGridExponent
  positivity

theorem oddGridConstant_pos : 0 < oddGridConstant := by unfold oddGridConstant; positivity

theorem oddGridExponent_ge_inv640 : (1/640:ℝ) ≤ oddGridExponent := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hm])

theorem oddGrid_decay_le {u d B : ℕ} (hu : 0 < u) (hd : u^B < d) :
    (d:ℝ)^(-oddGridExponent) ≤ (u:ℝ)^(-((B:ℝ)*oddGridExponent)) := by
  have huR : (0:ℝ)<u := Nat.cast_pos.mpr hu
  have hdu : ((u:ℝ)^B) ≤ (d:ℝ) := by exact_mod_cast hd.le
  calc
    _ ≤ ((u:ℝ)^B)^(-oddGridExponent) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdu (neg_nonpos.mpr oddGridExponent_pos.le)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul huR.le]; ring_nf

theorem oddGrid_decay_le_inv_nat_pow {u d B A : ℕ} (hu : 0 < u) (hd : u^B < d)
    (hB : 640 * A ≤ B) :
    (d:ℝ)^(-oddGridExponent) ≤ 1/(u:ℝ)^A := by
  have huR : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hreal : (640:ℝ)*(A:ℝ) ≤ B := by exact_mod_cast hB
  have hexp : (A:ℝ) ≤ (B:ℝ)*oddGridExponent := by
    apply le_trans _ (mul_le_mul_of_nonneg_left oddGridExponent_ge_inv640 (Nat.cast_nonneg _))
    linarith only [hreal]
  calc
    _ ≤ (u:ℝ)^(-((B:ℝ)*oddGridExponent)) := oddGrid_decay_le hu hd
    _ ≤ (u:ℝ)^(-(A:ℝ)) := Real.rpow_le_rpow_of_exponent_le huR (neg_le_neg hexp)
    _ = _ := by rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div]

end PacketPrincipal

end

section

namespace PacketPrincipal

open Finset Filter
open scoped BigOperators Topology

noncomputable def dyadicDamping (u h : ℕ) : ℝ :=
  min 1 ((2 : ℝ) ^ (h + 1) / (u : ℝ)^4)

theorem dyadicDamping_nonneg (u h : ℕ) : 0 ≤ dyadicDamping u h := by
  unfold dyadicDamping
  exact le_min (by norm_num) (by positivity)

theorem dyadicDamping_le_one (u h : ℕ) : dyadicDamping u h ≤ 1 := min_le_left ..

private lemma finiteGeom_le_of_lt_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ h ∈ range N, x^h) ≤ 1 / (1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx1)).2
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx0 _)

private lemma finiteGeom_le_of_one_lt (x : ℝ) (hx : 1 < x) (N : ℕ) :
    (∑ h ∈ range N, x^h) ≤ x^N / (x-1) := by
  apply (le_div_iff₀ (sub_pos.mpr hx)).2
  rw [geom_sum_mul]
  exact sub_le_self _ (by norm_num)

theorem dyadicDamping_geom (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγ2 : 1 < 2*γ)
    (u K : ℕ) (hu : 0 < u) :
    (∑ h ∈ range K, γ^h * dyadicDamping u h) ≤
      (2/(2*γ-1) + 1/(1-γ)) * γ^(4 * Nat.log 2 u) := by
  let M := 4 * Nat.log 2 u
  let W : ℕ → ℝ := fun h => γ^h * dyadicDamping u h
  have hWu (h : ℕ) : 0 ≤ W h := mul_nonneg (pow_nonneg hγ0.le _) (dyadicDamping_nonneg _ _)
  have hU : (2 : ℝ)^M ≤ (u : ℝ)^4 := by
    dsimp [M]
    rw [Nat.mul_comm, pow_mul]
    have hnat := Nat.pow_log_le_self 2 hu.ne'
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnat) 4
  have h1 (h : ℕ) : W h ≤ (2 / (2 : ℝ)^M) * (2*γ)^h := by
    calc
      W h ≤ γ^h * ((2:ℝ)^(h+1) / (u:ℝ)^4) :=
        mul_le_mul_of_nonneg_left (min_le_right ..) (pow_nonneg hγ0.le _)
      _ ≤ γ^h * ((2:ℝ)^(h+1) / (2:ℝ)^M) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hU) (pow_nonneg hγ0.le _)
      _ = _ := by rw [pow_succ (2:ℝ), mul_pow]; ring
  have h2 (h : ℕ) : W h ≤ γ^h :=
    mul_le_of_le_one_right (pow_nonneg hγ0.le _) (dyadicDamping_le_one _ _)
  have h3 : (∑ h ∈ range M, W h) ≤ (2/(2*γ-1)) * γ^M := by
    calc
      _ ≤ ∑ h ∈ range M, (2 / (2 : ℝ)^M) * (2*γ)^h := sum_le_sum fun h _ => h1 h
      _ = (2 / (2 : ℝ)^M) * (∑ h ∈ range M, (2*γ)^h) := (mul_sum ..).symm
      _ ≤ (2 / (2 : ℝ)^M) * ((2*γ)^M/(2*γ-1)) :=
        mul_le_mul_of_nonneg_left (finiteGeom_le_of_one_lt _ hγ2 _) (by positivity)
      _ = _ := by
        rw [mul_pow]
        have hpow : (2 : ℝ)^M ≠ 0 := by positivity
        have hden : 2*γ-1 ≠ 0 := (sub_pos.mpr hγ2).ne'
        field_simp
  have h4 : (∑ h ∈ range (max K M-M), W (M+h)) ≤ (1/(1-γ)) * γ^M := by
    calc
      _ ≤ ∑ h ∈ range (max K M-M), γ^(M+h) := sum_le_sum fun h _ => h2 _
      _ = γ^M * (∑ h ∈ range (max K M-M), γ^h) := by simp only [pow_add, mul_sum]
      _ ≤ γ^M * (1/(1-γ)) :=
        mul_le_mul_of_nonneg_left (finiteGeom_le_of_lt_one _ hγ0.le hγ1 _) (by positivity)
      _ = _ := mul_comm ..
  change (∑ h ∈ range K, W h) ≤ _
  calc
    _ ≤ ∑ h ∈ range (max K M), W h :=
      sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left ..)) (fun h _ _ => hWu h)
    _ = (∑ h ∈ range M, W h) + (∑ h ∈ range (max K M-M), W (M+h)) := by
      simpa only [Nat.add_sub_of_le (le_max_right K M)] using
        sum_range_add W M (max K M-M)
    _ ≤ (2/(2*γ-1))*γ^M + (1/(1-γ))*γ^M := add_le_add h3 h4
    _ = _ := by dsimp [M]; ring

theorem shiftedPolynomial_geometric_le {α γ : ℝ} (hα0 : 0 < α) (hαγ : α < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, ((h : ℝ)+2)^2 * α^h ≤ C*γ^h := by
  let r := α/γ
  have hγ0 : 0 < γ := hα0.trans hαγ
  have hr0 : 0 < r := div_pos hα0 hγ0
  have hr1 : r < 1 := (div_lt_one hγ0).2 hαγ
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0.le hr1
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max 1 B / r^2, div_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (pow_pos hr0 _), fun h => ?_⟩
  have hb := hB (Set.mem_range_self (h+2))
  have hb' : ((h:ℝ)+2)^2 * r^h * r^2 ≤ max 1 B := by
    apply le_trans _ (le_max_right _ _)
    simpa only [Nat.cast_add, Nat.cast_ofNat, pow_add r, mul_assoc] using hb
  have hh := (le_div_iff₀ (pow_pos hr0 2)).2 hb'
  have hm := mul_le_mul_of_nonneg_right hh (pow_nonneg hγ0.le h)
  convert hm using 1
  dsimp [r]
  rw [div_pow]
  have hpow : γ^h ≠ 0 := pow_ne_zero _ hγ0.ne'
  field_simp

theorem dyadicWeightedRate {β γ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ1 : γ < 1) (hγ2 : 1 < 2*γ) (hβγ : β^2 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u L K : ℕ, 0 < u → K ≤ 2*L+4 →
      (∑ h ∈ range K, ((h : ℝ)+2)^2 * β^(min (2*h-10) (L/10000)) *
        dyadicDamping u h) ≤
      C * (γ^(4 * Nat.log 2 u) + ((L:ℝ)+1)^3 * β^(L/10000)) := by
  have hγ0 : 0 < γ := lt_of_le_of_lt (sq_nonneg β) hβγ
  have hβ10 : 0 < β^10 := pow_pos hβ0 _
  obtain ⟨C0, hC0, hpoly⟩ := shiftedPolynomial_geometric_le (pow_pos hβ0 2) hβγ
  let C1 := C0/β^10 * (2/(2*γ-1) + 1/(1-γ))
  have hC1 : 0 < C1 := by
    dsimp [C1]
    exact mul_pos (div_pos hC0 hβ10) (add_pos (div_pos (by norm_num) (sub_pos.mpr hγ2))
      (div_pos (by norm_num) (sub_pos.mpr hγ1)))
  refine ⟨max C1 144, hC1.trans_le (le_max_left ..), ?_⟩
  intro u L K hu hK
  have hterm (h : ℕ) (hh : h ∈ range K) :
      ((h : ℝ)+2)^2 * β^(min (2*h-10) (L/10000)) * dyadicDamping u h ≤
      (C0/β^10) * (γ^h * dyadicDamping u h) + (6*((L:ℝ)+1))^2 * β^(L/10000) := by
    have hmin : β^(min (2*h-10) (L/10000)) ≤ β^(2*h-10) + β^(L/10000) := by
      rcases le_total (2*h-10) (L/10000) with h₁ | h₁
      · rw [min_eq_left h₁]
        exact le_add_of_nonneg_right (pow_nonneg hβ0.le _)
      · rw [min_eq_right h₁]
        exact le_add_of_nonneg_left (pow_nonneg hβ0.le _)
    have hs : β^(2*h-10) ≤ (β^2)^h / β^10 := by
      apply (le_div_iff₀ hβ10).2
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_of_le_one hβ0.le hβ1.le (by omega)
    have hfirst : ((h:ℝ)+2)^2*β^(2*h-10) ≤ C0/β^10*γ^h := by
      calc
        _ ≤ ((h:ℝ)+2)^2*((β^2)^h / β^10) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
        _ = (((h:ℝ)+2)^2*(β^2)^h)/β^10 := by ring
        _ ≤ (C0*γ^h)/β^10 := div_le_div_of_nonneg_right (hpoly h) hβ10.le
        _ = _ := by ring
    have hsmall : (h:ℝ)+2 ≤ 6*((L:ℝ)+1) := by
      have hnat : h+2 ≤ 6*(L+1) := by have := mem_range.mp hh; omega
      exact_mod_cast hnat
    have hlast : ((h:ℝ)+2)^2*β^(L/10000) * dyadicDamping u h ≤
        (6*((L:ℝ)+1))^2 * β^(L/10000) := by
      apply (mul_le_of_le_one_right (by positivity) (dyadicDamping_le_one _ _)).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsmall _)
        (pow_nonneg hβ0.le _)
    calc
      _ ≤ (((h:ℝ)+2)^2 * (β^(2*h-10) + β^(L/10000))) * dyadicDamping u h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (sq_nonneg _))
          (dyadicDamping_nonneg _ _)
      _ = ((h:ℝ)+2)^2*β^(2*h-10)*dyadicDamping u h +
          ((h:ℝ)+2)^2*β^(L/10000)*dyadicDamping u h := by ring
      _ ≤ (C0/β^10*γ^h)*dyadicDamping u h + (6*((L:ℝ)+1))^2*β^(L/10000) :=
        by exact add_le_add (mul_le_mul_of_nonneg_right hfirst (dyadicDamping_nonneg _ _)) hlast
      _ = _ := by ring
  have hhead :
      C0/β^10 * (∑ h ∈ range K, γ^h * dyadicDamping u h) ≤ C1*γ^(4 * Nat.log 2 u) := by
    dsimp [C1]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (dyadicDamping_geom γ hγ0 hγ1 hγ2 u K hu) (by positivity)
  have htail : (K:ℝ) * ((6*((L:ℝ)+1))^2 * β^(L/10000))
      ≤ 144 * (((L:ℝ)+1)^3 * β^(L/10000)) := by
    have hKr : (K:ℝ) ≤ 4*((L:ℝ)+1) := by
      exact_mod_cast (show K ≤ 4*(L+1) by omega)
    apply (mul_le_mul_of_nonneg_right hKr (by positivity)).trans
    ring_nf
    rfl
  calc
    _ ≤ ∑ h ∈ range K, ((C0/β^10) * (γ^h * dyadicDamping u h) +
        (6*((L:ℝ)+1))^2 * β^(L/10000)) := sum_le_sum hterm
    _ = (C0/β^10) * (∑ h ∈ range K, γ^h * dyadicDamping u h) +
        (K:ℝ) * ((6*((L:ℝ)+1))^2 * β^(L/10000)) := by
      rw [sum_add_distrib, ← mul_sum]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply (add_le_add hhead htail).trans
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end PacketPrincipal

end

section

namespace PacketPrincipal

open Finset

def oddGrid (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 Q) ×ˢ (range Q)).filter
    (fun p => 1 < p.1 ∧ Odd p.1 ∧ p.2 < p.1 ∧ p.2.Coprime p.1)

theorem mem_oddGrid {Q : ℕ} {p : ℕ × ℕ} :
    p ∈ oddGrid Q ↔ 1 < p.1 ∧ p.1 ≤ Q ∧ Odd p.1 ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  unfold oddGrid
  simp only [mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨hq, _⟩, h⟩
    exact ⟨h.1, hq.2, h.2⟩
  · rintro ⟨h1, hQ, ho, ha, hc⟩
    exact ⟨⟨⟨h1.le, hQ⟩, ha.trans_le hQ⟩, h1, ho, ha, hc⟩

def rationalCenter (p : ℕ × ℕ) : ℚ :=
  if h : p.1 ≠ 0 ∧ p.2.Coprime p.1 then
    Rat.mk' (p.2 : ℤ) p.1 h.1 (by simpa using h.2)
  else 0

theorem rationalCenter_den {p : ℕ × ℕ} (hp : p.1 ≠ 0) (hc : p.2.Coprime p.1) :
    (rationalCenter p).den = p.1 := by
  rw [rationalCenter, dite_eq_left ⟨hp, hc⟩]

theorem rationalCenter_num {p : ℕ × ℕ} (hp : p.1 ≠ 0) (hc : p.2.Coprime p.1) :
    (rationalCenter p).num = (p.2 : ℤ) := by
  rw [rationalCenter, dite_eq_left ⟨hp, hc⟩]

theorem rationalCenter_coe {p : ℕ × ℕ} (hp : p.1 ≠ 0) (hc : p.2.Coprime p.1) :
    ((rationalCenter p : ℚ) : ℝ) = (p.2 : ℝ) / p.1 := by
  rw [Rat.cast_def, rationalCenter_den hp hc, rationalCenter_num hp hc, Int.cast_natCast]

theorem rationalCenter_coe_grid {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q) :
    ((rationalCenter p : ℚ) : ℝ) = (p.2 : ℝ) / p.1 := by
  obtain ⟨h1, _, _, _, hc⟩ := mem_oddGrid.mp hp
  exact rationalCenter_coe (by omega) hc

theorem rationalCenter_injOn_grid (Q : ℕ) :
    Set.InjOn rationalCenter (↑(oddGrid Q) : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  obtain ⟨hp1, _, _, _, hpc⟩ := mem_oddGrid.mp hp
  obtain ⟨hq1, _, _, _, hqc⟩ := mem_oddGrid.mp hq
  have hp0 : p.1 ≠ 0 := by omega
  have hq0 : q.1 ≠ 0 := by omega
  have hd := congrArg Rat.den heq
  have hn := congrArg Rat.num heq
  rw [rationalCenter_den hp0 hpc, rationalCenter_den hq0 hqc] at hd
  rw [rationalCenter_num hp0 hpc, rationalCenter_num hq0 hqc] at hn
  exact Prod.ext hd (Int.ofNat_inj.mp hn)

theorem rationalCenter_inside {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q)
    {r : ℝ} (hr : r ≤ 1 / (Q : ℝ)) :
    0 ≤ ((rationalCenter p : ℚ) : ℝ) ∧ ((rationalCenter p : ℚ) : ℝ) + r ≤ 1 := by
  obtain ⟨hq, hQ, _, ha, _⟩ := mem_oddGrid.mp hp
  rw [rationalCenter_coe_grid hp]
  have hqr : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have hQr : (p.1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have har : (p.2 : ℝ) + 1 ≤ p.1 := by exact_mod_cast (Nat.succ_le_of_lt ha)
  refine ⟨div_nonneg (Nat.cast_nonneg _) hqr.le, ?_⟩
  calc
    _ ≤ (p.2 : ℝ) / p.1 + (1 / (p.1 : ℝ)) :=
      by exact add_le_add le_rfl (hr.trans (one_div_le_one_div_of_le hqr hQr))
    _ = ((p.2 : ℝ) + 1) / p.1 := (add_div ..).symm
    _ ≤ 1 := (div_le_one hqr).mpr har

def binaryShift (s : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, (2 ^ s * p.2) % p.1)

theorem residue_coprime {a q : ℕ} (h : a.Coprime q) : (a % q).Coprime q := by
  change Nat.gcd (a % q) q = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

theorem binaryShift_mapsTo (s Q : ℕ) :
    Set.MapsTo (binaryShift s) (↑(oddGrid Q) : Set (ℕ × ℕ))
      (↑(oddGrid Q) : Set (ℕ × ℕ)) := by
  intro p hp
  obtain ⟨h1, hQ, ho, ha, hc⟩ := mem_oddGrid.mp hp
  have h2 : Nat.Coprime (2 : ℕ) p.1 := Nat.coprime_two_left.mpr ho
  exact mem_oddGrid.mpr ⟨h1, hQ, ho, Nat.mod_lt _ (by omega),
    residue_coprime ((h2.pow_left s).mul_left hc)⟩

theorem binaryShift_injOn (s Q : ℕ) :
    Set.InjOn (binaryShift s) (↑(oddGrid Q) : Set (ℕ × ℕ)) := by
  rintro ⟨q, a⟩ ha ⟨r, b⟩ hb he
  obtain ⟨hqr, hm⟩ := Prod.mk.inj he
  change q = r at hqr
  subst r
  obtain ⟨_, _, ho, haq, _⟩ := mem_oddGrid.mp ha
  obtain ⟨_, _, _, hbq, _⟩ := mem_oddGrid.mp hb
  have hp : Nat.Coprime q ((2 : ℕ) ^ s) := (Nat.coprime_two_left.mpr ho).symm.pow_right s
  have hmod : (2 : ℕ) ^ s * a ≡ (2 : ℕ) ^ s * b [MOD q] := hm
  exact Prod.ext rfl ((Nat.ModEq.cancel_left_of_coprime hp hmod).eq_of_lt_of_lt haq hbq)

theorem binaryShift_coe_add_integer {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q) (s : ℕ) :
    (2 : ℝ) ^ s * ((rationalCenter p : ℚ) : ℝ) =
      ((rationalCenter (binaryShift s p) : ℚ) : ℝ) + ((2 ^ s * p.2) / p.1 : ℕ) := by
  rw [rationalCenter_coe_grid hp, rationalCenter_coe_grid (binaryShift_mapsTo s Q hp)]
  have hqr : (0 : ℝ) < p.1 := by
    exact_mod_cast (show 0 < p.1 from ((mem_oddGrid.mp hp).1).trans' Nat.zero_lt_one)
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div (2 ^ s * p.2) p.1)
  push_cast at h
  change (2 : ℝ) ^ s * ((p.2 : ℝ) / p.1) =
    (((2 ^ s * p.2) % p.1 : ℕ) : ℝ) / p.1 + ((2 ^ s * p.2) / p.1 : ℕ)
  field_simp [hqr.ne']
  nlinarith only [h]

theorem half_odd_of_squarefree_even {q : ℕ} (hq : Squarefree q) (he : q % 2 = 0) :
    Odd (q / 2) := by
  by_contra hn
  have ho : q / 2 % 2 ≠ 1 := fun h => hn (Nat.odd_iff.mpr h)
  have hd : 2 * 2 ∣ q := ⟨q / 4, by omega⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp hq) 2 Nat.prime_two hd

def evenProjection (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 / 2, p.2 % (p.1 / 2))

theorem evenProjection_mem {Q r a : ℕ} (hr : 1 < r) (hQ : 2 * r ≤ Q)
    (ho : Odd r) (hc : a.Coprime (2 * r)) :
    evenProjection (2 * r, a) ∈ oddGrid Q := by
  have hcop : a.Coprime r := hc.of_dvd_right (dvd_mul_left r 2)
  have hlt : a % r < r := Nat.mod_lt _ (by omega)
  have hid : evenProjection (2 * r, a) = (r, a % r) := by
    unfold evenProjection
    have h : (2 * r) / 2 = r := by omega
    simp [h]
  rw [hid, mem_oddGrid]
  exact ⟨hr, by omega, ho, hlt, residue_coprime hcop⟩

theorem mod_odd_inj_of_lt_double {r a b : ℕ} (hro : Odd r)
    (hao : Odd a) (hbo : Odd b) (ha : a < 2 * r) (hb : b < 2 * r)
    (hmod : a % r = b % r) :
    a = b := by
  have hr : 0 < r := by
    rcases hro with ⟨u, hu⟩
    omega
  have hda : a / r < 2 := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using ha)
  have hdb : b / r < 2 := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hb)
  have hA := Nat.mod_add_div a r
  have hB := Nat.mod_add_div b r
  rcases hro with ⟨u, hro⟩
  rcases hao with ⟨v, hao⟩
  rcases hbo with ⟨w, hbo⟩
  have hz₁ : 0 ≤ a / r := Nat.zero_le _
  have hz₂ : 0 ≤ b / r := Nat.zero_le _
  obtain hd₁ : a / r = 0 ∨ a / r = 1 := by omega
  obtain hd₂ : b / r = 0 ∨ b / r = 1 := by omega
  rcases hd₁ with hd₁ | hd₁ <;> rcases hd₂ with hd₂ | hd₂ <;>
    rw [hd₁] at hA <;> rw [hd₂] at hB <;> simp only [mul_zero, mul_one] at hA hB <;> omega

theorem double_even_center_coe {Q r a : ℕ} (hr : 1 < r) (hQ : 2 * r ≤ Q)
    (ho : Odd r) (hc : a.Coprime (2 * r)) :
    2 * ((a : ℝ) / (2 * r : ℕ)) =
      ((rationalCenter (evenProjection (2 * r, a)) : ℚ) : ℝ) + (a / r : ℕ) := by
  rw [rationalCenter_coe_grid (evenProjection_mem hr hQ ho hc)]
  have hid : evenProjection (2 * r, a) = (r, a % r) := by
    unfold evenProjection
    have h : (2 * r) / 2 = r := by omega
    simp [h]
  rw [hid]
  change 2 * ((a : ℝ) / (2 * r : ℕ)) = ((a % r : ℕ) : ℝ) / r + (a / r : ℕ)
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div a r)
  push_cast at h ⊢
  field_simp [hrR.ne']
  nlinarith only [h]

end PacketPrincipal

end

section

namespace PacketPrincipal

open Finset
open scoped BigOperators

noncomputable def cosineWave (j : ℕ) (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (2 : ℝ) ^ j * t)

noncomputable def cosinePrefix (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, cosineWave j t

noncomputable def cosinePacket (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, cosineWave (j + 1) t

theorem cosineWave_add_nat (j a : ℕ) (t : ℝ) :
    cosineWave j (t + (a : ℝ)) = cosineWave j t := by
  unfold cosineWave
  rw [show 2 * Real.pi * (2 : ℝ) ^ j * (t + (a : ℝ)) =
    2 * Real.pi * (2 : ℝ) ^ j * t + ((2 ^ j * a : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast
      ring]
  rw [Real.cos_add_nat_mul_two_pi]

theorem cosinePrefix_add_nat (m a : ℕ) (t : ℝ) :
    cosinePrefix m (t + (a : ℝ)) = cosinePrefix m t := by
  unfold cosinePrefix
  exact sum_congr rfl fun j _ => cosineWave_add_nat j a t

theorem cosineWave_mul_binary (j s : ℕ) (t : ℝ) :
    cosineWave j ((2 : ℝ) ^ s * t) = cosineWave (s + j) t := by
  unfold cosineWave
  rw [pow_add]
  congr 1
  ring

theorem cosinePacket_eq_prefix_double (m : ℕ) (t : ℝ) :
    cosinePacket m t = cosinePrefix m (2 * t) := by
  unfold cosinePacket cosinePrefix
  refine sum_congr rfl fun j _ => ?_
  rw [show (2 : ℝ) * t = (2 : ℝ)^1 * t by simp,
    cosineWave_mul_binary, Nat.add_comm]

theorem cosineWave_sub_le (j : ℕ) (x y : ℝ) :
    |cosineWave j x - cosineWave j y| ≤
      (2 * Real.pi * (2 : ℝ) ^ j) * |x - y| := by
  unfold cosineWave
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ 2 * Real.pi * (2 : ℝ) ^ j)]

theorem sum_two_pow_le (m : ℕ) :
    (∑ j ∈ range m, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    linarith only [ih]

theorem cosinePrefix_sub_le (m : ℕ) (x y : ℝ) :
    |cosinePrefix m x - cosinePrefix m y| ≤
      2 * Real.pi * (2 : ℝ) ^ m * |x - y| := by
  unfold cosinePrefix
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range m, |cosineWave j x - cosineWave j y| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ range m, (2 * Real.pi * (2 : ℝ) ^ j) * |x - y| :=
      sum_le_sum fun j _ => cosineWave_sub_le j x y
    _ = (2 * Real.pi * |x - y|) * (∑ j ∈ range m, (2 : ℝ) ^ j) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ (2 * Real.pi * |x - y|) * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left (sum_two_pow_le m) (by positivity)
    _ = _ := by ring

theorem cosinePacket_sub_le (m : ℕ) (x y : ℝ) :
    |cosinePacket m x - cosinePacket m y| ≤
      4 * Real.pi * (2 : ℝ) ^ m * |x - y| := by
  rw [cosinePacket_eq_prefix_double, cosinePacket_eq_prefix_double]
  apply (cosinePrefix_sub_le m (2*x) (2*y)).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf
  rfl

theorem cosineWave_grid_shift {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q) (s j : ℕ) :
    cosineWave (s + j) ((rationalCenter p : ℚ) : ℝ) =
      cosineWave j ((rationalCenter (binaryShift s p) : ℚ) : ℝ) := by
  rw [← cosineWave_mul_binary, binaryShift_coe_add_integer hp, cosineWave_add_nat]

theorem cosinePacket_eq_shifted_prefix {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddGrid Q) (m : ℕ) :
    cosinePacket m ((rationalCenter p : ℚ) : ℝ) =
      cosinePrefix m ((rationalCenter (binaryShift 1 p) : ℚ) : ℝ) := by
  rw [cosinePacket_eq_prefix_double]
  rw [show (2 : ℝ) * ((rationalCenter p : ℚ) : ℝ) =
      (2 : ℝ)^1 * ((rationalCenter p : ℚ) : ℝ) by ring]
  rw [binaryShift_coe_add_integer hp, cosinePrefix_add_nat]

theorem cosinePacket_eq_even_prefix {Q r a : ℕ} (hr : 1 < r) (hQ : 2 * r ≤ Q) (ho : Odd r)
    (hc : a.Coprime (2 * r)) (m : ℕ) :
    cosinePacket m ((a : ℝ) / (2 * r : ℕ)) =
      cosinePrefix m ((rationalCenter (evenProjection (2 * r, a)) : ℚ) : ℝ) := by
  rw [cosinePacket_eq_prefix_double, double_even_center_coe hr hQ ho hc, cosinePrefix_add_nat]

end PacketPrincipal

end

section

namespace PacketPrincipal

open Finset MeasureTheory
open scoped BigOperators

def poleMajorArcs (n U : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ U ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ (U : ℝ) / ((q : ℝ) * n)}

def poleOwnedArc (n P q a : ℕ) : Set ℝ :=
  {t | |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n)}

def polePacketBand (L : ℕ) : Set ℝ :=
  {t | 1/2 < cosinePacket L t / (L : ℝ)}

def poleMask (n P U L q a : ℕ) : Set ℝ :=
  poleOwnedArc n P q a ∩ (polePacketBand L \ poleMajorArcs n U)

noncomputable def polePhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def poleGeomSum (n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, polePhase ((k : ℝ)*β)

private theorem norm_polePhase (x : ℝ) : ‖polePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem polePhase_pow (j : ℕ) (β : ℝ) :
    polePhase ((j : ℝ) * β) = polePhase β ^ j := by
  unfold polePhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_poleGeomSum_le (n : ℕ) (β : ℝ) : ‖poleGeomSum n β‖ ≤ n := by
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖polePhase ((k : ℝ)*β)‖ := norm_sum_le _ _
    _ = n := by simp [norm_polePhase]

/-- The chord bound and geometric-series argument specialize the proof of
`goldbach_geometric_sum_le_inv_twice_round_distance` in goldbach-proofs PR
2486 (revision f3613cf846dfb3e7fe7d04fe6ce51c6ee25e7d4f) to the central period.
The multiplicative estimate includes the offset zero. -/
theorem abs_mul_norm_poleGeomSum_le_half (n : ℕ) {β : ℝ} (hβ : |β| ≤ 1/2) :
    |β| * ‖poleGeomSum n β‖ ≤ 1/2 := by
  have harg : |Real.pi * β| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, show Real.pi / 2 = Real.pi * (1 / 2) by ring]
    exact mul_le_mul_of_nonneg_left hβ Real.pi_pos.le
  have hsin : 2 * |β| ≤ |Real.sin (Real.pi * β)| := calc
    _ = 2 / Real.pi * |Real.pi * β| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin harg
  have hchord : 4 * |β| ≤ ‖polePhase β - 1‖ := by
    unfold polePhase
    rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
      show (2 * Real.pi * β) / 2 = Real.pi * β by ring, Real.norm_eq_abs, abs_mul]
    norm_num
    linarith
  have hprod : ‖poleGeomSum n β‖ * ‖polePhase β - 1‖ ≤ 2 := by
    unfold poleGeomSum
    simp_rw [polePhase_pow]
    rw [← norm_mul, geom_sum_mul]
    calc
      _ ≤ ‖polePhase β ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, norm_polePhase]
  linarith only [(mul_le_mul_of_nonneg_left hchord (norm_nonneg (poleGeomSum n β))).trans hprod]

private noncomputable def lorentz (r c t : ℝ) := 1 / (r^2 + (t - c)^2)

private theorem lorentzContinuous {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Continuous (lorentz r c) := by
  unfold lorentz
  fun_prop (disch := intro t; positivity)

private theorem lorentzIntegral {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, lorentz r c t) ≤ Real.pi / r := by
  let F := fun t : ℝ => Real.arctan ((t - c) / r) / r
  have deriv (t : ℝ) : HasDerivAt F (lorentz r c t) t := by
    have h := (((Real.hasDerivAt_arctan ((t - c) / r)).comp t
      (((hasDerivAt_id t).sub_const c).div_const r)).div_const r)
    have eq : lorentz r c t = 1 / (1 + ((t - c) / r)^2) * (1 / r) / r := by
      unfold lorentz
      field_simp
    rw [eq]
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    ((lorentzContinuous hr c).intervalIntegrable ..)]
  dsimp [F]
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hr.le
  have ha := Real.arctan_lt_pi_div_two ((1 - c) / r)
  have hb := Real.neg_pi_div_two_lt_arctan ((0 - c) / r)
  linarith


noncomputable def poleFunction (n q a : ℕ) (t : ℝ) : ℝ :=
  ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * poleGeomSum (n+1) (t-(a:ℝ)/q)‖^2

noncomputable def poleEnergyTerm (n P U L q a : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (poleMask n P U L q a).indicator (poleFunction n q a) t

private theorem norm_poleGeomSum_sq_le {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : |β| ≤ 1/2) :
    ‖poleGeomSum (n+1) β‖^2 ≤ 8 * lorentz (1 / (n : ℝ)) 0 β := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnorm := norm_poleGeomSum_le (n+1) β
  push_cast at hnorm
  have hnormSq : ‖poleGeomSum (n+1) β‖^2 ≤ (2 * (n : ℝ))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hnorm, hn1]) _
  have hdecay := pow_le_pow_left₀
    (mul_nonneg (abs_nonneg _) (norm_nonneg (poleGeomSum (n+1) β)))
    (abs_mul_norm_poleGeomSum_le_half (n+1) hβ) 2
  rw [mul_pow, sq_abs] at hdecay
  dsimp [lorentz]
  rw [sub_zero, div_pow, one_pow, mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hfirst := mul_le_mul_of_nonneg_right hnormSq
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)^2)
  rw [show (2*(n:ℝ))^2 * (1/(n:ℝ)^2) = 4 by field_simp; ring] at hfirst
  calc
    _ = ‖poleGeomSum (n+1) β‖^2 * (1/(n:ℝ)^2) + β^2 * ‖poleGeomSum (n+1) β‖^2 := by ring
    _ ≤ 4 + (1/2 : ℝ)^2 := add_le_add hfirst hdecay
    _ ≤ 8 := by norm_num

theorem cosinePacket_continuous (L : ℕ) : Continuous (cosinePacket L) := by
  unfold cosinePacket cosineWave
  fun_prop

private theorem poleMajorArcs_measurable (n U : ℕ) : MeasurableSet (poleMajorArcs n U) := by
  let Index := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ U ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1}
  have cover : poleMajorArcs n U = ⋃ i : Index, poleOwnedArc n U i.val.1 i.val.2 := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hQ, ha, hc, ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hQ, ha, hc⟩, ht⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1, i.property.2.2.1,
        i.property.2.2.2, hi⟩
  rw [cover]
  exact MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet

theorem poleMask_measurable (n P U L q a : ℕ) : MeasurableSet (poleMask n P U L q a) := by
  have hk : Continuous (fun t => cosinePacket L t / (L : ℝ)) :=
    (cosinePacket_continuous L).div_const _
  exact ((isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet).inter
    ((isOpen_lt continuous_const hk).measurableSet.diff (poleMajorArcs_measurable n U))

theorem poleFunction_continuous (n q a : ℕ) : Continuous (poleFunction n q a) := by
  unfold poleFunction poleGeomSum polePhase
  fun_prop

theorem poleTerm_integrable (n P U L q a : ℕ) :
    IntervalIntegrable ((poleMask n P U L q a).indicator (poleFunction n q a)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    ((poleFunction_continuous ..).intervalIntegrable (μ := volume) 0 1)).indicator
      (poleMask_measurable ..)

theorem poleEnergyTerm_nonneg (n P U L q a : ℕ) : 0 ≤ poleEnergyTerm n P U L q a := by
  apply intervalIntegral.integral_nonneg_of_forall (by norm_num)
  intro t
  by_cases ht : t ∈ poleMask n P U L q a
  · rw [Set.indicator_of_mem ht]
    exact sq_nonneg _
  · rw [Set.indicator_of_notMem ht]

theorem poleEnergyTerm_eq_zero_of_not_squarefree (n P U L : ℕ) {q : ℕ} (a : ℕ)
    (hq : ¬Squarefree q) : poleEnergyTerm n P U L q a = 0 := by
  have hzero : poleFunction n q a = 0 := by
    funext t
    simp [poleFunction, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  simp [poleEnergyTerm, hzero]

theorem poleEnergyTerm_eq_zero_of_center_small (n P U L q a : ℕ) (hL : 0 < L)
    (hvar : ∀ t ∈ poleOwnedArc n P q a,
      |cosinePacket L ((a:ℝ)/q) - cosinePacket L t| ≤ (1/10000 : ℝ))
    (hsmall : cosinePacket L ((a:ℝ)/q) ≤ (4999/10000 : ℝ)*(L:ℝ)) :
    poleEnergyTerm n P U L q a = 0 := by
  have he : poleMask n P U L q a = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hl : (0:ℝ) < L := by exact_mod_cast hL
    have hl1 : (1:ℝ) ≤ L := by exact_mod_cast hL
    have hh := hvar _ ht.1
    have hhigh : (1/2 : ℝ) < cosinePacket L t / (L:ℝ) := ht.2.1
    have hh' := (lt_div_iff₀ hl).1 hhigh
    have hlam := neg_abs_le (cosinePacket L ((a:ℝ)/q) - cosinePacket L t)
    linarith only [hsmall, hh, hh', hlam, hl1]
  simp [poleEnergyTerm, he]

private theorem poleFunction_le_lorentz {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (a : ℕ)
    {t : ℝ} (ht : |t - (a:ℝ)/q| ≤ 1/2) :
    poleFunction n q a t ≤ (8/(q.totient:ℝ)^2) * lorentz (1/(n:ℝ)) ((a:ℝ)/q) t := by
  have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold poleFunction
  rw [norm_mul, norm_div, Complex.norm_natCast, mul_pow, div_pow]
  calc
    _ ≤ (1/(q.totient:ℝ)^2) * ‖poleGeomSum (n+1) (t-(a:ℝ)/q)‖^2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) hμ 2)
          (sq_nonneg _)) (sq_nonneg _)
    _ ≤ (1/(q.totient:ℝ)^2) * (8 * lorentz (1/(n:ℝ)) 0 (t-(a:ℝ)/q)) :=
      mul_le_mul_of_nonneg_left (norm_poleGeomSum_sq_le hn ht) (by positivity)
    _ = _ := by simp only [lorentz, sub_zero]; ring

theorem poleEnergyTerm_le {n P U L q a : ℕ} (hn : 0 < n) (hU : 0 < U)
    (hq : 0 < q) (ha : a ≤ q) (hcop : a.Coprime q)
    (hoffset : ∀ t ∈ poleOwnedArc n P q a, |t - (a:ℝ)/q| ≤ 1/2) :
    poleEnergyTerm n P U L q a ≤
      16 * Real.pi * (n:ℝ) * min 1 ((q:ℝ)/(U:ℝ)) / (q.totient:ℝ)^2 := by
  let c : ℝ := (a:ℝ)/q
  let S := poleMask n P U L q a
  let f := poleFunction n q a
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hUR : (0:ℝ) < U := Nat.cast_pos.mpr hU
  have hqR : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hLor (r : ℝ) (hr : 0 < r)
      (hineq : ∀ t ∈ S, lorentz (1/(n:ℝ)) c t ≤ 2*lorentz r c t) :
      poleEnergyTerm n P U L q a ≤ (16/(q.totient:ℝ)^2) * (Real.pi / r) := by
    calc
      _ ≤ ∫ t in (0:ℝ)..1, (16/(q.totient:ℝ)^2) * lorentz r c t := by
        apply intervalIntegral.integral_mono_on (by norm_num) (poleTerm_integrable ..)
          (((lorentzContinuous hr c).intervalIntegrable ..).const_mul _)
        intro t _
        change S.indicator f t ≤ _
        by_cases ht : t ∈ S
        · rw [Set.indicator_of_mem ht]
          apply (poleFunction_le_lorentz hn hq _ (hoffset _ ht.1)).trans
          exact (mul_le_mul_of_nonneg_left (hineq t ht) (by positivity :
            0 ≤ (8/(q.totient:ℝ)^2))).trans_eq (by ring)
        · rw [Set.indicator_of_notMem ht]
          unfold lorentz
          positivity
      _ = (16/(q.totient:ℝ)^2) * (∫ t in (0:ℝ)..1, lorentz r c t) :=
        intervalIntegral.integral_const_mul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (lorentzIntegral hr _) (by positivity)
  by_cases hqU : q ≤ U
  · let r : ℝ := (U:ℝ)/((q:ℝ)*n)
    have hr : 0 < r := by dsimp [r]; positivity
    have hineq (t : ℝ) (ht : t ∈ S) :
        lorentz (1/(n:ℝ)) c t ≤ 2*lorentz r c t := by
      have hlarge : r < |t-c| := by
        by_contra! hc
        exact ht.2.2 ⟨q, a, hq, hqU, ha, hcop, hc⟩
      have hsq := pow_le_pow_left₀ hr.le hlarge.le 2
      rw [sq_abs] at hsq
      unfold lorentz
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [hsq, sq_nonneg (1/(n:ℝ))]
    apply (hLor r hr hineq).trans_eq
    rw [min_eq_right ((div_le_one hUR).2 (by exact_mod_cast hqU))]
    dsimp [r]
    field_simp
  · let r : ℝ := 1/(n:ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    have hineq (t : ℝ) (_ht : t ∈ S) :
        lorentz (1/(n:ℝ)) c t ≤ 2*lorentz r c t := by
      change lorentz r c t ≤ 2*lorentz r c t
      linarith only [show 0 ≤ lorentz r c t by unfold lorentz; positivity]
    apply (hLor r hr hineq).trans_eq
    rw [min_eq_left ((one_le_div hUR).2 (by exact_mod_cast (show U ≤ q by omega))), mul_one]
    dsimp [r]
    field_simp

end PacketPrincipal

end

section

namespace PacketPrincipal

open Set Filter Real
open scoped Topology

def poleLog (n : ℕ) : ℕ := Nat.log 2 (n+2)

def poleLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

noncomputable def poleCutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/7:ℝ)⌋₊

theorem poleLength_pos (n : ℕ) : 0 < poleLength n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

theorem poleLog_pos (n : ℕ) : 0 < poleLog n :=
  Nat.log_pos (by decide) (by omega)

theorem poleLog_le_length {n : ℕ} (hn : 2 ≤ n) : poleLog n ≤ 2*poleLength n+2 := by
  have hn' : n ≠ 0 := by omega
  have hlog := Nat.log_mono_right (b:=2) (show n+2 ≤ n*2 by omega)
  rw [Nat.log_mul_base (by decide) hn'] at hlog
  have hlen : Nat.log 2 n / 2 ≤ poleLength n := le_max_right ..
  dsimp [poleLog]
  omega

theorem pole_log_comparison {n : ℕ} (hn : 2 ≤ n) : 1 + Real.log n ≤ 2*poleLog n := by
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn₂ : (n:ℝ) ≤ (2:ℝ)^(poleLog n+1) := by
    exact_mod_cast (show n ≤ 2^(poleLog n+1) from
      (Nat.le_add_right n 2).trans (Nat.lt_pow_succ_log_self (by decide) (n+2)).le)
  have hp := Real.log_le_log hnR hn₂
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hp
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hl' : 2 ≤ poleLog n := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hl : (2:ℝ) ≤ poleLog n := by exact_mod_cast hl'
  have hm := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ ((poleLog n : ℝ)+1))
  have hh := hp.trans hm
  linarith only [hh, hl]

theorem poleCutoff_le (n : ℕ) (hn : 1 ≤ n) : poleCutoff n ≤ n := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold poleCutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hnR (show (2/7:ℝ) ≤ 1 by norm_num)).trans_eq
    (Real.rpow_one (n:ℝ))

theorem poleLength_tendsto : Tendsto poleLength atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro a
  refine ⟨2^(2*a), fun n hn => ?_⟩
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hlen : Nat.log 2 n / 2 ≤ poleLength n := le_max_right ..
  omega

theorem poleLog_tendsto : Tendsto poleLog atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro a
  refine ⟨2^a, fun n hn => ?_⟩
  exact Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_add_right n 2))

theorem poleDoubleLog_tendsto : Tendsto (fun n => Nat.log 2 (poleLog n)) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [((tendsto_atTop.1 poleLog_tendsto) (2^a))] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem poleShortLength_tendsto : Tendsto (fun n => poleLength n / 10000) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [((tendsto_atTop.1 poleLength_tendsto) (a*10000))] with n hn
  omega

theorem pole_ownedArc_targets :
    ∀ᶠ n : ℕ in atTop, ∀ q a : ℕ, 0 < q → ∀ t ∈ poleOwnedArc n (poleCutoff n) q a,
      |t - (a:ℝ)/q| ≤ 1/2 ∧
      |cosinePacket (poleLength n) ((a:ℝ)/q) - cosinePacket (poleLength n) t| ≤ 1/10000 := by
  have hsmall : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(3/14):ℝ) < 1/160000 := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/14)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (tendsto_order.1 ht).2 _ (by norm_num)
  filter_upwards [eventually_ge_atTop 4, hsmall] with n h4 hsm q a hq t ht
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hfloor : (poleCutoff n : ℝ) ≤ (n:ℝ)^(2/7:ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn.le _)
  have hdist : |t-(a:ℝ)/q| ≤ (n:ℝ)^(-(5/7):ℝ) := by
    calc
      _ ≤ (poleCutoff n : ℝ) / ((q:ℝ)*(n:ℝ)) := ht
      _ ≤ (poleCutoff n : ℝ) / (n:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hn (by
          simpa using mul_le_mul_of_nonneg_right hqr hn.le)
      _ ≤ (n:ℝ)^(2/7:ℝ)/(n:ℝ) := div_le_div_of_nonneg_right hfloor hn.le
      _ = _ := by rw [show (-(5/7):ℝ) = (2/7)-1 by norm_num, Real.rpow_sub hn, Real.rpow_one]
  have hpow : (2:ℝ) ^ poleLength n ≤ (n:ℝ)^(1/2:ℝ) := by
    have hlog : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using h4)
    have hlen : poleLength n = Nat.log 2 n / 2 := max_eq_right (by omega)
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) hn.le).2
    rw [← pow_mul]
    exact_mod_cast (show (2:ℕ)^(poleLength n * 2) ≤ n from
      (Nat.pow_le_pow_right (by decide) (by omega : poleLength n * 2 ≤ Nat.log 2 n)).trans
        (Nat.pow_log_le_self _ (by omega : n ≠ 0)))
  constructor
  · exact (hdist.trans (Real.rpow_le_rpow_of_exponent_le hn1
      (by norm_num : (-(5/7):ℝ) ≤ -(3/14)))).trans (hsm.le.trans (by norm_num))
  · have hd' := hdist
    rw [abs_sub_comm] at hd'
    calc
      _ ≤ 4 * Real.pi * (2:ℝ)^poleLength n * |(a:ℝ)/q-t| :=
        cosinePacket_sub_le _ _ _
      _ ≤ 16 * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(-(5/7):ℝ) := by
        gcongr
        nlinarith only [Real.pi_lt_four]
      _ = 16 * (n:ℝ)^(-(3/14):ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn, show (1/2:ℝ) + -(5/7) = -(3/14) by norm_num]
      _ ≤ _ := by linarith only [hsm]

noncomputable def poleRate (β γ : ℝ) (n : ℕ) : ℝ :=
  1 / (poleLog n : ℝ)^4 + γ^(4 * Nat.log 2 (poleLog n)) +
    ((poleLength n : ℝ) + 1)^3 * β^(poleLength n / 10000)

theorem poleRate_eventually (β γ C : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ : 4 * γ^4 < 1) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      C * poleRate β γ n ≤ 1 / (1600000 * (1 + Real.log (n:ℝ))^2) := by
  let j : ℕ → ℕ := fun n => poleLength n / 10000
  let k : ℕ → ℕ := fun n => Nat.log 2 (poleLog n)
  have hA : Tendsto (fun n : ℕ => 1 / (poleLog n : ℝ)^2) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp poleLog_tendsto)
    simpa only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, one_div] using ht
  have hB : Tendsto (fun n : ℕ => 4 * (4*γ^4)^(k n)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0:ℝ) ≤ 4*γ^4) hγ).comp
      poleDoubleLog_tendsto
    simpa only [mul_zero, Function.comp_def, k] using ht.const_mul (4:ℝ)
  have hC' : Tendsto (fun n : ℕ => (4*10000^5/β)*(↑(j n+1):ℝ)^5*β^(j n+1)) atTop (𝓝 0) := by
    have hJ : Tendsto (fun n => j n+1) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [(tendsto_atTop.1 poleShortLength_tendsto) b] with n hn
      exact hn.trans (Nat.le_succ _)
    have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 5 hβ0.le hβ1).comp hJ
    simpa only [mul_zero, Function.comp_def, mul_assoc] using ht.const_mul (4*10000^5/β)
  have hall := ((hA.add hB).add hC').const_mul C
  simp only [add_zero, mul_zero] at hall
  have he := (tendsto_order.1 hall).2 (1/6400000 : ℝ) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, he] with n hn he'
  have hu : (0:ℝ) < poleLog n := Nat.cast_pos.mpr (poleLog_pos n)
  have hnormalize : (poleLog n : ℝ)^2 * poleRate β γ n ≤
      1/(poleLog n : ℝ)^2 + 4*(4*γ^4)^(k n) +
        (4*10000^5/β)*(↑(j n+1):ℝ)^5*β^(j n+1) := by
    have hu2 : (poleLog n : ℝ) ≤ (2:ℝ)^(k n+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (poleLog n)).le
    have hB' : (poleLog n : ℝ)^2 * γ^(4*k n) ≤ 4*(4*γ^4)^(k n) := by
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hu2 2)
        (pow_nonneg hγ0.le _)).trans_eq
      have ht : ((2:ℝ)^(k n))^2 = (4:ℝ)^(k n) := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      rw [pow_succ (2:ℝ), mul_pow, ht, pow_mul γ, mul_pow (4:ℝ)]
      ring
    have hul : (poleLog n : ℝ) ≤ 2*((poleLength n : ℝ)+1) := by
      have := poleLog_le_length hn
      exact_mod_cast (show poleLog n ≤ 2*(poleLength n+1) by omega)
    have hlj : (poleLength n : ℝ)+1 ≤ 10000*((↑(j n+1):ℝ)) := by
      have hnat : poleLength n + 1 ≤ 10000*(j n+1) := by dsimp [j]; omega
      exact_mod_cast hnat
    have hC'' : (poleLog n : ℝ)^2 * (((poleLength n:ℝ)+1)^3 * β^(j n)) ≤
        (4*10000^5/β)*(↑(j n+1):ℝ)^5*β^(j n+1) := by
      calc
        _ ≤ (2*((poleLength n:ℝ)+1))^2 * (((poleLength n:ℝ)+1)^3 * β^(j n)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hul _) (by positivity)
        _ = 4*((poleLength n:ℝ)+1)^5 * β^(j n) := by ring
        _ ≤ 4*(10000*(↑(j n+1):ℝ))^5 * β^(j n) := by gcongr
        _ = _ := by rw [pow_succ β]; field_simp
    unfold poleRate
    rw [mul_add, mul_add, show (poleLog n:ℝ)^2*(1/(poleLog n:ℝ)^4) = 1/(poleLog n:ℝ)^2
       by field_simp]
    exact add_le_add (add_le_add le_rfl hB') hC''
  have hM := (mul_le_mul_of_nonneg_left hnormalize hC.le).trans he'.le
  have hlog : 1+Real.log (n:ℝ) ≤ 2*(poleLog n:ℝ) := pole_log_comparison (by omega)
  have hlogp : 0 < 1+Real.log (n:ℝ) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    linarith
  have hrate0 : 0 ≤ poleRate β γ n := by unfold poleRate; positivity
  have hsq := pow_le_pow_left₀ hlogp.le hlog 2
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ C * poleRate β γ n * (1600000 * (2*(poleLog n:ℝ))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num))
        (mul_nonneg hC.le hrate0)
    _ = 6400000 * (C * ((poleLog n:ℝ)^2*poleRate β γ n)) := by ring
    _ ≤ _ := by linarith only [hM]

end PacketPrincipal

end

section

open scoped BigOperators
open Finset

namespace PacketRationalGrid

private noncomputable def gridCharacter (q : ℕ) [NeZero q] (a : ZMod q) (k : ℤ) : ℂ :=
  ZMod.stdAddChar (a * (k : ZMod q))

private theorem gridCharacter_zero (q : ℕ) [NeZero q] (a : ZMod q) :
    gridCharacter q a 0 = 1 := by
  simp [gridCharacter, AddChar.map_zero_eq_one]

private theorem gridCharacter_add (q : ℕ) [NeZero q] (a : ZMod q) (j k : ℤ) :
    gridCharacter q a (j + k) = gridCharacter q a j * gridCharacter q a k := by
  simp only [gridCharacter, Int.cast_add, mul_add, AddChar.map_add_eq_mul]

private theorem gridCharacter_sum_zero (q : ℕ) [NeZero q] (k : ℤ)
    (hnz : (k : ZMod q) ≠ 0) :
    (∑ a : ZMod q, gridCharacter q a k) = 0 := by
  simpa [gridCharacter, hnz] using
    AddChar.sum_mulShift (k : ZMod q) (ZMod.isPrimitive_stdAddChar q)

private noncomputable def gridSum (q : ℕ) [NeZero q] (stride : ℤ) (c : ℂ)
    (m : ℕ) (k : ℤ) : ℂ :=
  ∑ a : ZMod q, gridCharacter q a (stride * k) *
    ∏ j ∈ range m, (1 + c * (gridCharacter q a (stride * (2 ^ j)) +
      gridCharacter q a (stride * (-(2 ^ j)))))

private theorem gridSum_succ (q : ℕ) [NeZero q] (stride : ℤ) (c : ℂ) (m : ℕ) (k : ℤ) :
    gridSum q stride c (m + 1) k =
      gridSum q stride c m k + c * (gridSum q stride c m (k + (2 : ℤ) ^ m) +
        gridSum q stride c m (k - (2 : ℤ) ^ m)) := by
  simp only [gridSum, prod_range_succ, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [sub_eq_add_neg, mul_add, gridCharacter_add]
  ring

private theorem gridSum_zero (q : ℕ) [NeZero q] (stride : ℤ) (c : ℂ) (bound : ℤ)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < bound → ((stride * k : ℤ) : ZMod q) ≠ 0) :
    ∀ (m : ℕ) (k : ℤ), (2 : ℤ) ^ m ≤ |k| →
      |k| + (2 : ℤ) ^ m - 1 < bound → gridSum q stride c m k = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hsize hq
    simp only [pow_zero] at hsize hq
    have hk : k ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hsize
      omega
    simpa [gridSum] using gridCharacter_sum_zero q (stride * k) (hmode k hk (by omega))
  | succ m ih =>
    intro k hsize hq
    let r : ℤ := 2 ^ m
    have hr : 0 < r := pow_pos (by decide : (0 : ℤ) < 2) m
    have hstep : (2 : ℤ) ^ (m + 1) = 2 * r := by
      simp [r, pow_succ, mul_comm]
    rw [hstep] at hsize hq
    have hlu : |k| ≤ |k + r| + r := by
      simpa only [add_neg_cancel_right, abs_neg, abs_of_pos hr] using abs_add_le (k + r) (-r)
    have hll : |k| ≤ |k - r| + r := by
      simpa only [sub_add_cancel, abs_of_pos hr] using abs_add_le (k - r) r
    have huu : |k + r| ≤ |k| + r := by
      simpa only [abs_of_pos hr] using abs_add_le k r
    have hul : |k - r| ≤ |k| + r := by
      simpa only [sub_eq_add_neg, abs_neg, abs_of_pos hr] using abs_add_le k (-r)
    have hmid : gridSum q stride c m k = 0 := ih k (by change r ≤ |k|; omega)
      (by change |k| + r - 1 < bound; omega)
    have hupper : gridSum q stride c m (k + r) = 0 := ih (k + r)
      (by change r ≤ |k + r|; omega) (by change |k + r| + r - 1 < bound; omega)
    have hlower : gridSum q stride c m (k - r) = 0 := ih (k - r)
      (by change r ≤ |k - r|; omega) (by change |k - r| + r - 1 < bound; omega)
    rw [gridSum_succ]
    change gridSum q stride c m k +
      c * (gridSum q stride c m (k + r) + gridSum q stride c m (k - r)) = 0
    simp [hmid, hupper, hlower]

private theorem character_product_sum_of_frequency_gap (q : ℕ) [NeZero q]
    (stride : ℤ) (c : ℂ) (m : ℕ) (bound : ℤ)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < bound → ((stride * k : ℤ) : ZMod q) ≠ 0)
    (hq : (2 : ℤ) ^ m - 1 < bound) :
    (∑ a : ZMod q, ∏ j ∈ range m,
      (1 + c * (gridCharacter q a (stride * ((2 : ℤ) ^ j)) +
        gridCharacter q a (stride * (-((2 : ℤ) ^ j)))))) = (q : ℂ) := by
  suffices h : gridSum q stride c m 0 = (q : ℂ) by
    rw [gridSum] at h
    simp only [mul_zero, gridCharacter_zero, one_mul] at h
    exact h
  induction m with
  | zero => simp [gridSum, gridCharacter_zero, ZMod.card]
  | succ m ih =>
    let r : ℤ := 2 ^ m
    have hr : 0 < r := pow_pos (by decide : (0 : ℤ) < 2) m
    have hstep : (2 : ℤ) ^ (m + 1) = 2 * r := by
      simp [r, pow_succ, mul_comm]
    rw [hstep] at hq
    have hprev : (2 : ℤ) ^ m - 1 < bound := by change r - 1 < bound; omega
    have hposmode : gridSum q stride c m r = 0 :=
      gridSum_zero q stride c bound hmode m r (by change r ≤ |r|; rw [abs_of_pos hr])
        (by change |r| + r - 1 < bound; rw [abs_of_pos hr]; omega)
    have hnegmode : gridSum q stride c m (-r) = 0 :=
      gridSum_zero q stride c bound hmode m (-r) (by change r ≤ |-r|; rw [abs_neg, abs_of_pos hr])
        (by change |-r| + r - 1 < bound; rw [abs_neg, abs_of_pos hr]; omega)
    rw [gridSum_succ]
    change gridSum q stride c m 0 +
      c * (gridSum q stride c m (0 + r) + gridSum q stride c m (0 - r)) = (q : ℂ)
    simp [ih hprev, hposmode, hnegmode]

private theorem unit_frequency_ne_zero (q : ℕ) [NeZero q] (k : ℤ)
    (hk : k ≠ 0) (hsize : |k| < (q : ℤ)) : (((1 * k : ℤ) : ZMod q)) ≠ 0 := by
  rw [one_mul]
  intro h
  exact hk (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd k q).mp h) hsize)

/-- The product of additive character factors has mean one when its degree is below the grid size. -/
theorem character_product_sum (q : ℕ) [NeZero q] (c : ℂ) (m : ℕ)
    (hq : (2 : ℤ) ^ m - 1 < (q : ℤ)) :
    (∑ a : ZMod q, ∏ j ∈ range m,
      (1 + c * (ZMod.stdAddChar (a * (((2 : ℤ) ^ j : ℤ) : ZMod q)) +
        ZMod.stdAddChar (a * ((-((2 : ℤ) ^ j) : ℤ) : ZMod q))))) = (q : ℂ) := by
  simpa only [one_mul, gridCharacter] using
    character_product_sum_of_frequency_gap q 1 c m q (unit_frequency_ne_zero q) hq

private theorem gridCharacter_pair (q : ℕ) [NeZero q] (a : ZMod q) (k : ℤ) :
    gridCharacter q a k + gridCharacter q a (-k) =
      ((2 * Real.cos (2 * Real.pi * (a.val : ℝ) * (k : ℝ) / (q : ℝ)) : ℝ) : ℂ) := by
  let x : ℝ := 2 * Real.pi * (a.val : ℝ) * (k : ℝ) / (q : ℝ)
  have hexp (j : ℤ) : gridCharacter q a j =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℤ) * j : ℤ) / (q : ℂ)) := by
    unfold gridCharacter
    have harg : a * (j : ZMod q) = ((↑(a.val) * j : ℤ) : ZMod q) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [harg, ZMod.stdAddChar_coe]
  have hpos : gridCharacter q a k = Complex.exp ((x : ℂ) * Complex.I) := by
    rw [hexp]
    congr 1
    dsimp [x]
    push_cast
    ring
  have hneg : gridCharacter q a (-k) = Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
    rw [hexp]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [hpos, hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  change ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) +
    ((Real.cos x : ℂ) + ((-Real.sin x : ℝ) : ℂ) * Complex.I) = ((2 * Real.cos x : ℝ) : ℂ)
  push_cast
  ring

private theorem cosine_product_sum_of_frequency_gap (q : ℕ) [NeZero q]
    (stride : ℤ) (c : ℝ) (m : ℕ) (bound : ℤ)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < bound → ((stride * k : ℤ) : ZMod q) ≠ 0)
    (hq : (2 : ℤ) ^ m - 1 < bound) :
    (∑ a : ZMod q, ∏ j ∈ range m,
      (1 + c * Real.cos
        (2 * Real.pi * (a.val : ℝ) * ((stride : ℝ) * (2 : ℝ) ^ j) / (q : ℝ)))) =
      (q : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  trans ∑ a : ZMod q, ∏ j ∈ range m,
      (1 + (c : ℂ) / 2 *
        (gridCharacter q a (stride * (2 : ℤ) ^ j) +
          gridCharacter q a (-(stride * (2 : ℤ) ^ j))))
  · refine sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [gridCharacter_pair]
    push_cast
    ring
  · simpa only [mul_neg] using
      character_product_sum_of_frequency_gap q stride ((c : ℂ) / 2) m bound hmode hq

/-- The Riesz product with a real coefficient has mean one on the finite rational grid. -/
theorem cosine_product_sum (q : ℕ) [NeZero q] (c : ℝ) (m : ℕ)
    (hq : (2 : ℤ) ^ m - 1 < (q : ℤ)) :
    (∑ a : ZMod q, ∏ j ∈ range m,
      (1 + c * Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ j / (q : ℝ)))) =
      (q : ℝ) := by
  simpa only [Int.cast_one, one_mul] using
    cosine_product_sum_of_frequency_gap q 1 c m q (unit_frequency_ne_zero q) hq

private theorem log_one_add_ge_quadratic {z : ℝ} (hlo : -(1 / 8 : ℝ) ≤ z)
    (hhi : z ≤ (1 / 8 : ℝ)) : z - z ^ 2 ≤ Real.log (1 + z) := by
  have hpos : 0 < 1 + z := by linarith
  have hbase : 0 ≤ 1 + (z ^ 2 - z) / 2 := by nlinarith [sq_nonneg z]
  have hexp : (1 + (z ^ 2 - z) / 2) ^ 2 ≤ Real.exp (z ^ 2 - z) := by
    calc
      _ ≤ Real.exp ((z ^ 2 - z) / 2) ^ 2 := by
        apply pow_le_pow_left₀ hbase _ 2
        simpa only [add_comm] using Real.add_one_le_exp ((z ^ 2 - z) / 2)
      _ = _ := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
  have hsq : z ^ 2 ≤ 1 / 64 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 8 + z by linarith)
      (show 0 ≤ 1 / 8 - z by linarith)]
  have hcub : -(1 / 8 : ℝ) * z ^ 2 ≤ z ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ z + 1 / 8 by linarith) (sq_nonneg z)]
  have hpoly : 0 ≤ 1 + 3 * z - z ^ 2 + z ^ 3 := by nlinarith
  have hmult : 1 ≤ (1 + z) * Real.exp (z ^ 2 - z) := by
    calc
      1 ≤ (1 + z) * (1 + (z ^ 2 - z) / 2) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg z) hpoly]
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hpos.le
  apply (Real.le_log_iff_exp_le hpos).2
  calc
    Real.exp (z - z ^ 2) = Real.exp (z - z ^ 2) * 1 := by rw [mul_one]
    _ ≤ Real.exp (z - z ^ 2) * ((1 + z) * Real.exp (z ^ 2 - z)) :=
      mul_le_mul_of_nonneg_left hmult (Real.exp_pos _).le
    _ = 1 + z := by
      rw [mul_left_comm, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, mul_one]

private theorem grid_large_cos_count_of_mean (q : ℕ) [NeZero q] (m : ℕ)
    (c : ZMod q → ℕ → ℝ) (hlo : ∀ a j, -1 ≤ c a j) (hhi : ∀ a j, c a j ≤ 1)
    (hsum : (∑ a : ZMod q, ∏ j ∈ range m, (1 + c a j / 8)) = (q : ℝ)) :
    (((univ.filter fun a : ZMod q => (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a j).card : ℕ) : ℝ)
      ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  classical
  let product (a : ZMod q) := ∏ j ∈ range m, (1 + c a j / 8)
  let good := univ.filter fun a : ZMod q => (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a j
  change (good.card : ℝ) ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64)
  have hfactor (a : ZMod q) (j : ℕ) : 0 < 1 + c a j / 8 := by linarith [hlo a j]
  have hprod (a : ZMod q) : 0 < product a := prod_pos fun j _ => hfactor a j
  have hpoint (a : ZMod q) (j : ℕ) : c a j / 8 - 1 / 64 ≤ Real.log (1 + c a j / 8) := by
    refine le_trans ?_ (log_one_add_ge_quadratic
      (by linarith [hlo a j]) (by linarith [hhi a j]))
    nlinarith [mul_nonneg (show 0 ≤ 1 + c a j by linarith [hlo a j])
      (show 0 ≤ 1 - c a j by linarith [hhi a j])]
  have hg (a : ZMod q) (ha : a ∈ good) : Real.exp ((m : ℝ) / 64) ≤ product a := by
    have ha' := (mem_filter.mp ha).2
    apply (Real.le_log_iff_exp_le (hprod a)).1
    rw [Real.log_prod (fun j _ => (hfactor a j).ne')]
    calc
      (m : ℝ) / 64 ≤ ∑ j ∈ range m, (c a j / 8 - 1 / 64) := by
        rw [sum_sub_distrib, ← sum_div]
        simp only [sum_const, card_range, nsmul_eq_mul]
        linarith
      _ ≤ _ := sum_le_sum fun j _ => hpoint a j
  have hmass : Real.exp ((m : ℝ) / 64) * (good.card : ℝ) ≤ (q : ℝ) := calc
    _ = ∑ a ∈ good, Real.exp ((m : ℝ) / 64) := by simp [mul_comm]
    _ ≤ ∑ a ∈ good, product a := sum_le_sum hg
    _ ≤ ∑ a : ZMod q, product a :=
      sum_le_sum_of_subset_of_nonneg (subset_univ good) fun a _ _ => (hprod a).le
    _ = _ := hsum
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos ((m : ℝ) / 64))).2 (by simpa [mul_comm] using hmass)

/-- A rational grid of size greater than the largest product frequency has at most
q times exp(-m/64) points where the first m doubling cosines have sum at least m/4. -/
theorem grid_large_cos_count (q : ℕ) [NeZero q] (m : ℕ)
    (hq : (2 : ℤ) ^ m - 1 < (q : ℤ)) :
    (((univ.filter fun a : ZMod q =>
      (m : ℝ) / 4 ≤ ∑ j ∈ range m,
        Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ j / (q : ℝ))).card : ℕ) : ℝ)
      ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  apply grid_large_cos_count_of_mean q m _ (fun _ _ => Real.neg_one_le_cos _)
    (fun _ _ => Real.cos_le_one _)
  simpa [div_eq_mul_inv, mul_comm] using cosine_product_sum q (1 / 8) m hq

private theorem shifted_frequency_ne_zero (q d shift : ℕ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (k : ℤ) (hk : k ≠ 0) (hsize : |k| < (d : ℤ)) :
    ((((2 : ℤ) ^ shift * k : ℤ) : ZMod q)) ≠ 0 := by
  intro h
  have hdvd : (d : ℤ) ∣ (2 : ℤ) ^ shift * k :=
    (Int.natCast_dvd_natCast.mpr hd).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have habs : d ∣ (2 : ℕ) ^ shift * k.natAbs := by
    have htwo : (2 : ℤ).natAbs = 2 := by decide
    simpa only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, htwo] using
      Int.natAbs_dvd_natAbs.mpr hdvd
  have hkabs : d ∣ k.natAbs := (hodd.coprime_two_right.pow_right shift).dvd_of_dvd_mul_left habs
  exact hk (Int.eq_zero_of_abs_lt_dvd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hkabs)) hsize)

/-- An odd divisor of the grid size gives the same exponential tail bound for
every shifted block of doubling cosines whose unshifted degree is smaller. -/
theorem grid_shifted_large_cos_count (q d m shift : ℕ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (hgap : (2 : ℤ) ^ m - 1 < (d : ℤ)) :
    (((univ.filter fun a : ZMod q =>
      (m : ℝ) / 4 ≤ ∑ j ∈ range m,
        Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ (shift + j) / (q : ℝ))).card : ℕ) : ℝ)
      ≤ (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  apply grid_large_cos_count_of_mean q m _ (fun _ _ => Real.neg_one_le_cos _)
    (fun _ _ => Real.cos_le_one _)
  have hsum := cosine_product_sum_of_frequency_gap q ((2 : ℤ) ^ shift) (1 / 8) m d
    (shifted_frequency_ne_zero q d shift hd hodd) hgap
  simpa [Int.cast_pow, Int.cast_ofNat, ← pow_add, div_eq_mul_inv, mul_comm] using hsum

private theorem sum_range_blocks (f : ℕ → ℝ) (m k : ℕ) :
    (∑ j ∈ range (k * m), f j) = ∑ b ∈ range k, ∑ j ∈ range m, f (b * m + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The full orbit count, with the size of the final incomplete block controlled by
8m ≤ L. The odd divisor d controls the frequency gap in every full block. -/
theorem grid_full_orbit_large_cos_count (q d L m shift : ℕ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (hgap : (2 : ℤ) ^ m - 1 < (d : ℤ))
    (hblockLen : 8 * m ≤ L) :
    (((univ.filter fun a : ZMod q =>
      (49 / 100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L,
        Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ (shift + j) / (q : ℝ))).card : ℕ) : ℝ)
      ≤ 8 * (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
  classical
  let c (a : ZMod q) (j : ℕ) :=
    Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ (shift + j) / (q : ℝ))
  let good := univ.filter fun a : ZMod q =>
    (49 / 100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L, c a j
  change (good.card : ℝ) ≤ 8 * (q : ℝ) * Real.exp (-(m : ℝ) / 64)
  by_cases hm0 : m = 0
  · have hcard : good.card ≤ q := by
      simpa [ZMod.card] using card_le_card (subset_univ good)
    have hcard' : (good.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard
    rw [hm0]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  let k := L / m
  let tail := L % m
  have hlength : k * m + tail = L := by
    simpa [k, tail, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div L m
  have hlength' : (k : ℝ) * (m : ℝ) + (tail : ℝ) = (L : ℝ) := by exact_mod_cast hlength
  have htail : (8 : ℝ) * (tail : ℝ) ≤ (L : ℝ) := by
    have htail_lt : tail < m := Nat.mod_lt _ hm
    have : 8 * tail ≤ L := by omega
    exact_mod_cast this
  have hk : 0 < (k : ℝ) := by
    exact_mod_cast Nat.div_pos (show m ≤ L by omega) hm
  let mark (a : ZMod q) (b : ℕ) : ℝ :=
    if (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a (b * m + j) then 1 else 0
  have hmark (a : ZMod q) (b : ℕ) : 0 ≤ mark a b := by
    unfold mark
    split <;> norm_num
  have hblock (a : ZMod q) (b : ℕ) :
      (∑ j ∈ range m, c a (b * m + j)) ≤ (m : ℝ) / 4 + (3 * (m : ℝ) / 4) * mark a b := by
    unfold mark
    split
    · calc
        _ ≤ ∑ _j ∈ range m, (1 : ℝ) := sum_le_sum fun _j _ => Real.cos_le_one _
        _ = _ := by simp; ring
    · rename_i h
      simp only [mul_zero, add_zero]
      exact le_of_lt (lt_of_not_ge h)
  have hweight (a : ZMod q) (ha : a ∈ good) : (k : ℝ) / 8 ≤ ∑ b ∈ range k, mark a b := by
    have hres := (mem_filter.mp ha).2
    have htail_sum : (∑ j ∈ range tail, c a (k * m + j)) ≤ (tail : ℝ) := by
      calc
        _ ≤ ∑ _j ∈ range tail, (1 : ℝ) := sum_le_sum fun _j _ => Real.cos_le_one _
        _ = _ := by simp
    have hmain_sum : (∑ b ∈ range k, ∑ j ∈ range m, c a (b * m + j)) ≤
        (k : ℝ) * (m : ℝ) / 4 + (3 * (m : ℝ) / 4) * (∑ b ∈ range k, mark a b) := by
      calc
        _ ≤ ∑ b ∈ range k, ((m : ℝ) / 4 + (3 * (m : ℝ) / 4) * mark a b) :=
          sum_le_sum fun b _ => hblock a b
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
    have hwhole : (49 / 100 : ℝ) * (L : ℝ) ≤
        (k : ℝ) * (m : ℝ) / 4 + (3 * (m : ℝ) / 4) * (∑ b ∈ range k, mark a b) + tail := by
      rw [← hlength, sum_range_add, sum_range_blocks] at hres
      have hres' : (49 / 100 : ℝ) * (L : ℝ) ≤
          (∑ b ∈ range k, ∑ j ∈ range m, c a (b * m + j)) +
            (∑ j ∈ range tail, c a (k * m + j)) := by simpa only [hlength] using hres
      exact hres'.trans (add_le_add hmain_sum htail_sum)
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    apply le_of_mul_le_mul_left _ hm'
    nlinarith only [hwhole, hlength', htail, Nat.cast_nonneg (α := ℝ) L]
  have hcolumn (b : ℕ) : (∑ a : ZMod q, mark a b) ≤
      (q : ℝ) * Real.exp (-(m : ℝ) / 64) := by
    calc
      _ = ((univ.filter fun a : ZMod q =>
          (m : ℝ) / 4 ≤ ∑ j ∈ range m, c a (b * m + j)).card : ℝ) := by
        simp only [mark, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        simpa only [c, Nat.add_assoc] using
          grid_shifted_large_cos_count q d m (shift + b * m) hd hodd hgap
  have hmass : (k : ℝ) / 8 * (good.card : ℝ) ≤
      (k : ℝ) * ((q : ℝ) * Real.exp (-(m : ℝ) / 64)) := calc
    _ = ∑ a ∈ good, (k : ℝ) / 8 := by simp [mul_comm]
    _ ≤ ∑ a ∈ good, ∑ b ∈ range k, mark a b := sum_le_sum hweight
    _ ≤ ∑ a : ZMod q, ∑ b ∈ range k, mark a b := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ good)
      exact fun a _ _ => sum_nonneg fun b _ => hmark a b
    _ = ∑ b ∈ range k, ∑ a : ZMod q, mark a b := sum_comm
    _ ≤ ∑ _b ∈ range k, (q : ℝ) * Real.exp (-(m : ℝ) / 64) :=
      sum_le_sum fun b _ => hcolumn b
    _ = _ := by simp
  apply le_of_mul_le_mul_left _ hk
  calc
    (k : ℝ) * (good.card : ℝ) = 8 * ((k : ℝ) / 8 * (good.card : ℝ)) := by ring
    _ ≤ 8 * ((k : ℝ) * ((q : ℝ) * Real.exp (-(m : ℝ) / 64))) :=
      mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = _ := by ring

/-- Taking the block size to be one tenth of the binary logarithm of the
odd divisor gives a fixed power saving uniformly in the orbit shift. -/
theorem grid_full_orbit_power_count (q d L shift : ℕ) [NeZero q]
    (hd : d ∣ q) (hodd : Odd d) (hblockLen : 8 * (Nat.log 2 d / 10) ≤ L) :
    (((univ.filter fun a : ZMod q =>
      (49 / 100 : ℝ) * (L : ℝ) ≤ ∑ j ∈ range L,
        Real.cos (2 * Real.pi * (a.val : ℝ) * (2 : ℝ) ^ (shift + j) / (q : ℝ))).card : ℕ) : ℝ)
      ≤ 8 * Real.exp (1 / 64) * (q : ℝ) * (d : ℝ) ^ (-(1 / (640 * Real.log 2))) := by
  let m := Nat.log 2 d / 10
  have hdpos : 0 < d := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hdpos' : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hg : (2 : ℤ) ^ m - 1 < (d : ℤ) := by
    have hnat : (2 : ℕ) ^ m ≤ d :=
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans
        (Nat.pow_log_le_self 2 hdpos.ne')
    have hint : (2 : ℤ) ^ m ≤ (d : ℤ) := by exact_mod_cast hnat
    omega
  have hlog : Real.log (d : ℝ) ≤ 10 * ((m : ℝ) + 1) * Real.log 2 := by
    have hexponent : Nat.log 2 d + 1 ≤ 10 * (m + 1) := by
      dsimp [m]
      omega
    have hnat : d ≤ (2 : ℕ) ^ (10 * (m + 1)) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) d).le.trans
        (Nat.pow_le_pow_right (by decide) hexponent)
    have hreal : (d : ℝ) ≤ (2 : ℝ) ^ (10 * (m + 1)) := by exact_mod_cast hnat
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      Real.log_le_log hdpos' hreal
  have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hdecay : Real.exp (-(m : ℝ) / 64) ≤
      Real.exp (1 / 64) * (d : ℝ) ^ (-(1 / (640 * Real.log 2))) := by
    rw [Real.rpow_def_of_pos hdpos', ← Real.exp_add, Real.exp_le_exp]
    have hratio : Real.log (d : ℝ) / (640 * Real.log 2) ≤ ((m : ℝ) + 1) / 64 := by
      rw [div_le_iff₀ (show 0 < 640 * Real.log 2 by positivity)]
      nlinarith only [hlog]
    rw [show Real.log (d : ℝ) * -(1 / (640 * Real.log 2)) =
      -(Real.log (d : ℝ) / (640 * Real.log 2)) by ring]
    linarith only [hratio]
  calc
    _ ≤ 8 * (q : ℝ) * Real.exp (-(m : ℝ) / 64) :=
      grid_full_orbit_large_cos_count q d L m shift hd hodd hg hblockLen
    _ ≤ 8 * (q : ℝ) * (Real.exp (1 / 64) * (d : ℝ) ^ (-(1 / (640 * Real.log 2)))) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = _ := by ring

end PacketRationalGrid

end

section

namespace PacketPrincipal

open Finset Filter MeasureTheory
open scoped BigOperators

def poleOddPart (q : ℕ) : ℕ := q / 2^(q.factorization 2)

theorem poleOddPart_dvd (q : ℕ) : poleOddPart q ∣ q := Nat.ordCompl_dvd q 2

theorem poleOddPart_odd {q : ℕ} (hq : 0 < q) : Odd (poleOddPart q) :=
  Nat.coprime_two_right.mp (Nat.coprime_ordCompl Nat.prime_two hq.ne').symm

noncomputable def resonantNarrowNumerators (n P L q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (q+1)).filter (fun a => a.Coprime q ∧
    ∃ t ∈ Set.Icc (0:ℝ) 1, t ∈ poleOwnedArc n P q a ∧ t ∈ polePacketBand L)

theorem mem_resonantNarrowNumerators {n P L q a : ℕ} :
    a ∈ resonantNarrowNumerators n P L q ↔
      a ≤ q ∧ a.Coprime q ∧
        ∃ t ∈ Set.Icc (0:ℝ) 1, t ∈ poleOwnedArc n P q a ∧ t ∈ polePacketBand L := by
  simp only [resonantNarrowNumerators, Finset.mem_filter, Finset.mem_range]
  exact and_congr_left' Nat.lt_succ_iff

theorem reduced_numerator_card_le_riesz (q L : ℕ) (hq : 1 < q) (s : Finset ℕ)
    (hs : ∀ a ∈ s, a ≤ q ∧ a.Coprime q ∧
      (49/100:ℝ)*(L:ℝ) ≤ cosinePacket L ((a:ℝ)/q))
    (hblock : 8*(Nat.log 2 (poleOddPart q)/10) ≤ L) :
    (s.card : ℝ) ≤ oddGridConstant*(q:ℝ)*(poleOddPart q:ℝ)^(-oddGridExponent) := by
  classical
  let _ : NeZero q := ⟨by omega⟩
  let A := Finset.univ.filter (fun a : ZMod q =>
    (49/100:ℝ)*(L:ℝ) ≤ ∑ j ∈ Finset.range L,
      Real.cos (2*Real.pi*(a.val:ℝ)*(2:ℝ)^(1+j)/(q:ℝ)))
  have halt (a : ℕ) (ha : a ∈ s) : a < q := by
    obtain ⟨hle,hcop,_⟩ := hs a ha
    by_contra! hge
    have h : a = q := by omega
    subst a
    have hq1 : q = 1 := by simpa only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] using hcop
    omega
  have hcard : s.card ≤ A.card := by
    apply card_le_card_of_injOn (fun a : ℕ => (a : ZMod q))
    · intro a ha
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt (halt a ha)]
      apply (hs a ha).2.2.trans_eq
      unfold cosinePacket cosineWave
      apply sum_congr rfl
      intro j _
      apply congrArg Real.cos
      rw [Nat.add_comm 1 j]
      ring
    · intro a ha b hb hab
      have he := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt (halt a ha), ZMod.val_natCast_of_lt (halt b hb)] at he
      exact he
  apply (Nat.cast_le.mpr hcard : (s.card:ℝ) ≤ A.card).trans
  exact PacketRationalGrid.grid_full_orbit_power_count q (poleOddPart q) L 1
    (poleOddPart_dvd q) (poleOddPart_odd (by omega)) hblock

theorem poleCutoff_sq_le (n : ℕ) : poleCutoff n ^ 2 ≤ n := by
  have hp : (poleCutoff n:ℝ) ≤ (n:ℝ)^(2/7:ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases hn : n = 0
  · subst n
    simp [poleCutoff, Real.zero_rpow (by norm_num : (2/7:ℝ) ≠ 0)]
  · have hR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hsqrt : (poleCutoff n:ℝ) ≤ Real.sqrt (n:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact hp.trans (Real.rpow_le_rpow_of_exponent_le hR (by norm_num))
    have hsq := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hsqrt
    exact_mod_cast hsq

theorem oddPart_blockLength_le {n q : ℕ} (hq : 0 < q) (hP : q ≤ poleCutoff n) :
    8*(Nat.log 2 (poleOddPart q)/10) ≤ poleLength n := by
  have hs : q^2 ≤ n := (Nat.pow_le_pow_left hP _).trans (poleCutoff_sq_le n)
  have hlogQ : 2 * Nat.log 2 q ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [Nat.mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hq.ne') _).trans hs
  have hlogD : Nat.log 2 (poleOddPart q) ≤ Nat.log 2 q :=
    Nat.log_mono_right (Nat.le_of_dvd hq (poleOddPart_dvd q))
  have hL : Nat.log 2 n / 2 ≤ poleLength n := le_max_right ..
  omega

theorem resonantNarrowNumerators_center (n P L q : ℕ) (hL : 0 < L)
    (hvar : ∀ a : ℕ, ∀ t ∈ poleOwnedArc n P q a,
      |cosinePacket L ((a:ℝ)/q)-cosinePacket L t| ≤ (1/10000:ℝ)) :
    ∀ a ∈ resonantNarrowNumerators n P L q,
      a ≤ q ∧ a.Coprime q ∧ (49/100:ℝ)*(L:ℝ) ≤ cosinePacket L ((a:ℝ)/q) := by
  intro a ha
  obtain ⟨haq,hc,t,ht01,htarc,htband⟩ := mem_resonantNarrowNumerators.mp ha
  have hLR : (0:ℝ) < L := by exact_mod_cast hL
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hlarge : (1/2:ℝ) < cosinePacket L t / (L:ℝ) := htband
  have hlarge' := (lt_div_iff₀ hLR).mp hlarge
  have hv := hvar a t htarc
  have habs := neg_abs_le (cosinePacket L ((a:ℝ)/q)-cosinePacket L t)
  exact ⟨haq,hc,by linarith only [hlarge',hv,habs,hL1]⟩

theorem resonantNarrowNumerators_card_le (n q : ℕ) (hq : 1 < q) (hP : q ≤ poleCutoff n)
    (hvar : ∀ a : ℕ, ∀ t ∈ poleOwnedArc n (poleCutoff n) q a,
      |cosinePacket (poleLength n) ((a:ℝ)/q)-cosinePacket (poleLength n) t| ≤ 1/10000) :
    ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) ≤
      oddGridConstant*(q:ℝ)*(poleOddPart q:ℝ)^(-oddGridExponent) :=
  reduced_numerator_card_le_riesz q (poleLength n) hq _
    (resonantNarrowNumerators_center n (poleCutoff n) (poleLength n) q (poleLength_pos n) hvar)
    (oddPart_blockLength_le (by omega) hP)

noncomputable def largeOddConductorMultiples (n B r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (poleCutoff n)).filter (fun q => r ∣ q ∧ poleLog n ^ B < poleOddPart q)

theorem mem_largeOddConductorMultiples {n B r q : ℕ} :
    q ∈ largeOddConductorMultiples n B r ↔
      0 < q ∧ q ≤ poleCutoff n ∧ r ∣ q ∧ poleLog n ^ B < poleOddPart q := by
  simp only [largeOddConductorMultiples, Finset.mem_filter, Finset.mem_Icc]
  omega

theorem resonant_large_odd_conductor_weight (n B r : ℕ) (hr : 0 < r)
    (hvar : ∀ q a : ℕ, 0 < q → ∀ t ∈ poleOwnedArc n (poleCutoff n) q a,
      |cosinePacket (poleLength n) ((a:ℝ)/q)-cosinePacket (poleLength n) t| ≤ 1/10000) :
    (∑ q ∈ largeOddConductorMultiples n B r,
      ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
        (r:ℝ)/(q.totient:ℝ)^2) ≤
      oddGridConstant * (poleLog n:ℝ)^(-((B:ℝ)*oddGridExponent)) *
      (((Nat.log 2 (poleCutoff n):ℝ)+1)^2*((Nat.log 2 (poleCutoff n):ℝ)+2)) := by
  let S := largeOddConductorMultiples n B r
  let V := fun q => ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ)
  let C := oddGridConstant * (poleLog n:ℝ)^(-((B:ℝ)*oddGridExponent))
  have hC : 0 ≤ C := mul_nonneg oddGridConstant_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine weighted_rational_grid_le hr S ?_ V C hC ?_
  · intro q hq
    obtain ⟨hq₀,hqP,hrq,_⟩ := mem_largeOddConductorMultiples.mp hq
    exact ⟨hq₀,hqP,hrq⟩
  · intro q hq
    obtain ⟨hq₀,hqP,_,hodd⟩ := mem_largeOddConductorMultiples.mp hq
    have huB : 1 ≤ poleLog n ^ B := Nat.one_le_pow _ _ (poleLog_pos n)
    have hq' : 1 < q := (huB.trans_lt hodd).trans_le (Nat.le_of_dvd hq₀ (poleOddPart_dvd q))
    have hriesz := resonantNarrowNumerators_card_le n q hq' hqP (fun a => hvar q a hq₀)
    calc
      V q ≤ _ := hriesz
      _ ≤ (oddGridConstant*(q:ℝ)) * (poleLog n:ℝ)^(-((B:ℝ)*oddGridExponent)) :=
        mul_le_mul_of_nonneg_left (oddGrid_decay_le (poleLog_pos n) hodd)
          (mul_nonneg oddGridConstant_pos.le (Nat.cast_nonneg _))
      _ = C*(q:ℝ) := by dsimp only [C]; ring

theorem resonant_large_odd_conductor_log_power (n B r A : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hB : 640*(A+3) ≤ B)
    (hvar : ∀ q a : ℕ, 0 < q → ∀ t ∈ poleOwnedArc n (poleCutoff n) q a,
      |cosinePacket (poleLength n) ((a:ℝ)/q)-cosinePacket (poleLength n) t| ≤ 1/10000) :
    (∑ q ∈ largeOddConductorMultiples n B r,
      ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
        (r:ℝ)/(q.totient:ℝ)^2) ≤
      27 * oddGridConstant / (poleLog n:ℝ)^A := by
  let S := largeOddConductorMultiples n B r
  let V := fun q => ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ)
  let u := poleLog n
  let C := oddGridConstant / (u:ℝ)^(A+3)
  have hC : 0 ≤ C := div_nonneg oddGridConstant_pos.le (by positivity)
  have hprelim : (∑ q ∈ S, V q * (r:ℝ)/(q.totient:ℝ)^2) ≤
      C * (((Nat.log 2 (poleCutoff n):ℝ)+1)^2*((Nat.log 2 (poleCutoff n):ℝ)+2)) := by
    refine weighted_rational_grid_le hr S ?_ V C hC ?_
    · intro q hq
      obtain ⟨hq₀,hqP,hrq,_⟩ := mem_largeOddConductorMultiples.mp hq
      exact ⟨hq₀,hqP,hrq⟩
    · intro q hq
      obtain ⟨hq₀,hqP,_,hodd⟩ := mem_largeOddConductorMultiples.mp hq
      have huB : 1 ≤ u ^ B := Nat.one_le_pow _ _ (poleLog_pos n)
      have hq' : 1 < q := (huB.trans_lt hodd).trans_le (Nat.le_of_dvd hq₀ (poleOddPart_dvd q))
      have hriesz := resonantNarrowNumerators_card_le n q hq' hqP (fun a => hvar q a hq₀)
      calc
        V q ≤ _ := hriesz
        _ ≤ (oddGridConstant*(q:ℝ)) * (1/(u:ℝ)^(A+3)) :=
          mul_le_mul_of_nonneg_left (oddGrid_decay_le_inv_nat_pow (poleLog_pos n) hodd hB)
            (mul_nonneg oddGridConstant_pos.le (Nat.cast_nonneg _))
        _ = C*(q:ℝ) := by dsimp only [C]; ring
  have hlog : (Nat.log 2 (poleCutoff n):ℝ) ≤ (u:ℝ) := by
    exact_mod_cast Nat.log_mono_right ((poleCutoff_le n hn).trans (Nat.le_add_right n 2))
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast poleLog_pos n
  have huR : (0:ℝ) < u := by positivity
  apply hprelim.trans
  calc
    _ ≤ C*((3*(u:ℝ))^2 * (3*(u:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [hlog,hu1]) 2)
        (by linarith only [hlog,hu1]) (by positivity) (by positivity)
    _ = _ := by
      change C*((3*(u:ℝ))^2 * (3*(u:ℝ))) = 27*oddGridConstant/(u:ℝ)^A
      dsimp only [C]
      rw [pow_add]
      field_simp
      ring

theorem eventually_resonant_large_odd_conductor_weight :
    ∀ᶠ n : ℕ in atTop, ∀ A B r : ℕ, 0 < r → 640*(A+3) ≤ B →
      (∑ q ∈ largeOddConductorMultiples n B r,
        ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
          (r:ℝ)/(q.totient:ℝ)^2) ≤
        27 * oddGridConstant / (poleLog n:ℝ)^A := by
  filter_upwards [eventually_ge_atTop 1, pole_ownedArc_targets] with n hn htarget A B r hr hB
  exact resonant_large_odd_conductor_log_power n B r A hn hr hB
    (fun q a hq t ht => (htarget q a hq t ht).2)

theorem integral_zero_of_inactive_resonant_arc (n P L q a : ℕ) (haq : a ≤ q)
    (hc : a.Coprime q) (hinactive : a ∉ resonantNarrowNumerators n P L q) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, (poleOwnedArc n P q a ∩ polePacketBand L).indicator f t) = 0 := by
  calc
    _ = ∫ _t in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      apply Set.indicator_of_notMem
      intro h
      exact hinactive (mem_resonantNarrowNumerators.mpr ⟨haq,hc,t,ht,h⟩)
    _ = 0 := intervalIntegral.integral_zero

theorem resonant_large_odd_sum_of_domination (n B r : ℕ) (term : ℕ → ℕ → ℝ) (M : ℝ)
    (hzero : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        a ∉ resonantNarrowNumerators n (poleCutoff n) (poleLength n) q → term q a = 0)
    (hbound : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ resonantNarrowNumerators n (poleCutoff n) (poleLength n) q,
        term q a ≤ M*((r:ℝ)/(q.totient:ℝ)^2)) :
    (∑ q ∈ largeOddConductorMultiples n B r,
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q), term q a) ≤
      M*(∑ q ∈ largeOddConductorMultiples n B r,
        ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
          (r:ℝ)/(q.totient:ℝ)^2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  let R := resonantNarrowNumerators n (poleCutoff n) (poleLength n) q
  let A := (Finset.range (q+1)).filter (fun a => a.Coprime q)
  have hsub : R ⊆ A := by
    intro a ha
    obtain ⟨haq,hc,_⟩ := mem_resonantNarrowNumerators.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩
  have heq := sum_subset hsub (fun a ha hna => hzero q hq a ha hna)
  change (∑ a ∈ A, term q a) ≤ M*((R.card:ℝ)*(r:ℝ)/(q.totient:ℝ)^2)
  rw [← heq]
  calc
    _ ≤ ∑ _a ∈ R, M*((r:ℝ)/(q.totient:ℝ)^2) := sum_le_sum (hbound q hq)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem interval_resonant_large_odd_of_domination (n B r : ℕ)
    (f : ℕ → ℕ → ℝ → ℝ) (M : ℝ)
    (hint : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        IntervalIntegrable
          ((poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)).indicator (f q a))
          volume 0 1)
    (hbound : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ resonantNarrowNumerators n (poleCutoff n) (poleLength n) q,
        (∫ t in (0:ℝ)..1,
          (poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)).indicator
            (f q a) t) ≤ M*((r:ℝ)/(q.totient:ℝ)^2)) :
    (∫ t in (0:ℝ)..1, ∑ q ∈ largeOddConductorMultiples n B r,
      ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        (poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)).indicator
          (f q a) t) ≤
      M*(∑ q ∈ largeOddConductorMultiples n B r,
        ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
          (r:ℝ)/(q.totient:ℝ)^2) := by
  let G (q a : ℕ) := (poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)).indicator
    (f q a)
  let R (q : ℕ) := (Finset.range (q+1)).filter (fun a => a.Coprime q)
  change (∫ t in (0:ℝ)..1, ∑ q ∈ largeOddConductorMultiples n B r,
    ∑ a ∈ R q, G q a t) ≤ _
  have hInt (q : ℕ) (hq : q ∈ largeOddConductorMultiples n B r) :
      IntervalIntegrable (fun t => ∑ a ∈ R q, G q a t) volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (R q) (hint q hq)
  rw [intervalIntegral.integral_finsetSum hInt]
  have hEq : (∑ q ∈ largeOddConductorMultiples n B r, ∫ t in (0:ℝ)..1,
      ∑ a ∈ R q, G q a t) =
      ∑ q ∈ largeOddConductorMultiples n B r, ∑ a ∈ R q, ∫ t in (0:ℝ)..1, G q a t := by
    apply sum_congr rfl
    intro q hq
    exact intervalIntegral.integral_finsetSum (hint q hq)
  rw [hEq]
  apply resonant_large_odd_sum_of_domination n B r (fun q a => ∫ t in (0:ℝ)..1, G q a t) M
  · intro q hq a ha hna
    obtain ⟨ha', hc⟩ := mem_filter.mp ha
    exact integral_zero_of_inactive_resonant_arc n (poleCutoff n) (poleLength n) q a
      (Nat.lt_succ_iff.mp (mem_range.mp ha')) hc hna _
  · exact hbound

end PacketPrincipal

end

section

namespace PacketPrincipal

open Finset Filter MeasureTheory
open scoped BigOperators Topology

noncomputable def largeOddDenominators (n B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (poleCutoff n)).filter (fun q => poleLog n ^ B < poleOddPart q)

noncomputable def ownedResonantBand (n q a : ℕ) : Set ℝ :=
  poleOwnedArc n (poleCutoff n) q a ∩ polePacketBand (poleLength n)

theorem ownedResonantBand_measurable (n q a : ℕ) : MeasurableSet (ownedResonantBand n q a) := by
  have hArc : MeasurableSet (poleOwnedArc n (poleCutoff n) q a) :=
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hPacket : Continuous (fun t => cosinePacket (poleLength n) t / (poleLength n : ℝ)) :=
    (cosinePacket_continuous _).div_const _
  exact hArc.inter (isOpen_lt continuous_const hPacket).measurableSet

theorem largeOddConductorMultiples_eq_filter (n B r : ℕ) :
    largeOddConductorMultiples n B r = (largeOddDenominators n B).filter (fun q => r ∣ q) := by
  ext q
  simp only [largeOddConductorMultiples, largeOddDenominators, mem_filter]
  tauto

noncomputable def weightedWindowEnergy (n B : ℕ) (coefficient : ℕ → ℕ → ℂ)
    (window : ℝ → ℂ) : ℝ :=
  ∫ t in (0:ℝ)..1, ∑ q ∈ largeOddDenominators n B,
    ∑ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
      (ownedResonantBand n q a).indicator
        (fun u => ‖coefficient q a * window (u-(a:ℝ)/q)‖^2) t

theorem masked_translated_window_const_mul (mask : Set ℝ) (window : ℝ → ℂ) (c : ℝ)
    (z : ℂ) :
    (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖z * window (u-c)‖^2) t) =
      ‖z‖^2 * (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖window (u-c)‖^2) t) := by
  have hpoint (t : ℝ) : mask.indicator (fun u => ‖z * window (u-c)‖^2) t =
      ‖z‖^2 * mask.indicator (fun u => ‖window (u-c)‖^2) t := by
    by_cases ht : t ∈ mask
    · simp only [Set.indicator_of_mem ht, norm_mul, mul_pow]
    · simp only [Set.indicator_of_notMem ht, mul_zero]
  simp_rw [hpoint]
  exact intervalIntegral.integral_const_mul ..

theorem weightedWindowEnergy_le_conductor_count (n B r : ℕ)
    (coefficient : ℕ → ℕ → ℂ) (window : ℝ → ℂ) (E : ℝ)
    (hContinuous : Continuous window) (hE : 0 ≤ E)
    (hMasked : ∀ (c : ℝ) (mask : Set ℝ), MeasurableSet mask →
      (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖window (u-c)‖^2) t) ≤ E)
    (hZero : ∀ q ∈ largeOddDenominators n B,
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        ¬r ∣ q → coefficient q a = 0)
    (hCoeff : ∀ q ∈ largeOddConductorMultiples n B r,
      ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
        ‖coefficient q a‖^2 ≤ (r:ℝ)/(q.totient:ℝ)^2) :
    weightedWindowEnergy n B coefficient window ≤
      E * (∑ q ∈ largeOddConductorMultiples n B r,
        ((resonantNarrowNumerators n (poleCutoff n) (poleLength n) q).card:ℝ) *
          (r:ℝ)/(q.totient:ℝ)^2) := by
  let f (q a : ℕ) (t : ℝ) := ‖coefficient q a * window (t-(a:ℝ)/q)‖^2
  let N (q : ℕ) := (Finset.range (q+1)).filter (fun a => a.Coprime q)
  let W (q a : ℕ) := (ownedResonantBand n q a).indicator (f q a)
  have hFilter (t : ℝ) :
      (∑ q ∈ largeOddDenominators n B, ∑ a ∈ N q, W q a t) =
        ∑ q ∈ largeOddConductorMultiples n B r, ∑ a ∈ N q, W q a t := by
    rw [largeOddConductorMultiples_eq_filter, sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hrq : r ∣ q
    · rw [ite_eq_left hrq]
    · rw [ite_eq_right hrq]
      apply sum_eq_zero
      intro a ha
      have hz := hZero q hq a ha hrq
      change (ownedResonantBand n q a).indicator (f q a) t = 0
      by_cases ht : t ∈ ownedResonantBand n q a
      · simp only [Set.indicator_of_mem ht, f, hz, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      · exact Set.indicator_of_notMem ht _
  change (∫ t in (0:ℝ)..1, ∑ q ∈ largeOddDenominators n B, ∑ a ∈ N q, W q a t) ≤ _
  simp_rw [hFilter]
  apply interval_resonant_large_odd_of_domination n B r f E
  · intro q _ a _
    have hf : Continuous (f q a) := by
      dsimp [f]
      fun_prop
    have hi := hf.intervalIntegrable (μ := volume) (0:ℝ) 1
    exact ⟨hi.1.indicator (ownedResonantBand_measurable ..),
      hi.2.indicator (ownedResonantBand_measurable ..)⟩
  · intro q hq a ha
    obtain ⟨haq,hcop,_⟩ := mem_resonantNarrowNumerators.mp ha
    have hn : a ∈ N q := mem_filter.mpr ⟨mem_range.mpr (by omega),hcop⟩
    have hC := hCoeff q hq a hn
    let mask := ownedResonantBand n q a
    change (∫ t in (0:ℝ)..1, mask.indicator (f q a) t) ≤ _
    calc
      _ = ‖coefficient q a‖^2 *
          (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖window (u-(a:ℝ)/q)‖^2) t) :=
        masked_translated_window_const_mul mask window _ _
      _ ≤ ‖coefficient q a‖^2 * E :=
        mul_le_mul_of_nonneg_left (hMasked _ mask (ownedResonantBand_measurable ..)) (sq_nonneg _)
      _ ≤ ((r:ℝ)/(q.totient:ℝ)^2) * E := mul_le_mul_of_nonneg_right hC hE
      _ = _ := mul_comm ..

theorem inv_poleLog_pow_le_real_log_pow {n : ℕ} (hn : 2 ≤ n) (A : ℕ) :
    1/(poleLog n:ℝ)^A ≤ (2:ℝ)^A/(1+Real.log (n:ℝ))^A := by
  have hu : (0:ℝ) < poleLog n := Nat.cast_pos.mpr (poleLog_pos n)
  have hlog : 0 < 1+Real.log (n:ℝ) := by
    have hlog0 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    linarith only [hlog0]
  apply (div_le_div_iff₀ (pow_pos hu _) (pow_pos hlog _)).2
  rw [one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hlog.le (pole_log_comparison hn) _

theorem eventually_weightedWindowEnergy_le_real_log :
    ∀ᶠ n : ℕ in atTop, ∀ A B r : ℕ, 0 < r → 640*(A+3) ≤ B →
      ∀ (coefficient : ℕ → ℕ → ℂ) (window : ℝ → ℂ) (E : ℝ),
      Continuous window → 0 ≤ E →
      (∀ (c : ℝ) (mask : Set ℝ), MeasurableSet mask →
        (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖window (u-c)‖^2) t) ≤ E) →
      (∀ q ∈ largeOddDenominators n B,
        ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
          ¬r ∣ q → coefficient q a = 0) →
      (∀ q ∈ largeOddConductorMultiples n B r,
        ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
          ‖coefficient q a‖^2 ≤ (r:ℝ)/(q.totient:ℝ)^2) →
      weightedWindowEnergy n B coefficient window ≤
        (27*oddGridConstant*(2:ℝ)^A) * E / (1+Real.log (n:ℝ))^A := by
  filter_upwards [eventually_ge_atTop 2, eventually_resonant_large_odd_conductor_weight]
    with n hn hGrid A B r hr hB coefficient window E hContinuous hE hMasked hZero hCoeff
  have hweights := hGrid A B r hr hB
  have hCoeffEnergy := weightedWindowEnergy_le_conductor_count n B r coefficient window E
    hContinuous hE hMasked hZero hCoeff
  apply hCoeffEnergy.trans
  calc
    _ ≤ E*(27*oddGridConstant/(poleLog n:ℝ)^A) := mul_le_mul_of_nonneg_left hweights hE
    _ = (E*(27*oddGridConstant)) * (1/(poleLog n:ℝ)^A) := by ring
    _ ≤ (E*(27*oddGridConstant)) * ((2:ℝ)^A/(1+Real.log (n:ℝ))^A) :=
      mul_le_mul_of_nonneg_left (inv_poleLog_pow_le_real_log_pow hn A)
        (mul_nonneg hE (mul_nonneg (by norm_num) oddGridConstant_pos.le))
    _ = _ := by ring

end PacketPrincipal

end

section

namespace PacketWindowPlancherel

open Complex MeasureTheory FourierTransform Set
open scoped SchwartzMap FourierTransform ContDiff ComplexInnerProductSpace

-- The ordinary Fourier integral and the L² transform agree by smooth testing.
-- This argument is adapted from ShortProgressionsMeanTheta.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a1e65c48/lean/Conjectures/Goldbach/ShortProgressionsMeanTheta.lean

private theorem test_fourier_swap {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 f) x • g x) = ∫ x, f x • (𝓕 g) x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf g.integrable

private theorem ae_eq_of_schwartz_test {u v : ℝ → ℂ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * u x) = ∫ x, φ x * v x) :
    u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro g hg hgc
  let φ := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  simp only [RCLike.real_smul_eq_coe_mul]
  exact h φ

private theorem lp_test (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 φ) x • v x) = ∫ x, φ x • (𝓕 v) x := calc
  _ = Lp.toTemperedDistribution v (𝓕 φ) := (Lp.toTemperedDistribution_apply ..).symm
  _ = (𝓕 (Lp.toTemperedDistribution v)) φ := rfl
  _ = Lp.toTemperedDistribution (𝓕 v) φ := by rw [Lp.fourier_toTemperedDistribution_eq]
  _ = _ := Lp.toTemperedDistribution_apply ..

private theorem fourier_agrees {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let v := h₂.toLp f
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_schwartz_test hc.locallyIntegrable
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num))
  intro φ
  have A := test_fourier_swap (f := f) h₁ φ
  have B := lp_test v φ
  simp only [smul_eq_mul] at A B
  have C : (∫ x : ℝ, f x * (𝓕 φ) x) = ∫ x : ℝ, (𝓕 φ) x * v x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change f x * (𝓕 φ) x = (𝓕 φ) x * (h₂.toLp f) x
    rw [hx, mul_comm]
  have D : (∫ x : ℝ, φ x * (𝓕 f) x) = ∫ x : ℝ, (𝓕 f) x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm ..)
  exact D.trans (A.trans (C.trans B))

private theorem lp_energy (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x‖^2 = ‖f‖^2 := by
  conv_rhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (f x))

theorem box_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let v := h₂.toLp f
  have he := fourier_agrees h₁ h₂
  have hae : (fun ξ => ‖𝓕 f ξ‖^2) =ᵐ[volume] (fun ξ => ‖(𝓕 v) ξ‖^2) := by
    filter_upwards [he] with ξ h using congrArg (fun z : ℂ => ‖z‖^2) h
  refine ⟨((Lp.memLp (𝓕 v)).norm.integrable_sq).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, lp_energy, Lp.norm_fourier_eq, ← lp_energy]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x h using congrArg (fun z : ℂ => ‖z‖^2) h


theorem compact_window_energy_le {f : ℝ → ℂ} {a b B : ℝ}
    (hab : a ≤ b)
    (hContinuous : ContinuousOn f (Icc a b))
    (hSupport : ∀ t ∉ Icc a b, f t = 0)
    (hBound : ∀ t ∈ Icc a b, ‖f t‖ ≤ B) :
    Integrable (fun ξ : ℝ => ‖𝓕 f ξ‖ ^ 2) ∧
      (∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2) ≤ (b - a) * B ^ 2 := by
  have hCut : (Icc a b).indicator f = f := by
    funext t
    by_cases ht : t ∈ Icc a b
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht, hSupport t ht]
  have hCutSquare :
      (Icc a b).indicator (fun t => ‖f t‖ ^ 2) = (fun t => ‖f t‖ ^ 2) := by
    funext t
    by_cases ht : t ∈ Icc a b
    · exact Set.indicator_of_mem ht _
    · simp [Set.indicator_of_notMem ht, hSupport t ht]
  have hfLocal := hContinuous.integrableOn_Icc (μ := volume)
  have hSquareLocal := (hContinuous.norm.pow 2).integrableOn_Icc (μ := volume)
  have hfI : Integrable f := hCut ▸ (integrable_indicator_iff measurableSet_Icc).2 hfLocal
  have hf2 : MemLp f 2 :=
    (memLp_two_iff_integrable_sq_norm hfI.aestronglyMeasurable).mpr
      (hCutSquare ▸ (integrable_indicator_iff measurableSet_Icc).2 hSquareLocal)
  have hFourier := box_plancherel hfI hf2
  refine ⟨hFourier.1, ?_⟩
  calc
    _ = ∫ t : ℝ, ‖f t‖ ^ 2 := hFourier.2
    _ = ∫ t in Icc a b, ‖f t‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Icc, hCutSquare]
    _ ≤ ∫ _t in Icc a b, B ^ 2 :=
      setIntegral_mono_on hSquareLocal continuous_const.integrableOn_Icc measurableSet_Icc
        (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hBound t ht) _)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]

open GoldbachTwistedMellin

set_option maxHeartbeats 1000000 in
theorem tapered_mode_energy_le {X a b : ℝ} (hX : 1 ≤ X) (ha : X ≤ a)
    (hab : a + 1 ≤ b) (hb : b + 1 ≤ 2 * X) {s : ℂ} (hσ : s.re ≤ 1) :
    Integrable (fun t : ℝ => ‖transform a b (2 * Real.pi * t) s‖ ^ 2) ∧
      (∫ t : ℝ, ‖transform a b (2 * Real.pi * t) s‖ ^ 2) ≤ X ^ (2 * s.re - 1) := by
  let g (x : ℝ) : ℂ := (taper a b x : ℂ) * (x : ℂ) ^ (s - 1)
  have hX0 := zero_lt_one.trans_le hX
  have ha0 := hX0.trans_le ha
  have hab' : a ≤ b + 1 := by linarith
  have hContinuous : ContinuousOn g (Icc a (b + 1)) := by
    apply ((continuous_ofReal.comp (continuous_taper a b)).continuousOn).mul
    intro x hx
    exact (differentiableAt_id.ofReal_cpow_const (s - 1) (ha0.trans_le hx.1).ne').continuousAt
      |>.continuousWithinAt
  have hSupport (x : ℝ) (hx : x ∉ Icc a (b + 1)) : g x = 0 := by
    by_cases hl : x ≤ a
    · simp [g, taper_left hl]
    · have hr : b + 1 ≤ x := by
        by_contra! hh
        exact hx ⟨(lt_of_not_ge hl).le, hh.le⟩
      simp [g, taper_right hr]
  have hBound (x : ℝ) (hx : x ∈ Icc a (b + 1)) : ‖g x‖ ≤ X ^ (s.re - 1) := by
    have hx0 := ha0.trans_le hx.1
    have hTaper0 : 0 ≤ taper a b x := le_max_left _ _
    have hTaper1 : taper a b x ≤ 1 :=
      max_le zero_le_one ((min_le_right ..).trans (min_le_left ..))
    have hRe : (s - 1).re = s.re - 1 := by simp
    unfold g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hTaper0,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, hRe]
    calc
      _ ≤ 1 * x ^ (s.re - 1) := mul_le_mul_of_nonneg_right hTaper1 (Real.rpow_nonneg hx0.le _)
      _ ≤ _ := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_nonpos hX0 (ha.trans hx.1) (sub_nonpos.mpr hσ)
  have hTransform (t : ℝ) : transform a b (2 * Real.pi * t) s = 𝓕 g (-t) := by
    rw [transform_eq_taper_integral ha0 hab, intervalIntegral.integral_of_le hab',
      Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ Ioc a (b + 1)
    · rw [Set.indicator_of_mem hx, smul_eq_mul]
      have hPhase : -2 * Real.pi * x * -t = (2 * Real.pi * t) * x := by ring
      simp only [density, phase, g, hPhase]
      ring
    · rw [Set.indicator_of_notMem hx, smul_eq_mul]
      have hZero : g x = 0 := by
        by_cases hl : x ≤ a
        · simp [g, taper_left hl]
        · have hr : b + 1 ≤ x := by
            by_contra! hh
            exact hx ⟨lt_of_not_ge hl, hh.le⟩
          simp [g, taper_right hr]
      rw [hZero, mul_zero]
  have he := compact_window_energy_le hab' hContinuous hSupport hBound
  refine ⟨?_, ?_⟩
  · simp_rw [hTransform]
    exact he.1.comp_neg
  calc
    _ = ∫ t : ℝ, ‖𝓕 g (-t)‖ ^ 2 := by simp_rw [hTransform]
    _ = ∫ t : ℝ, ‖𝓕 g t‖ ^ 2 :=
      integral_neg_eq_self (fun t : ℝ => ‖𝓕 g t‖ ^ 2) (volume : Measure ℝ)
    _ ≤ (b + 1 - a) * (X ^ (s.re - 1)) ^ 2 := he.2
    _ ≤ X * (X ^ (s.re - 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [ha, hb]) (sq_nonneg _)
    _ = X ^ (1 : ℝ) * (X ^ (s.re - 1)) ^ 2 := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_mul_natCast hX0.le, ← Real.rpow_add hX0]
      congr 1
      push_cast
      ring

theorem tapered_mode_masked_energy_le {X a b : ℝ} (hX : 1 ≤ X) (ha : X ≤ a)
    (hab : a + 1 ≤ b) (hb : b + 1 ≤ 2 * X) {s : ℂ} (hσ : s.re ≤ 1)
    (c : ℝ) {M : Set ℝ} (hM : MeasurableSet M) :
    (∫ t in (0 : ℝ)..1, M.indicator (fun u => ‖transform a b (2 * Real.pi * (u - c)) s‖ ^ 2) t)
      ≤ X ^ (2 * s.re - 1) := by
  let g (t : ℝ) := ‖transform a b (2 * Real.pi * t) s‖ ^ 2
  have hE := tapered_mode_energy_le hX ha hab hb hσ
  have hShift : Integrable (fun t : ℝ => g (t - c)) := by
    simpa only [sub_eq_add_neg] using hE.1.comp_add_right (-c)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hM]
  change (∫ t in Ioc (0 : ℝ) 1 ∩ M, g (t - c)) ≤ _
  calc
    _ ≤ ∫ t : ℝ, g (t - c) :=
      setIntegral_le_integral hShift (ae_of_all _ (fun _ => sq_nonneg _))
    _ = ∫ t : ℝ, g t := by
      simp only [sub_eq_add_neg]
      exact integral_add_right_eq_self (μ := volume) g (-c)
    _ ≤ _ := hE.2

end PacketWindowPlancherel

end

section

open Finset Goldbach GoldbachTwistedMellin GoldbachSmoothing GoldbachGRHWindow DeepThreeQuarters

namespace PacketNarrowContour

private theorem narrow_sqrt_budget {q : ℕ} [NeZero q] {x u P γ : ℝ}
    (hu : 1 ≤ u) (hux : u ≤ x) (hP : P ≤ x)
    (hq : (q : ℝ) ≤ P) (hphase : (q : ℝ) * |γ| * x ≤ 8 * P) :
    Real.sqrt q * (1 + Real.sqrt (1 + 4 * |γ| * u) + Real.log (heightCut u)) ≤
      17 * logScale x * Real.sqrt P := by
  have hx : 1 ≤ x := hu.trans hux
  have hP0 : 0 ≤ P := (Nat.cast_nonneg q).trans hq
  have hsqrt := Real.sqrt_le_sqrt hq
  have hphase' : (q : ℝ) * |γ| * u ≤ 8 * P :=
    (mul_le_mul_of_nonneg_left hux (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans hphase
  have harg : (q : ℝ) * (1 + 4 * |γ| * u) ≤ 64 * P := by
    nlinarith only [hq, hphase', hP0]
  have hosc : Real.sqrt q * Real.sqrt (1 + 4 * |γ| * u) ≤ 8 * Real.sqrt P := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
    exact (Real.sqrt_le_sqrt harg).trans_eq (by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num)
  have hlog := (log_window_scale hu hux (hq.trans hP)).2
  have hheight : 1 ≤ heightCut u := by
    unfold heightCut
    exact one_le_pow₀ (by linarith only [hu])
  have hh := mul_le_mul hsqrt hlog (Real.log_nonneg hheight) (Real.sqrt_nonneg P)
  have hL := mul_le_mul_of_nonneg_right (logScale_one hx) (Real.sqrt_nonneg P)
  nlinarith only [hsqrt, hosc, hh, hL]

set_option maxHeartbeats 1200000 in
/-- Character transfer on a dyadic block with an explicit denominator cap. -/
theorem signed_block_budget {n a b q : ℕ} [NeZero q] (v : ZMod q) {d C γ P : ℝ}
    (ha : 1 ≤ a) (hab : a+1 ≤ b) (hbn : b ≤ n) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hq : (q : ℝ) ≤ P) (hPn : P ≤ n) (hphase : (q : ℝ) * |γ| * (n : ℝ) ≤ 8 * P)
    (Z : DirichletCharacter ℂ q → ℂ)
    (model : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ Finset.Ioc a b, twistedCoefficient χ k * phase γ k) -
        (principalFlag χ * transform a b γ 1 - Z χ)‖ ≤
      C * (a : ℝ)^(1/2+d) * (logBudget q a)^2 *
        (1 + Real.sqrt (1 + 4 * |γ| * a) + Real.log (heightCut a))) :
    ‖(∑ k ∈ Finset.Ioc a b, primeError v γ k) +
      ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ * Z χ‖ ≤
      (12 + 1700*C) * (Real.sqrt P * (n : ℝ)^(1/2+d) * logScale n^3) := by
  have hn : 1 ≤ n := by omega
  have han : a ≤ n := by omega
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hanR : (a : ℝ) ≤ n := by exact_mod_cast han
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hP0 : 0 ≤ P := (Nat.cast_nonneg q).trans hq
  have hsqrt := Real.sqrt_le_sqrt hq
  let L := logScale n
  let S := (n : ℝ)^(1/2+d)
  let W := 1 + Real.sqrt (1 + 4 * |γ| * a) + Real.log (heightCut a)
  let B := C * (a : ℝ)^(1/2+d) * (logBudget q a)^2 * W
  have hL : 1 ≤ L := logScale_one hnR
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hL3 : L ≤ L^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : (1 : ℕ) ≤ 3)
  have hS : 1 ≤ S := Real.one_le_rpow hnR (by linarith only [hd])
  have hSn : Real.sqrt n ≤ S := by
    dsimp only [S]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hd])
  have hW : 0 ≤ W := by
    have hheight : 1 ≤ heightCut a := by
      unfold heightCut
      exact one_le_pow₀ (by linarith only [haR])
    dsimp only [W]
    positivity [Real.log_nonneg hheight]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsc : 0 ≤ Real.sqrt P * S * L^3 := by positivity
  have hsqrtW : Real.sqrt q * W ≤ 17 * L * Real.sqrt P :=
    narrow_sqrt_budget haR hanR hPn hq hphase
  have hpow : (a : ℝ)^(1/2+d) ≤ S :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hanR (by linarith only [hd])
  have hlogB : (logBudget q a)^2 ≤ (10 * L)^2 :=
    pow_le_pow_left₀
      (by
        unfold logBudget
        linarith only [logHeight_ge_one q (heightCut a)])
      (log_window_scale haR hanR (hq.trans hPn)).1 2
  have hmodel : Real.sqrt q * B ≤ 1700*C * (Real.sqrt P * S * L^3) := calc
    _ = C * (a : ℝ)^(1/2+d) * (logBudget q a)^2 * (Real.sqrt q * W) := by
      dsimp only [B]
      ring
    _ ≤ C * S * (10 * L)^2 * (17 * L * Real.sqrt P) := by
      apply mul_le_mul
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hlogB (sq_nonneg _) (by positivity)
      · exact hsqrtW
      · positivity
      · positivity
    _ = _ := by ring
  have hprime : Real.sqrt q * (2 * Real.sqrt n * Real.log n) ≤
      2 * (Real.sqrt P * S * L^3) := calc
    _ = 2 * (Real.sqrt q * Real.sqrt n * Real.log n) := by ring
    _ ≤ 2 * (Real.sqrt P * S * L^3) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (mul_le_mul hsqrt hSn (Real.sqrt_nonneg _) (by positivity))
        ((log_le_scale hnR).trans hL3) (Real.log_nonneg hnR) (by positivity)
  have hγ : Real.sqrt q * (((b : ℝ)-a) * |γ|) ≤ 8 * (Real.sqrt P * S * L^3) := calc
    _ ≤ (q : ℝ) * ((n : ℝ) * |γ|) := by
      have hqs := Real.sqrt_le_self_iff.mpr (Or.inr hq1)
      have hspan : (b : ℝ)-a ≤ n := by
        linarith only [show (b : ℝ) ≤ n by exact_mod_cast hbn, Nat.cast_nonneg (α := ℝ) a]
      have habR : (a : ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
      exact mul_le_mul hqs (mul_le_mul_of_nonneg_right hspan (abs_nonneg γ))
        (mul_nonneg (sub_nonneg.mpr habR) (abs_nonneg γ)) (Nat.cast_nonneg q)
    _ = (q : ℝ) * |γ| * (n : ℝ) := by ring
    _ ≤ 8 * P := hphase
    _ ≤ 8 * (Real.sqrt P * S * L^3) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        P = Real.sqrt P * Real.sqrt P := by rw [← sq, Real.sq_sqrt hP0]
        _ ≤ Real.sqrt P * S :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hPn).trans hSn) (Real.sqrt_nonneg P)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have hnonunit : Real.sqrt q * Real.log q ≤ Real.sqrt P * S * L^3 := calc
    _ ≤ Real.sqrt P * L^3 := by
      have hlog : Real.log (q : ℝ) ≤ L :=
        (Real.log_le_log (zero_lt_one.trans_le hq1) (hq.trans hPn)).trans (log_le_scale hnR)
      exact mul_le_mul hsqrt (hlog.trans hL3) (Real.log_nonneg hq1) (Real.sqrt_nonneg P)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Real.sqrt_nonneg P) hS) (pow_nonneg hL0 _)
  have htransfer := signed_dyadic_transfer v hbn hn (by omega) hab hB Z model
  refine htransfer.trans ?_
  change Real.sqrt q * (2 * Real.sqrt n * Real.log n + B + ((b : ℝ)-a)*|γ| + Real.log q) ≤ _
  nlinarith only [hmodel, hprime, hγ, hnonunit, hsc]

set_option maxHeartbeats 900000 in
/-- The canonical contour comparison on arcs of half-width P/(qn). -/
theorem rational_canonical_model {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/8) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 64 ≤ n → ∀ (a q : ℕ) [NeZero q], a.Coprime q →
      ∀ (P : ℝ), (q : ℝ) ≤ P → P ≤ Real.sqrt n → ∀ β : ℝ,
      |β| ≤ P / ((q : ℝ) * (n : ℝ)) →
      ‖weightedSum n primeWeight ((a : ℝ)/q+β) - rationalModel n q β +
        canonicalCorrection n (a : ZMod q) β‖ ≤
        K * (Real.sqrt P * (n : ℝ)^(1/2+2*d) * logScale n^4) := by
  classical
  obtain ⟨C, hC, model⟩ := fixed_dyadic_model hd hd'
  refine ⟨3*(12+1700*C), by positivity, ?_⟩
  intro n hn a q _ hc P hq hP β hβ
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hqN : 1 ≤ q := NeZero.pos q
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hqN
  have hP1 : 1 ≤ P := hqR.trans hq
  have hPn : P ≤ n := hP.trans (Real.sqrt_le_self_iff.mpr (Or.inr hnR))
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hqR
  let γ := 2*Real.pi*β
  have hβwide : |β| ≤ 1 / ((q : ℝ) * Real.sqrt n) := by
    refine hβ.trans ((div_le_div_iff₀ (mul_pos hq0 hn0) (by positivity)).mpr ?_)
    calc
      _ ≤ Real.sqrt n * ((q : ℝ) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_right hP (by positivity)
      _ = _ := by
        rw [show Real.sqrt n * ((q : ℝ) * Real.sqrt n) =
          (q : ℝ) * (Real.sqrt n)^2 by ring, Real.sq_sqrt hn0.le]
        simp only [one_mul]
  have hγ : |γ| ≤ 1 := (angular_range hn hqN hβwide).1
  have hphase : (q : ℝ) * |γ| * (n : ℝ) ≤ 8 * P := calc
    _ = (2*Real.pi) * (|β| * ((q : ℝ) * (n : ℝ))) := by
      dsimp only [γ]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
      ring
    _ ≤ (2*Real.pi) * P :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (mul_pos hq0 hn0)).mp hβ) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four])
      (zero_le_one.trans hP1)
  let L := logScale n
  let S := (n : ℝ)^(1/2+2*d)
  let D := (12+1700*C)*(Real.sqrt P * S * L^3)
  have hL : 1 ≤ L := logScale_one hnR
  have hS : 1 ≤ S := Real.one_le_rpow hnR (by linarith only [hd])
  have hD : 12 ≤ D := by
    have hp := Real.sqrt_le_sqrt hP1
    rw [Real.sqrt_one] at hp
    have hLS : 1 ≤ Real.sqrt P * S * L^3 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp hS) (one_le_pow₀ hL)
    exact (by linarith only [hC] : 12 ≤ 12+1700*C).trans
      (le_mul_of_one_le_right (by positivity) hLS)
  let z := fun p : ℕ×ℕ => ∑ χ : DirichletCharacter ℂ q, additiveWeight (a : ZMod q) χ *
    fixedZeroTerm χ p.1 p.2 p.1 γ
  have pre := dyadic_prefix_corrected (primeError (a : ZMod q) γ) z n (by omega) D
    (fun j hj => (primeError_small _ _ _ hj).trans hD) (fun p hp => by
      obtain ⟨hl, hlr, hr, hrn⟩ := prefixBlocks_valid hp
      have hb : p.2 ≤ n := by omega
      exact PacketNarrowContour.signed_block_budget (a : ZMod q) hl hlr hb (by positivity)
        hC.le hq hPn hphase
        (fun χ => fixedZeroTerm χ p.1 p.2 p.1 γ) (fun χ =>
          model q χ p.1 p.2 p.1 γ (by exact_mod_cast hl) le_rfl
            (by exact_mod_cast hlr) (by exact_mod_cast hr) hγ))
  change ‖(∑ k ∈ Finset.Ioc 0 n, primeError (a : ZMod q) (2*Real.pi*β) k) +
    canonicalCorrection n (a : ZMod q) β‖ ≤ _ at pre
  rw [primeError_prefix_eq a n hc β] at pre
  exact pre.trans ((mul_le_mul_of_nonneg_right (dyadic_count_le (by omega : 4 ≤ n))
    (show 0 ≤ D by dsimp only [D]; positivity)).trans_eq (by dsimp only [D,S,L]; ring))

private theorem phase_radians (t : ℝ) (k : ℕ) :
    phase (2 * Real.pi * t) k =
      Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  unfold phase
  rw [show 2 * Real.pi * t * (k : ℝ) = 2 * Real.pi * ((k : ℝ) * t) by ring]

private theorem norm_mangoldt_sub_prime (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
      weightedSum n primeWeight t‖ ≤ 2 * Real.sqrt n * Real.log n := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hχ (k : ℕ) : χ (k : ZMod 1) = 1 := by
    rw [Subsingleton.elim (k : ZMod 1) (1 : ZMod 1), map_one]
  have hRange : range (n + 1) = insert 0 (Ioc 0 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  have hprime :
      (∑ k ∈ Ioc 0 n, (primeLog k * phase (2 * Real.pi * t) k) * χ (k : ZMod 1)) =
        weightedSum n primeWeight t := by
    rw [weightedSum, hRange, sum_insert (by simp)]
    simp only [primeWeight, Nat.not_prime_zero, ite_false, Complex.ofReal_zero, zero_mul, zero_add]
    apply sum_congr rfl
    intro k _
    simp only [hχ, mul_one, phase_radians, primeLog]
  have hΛ :
      (∑ k ∈ Ioc 0 n, twistedCoefficient χ k * phase (2 * Real.pi * t) k) =
        weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t := by
    rw [weightedSum, hRange, sum_insert (by simp)]
    simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add]
    apply sum_congr rfl
    intro k _
    simp only [twistedCoefficient, Pi.mul_apply, hχ, one_mul, phase_radians]
  rw [← hprime, ← hΛ, norm_sub_rev]
  exact prime_removal χ 0 n n le_rfl hn (2 * Real.pi * t)

/-- The pole model with the constant Fourier coefficient included. -/
noncomputable def fullPole (n q : ℕ) (β : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * weightedSum n (fun _ => 1) β

private theorem norm_fullPole_sub_model (n q a : ℕ) [NeZero q] (ha : a.Coprime q) (β : ℝ) :
    ‖fullPole n q β - rationalModel n q β‖ ≤ 1 := by
  have hI : Ioc 0 n = Icc 1 n := by ext k; simp [Nat.lt_iff_add_one_le]
  have hRange : range (n + 1) = insert 0 (Ioc 0 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  have hsum : weightedSum n (fun _ => 1) β = 1 + positiveGeometricSum n β := by
    rw [weightedSum, hRange, sum_insert (by simp), hI, positiveGeometricSum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      Complex.ofReal_one, one_mul, geometricPhase]
  have hcoef : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
    rw [← additiveModel_eq_moebius (a : ZMod q) ((ZMod.isUnit_iff_coprime ..).mpr ha)]
    exact norm_unit_model (a : ZMod q)
  unfold fullPole rationalModel
  rw [hsum, mul_add, mul_one, add_sub_cancel_right]
  exact hcoef

set_option maxHeartbeats 900000 in
/-- The same canonical comparison for the full von Mangoldt sum and full pole. -/
theorem full_mangoldt_model {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/8) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 64 ≤ n → ∀ (a q : ℕ) [NeZero q], a.Coprime q →
      ∀ (P : ℝ), (q : ℝ) ≤ P → P ≤ Real.sqrt n → ∀ β : ℝ,
      |β| ≤ P / ((q : ℝ) * (n : ℝ)) →
      ‖weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) ((a : ℝ)/q+β) -
        fullPole n q β + canonicalCorrection n (a : ZMod q) β‖ ≤
        K * (Real.sqrt P * (n : ℝ)^(1/2+2*d) * logScale n^4) := by
  obtain ⟨K, hK, hmodel⟩ := PacketNarrowContour.rational_canonical_model hd hd'
  refine ⟨K+3, by positivity, ?_⟩
  intro n hn a q _ ha P hq hP β hβ
  let t : ℝ := (a : ℝ)/q+β
  let D : ℝ := Real.sqrt P * (n : ℝ)^(1/2+2*d) * logScale n^4
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hP1 : 1 ≤ P := hqR.trans hq
  have hsP := Real.sqrt_le_sqrt hP1
  rw [Real.sqrt_one] at hsP
  have hsN : Real.sqrt n ≤ (n : ℝ)^(1/2+2*d) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hd])
  have hpN : 1 ≤ (n : ℝ)^(1/2+2*d) := Real.one_le_rpow hnR (by linarith only [hd])
  have hL := logScale_one hnR
  have hL4 : logScale n ≤ logScale n^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : (1 : ℕ) ≤ 4)
  have hD : 1 ≤ D :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsP hpN) (one_le_pow₀ hL)
  have hΛ : 2 * Real.sqrt n * Real.log n ≤ 2 * D := calc
    _ ≤ 2 * ((n : ℝ)^(1/2+2*d) * logScale n^4) := by
      have h := mul_le_mul hsN ((log_le_scale hnR).trans hL4)
        (Real.log_nonneg hnR) (by positivity)
      linarith only [h]
    _ ≤ _ := by
      have h := le_mul_of_one_le_left (by positivity :
        0 ≤ (n : ℝ)^(1/2+2*d) * logScale n^4) hsP
      dsimp only [D]
      nlinarith only [h]
  have hEq :
      weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
        fullPole n q β + canonicalCorrection n (a : ZMod q) β =
      ((weightedSum n primeWeight t - rationalModel n q β +
        canonicalCorrection n (a : ZMod q) β) +
        (weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t - weightedSum n primeWeight t)) -
        (fullPole n q β - rationalModel n q β) := by abel
  change ‖weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
    fullPole n q β + canonicalCorrection n (a : ZMod q) β‖ ≤ (K+3) * D
  rw [hEq]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add (hmodel n hn a q ha P hq hP β hβ)
      ((norm_mangoldt_sub_prime n hn1 t).trans hΛ))) ((norm_fullPole_sub_model n q a ha β).trans hD)).trans_eq ?_)
  ring

end PacketNarrowContour

end

section

namespace PacketNarrowArcMass

open MeasureTheory Set
open scoped BigOperators

theorem weighted_integral_le (n P : ℕ) (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    (mask : ℕ → ℕ → Set ℝ) (f : ℕ → ℕ → ℝ → ℝ)
    (hm : ∀ q a, MeasurableSet (mask q a)) (hf : ∀ q a, Continuous (f q a))
    (hRadius : ∀ q ∈ Finset.Icc 1 P, ∀ a t, t ∈ mask q a →
      |t - (a : ℝ) / q| ≤ (P : ℝ) / ((q : ℝ) * n))
    (hBound : ∀ q ∈ Finset.Icc 1 P, ∀ a t, t ∈ mask q a → f q a t ≤ B) :
    (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
        (mask q a).indicator (f q a) t) ≤ 4 * (P : ℝ) ^ 2 / n * B := by
  let G (q a : ℕ) := (mask q a).indicator (f q a)
  let S (q : ℕ) := (Finset.range (q + 1)).filter (fun a => a.Coprime q)
  have hG (q a : ℕ) : IntervalIntegrable (G q a) volume (0 : ℝ) 1 := by
    exact ⟨((hf q a).intervalIntegrable _ _).1.indicator (hm q a),
      ((hf q a).intervalIntegrable _ _).2.indicator (hm q a)⟩
  have hSingle (q : ℕ) (hq : q ∈ Finset.Icc 1 P) (a : ℕ) :
      (∫ t in (0 : ℝ)..1, G q a t) ≤ 2 * ((P : ℝ) / ((q : ℝ) * n)) * B := by
    let c := (a : ℝ) / q
    let r := (P : ℝ) / ((q : ℝ) * n)
    let I := Set.Icc (c - r) (c + r)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hmask : Ioc (0 : ℝ) 1 ∩ mask q a ⊆ I := by
      intro t ht
      have habs := abs_le.mp (hRadius q hq a t ht.2)
      exact ⟨by dsimp [c, r] at *; linarith only [habs.1],
        by dsimp [c, r] at *; linarith only [habs.2]⟩
    have hvol : volume.real I = 2 * r := by
      unfold I Measure.real
      rw [Real.volume_Icc, ENNReal.toReal_ofReal]
      · ring
      · linarith only [hr]
    have hcmp : IntervalIntegrable ((mask q a).indicator (fun _ => B)) volume (0 : ℝ) 1 :=
      ⟨intervalIntegrable_const.1.indicator (hm q a), intervalIntegrable_const.2.indicator (hm q a)⟩
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, (mask q a).indicator (fun _ => B) t := by
        apply intervalIntegral.integral_mono_on zero_le_one (hG q a) hcmp
        intro t _
        by_cases ht : t ∈ mask q a
        · simpa [G, Set.indicator_of_mem ht] using hBound q hq a t ht
        · simp [G, Set.indicator_of_notMem ht]
      _ = volume.real (Ioc (0 : ℝ) 1 ∩ mask q a) * B := by
        rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (hm q a),
          setIntegral_const, smul_eq_mul]
      _ ≤ _ := by
        rw [← hvol]
        exact mul_le_mul_of_nonneg_right (measureReal_mono hmask (by dsimp [I]; simp)) hB
  have hGroup (q : ℕ) (hq : q ∈ Finset.Icc 1 P) :
      (∑ a ∈ S q, ∫ t in (0 : ℝ)..1, G q a t) ≤ (4 * (P : ℝ) / n) * B := by
    have hqN := (Finset.mem_Icc.mp hq).1
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hqN)
    have hcard : (S q).card ≤ 2 * q := calc
      _ ≤ q + 1 := (Finset.card_filter_le (Finset.range (q + 1)) (fun a : ℕ => a.Coprime q)).trans_eq
        (Finset.card_range _)
      _ ≤ _ := by omega
    calc
      _ ≤ ∑ _a ∈ S q, 2 * ((P : ℝ) / ((q : ℝ) * n)) * B :=
        Finset.sum_le_sum fun a _ => hSingle q hq a
      _ = ((S q).card : ℝ) * (2 * ((P : ℝ) / ((q : ℝ) * n)) * B) := by
        simp [nsmul_eq_mul]
      _ ≤ ((2 * q : ℕ) : ℝ) * (2 * ((P : ℝ) / ((q : ℝ) * n)) * B) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by push_cast; field_simp; ring
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ S q, G q a t) ≤ _
  have hsum (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ S q, G q a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (S q) (fun a _ => hG q a)
  rw [intervalIntegral.integral_finsetSum (fun q _ => hsum q)]
  simp_rw [intervalIntegral.integral_finsetSum (fun a _ => hG _ a)]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 P, (4 * (P : ℝ) / n) * B :=
      Finset.sum_le_sum hGroup
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]; ring

end PacketNarrowArcMass

end

section

open Finset Filter MeasureTheory Set GoldbachTwistedMellin DeepThreeQuarters
open scoped Classical Topology Interval

noncomputable section

namespace PacketCanonicalDiscrepancy

def length (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ)^(2/7 : ℝ)⌋₊

def resonantMask (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a : ℝ)/q| ≤ (cutoff n : ℝ) / ((q : ℝ) * (n : ℝ))} ∩
  {t : ℝ | (1/2 : ℝ) <
    (∑ j ∈ range (length n), Real.cos (2 * Real.pi * (2 : ℝ)^(j+1) * t)) / (length n : ℝ)}

def correction (n q a : ℕ) (β : ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    canonicalCorrection n (a : ZMod q) β

def discrepancy (n q a : ℕ) (t : ℝ) : ℂ :=
  weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
    PacketNarrowContour.fullPole n q (t - (a : ℝ)/q) + correction n q a (t - (a : ℝ)/q)

def energy (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 (cutoff n),
    ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      (resonantMask n q a).indicator (fun t => ‖discrepancy n q a t‖^2) t

theorem measurable_resonantMask (n q a : ℕ) : MeasurableSet (resonantMask n q a) := by
  unfold resonantMask
  refine MeasurableSet.inter (measurableSet_le (by fun_prop) measurable_const) ?_
  refine measurableSet_lt measurable_const (Continuous.measurable ?_)
  refine (continuous_finsetSum _ (fun j _ => ?_)).div_const _
  fun_prop

-- Adapted from GoldbachCorrectionBands.continuous_mellin_band in BinaryShiftExceptionUnion.
private theorem continuous_transform {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (s : ℂ) :
    Continuous (fun β : ℝ => transform a b β s) := by
  let g (β x : ℝ) :=
    (taper a b x : ℂ) * phase β x *
      Complex.exp ((s-1) * (Real.log (max (a/2) x) : ℂ))
  have hlog : Continuous (fun p : ℝ×ℝ => Real.log (max (a/2) p.2)) :=
    (continuous_const.max continuous_snd).log
      (fun p => ne_of_gt ((half_pos ha).trans_le (le_max_left (a/2) p.2)))
  have hweight : Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
  have hg : Continuous g.uncurry := by
    change Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ) * phase p.1 p.2 *
      Complex.exp ((s-1) * (Real.log (max (a/2) p.2) : ℂ)))
    unfold phase
    fun_prop
  have h : Continuous (fun β : ℝ => ∫ x in Set.Icc a (b+1), g β x) :=
    continuous_parametric_integral_of_continuous hg isCompact_Icc
  convert h using 1
  funext β
  rw [transform_eq_taper_integral ha hab,
    intervalIntegral.integral_of_le (show a ≤ b+1 by linarith only [hab]),
    integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  have hmax : max (a/2) x = x := max_eq_right (by linarith only [ha,hx.1])
  have hcp : (x : ℂ)^(s-1) = Complex.exp ((s-1) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    congr 1
    ring
  simp only [g,density,hmax,hcp]
  ring

private theorem continuous_fixed_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a b X : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) :
    Continuous (fun β => fixedZeroTerm χ a b X β) := by
  unfold fixedZeroTerm
  exact continuous_finsetSum _ (fun z _ => (continuous_transform ha hab z).const_mul _)

theorem continuous_canonical_correction {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q) :
    Continuous (canonicalCorrection n v) := by
  let term (p : ℕ × ℕ) (β : ℝ) :=
    ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ *
      fixedZeroTerm χ p.1 p.2 p.1 (2 * Real.pi * β)
  have hterm (p : ℕ × ℕ) (hp : p ∈ prefixBlocks (n-2)) : Continuous (term p) := by
    obtain ⟨ha, hab, _, _⟩ := prefixBlocks_valid hp
    have haR : 0 < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
    have habR : (p.1 : ℝ)+1 ≤ p.2 := by exact_mod_cast hab
    exact continuous_finsetSum _ (fun χ _ => ((continuous_fixed_zero χ (X := p.1) haR habR).comp
      (by fun_prop : Continuous (fun β : ℝ => 2*Real.pi*β))).const_mul _)
  have hlist (s : List (ℕ × ℕ)) (hs : ∀ p ∈ s, Continuous (term p)) :
      Continuous (fun β => (s.map (fun p => term p β)).sum) := by
    induction s with
    | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    | cons p s ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (hs p (List.mem_cons_self)).add
          (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))
  exact hlist _ hterm

theorem continuous_correction (n q a : ℕ) : Continuous (correction n q a) := by
  change Continuous (fun β => correction n q a β)
  by_cases hq : q = 0
  · simp only [correction,dite_eq_left hq]
    exact continuous_const
  · let _ : NeZero q := ⟨hq⟩
    simpa only [correction,dite_eq_right hq] using continuous_canonical_correction n (a : ZMod q)

private theorem continuous_weighted_sum (n : ℕ) (w : ℕ → ℝ) :
    Continuous (weightedSum n w) := by
  unfold weightedSum
  exact continuous_finsetSum _ (fun _ _ => by fun_prop)

theorem continuous_discrepancy (n q a : ℕ) : Continuous (discrepancy n q a) := by
  have hshift : Continuous (fun t : ℝ => t - (a : ℝ)/q) := by fun_prop
  have hfull : Continuous (PacketNarrowContour.fullPole n q) := by
    unfold PacketNarrowContour.fullPole
    exact (continuous_weighted_sum n _).const_mul _
  exact ((continuous_weighted_sum n _).sub (hfull.comp hshift)).add
    ((continuous_correction n q a).comp hshift)

theorem energy_nonneg (n : ℕ) : 0 ≤ energy n := by
  unfold energy
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  apply sum_nonneg
  intro q _
  apply sum_nonneg
  intro a _
  by_cases ht : t ∈ resonantMask n q a
  · rw [Set.indicator_of_mem ht]
    exact sq_nonneg _
  · rw [Set.indicator_of_notMem ht]

set_option maxHeartbeats 900000 in
/-- The squared contour discrepancy on the full frozen family of resonant narrow arcs. -/
theorem energy_le_power :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 64 ≤ n →
      energy n ≤ C * (n : ℝ)^(157/175 : ℝ) * logScale n^8 := by
  obtain ⟨K,hK,hmodel⟩ := PacketNarrowContour.full_mangoldt_model
    (show (0:ℝ) < 1/100 by norm_num) (show (1/100:ℝ) ≤ 1/8 by norm_num)
  refine ⟨4*K^2,by positivity,?_⟩
  intro n hn
  let x : ℝ := n
  let P := cutoff n
  let L := logScale x
  let U := x^(1/2 + 2*(1/100:ℝ))
  let B := (K * (Real.sqrt P * U * L^4))^2
  have hn0 : 0 < n := by omega
  have hx0 : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast hn0
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hP : (P : ℝ) ≤ x^(2/7:ℝ) := Nat.floor_le (by positivity)
  have hsqrt : (P : ℝ) ≤ Real.sqrt x := by
    refine hP.trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  let F (q a : ℕ) (t : ℝ) : ℝ :=
    if a.Coprime q then ‖discrepancy n q a t‖^2 else 0
  have hcont (q a : ℕ) : Continuous (F q a) := by
    by_cases ha : a.Coprime q
    · simp only [F,ite_eq_left ha]
      exact (continuous_pow 2).comp (continuous_discrepancy n q a).norm
    · simp only [F,ite_eq_right ha]
      exact continuous_const
  have hbound (q : ℕ) (hq : q ∈ Finset.Icc 1 P) (a : ℕ) (t : ℝ)
      (ht : t ∈ resonantMask n q a) : F q a t ≤ B := by
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    let _ : NeZero q := ⟨hq0⟩
    by_cases ha : a.Coprime q
    · have hqP : (q : ℝ) ≤ P := by exact_mod_cast (Finset.mem_Icc.mp hq).2
      have h := hmodel n hn a q ha P hqP hsqrt (t-(a:ℝ)/q) ht.1
      have hcenter : (a : ℝ)/q + (t-(a:ℝ)/q) = t := by ring
      rw [hcenter] at h
      have h' : ‖discrepancy n q a t‖ ≤ K * (Real.sqrt P * U * L^4) := by
        simpa only [discrepancy,correction,dite_eq_right hq0] using h
      simpa only [F,ite_eq_left ha,B] using pow_le_pow_left₀ (norm_nonneg _) h' 2
    · simp only [F,ite_eq_right ha]
      exact sq_nonneg _
  have hmass := PacketNarrowArcMass.weighted_integral_le n P hn0 (B := B) (sq_nonneg _)
    (resonantMask n) F (measurable_resonantMask n) hcont
    (fun q _ a t ht => ht.1) hbound
  have hEq :
      (fun t : ℝ => ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        (resonantMask n q a).indicator (fun t => ‖discrepancy n q a t‖^2) t) =
      (fun t : ℝ => ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        (resonantMask n q a).indicator (F q a) t) := by
    funext t
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro a ha
    simp only [F,ite_eq_left (mem_filter.mp ha).2]
  have henergy : energy n ≤ 4 * (P : ℝ)^2 / x * B := by
    unfold energy
    change (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
      ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        (resonantMask n q a).indicator (fun t => ‖discrepancy n q a t‖^2) t) ≤ _
    rw [hEq]
    exact hmass
  have hU : U^2 = x^(26/25 : ℝ) := by
    dsimp only [U]
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hUdiv : U^2 / x = x^(1/25 : ℝ) := calc
    _ = x^(26/25 : ℝ) / x^(1 : ℝ) := by rw [hU,Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hx0]; norm_num
  have hP3 : (P : ℝ)^3 ≤ x^(6/7 : ℝ) := calc
    _ ≤ (x^(2/7 : ℝ))^3 := pow_le_pow_left₀ (Nat.cast_nonneg P) hP 3
    _ = _ := by rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  have hB : B = K^2 * (P : ℝ) * U^2 * L^8 := by
    dsimp only [B]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg P)]
    ring
  calc
    energy n ≤ 4 * (P : ℝ)^2 / x * B := henergy
    _ = 4*K^2 * (P : ℝ)^3 * (U^2 / x) * L^8 := by rw [hB]; ring
    _ ≤ 4*K^2 * x^(6/7 : ℝ) * x^(1/25 : ℝ) * L^8 := by
      rw [hUdiv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP3 (by positivity)) (by positivity)) (by positivity)
    _ = 4*K^2 * x^(157/175 : ℝ) * L^8 := by
      rw [mul_assoc (4*K^2), ← Real.rpow_add hx0]
      norm_num

/-- The contour error meets any fixed multiple of the residual budget eventually. -/
theorem energy_eventually_le {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, energy n ≤ A * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  obtain ⟨C,hC,hpower⟩ := energy_le_power
  let D : ℝ := (3 : ℝ)^8 * (2 : ℝ)^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hscale : 0 < A / (C*D) := div_pos hA (mul_pos hC hD)
  have hlog := (isLittleO_log_rpow_rpow_atTop (10 : ℝ)
    (show (0 : ℝ) < 18/175 by norm_num)).bound hscale
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (64 : ℕ),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually hlog] with n hn hL1 hlittle
  let x : ℝ := n
  let U := 1+Real.log x
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog0 : 0 ≤ Real.log x := zero_le_one.trans hL1
  have hU0 : 0 < U := by dsimp only [U]; linarith only [hL1]
  have hScale0 : 0 ≤ logScale x := zero_le_one.trans (logScale_one hx)
  have hL3 : logScale x ≤ 3 * Real.log x := by
    unfold logScale
    rw [Real.log_mul (by norm_num) hx0.ne']
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at htwo
    linarith only [htwo,hL1]
  have hU2 : U ≤ 2 * Real.log x := by dsimp only [U]; linarith only [hL1]
  have hlogs : logScale x^8 * U^2 ≤ D * (Real.log x)^10 := calc
    _ ≤ (3 * Real.log x)^8 * (2 * Real.log x)^2 :=
      mul_le_mul (pow_le_pow_left₀ hScale0 hL3 8) (pow_le_pow_left₀ hU0.le hU2 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by dsimp only [D]; ring
  have hsaving : (Real.log x)^10 ≤ (A / (C*D)) * x^(18/175 : ℝ) := by
    change ‖(Real.log x)^(10 : ℝ)‖ ≤ (A / (C*D)) * ‖x^(18/175 : ℝ)‖ at hlittle
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hlog0 10),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le (18/175 : ℝ))] at hlittle
  change energy n ≤ A*x/U^2
  apply (le_div_iff₀ (pow_pos hU0 2)).mpr
  calc
    _ ≤ (C*x^(157/175 : ℝ) * logScale x^8) * U^2 :=
      mul_le_mul_of_nonneg_right (hpower n hn) (sq_nonneg _)
    _ = (C*x^(157/175 : ℝ)) * (logScale x^8 * U^2) := by ring
    _ ≤ (C*x^(157/175 : ℝ)) * (D*(Real.log x)^10) :=
      mul_le_mul_of_nonneg_left hlogs (by positivity)
    _ = (C*D*x^(157/175 : ℝ)) * (Real.log x)^10 := by ring
    _ ≤ (C*D*x^(157/175 : ℝ)) * ((A/(C*D))*x^(18/175 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsaving (by positivity)
    _ = ((C*D)*(A/(C*D))) * (x^(157/175 : ℝ)*x^(18/175 : ℝ)) := by ring
    _ = _ := by
      have hcancel : (C*D)*(A/(C*D)) = A := by
        rw [mul_comm (C*D),div_mul_cancel₀ _ (mul_pos hC hD).ne']
      rw [hcancel,← Real.rpow_add hx0]
      norm_num

theorem energy_isLittleO :
    energy =o[atTop] (fun n : ℕ => (n : ℝ) / (1 + Real.log (n : ℝ))^2) := by
  apply Asymptotics.IsLittleO.of_bound
  intro A hA
  filter_upwards [energy_eventually_le hA] with n h
  have hbase : 0 ≤ (n : ℝ) / (1 + Real.log (n : ℝ))^2 :=
    div_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  rw [Real.norm_of_nonneg (energy_nonneg n), Real.norm_of_nonneg hbase, ← mul_div_assoc]
  exact h

end PacketCanonicalDiscrepancy
end

end

section

namespace PacketFiniteModeEnergy

open MeasureTheory
open scoped BigOperators

theorem square_sum_integral_le {ι κ : Type*}
    (modes : Finset ι) (arcs : Finset κ)
    (mask : κ → Set ℝ) (f : ι → κ → ℝ → ℂ)
    (hMask : ∀ a, MeasurableSet (mask a)) (hContinuous : ∀ i a, Continuous (f i a)) :
    (∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, (mask a).indicator
      (fun u => ‖∑ i ∈ modes, f i a u‖ ^ 2) t) ≤
      (modes.card : ℝ) * ∑ i ∈ modes,
        ∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, (mask a).indicator (fun u => ‖f i a u‖ ^ 2) t := by
  let modeTerm (i : ι) (a : κ) := (mask a).indicator (fun u => ‖f i a u‖ ^ 2)
  let summedTerm (a : κ) := (mask a).indicator (fun u => ‖∑ i ∈ modes, f i a u‖ ^ 2)
  have hMasked (a : κ) (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable ((mask a).indicator g) volume (0 : ℝ) 1 := by
    exact ⟨(hg.intervalIntegrable _ _).1.indicator (hMask a),
      (hg.intervalIntegrable _ _).2.indicator (hMask a)⟩
  have hModeTerm (i : ι) (a : κ) : IntervalIntegrable (modeTerm i a) volume (0 : ℝ) 1 := by
    unfold modeTerm
    exact hMasked a _ ((hContinuous i a).norm.pow 2)
  have hSummedTerm (a : κ) : IntervalIntegrable (summedTerm a) volume (0 : ℝ) 1 := by
    have h : Continuous (fun u => ∑ i ∈ modes, f i a u) := by
      fun_prop
    exact hMasked a _ (h.norm.pow 2)
  have hMode (i : ι) :
      IntervalIntegrable (fun t => ∑ a ∈ arcs, modeTerm i a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum arcs (fun a _ => hModeTerm i a)
  have hSummed :
      IntervalIntegrable (fun t => ∑ a ∈ arcs, summedTerm a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum arcs (fun a _ => hSummedTerm a)
  have hModes :
      IntervalIntegrable (fun t => ∑ i ∈ modes, ∑ a ∈ arcs, modeTerm i a t) volume (0 : ℝ) 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum modes (fun i _ => hMode i)
  have hPoint (a : κ) (t : ℝ) :
      summedTerm a t ≤ (modes.card : ℝ) * ∑ i ∈ modes, modeTerm i a t := by
    by_cases ht : t ∈ mask a
    · simp only [summedTerm, modeTerm, Set.indicator_of_mem ht]
      calc
        _ ≤ (∑ i ∈ modes, ‖f i a t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ _ := sq_sum_le_card_mul_sum_sq
    · simp [summedTerm, modeTerm, Set.indicator_of_notMem ht]
  change (∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, summedTerm a t) ≤
    (modes.card : ℝ) * ∑ i ∈ modes, ∫ t in (0 : ℝ)..1, ∑ a ∈ arcs, modeTerm i a t
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (modes.card : ℝ) * ∑ i ∈ modes, ∑ a ∈ arcs, modeTerm i a t := by
      apply intervalIntegral.integral_mono_on zero_le_one hSummed (hModes.const_mul _)
      intro t _
      calc
        _ ≤ ∑ a ∈ arcs, (modes.card : ℝ) * ∑ i ∈ modes, modeTerm i a t :=
          Finset.sum_le_sum fun a _ => hPoint a t
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ => hMode i)]

end PacketFiniteModeEnergy

end

section

open Complex Finset Filter DirichletCharacter Goldbach GoldbachTwistedMellin
open scoped Classical Topology Interval

noncomputable section

namespace PacketCorrectionPartition

def shortHeight (n P r : ℕ) : ℝ := 32 * (n : ℝ)^(1/25 : ℝ) * (P : ℝ) / (r : ℝ)

def realGap (n : ℕ) : ℝ := 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

def near (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ 1-realGap n < z.re

def far (n P r : ℕ) (z : ℂ) : Prop :=
  |z.im| < shortHeight n P r ∧ z.re ≤ 1-realGap n

def high (n P r : ℕ) (z : ℂ) : Prop :=
  shortHeight n P r ≤ |z.im|

def blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) : Finset ℂ :=
  (exceptionalZeros χ (heightCut (p.1 : ℝ))).filter (keep χ.conductor)

theorem mem_blockZerosOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (z : ℂ) :
    z ∈ blockZerosOn χ p keep ↔
      (1/2 : ℝ) < z.re ∧ |z.im| ≤ heightCut (p.1 : ℝ) ∧
        regularizedL χ z = 0 ∧ keep χ.conductor z := by
  rw [blockZerosOn,mem_filter,mem_exceptionalZeros]
  tauto

theorem blockZerosOn_re_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (z : ℂ) (hz : z ∈ blockZerosOn χ p keep) :
    z.re ≤ 1 := by
  have h := (mem_blockZerosOn χ p keep z).mp hz
  exact le_of_not_gt (fun hgt => regularizedL_ne_zero_right χ hgt h.2.2.1)

theorem blockZerosOn_subset_global {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    (keep : ℕ → ℂ → Prop) :
    blockZerosOn χ p keep ⊆ blockZerosOn χ (n,n) keep := by
  obtain ⟨_,hab,_,hbn⟩ := prefixBlocks_valid hp
  have hpn : p.1 ≤ n := by omega
  have hH : heightCut (p.1 : ℝ) ≤ heightCut (n : ℝ) := by
    unfold heightCut
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpn) (by norm_num)) 8
  intro z hz
  obtain ⟨hre,him,hzero,hkeep⟩ := (mem_blockZerosOn χ p keep z).mp hz
  exact (mem_blockZerosOn χ (n,n) keep z).mpr ⟨hre,him.trans hH,hzero,hkeep⟩

def blockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  ∑ z ∈ blockZerosOn χ p keep, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
    transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z

def correctionOn {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  ((prefixBlocks (n-2)).map fun p =>
    ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ * blockTermOn χ p keep β).sum

theorem fixedZeroTerm_eq_three {q : ℕ} [NeZero q] (n P : ℕ)
    (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ) (β : ℝ) :
    fixedZeroTerm χ p.1 p.2 p.1 (2 * Real.pi * β) =
      blockTermOn χ p (near n P) β + blockTermOn χ p (far n P) β +
        blockTermOn χ p (high n P) β := by
  let S := exceptionalZeros χ (heightCut (p.1 : ℝ))
  let w (z : ℂ) := (analyticOrderNatAt (regularizedL χ) z : ℂ) *
    transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z
  let low (z : ℂ) := |z.im| < shortHeight n P χ.conductor
  let right (z : ℂ) := 1-realGap n < z.re
  have hsplit := Finset.sum_filter_add_sum_filter_not S low w
  have hsplitLow := Finset.sum_filter_add_sum_filter_not (S.filter low) right w
  have h := calc
    (∑ z ∈ S, w z) = (∑ z ∈ S.filter low, w z) +
        ∑ z ∈ S.filter (fun z => ¬low z), w z := hsplit.symm
    _ = ((∑ z ∈ (S.filter low).filter right, w z) +
        ∑ z ∈ (S.filter low).filter (fun z => ¬right z), w z) +
        ∑ z ∈ S.filter (fun z => ¬low z), w z := by rw [hsplitLow]
  have hnear : (S.filter low).filter right = blockZerosOn χ p (near n P) := by
    ext z
    simp only [mem_filter,blockZerosOn,S,low,right,near]
    tauto
  have hfar : (S.filter low).filter (fun z => ¬right z) = blockZerosOn χ p (far n P) := by
    ext z
    simp only [mem_filter,blockZerosOn,S,low,right,far,not_lt]
    tauto
  have hhigh : S.filter (fun z => ¬low z) = blockZerosOn χ p (high n P) := by
    ext z
    simp only [mem_filter,blockZerosOn,S,low,high,not_lt]
  rw [hnear,hfar,hhigh] at h
  simpa only [fixedZeroTerm,blockTermOn,S,w] using h

/-- Partition the exact dyadic canonical correction at conductor-dependent heights. -/
theorem canonicalCorrection_eq_three {q : ℕ} [NeZero q] (n P : ℕ) (v : ZMod q) (β : ℝ) :
    canonicalCorrection n v β =
      correctionOn n v (near n P) β + correctionOn n v (far n P) β +
        correctionOn n v (high n P) β := by
  unfold canonicalCorrection correctionOn
  simp_rw [fixedZeroTerm_eq_three n P,mul_add,Finset.sum_add_distrib,List.sum_map_add]

-- The Euler factors and orders below follow the same proofs as
-- FixedModulusZeroClassSquare and BinaryShiftExceptionUnion.
private theorem euler_factor_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 0 < z.re) :
    1 - χ (p : ZMod q) * (p : ℂ)^(-z) ≠ 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hre : (-z).re < 0 := by simpa only [neg_re,neg_neg_iff_pos] using hz
  have hpw : ‖(p : ℂ)^(-z)‖ < 1 := by
    rw [norm_natCast_cpow_of_re_ne_zero _ hre.ne]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hre
  have h := (mul_le_of_le_one_left (norm_nonneg ((p : ℂ)^(-z)))
    (χ.norm_le_one (p : ZMod q))).trans_lt hpw
  intro he
  have hh : χ (p : ZMod q) * (p : ℂ)^(-z) = 1 := (sub_eq_zero.mp he).symm
  rw [← norm_mul,hh,norm_one] at h
  exact (lt_irrefl (1 : ℝ)) h

private theorem regularized_changeLevel_coeff {q r : ℕ} [NeZero q] [NeZero r] (hr : r ∣ q)
    (χ : DirichletCharacter ℂ r) {z : ℂ} (hz : z ≠ 1) :
    regularizedL (changeLevel hr χ) z =
      regularizedL χ z * (∏ p ∈ q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ)^(-z))) := by
  have h := LFunction_changeLevel hr χ (Or.inr hz)
  by_cases hχ : χ = 1
  · subst χ
    rw [changeLevel_one] at h ⊢
    simp only [regularizedL,ite_true,LFunctionTrivChar₁,Function.update_of_ne hz]
    change (z - 1) * LFunction (1 : DirichletCharacter ℂ q) z = _
    rw [h,LFunctionTrivChar,mul_assoc]
  · have hq : changeLevel hr χ ≠ 1 := hχ ∘ (changeLevel_eq_one_iff hr).mp
    simpa only [regularizedL,hχ,hq,ite_false] using h

theorem regularized_primitive_zero_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {z : ℂ} (hz : 0 < z.re) :
    regularizedL χ z = 0 ↔ regularizedL χ.primitiveCharacter z = 0 := by
  by_cases hz1 : z = 1
  · subst z
    simp only [Goldbach.regularizedL_ne_zero_at_one]
  · have hF : (∏ p ∈ q.primeFactors,
        (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ)^(-z))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr
        (fun p hp => euler_factor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hz)
    have he := regularized_changeLevel_coeff χ.conductor_dvd_level χ.primitiveCharacter hz1
    rw [changeLevel_primitiveCharacter χ] at he
    rw [he,mul_eq_zero,or_iff_left hF]

theorem regularized_primitive_order {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {z : ℂ} (hz : 0 < z.re) :
    analyticOrderNatAt (regularizedL χ) z =
      analyticOrderNatAt (regularizedL χ.primitiveCharacter) z := by
  by_cases hz1 : z = 1
  · subst z
    have h {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) :
        analyticOrderAt (regularizedL ψ) 1 = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (Goldbach.regularizedL_ne_zero_at_one ψ))
    unfold analyticOrderNatAt
    rw [h χ,h χ.primitiveCharacter]
  · let F (s : ℂ) := ∏ p ∈ q.primeFactors,
      (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ)^(-s))
    have hF : F z ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun p hp => euler_factor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hz)
    have hFA : AnalyticAt ℂ F z := by
      apply Finset.analyticAt_fun_prod
      intro p hp
      have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hc : AnalyticAt ℂ (fun s : ℂ => (p : ℂ)^(-s)) z := by
        simp_rw [Complex.cpow_def_of_ne_zero hp₀]
        fun_prop
      exact analyticAt_const.sub (analyticAt_const.mul hc)
    have hEq : regularizedL χ =ᶠ[𝓝 z] fun s => regularizedL χ.primitiveCharacter s * F s := by
      filter_upwards [eventually_ne_nhds hz1] with s hs
      simpa only [changeLevel_primitiveCharacter χ] using
        regularized_changeLevel_coeff χ.conductor_dvd_level χ.primitiveCharacter hs
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr hEq]
    change (analyticOrderAt (regularizedL χ.primitiveCharacter * F) z).toNat = _
    rw [analyticOrderAt_mul (analytic_regularizedL χ.primitiveCharacter z (Set.mem_univ z)) hFA,
      hFA.analyticOrderAt_eq_zero.mpr hF,add_zero]

theorem blockZerosOn_eq_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) :
    blockZerosOn χ p keep = blockZerosOn χ.primitiveCharacter p keep := by
  have hc : χ.primitiveCharacter.conductor = χ.conductor := χ.primitiveCharacter_isPrimitive
  ext z
  rw [mem_blockZerosOn,mem_blockZerosOn,hc]
  constructor
  · rintro ⟨hre,him,hzero,hkeep⟩
    exact ⟨hre,him,(regularized_primitive_zero_iff χ ((by norm_num : (0 : ℝ) < 1/2).trans hre)).mp
      hzero,hkeep⟩
  · rintro ⟨hre,him,hzero,hkeep⟩
    exact ⟨hre,him,(regularized_primitive_zero_iff χ ((by norm_num : (0 : ℝ) < 1/2).trans hre)).mpr
      hzero,hkeep⟩

theorem blockTermOn_eq_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (β : ℝ) :
    blockTermOn χ p keep β = blockTermOn χ.primitiveCharacter p keep β := by
  unfold blockTermOn
  apply sum_congr (blockZerosOn_eq_primitive χ p keep)
  intro z hz
  have hRe := (mem_blockZerosOn χ.primitiveCharacter p keep z).mp hz |>.1
  have hpos : 0 < z.re := (show (0 : ℝ) < 1/2 by norm_num).trans hRe
  exact congrArg (fun k : ℕ => (k : ℂ) * _) (regularized_primitive_order χ hpos)

def primitiveBlockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  blockTermOn χ.primitiveCharacter p keep β

/-- This uses the original character's additive coefficient and the primitive zero profile. -/
theorem correctionOn_eq_primitive_profiles {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q)
    (keep : ℕ → ℂ → Prop) (β : ℝ) :
    correctionOn n v keep β = ((prefixBlocks (n-2)).map fun p =>
      ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ * primitiveBlockTermOn χ p keep β).sum := by
  have h (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ) :
      blockTermOn χ p keep β = primitiveBlockTermOn χ p keep β := by
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact blockTermOn_eq_primitive χ p keep β
  simp_rw [correctionOn,h]

def primitiveTag {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Σ r : ℕ, DirichletCharacter ℂ r :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

theorem primitiveTag_injective (q : ℕ) :
    Function.Injective (primitiveTag (q := q)) := by
  let recover (x : Σ r : ℕ, DirichletCharacter ℂ r) : DirichletCharacter ℂ q :=
    if h : x.1 ∣ q then changeLevel h x.2 else 1
  have h : Function.LeftInverse recover primitiveTag := by
    intro χ
    simp only [recover,primitiveTag,dite_eq_left χ.conductor_dvd_level,changeLevel_primitiveCharacter]
  exact h.injective

-- This inversion of the conductor tag follows GoldbachConductorRegroup.
private theorem changeLevel_cast {r s q : ℕ} (h : r = s) (hr : r ∣ q) (hs : s ∣ q)
    (χ : DirichletCharacter ℂ r) :
    changeLevel hs (cast (congrArg (DirichletCharacter ℂ) h) χ) = changeLevel hr χ := by
  subst s
  rfl

private theorem primitiveTag_changeLevel {r q : ℕ} [NeZero q] (h : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (hp : ψ.IsPrimitive) :
    primitiveTag (changeLevel h ψ) = (⟨r,ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) := by
  let χ := changeLevel h ψ
  have hc : χ.conductor = r := (conductor_changeLevel ψ h).trans hp
  change (⟨χ.conductor,χ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r,ψ⟩
  refine Sigma.ext hc ?_
  have hh : cast (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter = ψ := by
    apply changeLevel_injective (R := ℂ) h
    calc
      _ = changeLevel χ.conductor_dvd_level χ.primitiveCharacter :=
        changeLevel_cast hc χ.conductor_dvd_level h χ.primitiveCharacter
      _ = χ := changeLevel_primitiveCharacter χ
      _ = _ := rfl
  exact (cast_heq (congrArg (DirichletCharacter ℂ) hc) χ.primitiveCharacter).symm.trans (heq_of_eq hh)

theorem sum_by_conductor {A : Type*} [AddCommMonoid A] (q : ℕ) [NeZero q]
    (F : (r : ℕ) → DirichletCharacter ℂ r → A) :
    (∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
  classical
  let S := q.divisors.sigma fun r => (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun ψ => ψ.IsPrimitive)
  have hsum : (∑ x ∈ S, F x.1 x.2) =
      ∑ r ∈ q.divisors, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), F r ψ := by
    simp only [S,Finset.sum_sigma]
  rw [← hsum]
  refine Finset.sum_bij (fun χ _ => primitiveTag χ) ?_ ?_ ?_ ?_
  · intro χ _
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  · intro χ _ ψ _ h
    exact primitiveTag_injective q h
  · rintro ⟨r,ψ⟩ hx
    obtain ⟨hr,hp⟩ := Finset.mem_sigma.mp hx
    let h := (Nat.mem_divisors.mp hr).1
    exact ⟨changeLevel h ψ,mem_univ _,primitiveTag_changeLevel h ψ (mem_filter.mp hp).2⟩
  · intro χ _
    rfl

/-- Regroup the selected arc moduli into multiples of each primitive conductor. -/
theorem sum_moduli_by_conductor {A : Type*} [AddCommMonoid A]
    (P : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 P)
    (F : ℕ → (r : ℕ) → DirichletCharacter ℂ r → A) :
    (∑ q ∈ S, ∑ χ : DirichletCharacter ℂ q, F q χ.conductor χ.primitiveCharacter) =
      ∑ r ∈ Finset.Icc 1 P, ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), ∑ q ∈ S.filter (fun q => r ∣ q), F q r ψ := by
  classical
  let U (r : ℕ) := (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)
  have hdiv (q : ℕ) (hq : q ∈ S) :
      q.divisors = (Finset.Icc 1 P).filter (fun r => r ∣ q) := by
    obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp (hS hq)
    have hq0 : 0 < q := hq1
    ext r
    simp only [Nat.mem_divisors,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · intro hr
      exact ⟨⟨Nat.pos_of_dvd_of_pos hr.1 hq0,(Nat.le_of_dvd hq0 hr.1).trans hqP⟩,hr.1⟩
    · intro hr
      exact ⟨hr.2,hq0.ne'⟩
  calc
    _ = ∑ q ∈ S, ∑ r ∈ Finset.Icc 1 P, if r ∣ q then ∑ ψ ∈ U r, F q r ψ else 0 := by
      apply sum_congr rfl
      intro q hq
      let _ : NeZero q := ⟨by
        have := (Finset.mem_Icc.mp (hS hq)).1
        omega⟩
      rw [sum_by_conductor q (F q),hdiv q hq,Finset.sum_filter]
    _ = ∑ r ∈ Finset.Icc 1 P, ∑ q ∈ S.filter (fun q => r ∣ q), ∑ ψ ∈ U r, F q r ψ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ = _ := by
      exact sum_congr rfl (fun r _ => Finset.sum_comm)

theorem weighted_moduli_energy_le (P : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 P)
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ) (hF : ∀ r ψ, 0 ≤ F r ψ)
    (w : ℕ → ℕ → ℝ) (C : ℝ)
    (hw : ∀ r ∈ Finset.Icc 1 P, (∑ q ∈ S.filter (fun q => r ∣ q), w q r) ≤ C) :
    (∑ q ∈ S, ∑ χ : DirichletCharacter ℂ q,
      w q χ.conductor * F χ.conductor χ.primitiveCharacter) ≤
      C * (∑ r ∈ Finset.Icc 1 P,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive), F r ψ) := by
  rw [sum_moduli_by_conductor P S hS (fun q r ψ => w q r * F r ψ)]
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro ψ _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hw r hr) (hF r ψ)

/-- The powers one and two give the denominator costs for the character energy
and the individually counted resonant centers, respectively. -/
theorem multiple_weight_le (P r j : ℕ) (hr : 0 < r) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 P) :
    (∑ q ∈ S.filter (fun q => r ∣ q),
      ((q : ℝ) / (q.totient : ℝ))^j * ((r : ℝ) / (q : ℝ))) ≤
      (4 * Real.log ((P+2 : ℕ) : ℝ))^j * (1 + Real.log (P : ℝ)) := by
  let C := (4 * Real.log ((P+2 : ℕ) : ℝ))^j
  let Q := S.filter (fun q => r ∣ q)
  have hC : 0 ≤ C := by
    have hP : (1 : ℝ) ≤ ((P+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ P+2 by omega)
    exact pow_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hP)) j
  have hsub : Q ⊆ (Finset.Icc 1 P).image (fun k => r*k) := by
    intro q hq
    obtain ⟨hqS,hqdiv⟩ := mem_filter.mp hq
    obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp (hS hqS)
    obtain ⟨k,rfl⟩ := hqdiv
    have hk : 1 ≤ k := by
      by_contra! hh
      have h0 : k = 0 := by omega
      simp [h0] at hq1
    exact mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,(Nat.le_mul_of_pos_left k hr).trans hqP⟩,rfl⟩
  have hinj : Function.Injective (fun k : ℕ => r*k) := fun _ _ h => mul_left_cancel₀ hr.ne' h
  change (∑ q ∈ Q, ((q : ℝ) / (q.totient : ℝ))^j * ((r : ℝ) / (q : ℝ))) ≤
    C * (1 + Real.log (P : ℝ))
  calc
    _ ≤ ∑ q ∈ Q, C * (((q/r : ℕ) : ℝ)⁻¹) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hqS,hqdiv⟩ := mem_filter.mp hq
      obtain ⟨hq1,hqP⟩ := Finset.mem_Icc.mp (hS hqS)
      have hratio := DeepThreeQuarters.totient_ratio_le_four_log q hq1
      have hlog : 4*Real.log ((q+2 : ℕ) : ℝ) ≤ 4*Real.log ((P+2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hqP 2))
          (by norm_num)
      have hp : ((q : ℝ) / (q.totient : ℝ))^j ≤ C :=
        pow_le_pow_left₀ (by positivity) (hratio.trans hlog) j
      obtain ⟨k,rfl⟩ := hqdiv
      have hk : 0 < k := by
        by_contra! hh
        have h0 : k = 0 := by omega
        simp [h0] at hq1
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have he : (r : ℝ) / ((r*k : ℕ) : ℝ) = (k : ℝ)⁻¹ := by
        push_cast
        field_simp [hrR,hkR]
      rw [he,Nat.mul_div_cancel_left k hr]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ ∑ q ∈ (Finset.Icc 1 P).image (fun k => r*k), C * (((q/r : ℕ) : ℝ)⁻¹) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = C * (harmonic P : ℝ) := by
      rw [Finset.sum_image hinj.injOn]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        Nat.mul_div_cancel_left _ hr, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log P) hC

theorem additiveWeight_eq_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    additiveWeight a χ = gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) := by
  rw [weight_expansion]
  congr 1
  unfold gaussSum
  apply sum_congr rfl
  intro r _
  simp only [AddChar.mulShift_apply,starRingEnd_apply,MulChar.star_apply']
  rw [mul_comm]

theorem additiveWeight_unit_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) :
    additiveWeight (u : ZMod q) χ = additiveWeight 1 χ * χ (u : ZMod q) := by
  rw [additiveWeight_eq_gauss,additiveWeight_eq_gauss,gaussSum_mulShift_eq,inv_inv,
    AddChar.mulShift_one]
  ring

/-- A conductor-sensitive Gauss bound applies with the original modulus totient. -/
theorem additiveWeight_sq_le_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a)
    (hGauss : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor) :
    ‖additiveWeight a χ‖^2 ≤ (χ.conductor : ℝ) / (q.totient : ℝ)^2 := by
  obtain ⟨u,rfl⟩ := ha
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hnorm : ‖additiveWeight (u : ZMod q) χ‖ ≤
      Real.sqrt χ.conductor / (q.totient : ℝ) := calc
    _ = ‖additiveWeight 1 χ‖ * ‖χ (u : ZMod q)‖ := by
      rw [additiveWeight_unit_factor,norm_mul]
    _ ≤ ‖additiveWeight 1 χ‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ _ := by
      rw [additiveWeight_eq_gauss,AddChar.mulShift_one,norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hGauss hφ.le
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq ?_
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

open MeasureTheory

-- The continuity proof for the unfiltered discrepancy works with any fixed zero filter.
theorem continuous_block_transform {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (z : ℂ) :
    Continuous (fun β : ℝ => transform a b β z) := by
  let f (β x : ℝ) := (taper a b x : ℂ) * phase β x *
    Complex.exp ((z-1) * (Real.log (max (a/2) x) : ℂ))
  have hlog : Continuous (fun p : ℝ×ℝ => Real.log (max (a/2) p.2)) :=
    (continuous_const.max continuous_snd).log
      (fun p => ne_of_gt ((half_pos ha).trans_le (le_max_left (a/2) p.2)))
  have hweight : Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_taper a b).comp continuous_snd)
  have hf : Continuous f.uncurry := by
    change Continuous (fun p : ℝ×ℝ => (taper a b p.2 : ℂ) * phase p.1 p.2 *
      Complex.exp ((z-1) * (Real.log (max (a/2) p.2) : ℂ)))
    unfold phase
    fun_prop
  have h : Continuous (fun β : ℝ => ∫ x in Set.Icc a (b+1), f β x) :=
    continuous_parametric_integral_of_continuous hf isCompact_Icc
  convert h using 1
  funext β
  rw [transform_eq_taper_integral ha hab,
    intervalIntegral.integral_of_le (show a ≤ b+1 by linarith only [hab]),
    integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx0 : 0 < x := ha.trans hx.1
  have hmax : max (a/2) x = x := max_eq_right (by linarith only [ha,hx.1])
  have hcp : (x : ℂ)^(z-1) = Complex.exp ((z-1) * (Real.log x : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le]
    congr 1
    ring
  simp only [f,density,hmax,hcp]
  ring

theorem continuous_blockTermOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ) (ha : 1 ≤ p.1) (hab : p.1+1 ≤ p.2) (keep : ℕ → ℂ → Prop) :
    Continuous (blockTermOn χ p keep) := by
  have haR : (0 : ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have habR : (p.1 : ℝ)+1 ≤ p.2 := by exact_mod_cast hab
  change Continuous (fun β => blockTermOn χ p keep β)
  unfold blockTermOn
  exact continuous_finsetSum _ (fun ρ _ => ((continuous_block_transform haR habR ρ).comp
    (by fun_prop : Continuous (fun β : ℝ => 2 * Real.pi * β))).const_mul _)

theorem continuous_correctionOn {q : ℕ} [NeZero q] (n : ℕ) (v : ZMod q)
    (keep : ℕ → ℂ → Prop) : Continuous (correctionOn n v keep) := by
  let term (p : ℕ × ℕ) (β : ℝ) :=
    ∑ χ : DirichletCharacter ℂ q, additiveWeight v χ * blockTermOn χ p keep β
  have hterm (p : ℕ × ℕ) (hp : p ∈ prefixBlocks (n-2)) : Continuous (term p) := by
    obtain ⟨ha,hab,_,_⟩ := prefixBlocks_valid hp
    exact continuous_finsetSum _ (fun χ _ => (continuous_blockTermOn χ p ha hab keep).const_mul _)
  have hlist (s : List (ℕ × ℕ)) (hs : ∀ p ∈ s, Continuous (term p)) :
      Continuous (fun β => (s.map (fun p => term p β)).sum) := by
    induction s with
    | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    | cons p s ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (hs p List.mem_cons_self).add (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))
  exact hlist _ hterm

def arcPart (n q a : ℕ) (keep : ℕ → ℂ → Prop) (β : ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    correctionOn n (a : ZMod q) keep β

theorem continuous_arcPart (n q a : ℕ) (keep : ℕ → ℂ → Prop) :
    Continuous (arcPart n q a keep) := by
  change Continuous (fun β => arcPart n q a keep β)
  by_cases hq : q = 0
  · simp only [arcPart,dite_eq_left hq]
    exact continuous_const
  · let _ : NeZero q := ⟨hq⟩
    simpa only [arcPart,dite_eq_right hq] using continuous_correctionOn n (a : ZMod q) keep

theorem correction_eq_arcParts (n P q a : ℕ) (β : ℝ) :
    PacketCanonicalDiscrepancy.correction n q a β =
      arcPart n q a (near n P) β + arcPart n q a (far n P) β + arcPart n q a (high n P) β := by
  by_cases hq : q = 0
  · simp only [PacketCanonicalDiscrepancy.correction,arcPart,dite_eq_left hq,add_zero]
  · let _ : NeZero q := ⟨hq⟩
    simpa only [PacketCanonicalDiscrepancy.correction,arcPart,dite_eq_right hq] using
      canonicalCorrection_eq_three n P (a : ZMod q) β

def largeDenominators (n B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (PacketCanonicalDiscrepancy.cutoff n)).filter
    (fun q => Nat.log 2 (n+2)^B < q / 2^(q.factorization 2))

def maskedEnergy (n : ℕ) (Q : Finset ℕ) (f : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    (PacketCanonicalDiscrepancy.resonantMask n q a).indicator
      (fun u => ‖f q a (u - (a : ℝ)/q)‖^2) t

private def selectPart (n P : ℕ) (i : Fin 3) : ℕ → ℂ → Prop :=
  if i = 0 then near n P else if i = 1 then far n P else high n P

set_option maxHeartbeats 900000 in
/-- A square-energy budget for the three exact pieces, on any selected denominator set. -/
theorem correction_energy_le_parts (n P : ℕ) (Q : Finset ℕ) :
    maskedEnergy n Q (PacketCanonicalDiscrepancy.correction n) ≤
      3 * (maskedEnergy n Q (fun q a => arcPart n q a (near n P)) +
        maskedEnergy n Q (fun q a => arcPart n q a (far n P)) +
        maskedEnergy n Q (fun q a => arcPart n q a (high n P))) := by
  classical
  let labels : Finset (Σ _ : ℕ, ℕ) :=
    Q.sigma fun q => (range (q+1)).filter (fun a => a.Coprime q)
  let mask (p : Σ _ : ℕ, ℕ) := PacketCanonicalDiscrepancy.resonantMask n p.1 p.2
  let f (i : Fin 3) (p : Σ _ : ℕ, ℕ) (t : ℝ) :=
    arcPart n p.1 p.2 (selectPart n P i) (t - (p.2 : ℝ)/p.1)
  have hcont (i : Fin 3) (p : Σ _ : ℕ, ℕ) : Continuous (f i p) :=
    (continuous_arcPart n p.1 p.2 (selectPart n P i)).comp (by fun_prop)
  have hsum (p : Σ _ : ℕ, ℕ) (t : ℝ) :
      (∑ i ∈ (univ : Finset (Fin 3)), f i p t) =
        PacketCanonicalDiscrepancy.correction n p.1 p.2 (t - (p.2 : ℝ)/p.1) := by
    rw [Fin.sum_univ_three,correction_eq_arcParts n P]
    simp [f,selectPart]
  have h :=
    PacketFiniteModeEnergy.square_sum_integral_le (univ : Finset (Fin 3)) labels mask f
      (fun p => PacketCanonicalDiscrepancy.measurable_resonantMask n p.1 p.2) hcont
  have hmode (i : Fin 3) :
      (∫ t in (0 : ℝ)..1, ∑ p ∈ labels, (mask p).indicator (fun u => ‖f i p u‖^2) t) =
        maskedEnergy n Q (fun q a => arcPart n q a (selectPart n P i)) := by
    simp only [maskedEnergy,labels,mask, f, Finset.sum_sigma]
  simp_rw [hsum,hmode] at h
  simp only [labels,mask,Finset.sum_sigma,Finset.card_univ,Fintype.card_fin,Fin.sum_univ_three] at h
  simpa [maskedEnergy,selectPart] using h

end PacketCorrectionPartition
end

end

section

namespace PacketGaussBound

open Complex Finset
open scoped BigOperators

-- Gauss sum argument adapted from B13BilateralVaughanReduction at
-- 6a93e700fcd050321ea9f79da363efe72497de57 under the repository license.

noncomputable section

def additivePhase (x : ℝ) : ℂ := circleMap 0 1 (2 * Real.pi * x)

theorem additivePhase_add (x y : ℝ) : additivePhase (x + y) = additivePhase x * additivePhase y := by
  dsimp [additivePhase]
  rw [circleMap_zero_mul, one_mul, mul_add]

theorem sum_natCast_range_eq_zmod {R : Type*} [AddCommMonoid R] {q : ℕ} [NeZero q] (f : ZMod q → R) :
    ∑ u ∈ range q, f (u : ZMod q) = ∑ z : ZMod q, f z := by
  apply sum_bij (s := range q) (t := (univ : Finset (ZMod q))) (fun u _ => (u : ZMod q))
  · simp
  · intro u uMember v vMember equal
    have valEqual := congrArg ZMod.val equal
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp uMember),
      Nat.mod_eq_of_lt (mem_range.mp vMember)] using valEqual
  · intro z _
    exact ⟨z.val, mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro u _
    rfl


section

open scoped Classical

namespace DyadicMixedB4GaussLift

noncomputable section

theorem sum_range_blocks {R : Type*} [AddCommMonoid R] (d f : ℕ) (F : ℕ → R) :
    ∑ x ∈ range (d * f), F x = ∑ j ∈ range f, ∑ a ∈ range d, F (d * j + a) := by
  induction f with
  | zero => simp
  | succ f ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem stdAddChar_nat_fraction {q : ℕ} [NeZero q] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod q) = additivePhase ((k : ℝ) / q) := by
  rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
  unfold additivePhase
  rw [circleMap_zero, Complex.ofReal_one, one_mul]
  push_cast
  congr 1
  ring

theorem stdAddChar_mul_nat_fraction {q : ℕ} [NeZero q] (k a : ℕ) :
    ZMod.stdAddChar ((k : ZMod q) * (a : ZMod q)) = additivePhase ((k : ℝ) * a / q) := by
  rw [← Nat.cast_mul, stdAddChar_nat_fraction, Nat.cast_mul]

set_option maxHeartbeats 600000 in
theorem sum_phase_fraction_eq_if_dvd {q : ℕ} [NeZero q] (k : ℕ) :
    (∑ a ∈ range q, additivePhase ((k : ℝ) * a / q)) = if q ∣ k then (q : ℂ) else 0 := by
  simp_rw [← stdAddChar_mul_nat_fraction]
  rw [sum_natCast_range_eq_zmod (fun z => ZMod.stdAddChar ((k : ZMod q) * z))]
  simp_rw [mul_comm (k : ZMod q)]
  rw [AddChar.sum_mulShift (k : ZMod q) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  have zeroIff : (k : ZMod q) = 0 ↔ q ∣ k := by rw [ZMod.natCast_eq_zero_iff]
  by_cases divides : q ∣ k
  · simp [divides, zeroIff.mpr divides]
  · have nonzero : (k : ZMod q) ≠ 0 := fun zero => divides (zeroIff.mp zero)
    simp [divides, nonzero]

theorem gaussSum_as_fraction_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod d)) =
      ∑ a ∈ range d, χ (a : ZMod d) * additivePhase ((k : ℝ) * a / d) := by
  unfold gaussSum
  rw [← sum_natCast_range_eq_zmod]
  simp_rw [AddChar.mulShift_apply, stdAddChar_mul_nat_fraction]

set_option maxHeartbeats 600000 in
theorem lift_gaussSum {d f : ℕ} [NeZero d] [NeZero f]
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    (∑ u ∈ range (d * f), χ (u : ZMod d) * additivePhase ((k : ℝ) * u / ((d : ℝ) * f))) =
      if f ∣ k then (f : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift ((k / f : ℕ) : ZMod d)) else 0 := by
  have dNonzero : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have fNonzero : (f : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne f
  rw [sum_range_blocks, Finset.sum_comm]
  have liftEntry (a j : ℕ) :
      χ ((d * j + a : ℕ) : ZMod d) * additivePhase ((k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f)) =
        (χ (a : ZMod d) * additivePhase ((k : ℝ) * a / ((d : ℝ) * f))) *
          additivePhase ((k : ℝ) * j / f) := by
    have angle : (k : ℝ) * (d * j + a : ℕ) / ((d : ℝ) * f) =
        (k : ℝ) * a / ((d : ℝ) * f) + (k : ℝ) * j / f := by
      push_cast
      field_simp
      ring
    rw [angle, additivePhase_add, ← mul_assoc]
    have same : ((d * j + a : ℕ) : ZMod d) = (a : ZMod d) := by push_cast; simp
    rw [same]
  simp_rw [liftEntry, ← mul_sum, sum_phase_fraction_eq_if_dvd]
  by_cases divisible : f ∣ k
  · simp only [ite_eq_left divisible, ← Finset.sum_mul, gaussSum_as_fraction_sum]
    rw [mul_comm _ (f : ℂ)]
    apply congrArg (fun z : ℂ => (f : ℂ) * z)
    refine sum_congr rfl fun a _ => ?_
    have h : (k : ℝ) = ((k / f : ℕ) : ℝ) * f := by
      exact_mod_cast (Nat.div_mul_cancel divisible).symm
    have sameAngle : (k : ℝ) * a / ((d : ℝ) * f) = (((k / f : ℕ) : ℝ)) * a / d := by
      conv_lhs => rw [h]
      field_simp
    rw [sameAngle]
  · simp [divisible]

end
end DyadicMixedB4GaussLift

end

section

open Finset ArithmeticFunction DyadicMixedB4GaussLift
open scoped ArithmeticFunction.Moebius Classical

namespace DyadicMixedB4MoebiusGauss

noncomputable section

def moebiusComplex (m : ℕ) : ℂ := (μ m : ℂ)

theorem norm_moebiusComplex_le_one (m : ℕ) : ‖moebiusComplex m‖ ≤ 1 := by
  rw [moebiusComplex, Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := m))

theorem moebius_coprime_indicator {M : ℕ} (MPositive : 0 < M) (u : ℕ) :
    (∑ e ∈ M.divisors.filter (fun e => e ∣ u), moebiusComplex e) =
      if u.Coprime M then (1 : ℂ) else 0 := by
  let g := u.gcd M
  have gPositive : 0 < g := Nat.gcd_pos_of_pos_right u MPositive
  have divisorsEquality : M.divisors.filter (fun e => e ∣ u) = g.divisors := by
    ext e
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨eDividesM, _⟩, eDividesU⟩
      exact ⟨Nat.dvd_gcd eDividesU eDividesM, gPositive.ne'⟩
    · rintro ⟨eDividesG, _⟩
      exact ⟨⟨eDividesG.trans (Nat.gcd_dvd_right u M), MPositive.ne'⟩,
        eDividesG.trans (Nat.gcd_dvd_left u M)⟩
  have convolution : (∑ e ∈ g.divisors, μ e) = (1 : ArithmeticFunction ℤ) g := by
    rw [← coe_mul_zeta_apply (f := μ), moebius_mul_coe_zeta]
  rw [divisorsEquality]
  simp_rw [moebiusComplex, ← Int.cast_sum, convolution]
  change (((1 : ArithmeticFunction ℤ) g : ℤ) : ℂ) = if g = 1 then (1 : ℂ) else 0
  by_cases one : g = 1
  · simp [one]
  · simp [one]

theorem changeLevel_nat_indicator {d M : ℕ} (dDivides : d ∣ M) (χ : DirichletCharacter ℂ d)
    (u : ℕ) : DirichletCharacter.changeLevel dDivides χ (u : ZMod M) =
      (if u.Coprime M then (1 : ℂ) else 0) * χ (u : ZMod d) := by
  by_cases coprime : u.Coprime M
  · rw [ite_eq_left coprime, one_mul]
    have same := DirichletCharacter.changeLevel_eq_cast_of_dvd χ dDivides (ZMod.unitOfCoprime u coprime)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast dDivides] at same
    exact same
  · rw [ite_eq_right coprime, zero_mul]
    exact MulChar.map_nonunit _ (fun unit => coprime ((ZMod.isUnit_iff_coprime u M).mp unit))

theorem sum_filter_dvd_range {R : Type*} [AddCommMonoid R] {e M : ℕ}
    (ePositive : 0 < e) (eDivides : e ∣ M) (F : ℕ → R) :
    (∑ u ∈ (range M).filter (fun u => e ∣ u), F u) = ∑ v ∈ range (M / e), F (e * v) := by
  have quotient : e * (M / e) = M := Nat.mul_div_cancel' eDivides
  symm
  apply sum_bij (s := range (M / e)) (t := (range M).filter (fun u => e ∣ u)) (fun v _ => e * v)
  · intro v vMember
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right e v⟩
    rw [← quotient]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp vMember) ePositive
  · intro v _ w _ eq
    exact Nat.eq_of_mul_eq_mul_left ePositive eq
  · intro u uMember
    obtain ⟨uRange, v, h⟩ := mem_filter.mp uMember
    refine ⟨v, mem_range.mpr ?_, h.symm⟩
    have prodLt : e * v < e * (M / e) := h ▸ quotient.symm ▸ mem_range.mp uRange
    exact Nat.lt_of_mul_lt_mul_left prodLt
  · intro v _
    rfl

theorem sum_inducedGauss_moebius {d M : ℕ} [NeZero M] (dDivides : d ∣ M)
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum (DirichletCharacter.changeLevel dDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod M)) =
      ∑ e ∈ M.divisors, moebiusComplex e * χ (e : ZMod d) *
        (∑ v ∈ range (M / e), χ (v : ZMod d) * additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ))) := by
  rw [gaussSum_as_fraction_sum]
  calc
    _ = ∑ u ∈ range M, ∑ e ∈ M.divisors.filter (fun e => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      refine sum_congr rfl fun u _ => ?_
      rw [changeLevel_nat_indicator, ← moebius_coprime_indicator (NeZero.pos M), mul_assoc, sum_mul]
    _ = ∑ e ∈ M.divisors, ∑ u ∈ (range M).filter (fun u => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      simp_rw [sum_filter]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun e eMember => ?_
      have eDivides := (Nat.mem_divisors.mp eMember).1
      have ePositive := Nat.pos_of_mem_divisors eMember
      have eNonzero : (e : ℝ) ≠ 0 := by exact_mod_cast ePositive.ne'
      have MNonzero : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
      have quotientPositive : 0 < M / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) eDivides) ePositive
      have quotientNonzero : ((M / e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast quotientPositive.ne'
      have quotient : (M : ℝ) = e * ((M / e : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' eDivides).symm
      rw [sum_filter_dvd_range ePositive eDivides, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have scales : (k : ℝ) * (e * v : ℕ) / M = (k : ℝ) * v / ((M / e : ℕ) : ℝ) := by
        push_cast
        rw [quotient]
        field_simp
      rw [scales, Nat.cast_mul, map_mul]
      ring

end
end DyadicMixedB4MoebiusGauss

end

section

open Finset DyadicMixedB4GaussLift DyadicMixedB4MoebiusGauss
open scoped Classical

namespace DyadicMixedB4ImprimitiveBound

noncomputable section

theorem norm_primitive_gauss_shift_le {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (primitive : χ.IsPrimitive) (x : ZMod d) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift x)‖ ≤ Real.sqrt d := by
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar primitive, norm_mul,
    DirichletCharacter.norm_gaussSum_stdAddChar primitive]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (DirichletCharacter.norm_le_one _ _)

theorem conductor_cofactor {M d e : ℕ} [NeZero d] [NeZero M] (dDivides : d ∣ M)
    (eMember : e ∈ M.divisors) (coprime : e.Coprime d) :
    0 < M / e / d ∧ d * (M / e / d) = M / e ∧ e * (d * (M / e / d)) = M := by
  have eDivides := (Nat.mem_divisors.mp eMember).1
  have ePositive := Nat.pos_of_mem_divisors eMember
  have quotientPositive : 0 < M / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) eDivides) ePositive
  have joint : e * d ∣ M := coprime.mul_dvd_of_dvd_of_dvd eDivides dDivides
  have dividesQuotient : d ∣ M / e := (Nat.dvd_div_iff_mul_dvd eDivides).mpr (by simpa [mul_comm] using joint)
  have quotient := Nat.mul_div_cancel' dividesQuotient
  exact ⟨Nat.div_pos (Nat.le_of_dvd quotientPositive dividesQuotient) (NeZero.pos d), quotient,
    by rw [quotient, Nat.mul_div_cancel' eDivides]⟩

theorem norm_induced_gauss_term {M d e : ℕ} [NeZero M] [NeZero d] (dDivides : d ∣ M)
    (eMember : e ∈ M.divisors) (k : ℕ) {χ : DirichletCharacter ℂ d} (primitive : χ.IsPrimitive) :
    ‖moebiusComplex e * χ (e : ZMod d) *
        (∑ v ∈ range (M / e), χ (v : ZMod d) *
         additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ)))‖ ≤
      if e.Coprime d ∧ (M / e / d) ∣ k then ((M / e / d : ℕ) : ℝ) * Real.sqrt d else 0 := by
  by_cases coprime : e.Coprime d
  · obtain ⟨fPositive, hFactor, _⟩ := conductor_cofactor dDivides eMember coprime
    let f := M / e / d
    let _ : NeZero f := ⟨fPositive.ne'⟩
    have liftIdentity : (∑ v ∈ range (M / e), χ (v : ZMod d) *
       additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ))) =
        if f ∣ k then (f : ℂ) * gaussSum χ (ZMod.stdAddChar.mulShift ((k / f : ℕ) : ZMod d)) else 0 := by
      convert lift_gaussSum (f := f) χ k using 1
      rw [show (M / e : ℕ) = d * f from hFactor.symm, Nat.cast_mul]
    rw [liftIdentity]
    by_cases divides : f ∣ k
    · have divides' : (M / e / d) ∣ k := divides
      have relevant : e.Coprime d ∧ (M / e / d) ∣ k := ⟨coprime, divides'⟩
      simp only [ite_eq_left divides, ite_eq_left relevant, norm_mul, Complex.norm_natCast]
      have factor : ‖moebiusComplex e‖ * ‖χ (e : ZMod d)‖ ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans
          (by simpa only [mul_one] using norm_moebiusComplex_le_one e)
      refine (mul_le_of_le_one_left (by positivity) factor).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_primitive_gauss_shift_le primitive _) (Nat.cast_nonneg _)
    · have divides' : ¬(M / e / d) ∣ k := divides
      simp [divides, divides']
  · have valZero : χ (e : ZMod d) = 0 := MulChar.map_nonunit _
      (fun h => coprime ((ZMod.isUnit_iff_coprime e d).mp h))
    simp [coprime, valZero]

theorem norm_induced_gauss_le {M d : ℕ} [NeZero M] [NeZero d] (dDivides : d ∣ M)
    {χ : DirichletCharacter ℂ d} (primitive : χ.IsPrimitive) (k : ℕ) (kPositive : 0 < k) :
    ‖gaussSum (DirichletCharacter.changeLevel dDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod M))‖ ≤
      Real.sqrt d * ∑ f ∈ k.divisors.filter (fun f => d * f ∣ M), (f : ℝ) := by
  let cof (e : ℕ) := M / e / d
  let support := M.divisors.filter (fun e => e.Coprime d ∧ cof e ∣ k)
  let bound := k.divisors.filter (fun f => d * f ∣ M)
  have imageSubset : support.image cof ⊆ bound := by
    intro f member
    obtain ⟨e, eMember, rfl⟩ := mem_image.mp member
    obtain ⟨divisor, coprime, divides⟩ := mem_filter.mp eMember
    obtain ⟨_, _, identity⟩ := conductor_cofactor dDivides divisor coprime
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨divides, kPositive.ne'⟩,
      ⟨e, by rw [mul_comm]; exact identity.symm⟩⟩
  have injectiveOn : Set.InjOn cof (support : Set ℕ) := by
    intro e eMember e' e'Member same
    obtain ⟨divisor, coprime, _⟩ := mem_filter.mp eMember
    obtain ⟨divisor', coprime', _⟩ := mem_filter.mp e'Member
    obtain ⟨fPositive, _, identity⟩ := conductor_cofactor dDivides divisor coprime
    obtain ⟨_, _, identity'⟩ := conductor_cofactor dDivides divisor' coprime'
    change e * (d * cof e) = M at identity
    change e' * (d * cof e') = M at identity'
    rw [← same] at identity'
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (NeZero.pos d) fPositive) (identity.trans identity'.symm)
  have sumBound : (∑ e ∈ support, (cof e : ℝ)) ≤ ∑ f ∈ bound, (f : ℝ) := by
    rw [← sum_image injectiveOn]
    exact sum_le_sum_of_subset_of_nonneg imageSubset fun _ _ _ => Nat.cast_nonneg _
  rw [sum_inducedGauss_moebius]
  refine (norm_sum_le _ _).trans ?_
  have boundTerms := sum_le_sum (s := M.divisors)
    (fun e member => norm_induced_gauss_term dDivides member k primitive)
  refine boundTerms.trans ?_
  change (∑ e ∈ M.divisors, if e.Coprime d ∧ cof e ∣ k then (cof e : ℝ) * Real.sqrt d else 0) ≤
    Real.sqrt d * ∑ f ∈ bound, (f : ℝ)
  rw [← sum_filter, ← sum_mul, mul_comm (Real.sqrt d)]
  exact mul_le_mul_of_nonneg_right sumBound (Real.sqrt_nonneg _)

end
end DyadicMixedB4ImprimitiveBound
end

open DyadicMixedB4ImprimitiveBound

theorem norm_dirichlet_gauss_induced {r q : ℕ} [NeZero r] [NeZero q] (rDivides : r ∣ q)
    (χ : DirichletCharacter ℂ r) (k : ℕ) (kPositive : 0 < k) :
    ‖gaussSum (DirichletCharacter.changeLevel rDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod q))‖ ≤
      Real.sqrt χ.conductor * ∑ f ∈ k.divisors.filter (fun f => χ.conductor * f ∣ q), (f : ℝ) := by
  have conductorNonzero : χ.conductor ≠ 0 := fun zero => NeZero.ne r
    (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mp zero)
  let _ : NeZero χ.conductor := ⟨conductorNonzero⟩
  have inductionBound := norm_induced_gauss_le (χ.conductor_dvd_level.trans rDivides)
    χ.primitiveCharacter_isPrimitive k kPositive
  rw [DirichletCharacter.changeLevel_trans χ.primitiveCharacter χ.conductor_dvd_level rDivides,
    DirichletCharacter.changeLevel_primitiveCharacter] at inductionBound
  exact inductionBound

theorem norm_dirichlet_gauss_standard {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt χ.conductor := by
  have induced := norm_dirichlet_gauss_induced (dvd_refl r) χ 1 (by decide)
  have onlyOne : ((1 : ℕ).divisors.filter (fun f => χ.conductor * f ∣ r)) = {1} := by
    ext f
    simp only [Nat.divisors_one, mem_filter, mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, by simpa only [mul_one] using χ.conductor_dvd_level⟩
  rw [onlyOne] at induced
  simpa [DirichletCharacter.changeLevel_self, AddChar.mulShift_one] using induced


end
end PacketGaussBound

end

section

namespace PacketPrincipal

open Finset Filter MeasureTheory GoldbachTwistedMellin
open scoped BigOperators Topology

noncomputable def primitiveZeroWindow (p : ℕ × ℕ) (m : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (m:ℂ) * transform (p.1:ℝ) (p.2:ℝ) (2*Real.pi*t) s

theorem prefix_mode_scale_le {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    {s : ℂ} (hs : (1/2:ℝ) ≤ s.re) :
    (p.1:ℝ)^(2*s.re-1) ≤ (n:ℝ)^(2*s.re-1) := by
  obtain ⟨_,h₁,_,h₂⟩ := prefixBlocks_valid hp
  have hpn : p.1 ≤ n := by omega
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpn) (by linarith only [hs])

theorem primitiveZeroWindow_continuous {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    (m : ℕ) (s : ℂ) : Continuous (primitiveZeroWindow p m s) := by
  obtain ⟨h₁,h₂,_,_⟩ := prefixBlocks_valid hp
  have ha : (0:ℝ) < p.1 := by exact_mod_cast h₁
  have hab : (p.1:ℝ)+1 ≤ (p.2:ℝ) := by exact_mod_cast h₂
  unfold primitiveZeroWindow
  exact continuous_const.mul ((PacketCorrectionPartition.continuous_block_transform ha hab s).comp
    (by fun_prop : Continuous (fun t : ℝ => 2*Real.pi*t)))

theorem primitiveZeroWindow_masked_energy_le {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    (m : ℕ) {s : ℂ} (hσ : s.re ≤ 1) (c : ℝ) {mask : Set ℝ} (hmask : MeasurableSet mask) :
    (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖primitiveZeroWindow p m s (u-c)‖^2) t) ≤
      (m:ℝ)^2 * (p.1:ℝ)^(2*s.re-1) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := prefixBlocks_valid hp
  have hX : (1:ℝ) ≤ p.1 := by exact_mod_cast h₁
  have hab : (p.1:ℝ)+1 ≤ p.2 := by exact_mod_cast h₂
  have hb : (p.2:ℝ)+1 ≤ 2*(p.1:ℝ) := by exact_mod_cast h₃
  let F (t : ℝ) := transform (p.1:ℝ) (p.2:ℝ) (2*Real.pi*t) s
  have hEnergy := PacketWindowPlancherel.tapered_mode_masked_energy_le hX le_rfl hab hb hσ c hmask
  change (∫ t in (0:ℝ)..1, mask.indicator (fun u => ‖(m:ℂ)*F (u-c)‖^2) t) ≤ _
  rw [masked_translated_window_const_mul mask F c (m:ℂ), Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _)

theorem eventually_primitiveZeroWindow_energy_le :
    ∀ᶠ n : ℕ in atTop, ∀ A B r : ℕ, 0 < r → 640*(A+3) ≤ B →
      ∀ (p : ℕ × ℕ), p ∈ prefixBlocks (n-2) →
      ∀ (m : ℕ) (s : ℂ), s.re ≤ 1 →
      ∀ (coefficient : ℕ → ℕ → ℂ),
      (∀ q ∈ largeOddDenominators n B,
        ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
          ¬r ∣ q → coefficient q a = 0) →
      (∀ q ∈ largeOddConductorMultiples n B r,
        ∀ a ∈ (Finset.range (q+1)).filter (fun a => a.Coprime q),
          ‖coefficient q a‖^2 ≤ (r:ℝ)/(q.totient:ℝ)^2) →
      weightedWindowEnergy n B coefficient (primitiveZeroWindow p m s) ≤
        (27*oddGridConstant*(2:ℝ)^A)*((m:ℝ)^2*(p.1:ℝ)^(2*s.re-1)) /
          (1+Real.log (n:ℝ))^A := by
  filter_upwards [eventually_weightedWindowEnergy_le_real_log]
    with n hMode A B r hr hB p hp m s hσ coefficient hZero hCoeff
  exact hMode A B r hr hB coefficient (primitiveZeroWindow p m s) _
    (primitiveZeroWindow_continuous hp m s) (by positivity)
    (fun c _mask hmask => primitiveZeroWindow_masked_energy_le hp m hσ c hmask)
    hZero hCoeff

noncomputable def primitiveWindowCoefficient {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (q a : ℕ) : ℂ :=
  if h : 0 < q ∧ r ∣ q then
    haveI : NeZero q := ⟨h.1.ne'⟩
    additiveWeight (a : ZMod q) (DirichletCharacter.changeLevel h.2 χ)
  else 0

theorem primitiveWindowCoefficient_of_dvd {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hd : r ∣ q) (a : ℕ) :
    primitiveWindowCoefficient χ q a =
      additiveWeight (a : ZMod q) (DirichletCharacter.changeLevel hd χ) := by
  unfold primitiveWindowCoefficient
  rw [dif_pos ⟨NeZero.pos q, hd⟩]

theorem primitiveWindowCoefficient_eq_zero_of_not_dvd {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) {q : ℕ} (h : ¬r ∣ q) (a : ℕ) :
    primitiveWindowCoefficient χ q a = 0 := by
  simp [primitiveWindowCoefficient, h]

theorem primitiveWindowCoefficient_sq_le {r q : ℕ} [NeZero r] [NeZero q]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hd : r ∣ q)
    {a : ℕ} (ha : a.Coprime q) :
    ‖primitiveWindowCoefficient χ q a‖^2 ≤ (r:ℝ)/(q.totient:ℝ)^2 := by
  have hr : (DirichletCharacter.changeLevel hd χ).conductor = r :=
    (χ.conductor_changeLevel hd).trans hχ
  have hGauss' : ‖gaussSum (DirichletCharacter.changeLevel hd χ)⁻¹ ZMod.stdAddChar‖ ≤
      Real.sqrt ((DirichletCharacter.changeLevel hd χ).conductor:ℝ) := by
    simpa only [DirichletCharacter.conductor_inv] using
      PacketGaussBound.norm_dirichlet_gauss_standard (DirichletCharacter.changeLevel hd χ)⁻¹
  rw [primitiveWindowCoefficient_of_dvd χ hd]
  simpa only [hr] using PacketCorrectionPartition.additiveWeight_sq_le_conductor
    (DirichletCharacter.changeLevel hd χ) ((ZMod.isUnit_iff_coprime a q).mpr ha) hGauss'

theorem eventually_primitive_character_window_energy_le :
    ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 640*(A+3) ≤ B →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ (p : ℕ × ℕ), p ∈ prefixBlocks (n-2) →
      ∀ (m : ℕ) (s : ℂ), s.re ≤ 1 →
      weightedWindowEnergy n B (primitiveWindowCoefficient χ) (primitiveZeroWindow p m s) ≤
        (27*oddGridConstant*(2:ℝ)^A)*((m:ℝ)^2*(p.1:ℝ)^(2*s.re-1)) /
          (1+Real.log (n:ℝ))^A := by
  filter_upwards [eventually_primitiveZeroWindow_energy_le] with n hMode
  intro A B hB r _ χ hχ p hp m s hσ
  apply hMode A B r (NeZero.pos r) hB p hp m s hσ (primitiveWindowCoefficient χ)
  · intro q _ a _ hd
    exact primitiveWindowCoefficient_eq_zero_of_not_dvd χ hd a
  · intro q hq a ha
    obtain ⟨hq0,_,hrq,_⟩ := mem_largeOddConductorMultiples.mp hq
    let _ : NeZero q := ⟨hq0.ne'⟩
    exact primitiveWindowCoefficient_sq_le χ hχ hrq (mem_filter.mp ha).2

end PacketPrincipal

end

section

namespace PacketNearModeExpansion

open Complex Finset Goldbach GoldbachTwistedMellin DirichletCharacter MeasureTheory
open PacketCanonicalDiscrepancy (cutoff)
open PacketCorrectionPartition PacketPrincipal
open scoped Classical

noncomputable section

abbrev CharacterTag := Σ r : ℕ, DirichletCharacter ℂ r
abbrev ZeroTag := Σ _ : CharacterTag, ℂ
abbrev ZeroCopy := Σ _ : ZeroTag, ℕ
abbrev Mode := (ℕ × ℕ) × ZeroCopy

def primitiveFamily (Q : ℕ) : Finset CharacterTag :=
  (Icc 1 Q).sigma fun r => univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive)

def globalZeros (n : ℕ) (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  if h : r = 0 then ∅ else
    letI : NeZero r := ⟨h⟩
    blockZerosOn χ (n,n) (near n (cutoff n))

def zeroOrder (i : ZeroTag) : ℕ :=
  if h : i.1.1 = 0 then 0 else
    letI : NeZero i.1.1 := ⟨h⟩
    analyticOrderNatAt (regularizedL i.1.2) i.2

def zeroTags (n : ℕ) : Finset ZeroTag :=
  (primitiveFamily (cutoff n)).sigma fun i => globalZeros n i.1 i.2

def copies (n : ℕ) : Finset ZeroCopy :=
  (zeroTags n).sigma fun z => range (zeroOrder z)

def modes (n : ℕ) : Finset Mode :=
  (prefixBlocks (n-2)).toFinset ×ˢ copies n

def modeWindow (n : ℕ) (i : Mode) (q a : ℕ) (β : ℝ) : ℂ :=
  if h : i.2.1.1.1 = 0 then 0 else
    letI : NeZero i.2.1.1.1 := ⟨h⟩
    if i.1 ∈ prefixBlocks (n-2) ∧
        i.2.1.2 ∈ blockZerosOn i.2.1.1.2 i.1 (near n (cutoff n)) then
      primitiveWindowCoefficient i.2.1.1.2 q a * primitiveZeroWindow i.1 1 i.2.1.2 β
    else 0

theorem prefixBlocks_length_le_log (m : ℕ) : (prefixBlocks m).length ≤ Nat.log 2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 2
    · rw [prefixBlocks, dite_eq_left hm]
      exact Nat.zero_le _
    · have hbig : 2 ≤ m := by omega
      rw [prefixBlocks, dite_eq_right hm, List.length_cons,
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) hbig]
      exact Nat.succ_le_succ (ih (m / 2) (Nat.div_lt_self (by omega) (by decide)))

private theorem prefixBlocks_head_not_mem {m : ℕ} (hm : 2 ≤ m) :
    (m / 2 + 2, m + 2) ∉ prefixBlocks (m / 2) := by
  intro h
  have hp := (prefixBlocks_valid h).2.2.2
  dsimp at hp
  have hh := Nat.div_lt_self (by omega : 0 < m) (by decide : 1 < 2)
  omega

theorem sum_prefixBlocks_toFinset {α : Type*} [AddCommMonoid α] (m : ℕ) (f : (ℕ × ℕ) → α) :
    ((prefixBlocks m).map f).sum = ∑ p ∈ (prefixBlocks m).toFinset, f p := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < 2
    · rw [prefixBlocks, dite_eq_left hm]
      simp
    · have hbig : 2 ≤ m := by omega
      have hhead : (m / 2 + 2, m + 2) ∉ (prefixBlocks (m / 2)).toFinset :=
        fun h => prefixBlocks_head_not_mem hbig (List.mem_toFinset.mp h)
      rw [prefixBlocks, dite_eq_right hm, List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert hhead, ih (m/2) (Nat.div_lt_self (by omega) (by decide))]

theorem nearModes_card_le (n : ℕ) :
    (modes n).card ≤ Nat.log 2 (n+2) * ∑ z ∈ zeroTags n, zeroOrder z := by
  rw [modes, card_product, copies, card_sigma]
  simp only [card_range]
  exact Nat.mul_le_mul_right _
    ((List.toFinset_card_le _).trans ((prefixBlocks_length_le_log _).trans
      (Nat.log_mono_right (by omega))))

theorem continuous_modeWindow (n : ℕ) (j : Mode) (q a : ℕ) :
    Continuous (modeWindow n j q a) := by
  unfold modeWindow
  split_ifs with h hp
  · exact continuous_const
  · exact (primitiveZeroWindow_continuous hp.1 1 j.2.1.2).const_mul _
  · exact continuous_const

private theorem character_copies_sum (n : ℕ) (hn : 2 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) (r q a : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (β : ℝ) :
    (∑ z ∈ globalZeros n r χ,
      ∑ j ∈ range (zeroOrder (⟨⟨r,χ⟩,z⟩ : ZeroTag)),
        modeWindow n (p,⟨⟨⟨r,χ⟩,z⟩,j⟩) q a β) =
      primitiveWindowCoefficient χ q a * blockTermOn χ p (near n (cutoff n)) β := by
  let localZeros := blockZerosOn χ p (near n (cutoff n))
  let contribution (z : ℂ) := ∑ j ∈ range (zeroOrder (⟨⟨r,χ⟩,z⟩ : ZeroTag)),
    modeWindow n (p,⟨⟨⟨r,χ⟩,z⟩,j⟩) q a β
  have hsub : localZeros ⊆ globalZeros n r χ := by
    simpa only [localZeros, globalZeros, dite_eq_right (NeZero.ne r)] using
      blockZerosOn_subset_global χ hn hp (near n (cutoff n))
  have hout (z : ℂ) (_ : z ∈ globalZeros n r χ) (hz : z ∉ localZeros) : contribution z = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [modeWindow, NeZero.ne r, localZeros, hp, hz]
  calc
    _ = ∑ z ∈ localZeros, contribution z := (sum_subset hsub hout).symm
    _ = _ := by
      rw [blockTermOn, mul_sum]
      apply sum_congr rfl
      intro z hz
      dsimp only [localZeros] at hz
      have hIn : p ∈ prefixBlocks (n-2) ∧ z ∈ blockZerosOn χ p (near n (cutoff n)) := ⟨hp,hz⟩
      simp only [contribution, modeWindow, zeroOrder, dite_eq_right (NeZero.ne r),
        ite_eq_left hIn, primitiveZeroWindow, Nat.cast_one, one_mul]
      let m := analyticOrderNatAt (regularizedL χ) z
      let c := primitiveWindowCoefficient χ q a
      let w := transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z
      calc
        _ = (range m).card • (c * w) := Finset.sum_eq_card_nsmul (fun _ _ => rfl)
        _ = _ := by rw [Finset.card_range, nsmul_eq_mul]; ring

theorem block_characters_eq_copies (n : ℕ) (hn : 2 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) (q : ℕ) [NeZero q] (hq : q ≤ cutoff n) (a : ℕ) (β : ℝ) :
    (∑ χ : DirichletCharacter ℂ q,
      additiveWeight (a : ZMod q) χ * primitiveBlockTermOn χ p (near n (cutoff n)) β) =
      ∑ j ∈ copies n, modeWindow n (p,j) q a β := by
  let f (r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
    if hr : r = 0 then 0 else
      letI : NeZero r := ⟨hr⟩
      primitiveWindowCoefficient χ q a * blockTermOn χ p (near n (cutoff n)) β
  have hf (χ : DirichletCharacter ℂ q) :
      additiveWeight (a : ZMod q) χ * primitiveBlockTermOn χ p (near n (cutoff n)) β =
        f χ.conductor χ.primitiveCharacter := by
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    simp only [f, dite_eq_right χ.conductor_ne_zero]
    rw [primitiveWindowCoefficient_of_dvd _ χ.conductor_dvd_level, changeLevel_primitiveCharacter]
    rfl
  let sumFiber (r : ℕ) :=
    ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive), f r ψ
  have hsub : q.divisors ⊆ Icc 1 (cutoff n) := by
    intro r hr
    have hd := (Nat.mem_divisors.mp hr).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (NeZero.pos q), (Nat.le_of_dvd (NeZero.pos q) hd).trans hq⟩
  have hzero (r : ℕ) (hr : r ∈ Icc 1 (cutoff n)) (hnd : r ∉ q.divisors) : sumFiber r = 0 := by
    have hr0 : r ≠ 0 := (show 0 < r from (mem_Icc.mp hr).1).ne'
    let _ : NeZero r := ⟨hr0⟩
    have hNo : ¬r ∣ q := fun h => hnd (Nat.mem_divisors.mpr ⟨h, NeZero.ne q⟩)
    apply sum_eq_zero
    intro ψ _
    simp [f, hr0, primitiveWindowCoefficient_eq_zero_of_not_dvd ψ hNo]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, f χ.conductor χ.primitiveCharacter :=
      sum_congr rfl (fun χ _ => hf χ)
    _ = ∑ r ∈ q.divisors, sumFiber r := sum_by_conductor q f
    _ = ∑ r ∈ Icc 1 (cutoff n), sumFiber r := sum_subset hsub hzero
    _ = _ := by
      simp only [copies, zeroTags, primitiveFamily, sum_sigma]
      apply sum_congr rfl
      intro r hr
      let _ : NeZero r := ⟨(show 0 < r from (mem_Icc.mp hr).1).ne'⟩
      apply sum_congr rfl
      intro ψ _
      simpa only [f, dite_eq_right (NeZero.ne r)] using (character_copies_sum n hn hp r q a ψ β).symm

theorem near_arcPart_eq_modes (n : ℕ) (hn : 2 ≤ n) (q : ℕ) [NeZero q]
    (hq : q ≤ cutoff n) (a : ℕ) (β : ℝ) :
    arcPart n q a (near n (cutoff n)) β = ∑ j ∈ modes n, modeWindow n j q a β := by
  rw [arcPart, dite_eq_right (NeZero.ne q), correctionOn_eq_primitive_profiles,
    sum_prefixBlocks_toFinset, modes, sum_product]
  apply sum_congr rfl
  intro p hp
  exact block_characters_eq_copies n hn (List.mem_toFinset.mp hp) q hq a β

end
end PacketNearModeExpansion

end

section

namespace PacketLargeOddResidual

open Finset Filter MeasureTheory
open DeepThreeQuarters (weightedSum)
open PacketCanonicalDiscrepancy
open scoped Topology

noncomputable section

def largeOddDenominators (n B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (cutoff n)).filter
    (fun q => (Nat.log 2 (n + 2)) ^ B < q / 2 ^ (q.factorization 2))

def correctionAt (n q a : ℕ) (t : ℝ) : ℂ :=
  correction n q a (t - (a : ℝ) / q)

def residualAt (n q a : ℕ) (t : ℝ) : ℂ :=
  weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
    PacketNarrowContour.fullPole n q (t - (a : ℝ) / q)

private def maskedDenominatorSquare (n : ℕ) (f : ℕ → ℕ → ℝ → ℂ)
    (q : ℕ) (t : ℝ) : ℝ :=
  ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
    (resonantMask n q a).indicator (fun u => ‖f q a u‖ ^ 2) t

def squareEnergyOver (n : ℕ) (denominators : Finset ℕ) (f : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ denominators, maskedDenominatorSquare n f q t

private theorem squareEnergy_integrable (n : ℕ) (denominators : Finset ℕ)
    (f : ℕ → ℕ → ℝ → ℂ) (hf : ∀ q a, Continuous (f q a)) :
    IntervalIntegrable (fun t => ∑ q ∈ denominators, maskedDenominatorSquare n f q t) volume
      (0 : ℝ) 1 := by
  have hTerm (q a : ℕ) :
      IntervalIntegrable ((resonantMask n q a).indicator (fun u => ‖f q a u‖ ^ 2)) volume
        (0 : ℝ) 1 := by
    have h : IntervalIntegrable (fun u => ‖f q a u‖ ^ 2) volume (0 : ℝ) 1 :=
      ((hf q a).norm.pow 2).intervalIntegrable _ _
    exact ⟨h.1.indicator (measurable_resonantMask n q a), h.2.indicator (measurable_resonantMask n q a)⟩
  have hSum (q : ℕ) : IntervalIntegrable (maskedDenominatorSquare n f q) volume (0 : ℝ) 1 := by
    unfold maskedDenominatorSquare
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum
      ((Finset.range (q + 1)).filter fun a => a.Coprime q) (fun a _ => hTerm q a)
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum denominators (fun q _ => hSum q)

theorem residual_energy_le (n B : ℕ) :
    squareEnergyOver n (largeOddDenominators n B) (residualAt n) ≤
      2 * (energy n + squareEnergyOver n (largeOddDenominators n B) (correctionAt n)) := by
  let selected := largeOddDenominators n B
  let all := Finset.Icc 1 (cutoff n)
  have hSub : selected ⊆ all := Finset.filter_subset _ _
  have hCorrection (q a : ℕ) : Continuous (correctionAt n q a) :=
    (continuous_correction n q a).comp (continuous_id.sub continuous_const)
  have hResidualEq (q a : ℕ) (t : ℝ) :
      residualAt n q a t = discrepancy n q a t - correctionAt n q a t := by
    simp [discrepancy, residualAt, correctionAt]
  have hResidual (q a : ℕ) : Continuous (residualAt n q a) := by
    have heq : residualAt n q a = discrepancy n q a - correctionAt n q a :=
      funext (hResidualEq q a)
    rw [heq]
    exact (continuous_discrepancy n q a).sub (hCorrection q a)
  have hTerm (q a : ℕ) (t : ℝ) :
      (resonantMask n q a).indicator (fun u => ‖residualAt n q a u‖ ^ 2) t ≤
        2 * ((resonantMask n q a).indicator (fun u => ‖discrepancy n q a u‖ ^ 2) t +
          (resonantMask n q a).indicator (fun u => ‖correctionAt n q a u‖ ^ 2) t) := by
    by_cases ht : t ∈ resonantMask n q a
    · simp only [Set.indicator_of_mem ht, hResidualEq]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      nlinarith only [sq_nonneg (‖discrepancy n q a t‖ - ‖correctionAt n q a t‖)]
    · simp [Set.indicator_of_notMem ht]
  let error (t : ℝ) := ∑ q ∈ all, maskedDenominatorSquare n (discrepancy n) q t
  let zero (t : ℝ) := ∑ q ∈ selected, maskedDenominatorSquare n (correctionAt n) q t
  have hErrorInt : IntervalIntegrable error volume (0 : ℝ) 1 :=
    squareEnergy_integrable n all _ (continuous_discrepancy n)
  have hZeroInt : IntervalIntegrable zero volume (0 : ℝ) 1 :=
    squareEnergy_integrable n selected _ hCorrection
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 2 * (error t + zero t) := by
      apply intervalIntegral.integral_mono_on zero_le_one (squareEnergy_integrable n selected _ hResidual)
        ((hErrorInt.add hZeroInt).const_mul 2)
      intro t _
      have hPoint (q : ℕ) :
          maskedDenominatorSquare n (residualAt n) q t ≤
            2 * (maskedDenominatorSquare n (discrepancy n) q t +
              maskedDenominatorSquare n (correctionAt n) q t) := by
        unfold maskedDenominatorSquare
        calc
          _ ≤ ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), _ :=
            Finset.sum_le_sum fun a _ => hTerm q a t
          _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hError :
          (∑ q ∈ selected, maskedDenominatorSquare n (discrepancy n) q t) ≤ error t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSub
        intro q _ _
        apply Finset.sum_nonneg
        intro a _
        by_cases ha : t ∈ resonantMask n q a
        · rw [Set.indicator_of_mem ha]
          exact sq_nonneg _
        · rw [Set.indicator_of_notMem ha]
      calc
        _ ≤ ∑ q ∈ selected, 2 * (maskedDenominatorSquare n (discrepancy n) q t +
              maskedDenominatorSquare n (correctionAt n) q t) :=
          Finset.sum_le_sum fun q _ => hPoint q
        _ = 2 * ((∑ q ∈ selected, maskedDenominatorSquare n (discrepancy n) q t) + zero t) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ _ := by gcongr
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hErrorInt hZeroInt]
      rfl

theorem frozen_large_odd_of_correction
    (hCorrection : ∃ B : ℕ, ∀ᶠ n : ℕ in atTop,
      squareEnergyOver n (largeOddDenominators n B) (correctionAt n) ≤
        (1 / 12800000 : ℝ) * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2) :
    (∃ (x1 : ℕ) (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ));     have x6 : ℕ := ⌊(↑x3 : ℝ) ^ (2 / 7 : ℝ)⌋₊;     have x7 : Set ℝ := {x7 : ℝ | (1 / 2 : ℝ) < (∑ x8 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / (↑x5 : ℝ)};     have x8 : (ℕ → ℂ) → ℝ → ℂ := fun (x8 : ℕ → ℂ) (x9 : ℝ) => ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), x8 x10 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I);     ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x10 ∈ Finset.Icc (1 : ℕ) x6 with Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ x1 < x10 / (2 : ℕ) ^ (x10.factorization : ℕ → ℕ) (2 : ℕ), ∑ x11 ∈ Finset.range (x10 + (1 : ℕ)) with x11.Coprime x10, ({x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑x6 : ℝ) / ((↑x10 : ℝ) * (↑x3 : ℝ))} ∩ x7).indicator (fun (x12 : ℝ) => ‖x8 (fun (x13 : ℕ) => (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13) : ℂ)) x12 - (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℂ) / (↑x10.totient : ℂ) * x8 (fun (x13 : ℕ) => (1 : ℂ)) (x12 - (↑x11 : ℝ) / (↑x10 : ℝ))‖ ^ (2 : ℕ)) x9 ≤ (↑x3 : ℝ) / ((3200000 : ℝ) * ((1 : ℝ) + Real.log (↑x3 : ℝ)) ^ (2 : ℕ))) := by
  obtain ⟨B, hB⟩ := hCorrection
  have hDiscrepancy := energy_eventually_le (A := 1 / 12800000) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.and hDiscrepancy)
  refine ⟨B, N, ?_⟩
  intro n hn
  have h := hN n hn
  have hResidual : squareEnergyOver n (largeOddDenominators n B) (residualAt n) ≤
      (n : ℝ) / (3200000 * (1 + Real.log (n : ℝ)) ^ 2) := by
    calc
      _ ≤ 2 * (energy n + squareEnergyOver n (largeOddDenominators n B) (correctionAt n)) :=
        residual_energy_le n B
      _ ≤ 2 * ((1 / 12800000 : ℝ) * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 +
          (1 / 12800000 : ℝ) * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h.2 h.1) (by norm_num)
      _ = _ := by rw [div_mul_eq_div_div]; ring
  simpa only [squareEnergyOver, largeOddDenominators, maskedDenominatorSquare, resonantMask, length,
    cutoff, residualAt, PacketNarrowContour.fullPole, weightedSum, Complex.ofReal_one] using hResidual

end
end PacketLargeOddResidual

end

section

namespace PacketLargeOddResidual

open Finset Filter MeasureTheory
open scoped Topology

theorem squareEnergyOver_sum_modes_le {ι : Type*} (n B : ℕ) (modes : Finset ι)
    (f : ι → ℕ → ℕ → ℝ → ℂ) (hf : ∀ i q a, Continuous (f i q a)) :
    squareEnergyOver n (largeOddDenominators n B) (fun q a t => ∑ i ∈ modes, f i q a t) ≤
      (modes.card : ℝ) * ∑ i ∈ modes, squareEnergyOver n (largeOddDenominators n B) (f i) := by
  let arcs : Finset (Σ _ : ℕ, ℕ) := (largeOddDenominators n B).sigma
    (fun q => (Finset.range (q + 1)).filter (fun a => a.Coprime q))
  have h := PacketFiniteModeEnergy.square_sum_integral_le modes arcs
    (fun p => PacketCanonicalDiscrepancy.resonantMask n p.1 p.2)
    (fun i p => f i p.1 p.2)
    (fun p => PacketCanonicalDiscrepancy.measurable_resonantMask n p.1 p.2)
    (fun i p => hf i p.1 p.2)
  simp only [arcs, Finset.sum_sigma] at h
  exact h

theorem summed_mode_energy_eventually_le {ι : Type*} (B D : ℕ) {C E : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (modes : ℕ → Finset ι) (f : ℕ → ι → ℕ → ℕ → ℝ → ℂ)
    (hf : ∀ n i q a, Continuous (f n i q a))
    (hCard : ∀ᶠ n : ℕ in atTop, ((modes n).card : ℝ) ≤ C * (PacketPrincipal.poleLog n : ℝ) ^ D)
    (hEnergy : ∀ᶠ n : ℕ in atTop, ∀ i ∈ modes n,
      squareEnergyOver n (largeOddDenominators n B) (f n i) ≤
        E * (n : ℝ) / (PacketPrincipal.poleLog n : ℝ) ^ (2 * D + 3)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      squareEnergyOver n (largeOddDenominators n B)
        (fun q a t => ∑ i ∈ modes n, f n i q a t) ≤
        ε * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  intro ε hε
  have hu : Tendsto (fun n : ℕ => (PacketPrincipal.poleLog n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp PacketPrincipal.poleLog_tendsto
  have huLarge := (tendsto_atTop.1 hu) (max 1 (4 * C ^ 2 * E / ε))
  filter_upwards [hCard, hEnergy, huLarge, eventually_ge_atTop (2 : ℕ)] with n hCard' hEnergy' hLarge hn
  let u : ℝ := PacketPrincipal.poleLog n
  let scale := 1 + Real.log (n : ℝ)
  have hu1 : 1 ≤ u := (le_max_left ..).trans hLarge
  have hu0 := zero_lt_one.trans_le hu1
  have hscale : 0 < scale := by
    dsimp [scale]
    linarith only [Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)]
  have hcomparison : scale ≤ 2 * u :=
    PacketPrincipal.pole_log_comparison hn
  have hScaleSquare : scale ^ 2 ≤ (2 * u) ^ 2 :=
    pow_le_pow_left₀ hscale.le hcomparison 2
  have hpart : ∀ i ∈ modes n, squareEnergyOver n (largeOddDenominators n B) (f n i) ≤
      E * (n : ℝ) / u ^ (2 * D + 3) := hEnergy'
  have hsum :
      squareEnergyOver n (largeOddDenominators n B) (fun q a t => ∑ i ∈ modes n, f n i q a t) ≤
        C ^ 2 * E * (n : ℝ) / u ^ 3 := by
    calc
      _ ≤ ((modes n).card : ℝ) *
          ∑ i ∈ modes n, squareEnergyOver n (largeOddDenominators n B) (f n i) :=
        squareEnergyOver_sum_modes_le n B (modes n) (f n) (hf n)
      _ ≤ ((modes n).card : ℝ) *
          (∑ _i ∈ modes n, E * (n : ℝ) / u ^ (2 * D + 3)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpart) (Nat.cast_nonneg _)
      _ = ((modes n).card : ℝ) ^ 2 * (E * (n : ℝ) / u ^ (2 * D + 3)) := by
        simp [nsmul_eq_mul]
        ring
      _ ≤ (C * u ^ D) ^ 2 * (E * (n : ℝ) / u ^ (2 * D + 3)) := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard' 2)
        positivity
      _ = _ := by
        rw [mul_pow, show 2 * D + 3 = D * 2 + 3 by omega, pow_add, pow_mul]
        field_simp
  have hthreshold : 4 * C ^ 2 * E / ε ≤ u := (le_max_right ..).trans hLarge
  have hcoef : 4 * C ^ 2 * E / u ≤ ε := by
    apply (div_le_iff₀ hu0).mpr
    exact ((div_le_iff₀ hε).mp hthreshold).trans_eq (mul_comm _ _)
  change _ ≤ ε * (n : ℝ) / scale ^ 2
  apply (le_div_iff₀ (pow_pos hscale 2)).mpr
  calc
    _ ≤ (C ^ 2 * E * (n : ℝ) / u ^ 3) * (2 * u) ^ 2 :=
      mul_le_mul hsum hScaleSquare (sq_nonneg _) (by positivity)
    _ = (4 * C ^ 2 * E / u) * (n : ℝ) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)

end PacketLargeOddResidual

end

section

namespace PacketLargeOddResidual

open Filter PacketCorrectionPartition PacketCanonicalDiscrepancy
open scoped Topology

noncomputable section

def spectralEnergy (n B : ℕ) (keep : ℕ → ℂ → Prop) : ℝ :=
  maskedEnergy n (largeDenominators n B) (fun q a => arcPart n q a keep)

theorem frozen_large_odd_of_spectral_energies
    (hNear : ∃ B : ℕ, ∀ᶠ n : ℕ in atTop,
      spectralEnergy n B (near n (cutoff n)) ≤
        (1 / 115200000 : ℝ) * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2)
    (hFar : ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
      spectralEnergy n B (far n (cutoff n)) ≤
        (1 / 115200000 : ℝ) * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2)
    (hHigh : ∀ B : ℕ, ∀ᶠ n : ℕ in atTop,
      spectralEnergy n B (high n (cutoff n)) ≤
        (1 / 115200000 : ℝ) * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2) :
    (∃ (x1 : ℕ) (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ));     have x6 : ℕ := ⌊(↑x3 : ℝ) ^ (2 / 7 : ℝ)⌋₊;     have x7 : Set ℝ := {x7 : ℝ | (1 / 2 : ℝ) < (∑ x8 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / (↑x5 : ℝ)};     have x8 : (ℕ → ℂ) → ℝ → ℂ := fun (x8 : ℕ → ℂ) (x9 : ℝ) => ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), x8 x10 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I);     ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x10 ∈ Finset.Icc (1 : ℕ) x6 with Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ x1 < x10 / (2 : ℕ) ^ (x10.factorization : ℕ → ℕ) (2 : ℕ), ∑ x11 ∈ Finset.range (x10 + (1 : ℕ)) with x11.Coprime x10, ({x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑x6 : ℝ) / ((↑x10 : ℝ) * (↑x3 : ℝ))} ∩ x7).indicator (fun (x12 : ℝ) => ‖x8 (fun (x13 : ℕ) => (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13) : ℂ)) x12 - (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℂ) / (↑x10.totient : ℂ) * x8 (fun (x13 : ℕ) => (1 : ℂ)) (x12 - (↑x11 : ℝ) / (↑x10 : ℝ))‖ ^ (2 : ℕ)) x9 ≤ (↑x3 : ℝ) / ((3200000 : ℝ) * ((1 : ℝ) + Real.log (↑x3 : ℝ)) ^ (2 : ℕ))) := by
  apply frozen_large_odd_of_correction
  obtain ⟨B, hNear⟩ := hNear
  refine ⟨B, ?_⟩
  filter_upwards [hNear, hFar B, hHigh B] with n hn hf hh
  calc
    _ ≤ 3 * (spectralEnergy n B (near n (cutoff n)) +
        spectralEnergy n B (far n (cutoff n)) + spectralEnergy n B (high n (cutoff n))) :=
      correction_energy_le_parts n (cutoff n) (largeDenominators n B)
    _ ≤ 3 * ((1 / 115200000 : ℝ) * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 +
        (1 / 115200000 : ℝ) * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 +
        (1 / 115200000 : ℝ) * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hn hf) hh) (by norm_num)
    _ = _ := by ring

end
end PacketLargeOddResidual

end

section

namespace PacketLargeOddResidual

open Finset Filter MeasureTheory GoldbachTwistedMellin
open PacketNearModeExpansion PacketCorrectionPartition
open PacketCanonicalDiscrepancy (cutoff resonantMask)
open PacketPrincipal hiding largeOddDenominators
open scoped Classical Topology

noncomputable section

private def shiftedModeWindow (n : ℕ) (j : Mode) (q a : ℕ) (t : ℝ) : ℂ :=
  modeWindow n j q a (t - (a : ℝ) / q)

private theorem modeEnergy_eventually_le (A B : ℕ) (hB : 640 * (A + 3) ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ j ∈ modes n,
      squareEnergyOver n (largeOddDenominators n B) (shiftedModeWindow n j) ≤
        (27 * oddGridConstant) * (n : ℝ) / (poleLog n : ℝ) ^ A := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_resonant_large_odd_conductor_weight]
    with n hn hGrid j hj
  have hpj := mem_product.mp (show j ∈ (prefixBlocks (n-2)).toFinset ×ˢ copies n from hj)
  have hp := List.mem_toFinset.mp hpj.1
  have hzj := (mem_sigma.mp (show j.2 ∈ (zeroTags n).sigma
    (fun z => range (zeroOrder z)) from hpj.2)).1
  have hcj := (mem_sigma.mp (show j.2.1 ∈ (primitiveFamily (cutoff n)).sigma
    (fun i => globalZeros n i.1 i.2) from hzj)).1
  obtain ⟨hr,hχ⟩ := mem_sigma.mp (show j.2.1.1 ∈ (Icc 1 (cutoff n)).sigma
    (fun r => univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive)) from hcj)
  have hPrim := (mem_filter.mp hχ).2
  let r := j.2.1.1.1
  let χ := j.2.1.1.2
  let z := j.2.1.2
  have hrpos : 0 < r := (mem_Icc.mp hr).1
  let _ : NeZero r := ⟨hrpos.ne'⟩
  have hBound0 : 0 ≤ (27 * oddGridConstant) * (n : ℝ) / (poleLog n : ℝ)^A :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) oddGridConstant_pos.le) (Nat.cast_nonneg _))
      (by positivity)
  by_cases hz : z ∈ blockZerosOn χ j.1 (near n (cutoff n))
  · have hσ := blockZerosOn_re_le_one χ j.1 (near n (cutoff n)) z hz
    have hσ₀ := ((mem_blockZerosOn χ j.1 (near n (cutoff n)) z).mp hz).1
    have hEnergyEq :
        shiftedModeWindow n j = fun q a t =>
          primitiveWindowCoefficient χ q a * primitiveZeroWindow j.1 1 z (t - (a : ℝ)/q) := by
      funext q a t
      unfold shiftedModeWindow modeWindow
      have hIn : j.1 ∈ prefixBlocks (n-2) ∧
          z ∈ blockZerosOn χ j.1 (near n (cutoff n)) := ⟨hp,hz⟩
      rw [dite_eq_right (show j.2.1.1.1 ≠ 0 from hrpos.ne'), ite_eq_left hIn]
    rw [hEnergyEq]
    change weightedWindowEnergy n B (primitiveWindowCoefficient χ) (primitiveZeroWindow j.1 1 z) ≤ _
    have hWindow := weightedWindowEnergy_le_conductor_count n B r (primitiveWindowCoefficient χ)
      (primitiveZeroWindow j.1 1 z) ((j.1.1 : ℝ) ^ (2 * z.re - 1))
      (primitiveZeroWindow_continuous hp 1 z) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun c m hm => by
        simpa only [Nat.cast_one, one_pow, one_mul] using
          (primitiveZeroWindow_masked_energy_le hp 1 hσ c (mask := m) hm))
      (fun q _ a _ hnd => primitiveWindowCoefficient_eq_zero_of_not_dvd χ hnd a)
      (fun q hq a ha => by
        obtain ⟨hq₀,_,hd,_⟩ := mem_largeOddConductorMultiples.mp hq
        let _ : NeZero q := ⟨hq₀.ne'⟩
        exact primitiveWindowCoefficient_sq_le χ hPrim hd (mem_filter.mp ha).2)
    have hScale : (j.1.1 : ℝ) ^ (2 * z.re - 1) ≤ (n : ℝ) := by
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact (prefix_mode_scale_le hn hp hσ₀.le).trans (by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hn₁ (show 2*z.re-1 ≤ 1 by linarith only [hσ])))
    have hWeight := hGrid A B r hrpos hB
    calc
      _ ≤ (j.1.1 : ℝ) ^ (2*z.re-1) * (27*oddGridConstant/(poleLog n : ℝ)^A) :=
        hWindow.trans (mul_le_mul_of_nonneg_left hWeight (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ ≤ (n : ℝ) * (27*oddGridConstant/(poleLog n : ℝ)^A) :=
        mul_le_mul_of_nonneg_right hScale
          (div_nonneg (mul_nonneg (by norm_num) oddGridConstant_pos.le) (by positivity))
      _ = _ := by ring
  · have hEnergyEq : shiftedModeWindow n j = fun _ _ _ => 0 := by
      funext q a t
      unfold shiftedModeWindow modeWindow
      have hOut : ¬(j.1 ∈ prefixBlocks (n-2) ∧
          z ∈ blockZerosOn χ j.1 (near n (cutoff n))) := fun h => hz h.2
      rw [dite_eq_right (show j.2.1.1.1 ≠ 0 from hrpos.ne'), ite_eq_right hOut]
    rw [hEnergyEq]
    change (∫ t in (0 : ℝ)..1, ∑ q ∈ largeOddDenominators n B,
      ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        (resonantMask n q a).indicator (fun _ => ‖(0 : ℂ)‖^2) t) ≤ _
    simpa using hBound0

private theorem spectralEnergy_near_eq_modes (n : ℕ) (hn : 2 ≤ n) (B : ℕ) :
    spectralEnergy n B (near n (cutoff n)) =
      squareEnergyOver n (largeOddDenominators n B)
        (fun q a t => ∑ j ∈ modes n, shiftedModeWindow n j q a t) := by
  let F (q a : ℕ) (t : ℝ) := arcPart n q a (near n (cutoff n)) (t-(a : ℝ)/q)
  let G (q a : ℕ) (t : ℝ) := ∑ j ∈ modes n, shiftedModeWindow n j q a t
  change squareEnergyOver n (largeOddDenominators n B) F =
    squareEnergyOver n (largeOddDenominators n B) G
  unfold squareEnergyOver
  apply congrArg (fun f : ℝ → ℝ => ∫ t in (0 : ℝ)..1, f t)
  funext t
  apply sum_congr rfl
  intro q hq
  have hqI := mem_Icc.mp (mem_filter.mp
    (show q ∈ (Icc 1 (cutoff n)).filter (fun d => poleLog n ^ B < poleOddPart d) from hq)).1
  let _ : NeZero q := ⟨(show 0 < q from hqI.1).ne'⟩
  have hFG (a : ℕ) : F q a = G q a := by
    funext u
    exact near_arcPart_eq_modes n hn q hqI.2 a (u - (a : ℝ)/q)
  change (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    (resonantMask n q a).indicator (fun u => ‖F q a u‖^2) t) =
    ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      (resonantMask n q a).indicator (fun u => ‖G q a u‖^2) t
  exact sum_congr rfl (fun a _ => by rw [hFG a])

/-- A polylogarithmic count with multiplicity implies an arbitrarily small
near-one energy budget on denominators with large odd part. -/
theorem nearEnergy_eventually_le_of_count (D : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hCount : ∀ᶠ n : ℕ in atTop,
      (∑ z ∈ zeroTags n, (zeroOrder z : ℝ)) ≤ C * (poleLog n : ℝ)^D) :
    ∃ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      spectralEnergy n B (near n (cutoff n)) ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  let A := 2 * (D + 1) + 3
  let B := 640 * (A + 3)
  have hCard : ∀ᶠ n : ℕ in atTop, ((modes n).card : ℝ) ≤ C * (poleLog n : ℝ)^(D+1) := by
    filter_upwards [hCount] with n hn
    have h : ((modes n).card : ℝ) ≤
        ((Nat.log 2 (n+2) * ∑ z ∈ zeroTags n, zeroOrder z : ℕ) : ℝ) := by
      exact_mod_cast nearModes_card_le n
    rw [Nat.cast_mul, Nat.cast_sum] at h
    change ((modes n).card : ℝ) ≤ (poleLog n : ℝ) * ∑ z ∈ zeroTags n, (zeroOrder z : ℝ) at h
    calc
      _ ≤ _ := h
      _ ≤ (poleLog n : ℝ) * (C * (poleLog n : ℝ)^D) :=
        mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
      _ = _ := by rw [pow_succ]; ring
  have hCont (n : ℕ) (j : Mode) (q a : ℕ) : Continuous (shiftedModeWindow n j q a) :=
    (continuous_modeWindow n j q a).comp (continuous_id.sub continuous_const)
  have h := summed_mode_energy_eventually_le B (D+1) hC
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 27) oddGridConstant_pos.le)
    modes shiftedModeWindow hCont hCard (modeEnergy_eventually_le A B le_rfl)
  refine ⟨B, fun ε hε => ?_⟩
  filter_upwards [h ε hε, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  exact (spectralEnergy_near_eq_modes n hn₂ B).trans_le hn

end
end PacketLargeOddResidual

end

section

open Complex Filter Finset Goldbach GoldbachTwistedMellin OAI.Ostmann
open scoped Classical Topology

noncomputable section
namespace PacketPrimitiveDensity

abbrev CharacterTag (Q : ℕ) := Σ r : Fin Q, DirichletCharacter ℂ (r.val + 1)
abbrev ZeroTag (Q : ℕ) := Σ _ : CharacterTag Q, ℂ

def nonprincipalFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  @Finset.filter (CharacterTag Q) (fun i => i.2.IsPrimitive ∧ i.2 ≠ 1)
    (fun _ => Classical.propDecidable _) univ

theorem mem_nonprincipalFamily {Q : ℕ} {i : CharacterTag Q} :
    i ∈ nonprincipalFamily Q ↔ i.2.IsPrimitive ∧ i.2 ≠ 1 := by
  simp [nonprincipalFamily]

def primitiveFamily (Q : ℕ) : Finset (CharacterTag Q) :=
  univ.filter (fun i => i.2.IsPrimitive)

def selectedNonprincipal (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (nonprincipalFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

def selected (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    Finset (ZeroTag Q) :=
  (primitiveFamily Q).sigma (fun i => F (i.1.val + 1) i.2)

theorem mem_selected {Q : ℕ} {F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ}
    {i : ZeroTag Q} : i ∈ selected Q F ↔ i.1.2.IsPrimitive ∧ i.2 ∈ F _ i.1.2 := by
  simp [selected, primitiveFamily]

def order {Q : ℕ} (i : ZeroTag Q) : ℝ :=
  analyticOrderNatAt (regularizedL i.1.2) i.2

theorem selected_filter_re (Q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (σ : ℝ) :
    (selected Q F).filter (fun i => σ ≤ i.2.re) =
      selected Q (fun r χ => (F r χ).filter (fun z => σ ≤ z.re)) := by
  ext i
  simp only [mem_filter, mem_selected, and_assoc]

private def familyCharacter {Q : ℕ} (i : ↥(nonprincipalFamily Q)) :
    PrimitiveComplexCharacter :=
  ⟨i.val.1.val + 1, Nat.succ_pos _, i.val.2,
    (mem_nonprincipalFamily.mp i.property).1, (mem_nonprincipalFamily.mp i.property).2⟩

private theorem familyCharacter_injective (Q : ℕ) :
    Function.Injective (familyCharacter (Q := Q)) := by
  intro i j h
  have hr : i.val.1 = j.val.1 :=
    Fin.ext (Nat.add_right_cancel (congrArg PrimitiveComplexCharacter.modulus h))
  have hchar := congrArg
    (fun χ : PrimitiveComplexCharacter => (⟨χ.modulus, χ.character⟩ :
      Σ r : ℕ, DirichletCharacter ℂ r)) h
  exact Subtype.ext (Sigma.ext hr (Sigma.mk.inj_iff.mp hchar).2)

/-- Each analytic multiplicity index of a chosen zero yields a distinct Ostmann index.
The injection adapts `GoldbachScaledDensity.densityZeros_order_le_ostmann_count`
to an arbitrary finite selection. -/
theorem nonprincipal_order_le_ostmann {Q : ℕ} (i : ↥(nonprincipalFamily Q))
    {σ T : ℝ} (hσ : 0 < σ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL i.val.2 z = 0) :
    (∑ z ∈ S, analyticOrderNatAt (regularizedL i.val.2) z) ≤
      (V1 (familyCharacter i)).count σ T := by
  let m := fun z : ℂ => analyticOrderNatAt (regularizedL i.val.2) z
  let F := S.attach.sigma (fun z => range (m z.val))
  let χ := familyCharacter i
  have hχ : i.val.2 ≠ 1 := (mem_nonprincipalFamily.mp i.property).2
  have hL : χ.L = i.val.2.LFunction := rfl
  have he : χ.L = regularizedL i.val.2 := by
    simpa only [regularizedL, ite_eq_right hχ] using hL
  let packed (p : ↥F) : V2o χ := by
    obtain ⟨hre, _, hzero⟩ := hS p.val.1.val p.val.1.property
    have hz' : i.val.2.LFunction p.val.1.val = 0 := by
      simpa only [regularizedL, ite_eq_right hχ] using hzero
    have hre' : p.val.1.val.re < 1 := lt_of_not_ge fun h =>
      i.val.2.LFunction_ne_zero_of_one_le_re (Or.inl hχ) h hz'
    refine ⟨⟨p.val.1.val, p.val.2⟩, ⟨hσ.trans_le hre, hre', by rw [hL, hz']⟩, ?_⟩
    rw [he]
    exact mem_range.mp (mem_sigma.mp p.property).2
  let index (p : ↥F) := (V37 χ).symm (packed p)
  have hIndex (p : ↥F) : (V1 χ).zeros (index p) = p.val.1.val := by
    change ((V37 χ) ((V37 χ).symm (packed p))).val.1 = _
    rw [Equiv.apply_symm_apply]
  have hInj : Function.Injective index := by
    intro p p' hp
    have hh := congrArg Subtype.val ((V37 χ).symm.injective hp : packed p = packed p')
    change (p.val.1.val, p.val.2) = (p'.val.1.val, p'.val.2) at hh
    apply Subtype.ext
    refine Sigma.ext (Subtype.ext (congrArg Prod.fst hh)) ?_
    exact heq_of_eq (congrArg Prod.snd hh)
  have hCard : F.card = ((Finset.univ : Finset ↥F).card) := by simp
  calc
    _ = F.card := by simp only [F, card_sigma, card_range, m, Finset.sum_attach]
    _ = (Finset.univ : Finset ↥F).card := hCard
    _ ≤ _ := by
      unfold ComplexZeroEnumeration.count
      apply card_le_card_of_injOn index
      · intro p _
        obtain ⟨hre, him, _⟩ := hS p.val.1.val p.val.1.property
        refine mem_filter.mpr ⟨(ComplexZeroEnumeration.V2r (V1 χ) T _).mpr ?_, ?_⟩
        · rwa [hIndex]
        · rwa [hIndex]
      · intro p _ p' _ h
        exact hInj h

/-- The raw verified density bound on a finite selection of regularized zeros of
primitive nonprincipal characters, including analytic multiplicities. -/
theorem nonprincipal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → χ ≠ 1 → ∀ z ∈ F r χ,
        σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selectedNonprincipal Q F, order i) ≤
        C * ((Q : ℝ)^2 * T)^(3*(1-σ)/(2-σ)) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C, hC, hCount⟩ := OAI.Ostmann.V1f0
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  let g : (↥(nonprincipalFamily Q)) ↪ PrimitiveComplexCharacter :=
    ⟨familyCharacter, familyCharacter_injective Q⟩
  let K := (nonprincipalFamily Q).attach.map g
  have hK : ∀ χ ∈ K, χ.modulus ≤ Q := by
    intro χ hχ
    obtain ⟨i, _, rfl⟩ := mem_map.mp hχ
    exact i.val.1.isLt
  refine le_trans ?_ (hCount Q hQ T σ hT hσ hσ1 K hK)
  rw [selectedNonprincipal, Finset.sum_sigma, show K = (nonprincipalFamily Q).attach.map g from rfl,
    Finset.sum_map, ← Finset.sum_attach (s := nonprincipalFamily Q)]
  apply sum_le_sum
  intro i _
  obtain ⟨hprim, hne⟩ := mem_nonprincipalFamily.mp i.property
  have hh := nonprincipal_order_le_ostmann i (show 0 < σ by linarith only [hσ]) _
    (hF _ i.val.2 i.val.1.isLt hprim hne)
  change (∑ z ∈ F (i.val.1.val+1) i.val.2,
    (analyticOrderNatAt (regularizedL i.val.2) z : ℝ)) ≤
      ((V1 (familyCharacter i)).count σ T : ℝ)
  exact_mod_cast hh

private theorem principal_zero_mem {z : ℂ}
    (hre : 0 < z.re) (hz : regularizedL (1 : DirichletCharacter ℂ 1) z = 0) :
    z ∈ Vx.V59 := by
  have h1 : z ≠ 1 := fun he =>
    regularizedL_ne_zero_at_one (1 : DirichletCharacter ℂ 1) (he ▸ hz)
  have hzeta : riemannZeta z = 0 := by
    rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne h1] at hz
    change (z-1)*(1:DirichletCharacter ℂ 1).LFunction z = 0 at hz
    rw [DirichletCharacter.LFunction_modOne_eq] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h1)
  exact ⟨hre, lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hzeta), hzeta⟩

private theorem principal_order_eq {z : ℂ} (h1 : z ≠ 1) :
    analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z =
      analyticOrderNatAt riemannZeta z := by
  have he : regularizedL (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 z]
      (fun s : ℂ => (s-1)*riemannZeta s) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    rw [regularizedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne (Set.mem_compl_singleton_iff.mp hw)]
    change (w-1)*(1:DirichletCharacter ℂ 1).LFunction w = _
    rw [DirichletCharacter.LFunction_modOne_eq]
  have hAn : AnalyticAt ℂ (fun w : ℂ => w-1) z := analyticAt_id.sub analyticAt_const
  have hZ : AnalyticAt ℂ riemannZeta z := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr h1)] with w hw
    exact differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hw)
  have hm := hAn.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h1)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul hAn hZ, hm, zero_add]

/-- The multiplicity injection from
`GoldbachPrincipalDensity.regularized_principal_finite_count_three`. -/
private theorem principal_order_le_of_tag_count {σ T E : ℝ} (hσ : 0 < σ)
    (hCount : ∀ U : Finset Vx.V1o, (∀ t ∈ U, σ ≤ t.val.1.re) →
      (∀ t ∈ U, |t.val.1.im| ≤ T) → (U.card : ℝ) ≤ E)
    (S : Finset ℂ) (hS : ∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
      regularizedL (1 : DirichletCharacter ℂ 1) z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤ E := by
  let m (z : ℂ) := analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z
  let D := S.attach.sigma (fun z => range (m z.1))
  let f (t : D) : Vx.V1o := ⟨(t.1.1.1,t.1.2),
    principal_zero_mem (hσ.trans_le (hS t.1.1.1 t.1.1.2).1)
      (hS t.1.1.1 t.1.1.2).2.2, by
    have hm := mem_range.mp (mem_sigma.mp t.2).2
    rw [← principal_order_eq (fun h => regularizedL_ne_zero_at_one
      (1 : DirichletCharacter ℂ 1) (h ▸ (hS t.1.1.1 t.1.1.2).2.2))]
    exact hm⟩
  have hf : Function.Injective f := by
    intro s t he
    have hv := congrArg Subtype.val he
    have hz : s.1.1=t.1.1 := Subtype.ext (congrArg Prod.fst hv)
    have hn : s.1.2=t.1.2 := congrArg Prod.snd hv
    exact Subtype.ext (Sigma.ext hz (heq_of_eq hn))
  let U := D.attach.image f
  have hCount' := hCount U
    (fun t ht => by obtain ⟨s, _, rfl⟩ := mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).1)
    (fun t ht => by obtain ⟨s, _, rfl⟩ := mem_image.mp ht; exact (hS s.1.1.1 s.1.1.2).2.1)
  have hCard : (U.card : ℝ) = ∑ z ∈ S, (m z : ℝ) := by
    rw [show U = D.attach.image f from rfl, card_image_of_injective _ hf, card_attach, card_sigma]
    simp only [card_range, Nat.cast_sum]
    exact sum_attach S (fun z : ℂ => (m z : ℝ))
  rw [← hCard]
  exact hCount'

/-- The finite regularized principal count from the certified zeta density theorem. -/
theorem principal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
        regularizedL (1 : DirichletCharacter ℂ 1) z = 0) →
      (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        C * T^(3*(1-σ)) * (Real.log T)^13 := by
  obtain ⟨C, hC, hCount⟩ := GoldbachPrincipalDensityThree.principal_density_three
  refine ⟨C, hC, ?_⟩
  intro σ T hT hlo hhi S hS
  exact principal_order_le_of_tag_count (by linarith only [hlo]) (hCount T σ hT hlo hhi) S hS

/-- The zeta count capped by the total multiplicity through the given height. -/
theorem principal_count_capped :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset ℂ, (∀ z ∈ S, σ ≤ z.re ∧ |z.im| ≤ T ∧
        regularizedL (1 : DirichletCharacter ℂ 1) z = 0) →
      (∑ z ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        C * T^(min 1 (3*(1-σ))) * (Real.log T)^13 := by
  obtain ⟨C, hC, hCount⟩ := principal_count
  let D : ℝ := (39/Real.log (14/13))*(Real.log 2)⁻¹^12
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C+D, by positivity, ?_⟩
  intro σ T hT hσ hσ1 S hS
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hLogT := Real.log_nonneg (show 1 ≤ T by linarith only [hT])
  by_cases h : 3*(1-σ) ≤ 1
  · rw [min_eq_right h]
    exact (hCount hT hσ hσ1 S hS).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (Real.rpow_nonneg hT0 _)) (pow_nonneg hLogT _))
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h)), Real.rpow_one]
    have hLinear : (∑ z ∈ S,
        (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ)) ≤
        (39/Real.log (14/13))*T*Real.log T := by
      apply principal_order_le_of_tag_count (by linarith only [hσ]) _ S hS
      intro U hU hUT
      exact Vam.Vdt T hT U (fun t ht => hσ.trans (hU t ht)) hUT
    have hLog := OAI.Ostmann.Vka (Real.log T)
      (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT)
    refine hLinear.trans ?_
    calc
      (39/Real.log (14/13))*T*Real.log T ≤
          (39/Real.log (14/13))*T*((Real.log 2)⁻¹^12*(Real.log T)^13) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = D*T*(Real.log T)^13 := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) hT0) (pow_nonneg hLogT _)

def fiberSum {A : Type*} [AddCommMonoid A]
    (P : (r : ℕ) → DirichletCharacter ℂ r → Prop) (r : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) : A :=
  if h : r = 0 then 0 else
    letI : NeZero r := ⟨h⟩
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (P r), ∑ z ∈ F r χ, w r χ z

theorem family_sum_eq {A : Type*} [AddCommMonoid A] (Q : ℕ)
    (P : (r : ℕ) → DirichletCharacter ℂ r → Prop)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) :
    (∑ i ∈ ((univ : Finset (CharacterTag Q)).filter (fun i => P (i.1.val+1) i.2)).sigma
      (fun i => F (i.1.val+1) i.2), w _ i.1.2 i.2) =
    ∑ r ∈ Icc 1 Q, fiberSum P r F w := by
  let f (r : ℕ) := fiberSum P r F w
  calc
    _ = ∑ r : Fin Q, f (r.val+1) := by
      rw [sum_sigma]
      simp only [sum_filter, Fintype.sum_sigma, f, fiberSum, Nat.succ_ne_zero, dite_false]
    _ = _ := by
      refine sum_bij (fun r _ => r.val+1) ?_ ?_ ?_ ?_
      · intro r _
        exact mem_Icc.mpr ⟨Nat.succ_pos _, r.isLt⟩
      · intro r _ s _ h
        exact Fin.ext (Nat.add_right_cancel h)
      · intro r hr
        obtain ⟨hr₁, hrQ⟩ := mem_Icc.mp hr
        exact ⟨⟨r-1, by omega⟩, mem_univ _, by dsimp; omega⟩
      · intro r _
        rfl

/-- Rewrite the exact selected primitive tags as a sum over positive integer conductors. -/
theorem selected_sum_eq {A : Type*} [AddCommMonoid A] (Q : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) :
    (∑ i ∈ selected Q F, w _ i.1.2 i.2) =
      ∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive) r F w :=
  family_sum_eq Q (fun _ χ => χ.IsPrimitive) F w

private theorem fiberSum_eq_split {A : Type*} [AddCommMonoid A] {r : ℕ} (hr : 1 ≤ r)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (w : (r : ℕ) → [NeZero r] → DirichletCharacter ℂ r → ℂ → A) :
    fiberSum (fun _ χ => χ.IsPrimitive) r F w =
      fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w +
        if r = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0 := by
  have hr0 : r ≠ 0 := by omega
  letI : NeZero r := ⟨hr0⟩
  simp only [fiberSum, dite_eq_right hr0]
  by_cases he : r = 1
  · subst r
    have hchars : (univ : Finset (DirichletCharacter ℂ 1)).filter (fun χ => χ.IsPrimitive) = {1} := by
      ext χ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ => DirichletCharacter.level_one χ, fun h => by
        rw [h]
        exact DirichletCharacter.isPrimitive_one_level_one⟩
    have hnone : (univ : Finset (DirichletCharacter ℂ 1)).filter
        (fun χ => χ.IsPrimitive ∧ χ ≠ 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro χ hχ
      exact (mem_filter.mp hχ).2.2 (DirichletCharacter.level_one χ)
    rw [hchars, hnone, sum_singleton, sum_empty, zero_add, ite_eq_left rfl]
  · rw [ite_eq_right he, add_zero]
    congr 1
    ext χ
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hp => ⟨hp, ?_⟩, And.left⟩
    intro hc
    exact he (((DirichletCharacter.isPrimitive_def χ).mp hp).symm.trans
      (DirichletCharacter.eq_one_iff_conductor_eq_one.mp hc))

private theorem selected_count_split (Q : ℕ) (hQ : 1 ≤ Q)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ) :
    (∑ i ∈ selected Q F, order i) =
      (∑ i ∈ selectedNonprincipal Q F, order i) +
        ∑ z ∈ F 1 1, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) := by
  let w (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    analyticOrderNatAt (regularizedL χ) z
  have hnon : (∑ i ∈ selectedNonprincipal Q F, w _ i.1.2 i.2) =
      ∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w :=
    family_sum_eq Q (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) F w
  have hone : (∑ r ∈ Icc 1 Q, if r = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0) =
      ∑ z ∈ F 1 1, w 1 1 z := by
    calc
      _ = if (1 : ℕ) = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0 :=
        sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hQ⟩)
          (fun _ _ hne => ite_eq_right hne)
      _ = _ := ite_eq_left rfl
  change (∑ i ∈ selected Q F, w _ i.1.2 i.2) =
    (∑ i ∈ selectedNonprincipal Q F, w _ i.1.2 i.2) + ∑ z ∈ F 1 1, w 1 1 z
  calc
    _ = ∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive) r F w := selected_sum_eq Q F w
    _ = ∑ r ∈ Icc 1 Q, (fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w +
      if r = 1 then ∑ z ∈ F 1 1, w 1 1 z else 0) :=
      sum_congr rfl fun r hr => fiberSum_eq_split (mem_Icc.mp hr).1 F w
    _ = (∑ r ∈ Icc 1 Q, fiberSum (fun _ χ => χ.IsPrimitive ∧ χ ≠ 1) r F w) +
        ∑ z ∈ F 1 1, w 1 1 z := by
      rw [sum_add_distrib, hone]
    _ = _ := congrArg (fun v : ℝ => v + ∑ z ∈ F 1 1, w 1 1 z) hnon.symm

/-- Principal and nonprincipal selected zero tags with an exponent at most one. -/
theorem selected_count_capped :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤
        C * ((Q : ℝ)^2 * T)^(min 1 (3*(1-σ))) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨A, hA, hNon⟩ := nonprincipal_count
  obtain ⟨B, hB, hPrin⟩ := principal_count_capped
  refine ⟨A+B, by positivity, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  have hNon' := hNon Q hQ hT hσ hσ1 F (by
    intro r _ χ hr hpri _ z hz
    exact hF r χ hr hpri z hz)
  have hPrin' := hPrin hT hσ hσ1 (F 1 1)
    (hF 1 1 hQ DirichletCharacter.isPrimitive_one_level_one)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQsq : (1 : ℝ) ≤ (Q : ℝ)^2 := one_le_pow₀ hQ1
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hbase : 1 ≤ (Q : ℝ)^2*T := one_le_mul_of_one_le_of_one_le hQsq hT1
  have hexp : 0 ≤ 3*(1-σ) := by linarith only [hσ1]
  have hNonExp : 3*(1-σ)/(2-σ) ≤ min 1 (3*(1-σ)) :=
    le_min ((div_le_iff₀ (by linarith only [hσ1] : 0 < 2-σ)).mpr
      (by linarith only [hσ])) (div_le_self hexp (by linarith only [hσ1]))
  have hNonPow : ((Q : ℝ)^2*T)^(3*(1-σ)/(2-σ)) ≤ ((Q : ℝ)^2*T)^(min 1 (3*(1-σ))) :=
    Real.rpow_le_rpow_of_exponent_le hbase hNonExp
  have hPrinPow : T^(min 1 (3*(1-σ))) ≤ ((Q : ℝ)^2*T)^(min 1 (3*(1-σ))) :=
    Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_left (by positivity) hQsq)
      (le_min zero_le_one hexp)
  have hL : Real.log T ≤ Real.log ((Q : ℝ)*T) :=
    Real.log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) hQ1)
  have hA' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hNonPow hA.le) (by
      exact pow_nonneg (Real.log_nonneg (hT1.trans (le_mul_of_one_le_left (by positivity) hQ1))) 13)
  have hB' := mul_le_mul (mul_le_mul_of_nonneg_left hPrinPow hB.le)
    (pow_le_pow_left₀ (Real.log_nonneg hT1) hL 13)
    (pow_nonneg (Real.log_nonneg hT1) 13) (by positivity)
  rw [selected_count_split Q hQ F]
  exact (add_le_add (hNon'.trans hA') (hPrin'.trans hB')).trans_eq (by ring)

/-- Principal and nonprincipal selected zero tags in one count with a common exponent. -/
theorem selected_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T →
      1/2 ≤ σ → σ ≤ 1 → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤
        C * ((Q : ℝ)^2 * T)^(3*(1-σ)) * (Real.log ((Q : ℝ)*T))^13 := by
  obtain ⟨C, hC, hCount⟩ := selected_count_capped
  refine ⟨C, hC, ?_⟩
  intro Q hQ σ T hT hσ hσ1 F hF
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hbase : 1 ≤ (Q : ℝ)^2*T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ1) hT1
  have hlog := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ1 hT1)
  exact (hCount Q hQ hT hσ hσ1 F hF).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hbase (min_le_right _ _)) hC.le) (pow_nonneg hlog _))

/-- Rescale the exact family count for a box with base bounded by a fixed power of `x`. -/
theorem selected_count_scaled {A a : ℝ} (hA : 1 ≤ A) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x → ∀ (Q : ℕ), 1 ≤ Q →
      ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      (Q : ℝ)^2*T ≤ A*x^a → ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤ C*(1+Real.log x)^13*x^(3*a*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := selected_count
  have hA0 := zero_lt_one.trans_le hA
  have hLA := Real.log_nonneg hA
  let D := 1 + Real.log A + a
  refine ⟨C*A^2*D^13, by dsimp [D]; positivity, ?_⟩
  intro x hx Q hQ σ T hT hσ hσ1 hScale F hF
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 := zero_lt_one.trans_le hx1
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQsq : (Q : ℝ) ≤ (Q : ℝ)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) (sub_nonneg.mpr hQ1)]
  have hT1 : 1 ≤ T := by linarith only [hT]
  have hQT : 1 ≤ (Q : ℝ)*T := one_le_mul_of_one_le_of_one_le hQ1 hT1
  have hL0 := Real.log_nonneg hQT
  have hxL := Real.log_nonneg hx1
  have hL : Real.log ((Q : ℝ)*T) ≤ D*(1+Real.log x) := by
    have h := Real.log_le_log (zero_lt_one.trans_le hQT)
      ((mul_le_mul_of_nonneg_right hQsq (by positivity)).trans hScale)
    rw [Real.log_mul hA0.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h
    dsimp only [D]
    nlinarith only [h, hxL, hLA, ha, mul_nonneg hxL hLA]
  let e := 3*(1-σ)
  have he0 : 0 ≤ e := by dsimp [e]; linarith only [hσ1]
  have he2 : e ≤ 2 := by dsimp [e]; linarith only [hσ]
  have hPow : ((Q : ℝ)^2*T)^e ≤ A^2*x^(a*e) := calc
    _ ≤ (A*x^a)^e := Real.rpow_le_rpow (by positivity) hScale he0
    _ = A^e*x^(a*e) := by rw [Real.mul_rpow hA0.le (by positivity), ← Real.rpow_mul hx0.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hA (by simpa using he2)
  refine (hCount Q hQ hT hσ hσ1 F hF).trans ?_
  calc
    _ ≤ C*(A^2*x^(a*e))*(D*(1+Real.log x))^13 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPow hC.le)
        (pow_le_pow_left₀ hL0 hL 13) (by positivity) (by positivity)
    _ = _ := by rw [show a*e = 3*a*(1-σ) by dsimp [e]; ring]; ring

/-- The multiplicity of an individual selected zero is logarithmic in a polynomial-height box. -/
theorem point_order_scaled {A a : ℝ} (hA : 1 ≤ A) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x → ∀ {Q : ℕ} {T : ℝ}, 2 ≤ T →
      (Q : ℝ)^2*T ≤ A*x^a → ∀ {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
      ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 2 → |z.im| ≤ T →
        (analyticOrderNatAt (regularizedL χ) z : ℝ) ≤ C*(1+Real.log x) := by
  obtain ⟨C, hC, hCount⟩ := unconditional_right_slice_count
  have hA0 := zero_lt_one.trans_le hA
  have hLA : 0 ≤ Real.log (4*A) := Real.log_nonneg (by linarith only [hA])
  refine ⟨C*(1+Real.log (4*A)+a), by positivity, ?_⟩
  intro x hx Q T hT hScale r _ χ hr z hrez hz2 him
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 := zero_lt_one.trans_le hx1
  have hxL := Real.log_nonneg hx1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (NeZero.pos r).trans_le hr
  have hrQ : (r : ℝ) ≤ Q := by exact_mod_cast hr
  have hQsq : (Q : ℝ) ≤ (Q : ℝ)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) (sub_nonneg.mpr hQ1)]
  have hbase : 2*(r : ℝ)*(2+|z.im|) ≤ 4*A*x^a := calc
    _ ≤ (2*((Q : ℝ)^2))*(2*T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hrQ.trans hQsq) (by norm_num))
        (by linarith only [him, hT]) (by positivity) (by positivity)
    _ = 4*((Q : ℝ)^2*T) := by ring
    _ ≤ _ := by linarith only [hScale]
  have hlog : logHeight r z.im ≤ (1+Real.log (4*A)+a)*(1+Real.log x) := by
    have h := Real.log_le_log (by positivity : 0 < 2*(r : ℝ)*(2+|z.im|)) hbase
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h
    unfold logHeight
    nlinarith only [h, hxL, hLA, ha, mul_nonneg hxL hLA]
  have hzCount := hCount r χ z.im ({z} : Finset ℂ) (by
    intro w hw
    rw [mem_singleton.mp hw]
    exact ⟨hrez, hz2, by simp⟩)
  calc
    _ ≤ C*logHeight r z.im := by simpa only [sum_singleton] using hzCount
    _ ≤ C*((1+Real.log (4*A)+a)*(1+Real.log x)) := mul_le_mul_of_nonneg_left hlog hC.le
    _ = _ := by ring

/-- The common short-box family bound with density exponent `15/8`. -/
theorem short_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x → ∀ (Q : ℕ), 1 ≤ Q →
      ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      (Q : ℝ)^2*(T+1) ≤ 1024*x^(5/8 : ℝ) →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤ C*(1+Real.log x)^13*x^((15/8 : ℝ)*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := selected_count_scaled (A := 1024) (a := 5/8) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro x hx Q hQ σ T hT hσ hσ1 hScale F hF
  have hs : (Q : ℝ)^2*T ≤ 1024*x^(5/8 : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith : T ≤ T+1) (sq_nonneg (Q : ℝ))).trans hScale
  simpa only [show (3 : ℝ)*(5/8) = 15/8 by norm_num] using hCount hx Q hQ hT hσ hσ1 hs F hF

/-- The same finite family count at the full height of the canonical block correction. -/
theorem canonical_height_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x → ∀ (Q : ℕ), 1 ≤ Q → (Q : ℝ) ≤ x →
      ∀ {σ : ℝ}, 1/2 ≤ σ → σ ≤ 1 →
      ∀ (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ F r χ, σ ≤ z.re ∧ |z.im| ≤ heightCut x ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q F, order i) ≤ C*(1+Real.log x)^13*x^(30*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := selected_count_scaled (A := 256) (a := 10) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro x hx Q hQ hQx σ hσ hσ1 F hF
  have hHeight : 2 ≤ heightCut x := by
    unfold heightCut
    calc
      (2 : ℝ) ≤ 2^8 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hx]) 8
  have hScale : (Q : ℝ)^2*heightCut x ≤ 256*x^(10 : ℝ) := calc
    _ ≤ x^2*(2*x)^8 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hQx 2) (by positivity)
    _ = _ := by rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  simpa only [show (3 : ℝ)*10 = 30 by norm_num] using hCount hx Q hQ hHeight hσ hσ1 hScale F hF

end PacketPrimitiveDensity
end

end

section

open Complex Filter Finset Goldbach GoldbachTwistedMellin
open PacketCorrectionPartition PacketPrimitiveDensity
open scoped Classical Topology

noncomputable section
namespace PacketCanonicalSelectedDensity

/-- The upper-height zero sets containing every block's selected zeros. -/
def globalSelection (n : ℕ) (keep : ℕ → ℂ → Prop)
    (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  if hr : r = 0 then ∅ else
    letI : NeZero r := ⟨hr⟩
    blockZerosOn χ (n,n) keep

theorem mem_globalSelection {n r : ℕ} [NeZero r] (keep : ℕ → ℂ → Prop)
    (χ : DirichletCharacter ℂ r) (z : ℂ) : z ∈ globalSelection n keep r χ ↔
      (1/2 : ℝ) < z.re ∧ |z.im| ≤ heightCut (n : ℝ) ∧
        regularizedL χ z = 0 ∧ keep χ.conductor z := by
  unfold globalSelection
  rw [dite_eq_right (NeZero.ne r), mem_blockZerosOn]

theorem block_subset_globalSelection {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ prefixBlocks (n-2))
    (keep : ℕ → ℂ → Prop) : blockZerosOn χ p keep ⊆ globalSelection n keep r χ := by
  unfold globalSelection
  rw [dite_eq_right (NeZero.ne r)]
  exact blockZerosOn_subset_global χ hn hp keep

/-- Analytic multiplicities dominate the unweighted number of actual selected tags. -/
theorem card_globalSelection_le_order_sum (n Q : ℕ) (keep : ℕ → ℂ → Prop) :
    ((selected Q (globalSelection n keep)).card : ℝ) ≤
      ∑ i ∈ selected Q (globalSelection n keep), order i := by
  calc
    _ = ∑ _ ∈ selected Q (globalSelection n keep), (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      obtain ⟨_, hiz⟩ := mem_selected.mp hi
      have hz := (mem_globalSelection keep i.1.2 i.2).mp hiz
      have hm := (regularizedL_analyticOrderNatAt_pos_iff i.1.2 i.2).mpr hz.2.2.1
      change (1 : ℝ) ≤ (analyticOrderNatAt (regularizedL i.1.2) i.2 : ℝ)
      exact_mod_cast hm

/-- The exact selected near-one order sum on the full canonical height.
The cutoff `keep` may impose an additional restriction on the ordinate. -/
theorem global_near_order_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Q : ℕ), 2 ≤ n → 1 ≤ Q → Q ≤ n →
      0 ≤ realGap n → realGap n ≤ 1/2 →
      ∀ (keep : ℕ → ℂ → Prop), (∀ r z, keep r z → 1-realGap n ≤ z.re) →
      (∑ i ∈ selected Q (globalSelection n keep), order i) ≤
        C*(1+Real.log (n : ℝ))^(90013 : ℕ) := by
  obtain ⟨C, hC, hCount⟩ := canonical_height_count
  refine ⟨C, hC, ?_⟩
  intro n Q hn hQ hQn hGap0 hGap1 keep hKeep
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n := by linarith only [hn2]
  have hn0 := zero_lt_one.trans hn1
  have hLog := Real.log_pos hn1
  have hh := hCount (x := (n : ℝ)) hn2 Q hQ (by exact_mod_cast hQn)
    (σ := 1-realGap n) (by linarith only [hGap1]) (by linarith only [hGap0])
    (globalSelection n keep) (by
      intro r _ χ _ _ z hz
      obtain ⟨_, him, hzero, hkeep⟩ := (mem_globalSelection keep χ z).mp hz
      exact ⟨hKeep _ _ hkeep, him, hzero⟩)
  have hExp : (n : ℝ)^(30*(1-(1-realGap n))) = (Real.log (n : ℝ))^(90000 : ℕ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hLog]
    congr 1
    unfold realGap
    push_cast
    field_simp [hLog.ne']
    <;> ring
  rw [hExp] at hh
  refine hh.trans ?_
  calc
    _ ≤ C*(1+Real.log (n : ℝ))^13*(1+Real.log (n : ℝ))^(90000 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le (by linarith) 90000) (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add]

theorem realGap_eventually_small :
    ∀ᶠ n : ℕ in atTop, 0 ≤ realGap n ∧ realGap n ≤ 1/2 := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (tendsto_atTop.1 hlog) 1
  have ht : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hGap : Tendsto realGap atTop (𝓝 0) := by
    have h := (ht.comp hlog).const_mul (3000 : ℝ)
    change Tendsto (fun n : ℕ => 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0)
    simpa only [Function.comp_apply, mul_div_assoc, mul_zero] using h
  filter_upwards [hl, (tendsto_order.1 hGap).2 (1/2) (by norm_num)] with n hl hn
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl)) (zero_le_one.trans hl), hn.le⟩

private theorem cutoff_le_self {n : ℕ} (hn : 1 ≤ n) :
    PacketCanonicalDiscrepancy.cutoff n ≤ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold PacketCanonicalDiscrepancy.cutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2/7 : ℝ) ≤ 1)).trans_eq
    (Real.rpow_one (n : ℝ))

/-- Eventual growth in the exact binary logarithm used for the large odd-part cutoff. -/
theorem global_near_order_count_eventually
    (hLog : ∀ {n : ℕ}, 2 ≤ n → 1+Real.log (n : ℝ) ≤ 2*(Nat.log 2 (n+2) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ Q : ℕ, 1 ≤ Q → Q ≤ n →
      ∀ (keep : ℕ → ℂ → Prop), (∀ r z, keep r z → 1-realGap n ≤ z.re) →
      (∑ i ∈ selected Q (globalSelection n keep), order i) ≤
        C*(Nat.log 2 (n+2) : ℝ)^(90013 : ℕ) := by
  obtain ⟨C, hC, hCount⟩ := global_near_order_count
  refine ⟨C*(2 : ℝ)^90013, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, realGap_eventually_small] with n hn hgap
  intro Q hQ hQn keep hkeep
  have hlog0 : 0 ≤ 1+Real.log (n : ℝ) := by
    have hh : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact add_nonneg zero_le_one (Real.log_nonneg hh)
  calc
    _ ≤ C*(1+Real.log (n : ℝ))^90013 := hCount n Q hn hQ hQn hgap.1 hgap.2 keep hkeep
    _ ≤ C*(2*(Nat.log 2 (n+2) : ℝ))^90013 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 (hLog hn) _) hC.le
    _ = _ := by rw [mul_pow, mul_assoc]

/-- The near-one order sum for the canonical denominator cutoff. -/
theorem canonical_near_order_count_eventually
    (hLog : ∀ {n : ℕ}, 2 ≤ n → 1+Real.log (n : ℝ) ≤ 2*(Nat.log 2 (n+2) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ selected (PacketCanonicalDiscrepancy.cutoff n)
        (globalSelection n (near n (PacketCanonicalDiscrepancy.cutoff n))), order i) ≤
          C*(Nat.log 2 (n+2) : ℝ)^(90013 : ℕ) := by
  obtain ⟨C, hC, hCount⟩ := global_near_order_count_eventually hLog
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCount, eventually_ge_atTop 2] with n hcount hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hP : 1 ≤ PacketCanonicalDiscrepancy.cutoff n := by
    have hp := Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 2/7 by norm_num)
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hp)
  exact hcount _ hP (cutoff_le_self (by omega)) _ (fun _ _ h => h.2.le)

/-- The low-height, far-real zero sets in a conductor bin with lower endpoint `R`. -/
def farSelection (n P R : ℕ) (r : ℕ) (χ : DirichletCharacter ℂ r) : Finset ℂ :=
  globalSelection n (fun s z => R ≤ s ∧ far n P s z) r χ

theorem farSelection_geometry {n P R r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hR : 1 ≤ R) (hχ : χ.IsPrimitive) {z : ℂ} (hz : z ∈ farSelection n P R r χ) :
    (1/2 : ℝ) < z.re ∧ z.re ≤ 1-realGap n ∧ |z.im| ≤ shortHeight n P R ∧
      regularizedL χ z = 0 := by
  obtain ⟨hre, _, hzero, hr, him, hgap⟩ := (mem_globalSelection _ χ z).mp hz
  rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at hr him
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (zero_lt_one.trans_le hR)
  have hrr : (R : ℝ) ≤ r := by exact_mod_cast hr
  have hh : shortHeight n P r ≤ shortHeight n P R :=
    div_le_div_of_nonneg_left (by positivity) hR0 hrr
  exact ⟨hre, hgap, him.le.trans hh, hzero⟩

/-- Short-box distribution of the exact canonical far-real modes, with all multiplicities. -/
theorem canonical_far_order_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P R Q : ℕ), 2 ≤ n → 1 ≤ R → 1 ≤ Q →
      2 ≤ shortHeight n P R →
      (Q : ℝ)^2*(shortHeight n P R+1) ≤ 1024*(n : ℝ)^(5/8 : ℝ) →
      ∀ {σ : ℝ}, 1/2 ≤ σ → σ ≤ 1 →
      (∑ i ∈ (selected Q (farSelection n P R)).filter (fun i => σ ≤ i.2.re), order i) ≤
        C*(1+Real.log (n : ℝ))^13*(n : ℝ)^((15/8 : ℝ)*(1-σ)) := by
  obtain ⟨C, hC, hCount⟩ := short_count
  refine ⟨C, hC, ?_⟩
  intro n P R Q hn hR hQ hT hScale σ hσ hσ1
  rw [selected_filter_re]
  exact hCount (by exact_mod_cast hn) Q hQ hT hσ hσ1 hScale _ (by
    intro r _ χ _ hχ z hz
    obtain ⟨hz, hσz⟩ := mem_filter.mp hz
    obtain ⟨_, _, him, hzero⟩ := farSelection_geometry hR hχ hz
    exact ⟨hσz, him, hzero⟩)

/-- A conductor interval up to twice its lower endpoint fits the canonical short box. -/
theorem dyadic_shortHeight_geometry {n R Q : ℕ} (hn : 2 ≤ n) (hR : 1 ≤ R)
    (hRP : R ≤ PacketCanonicalDiscrepancy.cutoff n)
    (hQP : Q ≤ PacketCanonicalDiscrepancy.cutoff n) (hQR : Q ≤ 2*R) :
    2 ≤ shortHeight n (PacketCanonicalDiscrepancy.cutoff n) R ∧
    (Q : ℝ)^2 * (shortHeight n (PacketCanonicalDiscrepancy.cutoff n) R + 1) ≤
      1024*(n : ℝ)^(5/8 : ℝ) := by
  let P := PacketCanonicalDiscrepancy.cutoff n
  let U := (n : ℝ)^(1/25 : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRP' : (R : ℝ) ≤ P := by exact_mod_cast hRP
  have hQP' : (Q : ℝ) ≤ P := by exact_mod_cast hQP
  have hQR' : (Q : ℝ) ≤ 2*(R : ℝ) := by exact_mod_cast hQR
  have hU : 1 ≤ U := Real.one_le_rpow hn1 (by norm_num)
  have hP : (P : ℝ) ≤ (n : ℝ)^(2/7 : ℝ) := Nat.floor_le (by positivity)
  have hT : 2 ≤ shortHeight n P R := by
    change (2 : ℝ) ≤ 32 * U * (P : ℝ) / (R : ℝ)
    apply (le_div_iff₀ hR0).mpr
    have hMul := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) P) hU
    linarith only [hMul, hRP', hR0]
  refine ⟨hT, ?_⟩
  have hSqRatio : (Q : ℝ)^2 / (R : ℝ) ≤ 2*(P : ℝ) := by
    apply (div_le_iff₀ hR0).mpr
    have h := mul_le_mul hQR' hQP' (Nat.cast_nonneg (α := ℝ) Q) (by positivity)
    nlinarith only [h]
  have hSq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Q) hQP' 2
  have hUP : (P : ℝ)^2 ≤ U*(P : ℝ)^2 :=
    le_mul_of_one_le_left (sq_nonneg (P : ℝ)) hU
  have hExponent : U * ((n : ℝ)^(2/7 : ℝ))^2 = (n : ℝ)^(107/175 : ℝ) := by
    dsimp only [U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 1
    norm_num
  calc
    _ = (32*U*(P : ℝ)) * ((Q : ℝ)^2/(R : ℝ)) + (Q : ℝ)^2 := by
      change (Q : ℝ)^2 * (32*U*(P : ℝ)/(R : ℝ)+1) = _
      ring
    _ ≤ (32*U*(P : ℝ)) * (2*(P : ℝ)) + (P : ℝ)^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hSqRatio (by positivity)) hSq
    _ ≤ 65 * (U*(P : ℝ)^2) := by nlinarith only [hUP]
    _ ≤ 65 * (U*((n : ℝ)^(2/7 : ℝ))^2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2) (zero_le_one.trans hU)) (by norm_num)
    _ = 65 * (n : ℝ)^(107/175 : ℝ) := by rw [hExponent]
    _ ≤ 65 * (n : ℝ)^(5/8 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end PacketCanonicalSelectedDensity
end

end

section

namespace PacketLargeOddResidual

open Finset Filter Goldbach
open PacketNearModeExpansion PacketCorrectionPartition PacketCanonicalSelectedDensity
open PacketCanonicalDiscrepancy (cutoff)
open PacketPrincipal (poleLog pole_log_comparison)
open scoped Classical Topology

noncomputable section

private theorem selected_near_order_sum (n : ℕ) :
    (∑ i ∈ PacketPrimitiveDensity.selected (cutoff n)
      (globalSelection n (near n (cutoff n))), PacketPrimitiveDensity.order i) =
        ∑ z ∈ zeroTags n, (zeroOrder z : ℝ) := by
  let w (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    analyticOrderNatAt (regularizedL χ) z
  calc
    _ = ∑ r ∈ Icc 1 (cutoff n), PacketPrimitiveDensity.fiberSum
      (fun _ χ => χ.IsPrimitive) r (globalSelection n (near n (cutoff n))) w :=
        PacketPrimitiveDensity.selected_sum_eq _ _ w
    _ = _ := by
      simp only [zeroTags, primitiveFamily, sum_sigma]
      apply sum_congr rfl
      intro r hr
      have hr₀ : r ≠ 0 := (show 0 < r from (mem_Icc.mp hr).1).ne'
      simp only [PacketPrimitiveDensity.fiberSum, zeroOrder, dite_eq_right hr₀, w] <;> rfl

theorem near_spectralEnergy_eventually_le :
    ∃ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      spectralEnergy n B (near n (cutoff n)) ≤ ε * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  obtain ⟨C,hC,hDensity⟩ := canonical_near_order_count_eventually
    (fun hn => pole_log_comparison hn)
  apply nearEnergy_eventually_le_of_count 90013 hC.le
  filter_upwards [hDensity] with n hn
  rwa [← selected_near_order_sum]

end
end PacketLargeOddResidual

end

section

open Complex Finset MeasureTheory DirichletCharacter Goldbach GoldbachTwistedMellin
open PacketCorrectionPartition
open PacketCanonicalDiscrepancy (cutoff measurable_resonantMask resonantMask)
open scoped Classical ComplexConjugate Interval

noncomputable section
namespace PacketCanonicalCharacterEnergy

def radius (P n q : ℕ) : ℝ := (P : ℝ) / ((q : ℝ) * (n : ℝ))

def bandEnergy (f : ℝ → ℂ) (R : ℝ) : ℝ := ∫ β in (-R)..R, ‖f β‖^2

theorem bandEnergy_nonneg (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ bandEnergy f R :=
  intervalIntegral.integral_nonneg_of_forall (neg_le_self hR) (fun _ => sq_nonneg _)

theorem bandEnergy_mono (f : ℝ → ℂ) (hf : Continuous f) {R S : ℝ}
    (hR : 0 ≤ R) (hRS : R ≤ S) : bandEnergy f R ≤ bandEnergy f S := by
  rw [bandEnergy, bandEnergy, intervalIntegral.integral_of_le (neg_le_self hR),
    intervalIntegral.integral_of_le (neg_le_self (hR.trans hRS))]
  exact setIntegral_mono_set ((hf.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun _ hx => ⟨(neg_le_neg hRS).trans_lt hx.1, hx.2.trans hRS⟩))

private theorem masked_integral_le_band (n q a : ℕ) (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, (resonantMask n q a).indicator (fun u => ‖f (u-(a : ℝ)/q)‖^2) t) ≤
      bandEnergy f (radius (cutoff n) n q) := by
  let c := (a : ℝ)/q
  let R := radius (cutoff n) n q
  let g (u : ℝ) := ‖f u‖^2
  have hR : 0 ≤ R := by dsimp [R, radius]; positivity
  have hc : c-R ≤ c+R := by linarith only [hR]
  have hT : Set.Ioc (0 : ℝ) 1 ∩ resonantMask n q a ⊆ Set.Icc (c-R) (c+R) := by
    intro x hx
    have hab : |x-c| ≤ R := hx.2.1
    obtain ⟨hl, hu⟩ := abs_le.mp hab
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hcont : Continuous (fun u : ℝ => g (u-c)) :=
    (hf.norm.pow 2).comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator (measurable_resonantMask ..)]
  change (∫ t in Set.Ioc (0 : ℝ) 1 ∩ resonantMask n q a, g (t-c)) ≤ _
  calc
    _ ≤ ∫ t in Set.Icc (c-R) (c+R), g (t-c) :=
      setIntegral_mono_set hcont.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hT)
    _ = bandEnergy f R := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc]
      have hShift := intervalIntegral.integral_comp_add_right (f := g) (a := c-R) (b := c+R) (-c)
      rw [show c-R + -c = -R by ring, show c+R + -c = R by ring] at hShift
      simpa only [sub_eq_add_neg, bandEnergy, g] using hShift

/- Character orthogonality follows the verified GoldbachMajorEnergy proof in
Conjectures/Goldbach/BinaryShiftExceptionUnion.lean. -/
private theorem norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖^2) =
      ∑ r : A, D r * ‖f r‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, sum_ite_eq]
      rw [if_pos (mem_univ r)] <;> ring

private theorem character_energy_identity {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) =
      ∑ χ : DirichletCharacter ℂ q, (q.totient : ℝ) * ‖f χ * additiveWeight 1 χ‖^2 := by
  have horth (χ ψ : DirichletCharacter ℂ q) :
      (∑ b : (ZMod q)ˣ, conj (χ (b : ZMod q)) * ψ (b : ZMod q)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
    have he (b : ZMod q) : conj (χ b) * ψ b = (χ⁻¹ * ψ) b := by
      rw [MulChar.mul_apply, ← MulChar.star_apply', starRingEnd_apply]
    simp_rw [he]
    have hs (θ : DirichletCharacter ℂ q) :
        (∑ a : (ZMod q)ˣ, θ (a : ZMod q)) = ∑ a : ZMod q, θ a := by
      apply Fintype.sum_of_injective Units.val Units.val_injective
      · intro a ha
        exact MulChar.map_nonunit _ (fun ⟨b, hb⟩ => ha ⟨b, hb⟩)
      · intro a
        rfl
    rw [hs]
    by_cases h : χ = ψ
    · subst ψ
      rw [inv_mul_cancel, ite_eq_left rfl, MulChar.sum_one_eq_card_units,
        ZMod.card_units_eq_totient]
    · rw [ite_eq_right h, MulChar.sum_eq_zero_of_ne_one]
      intro hh
      apply h
      rw [← mul_left_cancel_iff (a := χ⁻¹), hh, inv_mul_cancel]
  rw [← norm_energy_of_columns (fun χ (b : (ZMod q)ˣ) => χ (b : ZMod q))
    (fun _ => (q.totient : ℝ)) (by simpa only [Complex.ofReal_natCast] using horth)
    (fun χ => f χ * additiveWeight 1 χ)]
  simp_rw [additiveWeight_unit_factor, mul_assoc]

private theorem character_energy_le {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) ≤
      ∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ) / q.totient * ‖f χ‖^2 := by
  rw [character_energy_identity]
  apply sum_le_sum
  intro χ _
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hg := PacketGaussBound.norm_dirichlet_gauss_standard χ⁻¹
  rw [conductor_inv] at hg
  have h := additiveWeight_sq_le_conductor χ (isUnit_one : IsUnit (1 : ZMod q)) hg
  rw [norm_mul, mul_pow]
  calc
    _ ≤ (q.totient : ℝ) * (‖f χ‖^2 * ((χ.conductor : ℝ) / (q.totient : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hφ.le
    _ = _ := by field_simp [hφ.ne']

private theorem sum_reduced {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), f a) =
      ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt (u : ZMod q)), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod q)) huv
  · intro r hr
    obtain ⟨hrange, hcop⟩ := mem_filter.mp hr
    let hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
    exact ⟨hu.unit, mem_univ _, by rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (mem_range.mp hrange)]⟩
  · intro u _
    rfl

def arcProfile (_n q a : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ)
    (β : ℝ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ χ : DirichletCharacter ℂ q,
      F χ.conductor χ.primitiveCharacter β * additiveWeight (a : ZMod q) χ

theorem arcProfile_continuous (n q a : ℕ)
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (hF : ∀ r ψ, Continuous (F r ψ)) :
    Continuous (arcProfile n q a F) := by
  unfold arcProfile
  by_cases hq : q = 0
  · simp only [dif_pos hq]
    exact continuous_const
  · haveI : NeZero q := ⟨hq⟩
    simp only [dif_neg hq]
    exact continuous_finsetSum _ (fun χ _ => (hF _ _).mul_const _)

private theorem arcProfile_closed_numerators_le (n q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) :
    (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      bandEnergy (arcProfile n q a F) (radius (cutoff n) n q)) ≤
      2 * (∑ a ∈ (range q).filter (fun a => a.Coprime q),
        bandEnergy (arcProfile n q a F) (radius (cutoff n) n q)) := by
  let f (a : ℕ) := bandEnergy (arcProfile n q a F) (radius (cutoff n) n q)
  have hnonneg (a : ℕ) : 0 ≤ f a :=
    bandEnergy_nonneg _ (by unfold radius; positivity)
  have hcast : arcProfile n q q F = arcProfile n q 0 F := by
    funext β
    simp only [arcProfile, ZMod.natCast_self, Nat.cast_zero]
  simp only [f] at hnonneg
  change (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), f a) ≤
    2 * (∑ a ∈ (range q).filter (fun a => a.Coprime q), f a)
  rw [sum_filter, sum_range_succ, ← sum_filter]
  by_cases hq : q.Coprime q
  · have hq1 : q = 1 := by simpa only [Nat.Coprime, Nat.gcd_self] using hq
    have hfq : f q = f 0 := by simp only [f, hcast]
    rw [if_pos hq, hfq]
    have hm : 0 ∈ (range q).filter (fun a => a.Coprime q) := by simp [hq1]
    have hone : f 0 ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
      single_le_sum (fun a _ => hnonneg a) hm
    linarith only [hone]
  · rw [if_neg hq, add_zero]
    have hs : 0 ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
      sum_nonneg (fun a _ => hnonneg a)
    linarith only [hs]

private theorem reduced_band_le (n q : ℕ) [NeZero q]
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (hF : ∀ r ψ, Continuous (F r ψ)) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      bandEnergy (arcProfile n q a F) (radius (cutoff n) n q)) ≤
      ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
        bandEnergy (F χ.conductor χ.primitiveCharacter) (radius (cutoff n) n q) := by
  let R := radius (cutoff n) n q
  let A (a : (ZMod q)ˣ) (t : ℝ) := ‖arcProfile n q (a : ZMod q).val F t‖^2
  let V (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ((χ.conductor : ℝ)/q.totient) * ‖F χ.conductor χ.primitiveCharacter t‖^2
  have hA (a : (ZMod q)ˣ) : IntervalIntegrable (A a) volume (-R) R :=
    ((arcProfile_continuous n q (a : ZMod q).val F hF).norm.pow 2).intervalIntegrable _ _
  have hV (χ : DirichletCharacter ℂ q) : IntervalIntegrable (V χ) volume (-R) R :=
    (((hF χ.conductor χ.primitiveCharacter).norm.pow 2).const_mul _).intervalIntegrable _ _
  rw [sum_reduced]
  simp only [bandEnergy, ← intervalIntegral.integral_const_mul]
  change (∑ a : (ZMod q)ˣ, (∫ β in (-R)..R, A a β)) ≤
    ∑ χ : DirichletCharacter ℂ q, (∫ β in (-R)..R, V χ β)
  rw [← intervalIntegral.integral_finsetSum (fun a _ => hA a),
    ← intervalIntegral.integral_finsetSum (fun χ _ => hV χ)]
  have hR : 0 ≤ R := by dsimp [R, radius]; positivity
  apply intervalIntegral.integral_mono_on (neg_le_self hR)
  · simpa only [sum_fn] using IntervalIntegrable.sum (univ : Finset ((ZMod q)ˣ)) (fun a _ => hA a)
  · simpa only [sum_fn] using IntervalIntegrable.sum (univ : Finset (DirichletCharacter ℂ q))
      (fun χ _ => hV χ)
  · intro β _
    have he (a : (ZMod q)ˣ) : arcProfile n q (a : ZMod q).val F β =
        ∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter β *
          additiveWeight (a : ZMod q) χ := by
      simp only [arcProfile, dif_neg (NeZero.ne q), ZMod.natCast_zmod_val]
    simpa only [A,V,he] using character_energy_le (fun χ => F χ.conductor χ.primitiveCharacter β)

def modulusCost (P : ℕ) : ℝ := (4 * Real.log ((P+2 : ℕ) : ℝ)) * (1 + Real.log (P : ℝ))

set_option maxHeartbeats 800000 in
theorem primitive_energy_le (n : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (hQ : Q ⊆ Icc 1 (cutoff n)) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ)
    (hF : ∀ r ψ, Continuous (F r ψ)) :
    maskedEnergy n Q (fun q a => arcProfile n q a F) ≤
      2 * modulusCost (cutoff n) *
        (∑ r ∈ Icc 1 (cutoff n), ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive), bandEnergy (F r ψ) (radius (cutoff n) n r)) := by
  let P := cutoff n
  let A (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)
  let W (q a : ℕ) (t : ℝ) := (resonantMask n q a).indicator
    (fun u => ‖arcProfile n q a F (u-(a : ℝ)/q)‖^2) t
  have hW (q a : ℕ) : IntervalIntegrable (W q a) volume (0 : ℝ) 1 := by
    have hc : Continuous (fun t : ℝ => arcProfile n q a F (t - (a : ℝ)/q)) :=
      (arcProfile_continuous n q a F hF).comp (continuous_id.sub continuous_const)
    have h := (hc.norm.pow 2).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨h.1.indicator (measurable_resonantMask ..), h.2.indicator (measurable_resonantMask ..)⟩
  have hA (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ A q, W q a t) volume (0 : ℝ) 1 := by
    simpa only [sum_fn] using IntervalIntegrable.sum (A q) (fun a _ => hW q a)
  have hweight (r : ℕ) (hr : r ∈ Icc 1 P) :
      (∑ q ∈ Q.filter (fun q => r ∣ q), (r : ℝ)/q.totient) ≤ modulusCost P := by
    have he (q : ℕ) (hq : q ∈ Q.filter (fun q => r ∣ q)) :
        (r : ℝ)/q.totient = ((q : ℝ)/(q.totient : ℝ))^1 * ((r : ℝ)/q) := by
      have hq0 : 0 < q := (mem_Icc.mp (hQ (mem_filter.mp hq).1)).1
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
      have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
      field_simp [hqR, hφ] <;> ring
    rw [sum_congr rfl he]
    exact multiple_weight_le P r 1 (mem_Icc.mp hr).1 Q hQ |>.trans_eq (by simp [modulusCost])
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ A q, W q a t) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun q _ => hA q)]
  calc
    _ ≤ ∑ q ∈ Q, ∑ a ∈ A q, bandEnergy (arcProfile n q a F) (radius P n q) := by
      apply sum_le_sum
      intro q _
      rw [intervalIntegral.integral_finsetSum (fun a _ => hW q a)]
      exact sum_le_sum (fun a _ => masked_integral_le_band n q a _ (arcProfile_continuous n q a F hF))
    _ ≤ ∑ q ∈ Q, 2 * ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
          bandEnergy (F χ.conductor χ.primitiveCharacter) (radius P n q) := by
      apply sum_le_sum
      intro q hq
      haveI : NeZero q := ⟨(show 0 < q from (mem_Icc.mp (hQ hq)).1).ne'⟩
      exact (arcProfile_closed_numerators_le n q F).trans
        (mul_le_mul_of_nonneg_left (reduced_band_le n q F hF) (by norm_num))
    _ ≤ 2 * ∑ q ∈ Q, ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
          bandEnergy (F χ.conductor χ.primitiveCharacter) (radius P n χ.conductor) := by
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      haveI : NeZero q := ⟨(show 0 < q from (mem_Icc.mp (hQ hq)).1).ne'⟩
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro χ _
      have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hrR : 0 < (χ.conductor : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      have hrq : (χ.conductor : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
      have hrad : radius P n q ≤ radius P n χ.conductor :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg P) (mul_pos hrR hnR)
          (mul_le_mul_of_nonneg_right hrq hnR.le)
      exact mul_le_mul_of_nonneg_left
        (bandEnergy_mono _ (hF χ.conductor χ.primitiveCharacter)
          (by unfold radius; positivity) hrad) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact weighted_moduli_energy_le P Q hQ
        (fun r ψ => bandEnergy (F r ψ) (radius P n r))
        (fun r ψ => bandEnergy_nonneg _ (by unfold radius; positivity))
        (fun q r => (r : ℝ)/q.totient) (modulusCost P) hweight


/-- The primitive block profile includes the correction's exact taper and multiplicities. -/
def blockProfile (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) (r : ℕ)
    (ψ : DirichletCharacter ℂ r) : ℝ → ℂ :=
  if hr : r = 0 then 0 else
    letI : NeZero r := ⟨hr⟩
    blockTermOn ψ p keep

theorem continuous_blockProfile {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) (keep : ℕ → ℂ → Prop)
    (r : ℕ) (ψ : DirichletCharacter ℂ r) :
    Continuous (blockProfile p keep r ψ) := by
  unfold blockProfile
  by_cases hr : r = 0
  · simp only [dif_pos hr]
    exact continuous_const
  · haveI : NeZero r := ⟨hr⟩
    rw [dif_neg hr]
    obtain ⟨ha,hab,_,_⟩ := prefixBlocks_valid hp
    exact continuous_blockTermOn ψ p ha hab keep

def prefixBlock (n : ℕ) (i : Fin (prefixBlocks (n-2)).length) : ℕ × ℕ :=
  (prefixBlocks (n-2))[i.val]

theorem prefixBlock_mem (n : ℕ) (i : Fin (prefixBlocks (n-2)).length) :
    prefixBlock n i ∈ prefixBlocks (n-2) :=
  List.getElem_mem i.isLt

def primitiveBlockBudget (n : ℕ) (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) : ℝ :=
  ∑ r ∈ Icc 1 (cutoff n), ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
    (fun ψ => ψ.IsPrimitive), bandEnergy (blockProfile p keep r ψ) (radius (cutoff n) n r)

theorem arcPart_eq_prefixBlocks (n q a : ℕ) (keep : ℕ → ℂ → Prop) (β : ℝ) :
    arcPart n q a keep β = ∑ i : Fin (prefixBlocks (n-2)).length,
      arcProfile n q a (blockProfile (prefixBlock n i) keep) β := by
  by_cases hq : q = 0
  · simp only [arcPart, arcProfile, dif_pos hq, sum_const_zero]
  · haveI : NeZero q := ⟨hq⟩
    rw [arcPart, dif_neg hq, correctionOn_eq_primitive_profiles, ← List.ofFn_getElem_eq_map,
      List.sum_ofFn]
    apply sum_congr rfl
    intro i _
    simp only [arcProfile, dif_neg hq]
    apply sum_congr rfl
    intro χ _
    rw [blockProfile, dif_neg χ.conductor_ne_zero, mul_comm]
    rfl

/-- The exact resonant square energy is bounded by primitive block energies on
symmetric bands of radius cutoff divided by conductor and target integer. -/
theorem maskedEnergy_le_primitive_blocks (n : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (hQ : Q ⊆ Icc 1 (cutoff n)) (keep : ℕ → ℂ → Prop) :
    maskedEnergy n Q (fun q a => arcPart n q a keep) ≤
      2 * modulusCost (cutoff n) * ((prefixBlocks (n-2)).length : ℝ) *
        ∑ i : Fin (prefixBlocks (n-2)).length, primitiveBlockBudget n (prefixBlock n i) keep := by
  let L := (prefixBlocks (n-2)).length
  let S : Finset (Σ _ : ℕ, ℕ) := Q.sigma fun q => (range (q+1)).filter (fun a => a.Coprime q)
  let f (i : Fin L) (a : Σ _ : ℕ, ℕ) (t : ℝ) :=
    arcProfile n a.1 a.2 (blockProfile (prefixBlock n i) keep) (t - (a.2 : ℝ)/a.1)
  have hf (i : Fin L) (a : Σ _ : ℕ, ℕ) : Continuous (f i a) :=
    (arcProfile_continuous n a.1 a.2 _ (continuous_blockProfile (prefixBlock_mem n i) keep)).comp
      (continuous_id.sub continuous_const)
  have he (a : Σ _ : ℕ, ℕ) (t : ℝ) :
      (∑ i : Fin L, f i a t) = arcPart n a.1 a.2 keep (t - (a.2 : ℝ)/a.1) :=
    (arcPart_eq_prefixBlocks n a.1 a.2 keep _).symm
  have h := PacketFiniteModeEnergy.square_sum_integral_le (univ : Finset (Fin L)) S
    (fun a => resonantMask n a.1 a.2) f (fun a => measurable_resonantMask n a.1 a.2) hf
  simp only [he, S, sum_sigma, card_univ, Fintype.card_fin] at h
  calc
    _ ≤ (L : ℝ) * ∑ i : Fin L,
        maskedEnergy n Q (fun q a => arcProfile n q a (blockProfile (prefixBlock n i) keep)) := h
    _ ≤ (L : ℝ) * ∑ i : Fin L,
        (2 * modulusCost (cutoff n)) * primitiveBlockBudget n (prefixBlock n i) keep := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro i _
      exact primitive_energy_le n hn Q hQ _ (continuous_blockProfile (prefixBlock_mem n i) keep)
    _ = _ := by rw [← mul_sum]; ring

end PacketCanonicalCharacterEnergy
end

end

section

namespace PacketLargeOddResidual

open Finset Filter GoldbachTwistedMellin
open PacketCanonicalCharacterEnergy PacketCanonicalDiscrepancy PacketCorrectionPartition
open scoped Topology

noncomputable section

theorem log_add_two_le_log_scale {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n+2 : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn₂]
  have h := Real.log_le_log (by positivity : 0 < ((n+2 : ℕ) : ℝ))
    (show ((n+2 : ℕ) : ℝ) ≤ 2*(n : ℝ) by push_cast; linarith only [hn₂])
  rw [Real.log_mul (by norm_num) hn₀.ne'] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem binaryLog_le_log_scale {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 (n+2) : ℝ) ≤ (1+Real.log (n : ℝ)) / Real.log 2 := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpow : (2 : ℝ) ^ Nat.log 2 (n+2) ≤ ((n+2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n+2 ≠ 0 by omega)
  have h := (Real.log_le_log (by positivity) hpow).trans (log_add_two_le_log_scale hn)
  rw [Real.log_pow] at h
  exact (le_div_iff₀ h₂).mpr h

private theorem cutoff_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ cutoff n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPow : (1 : ℝ) ≤ (n : ℝ)^(2/7 : ℝ) :=
    Real.one_le_rpow hn₁ (by norm_num)
  exact Nat.le_floor (by simpa only [Nat.cast_one] using hPow)

private theorem modulusCost_cutoff_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ modulusCost (cutoff n) ∧ modulusCost (cutoff n) ≤ 4*(1+Real.log (n : ℝ))^2 := by
  have hP : cutoff n ≤ n := PacketPrincipal.poleCutoff_le n (by omega)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPc : (1 : ℝ) ≤ cutoff n := by exact_mod_cast cutoff_pos_of_two_le hn
  have hPlog := Real.log_le_log (zero_lt_one.trans_le hPc) (by exact_mod_cast hP : (cutoff n : ℝ) ≤ n)
  have hP₂ : ((cutoff n + 2 : ℕ) : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hP 2
  have hP₂log := (Real.log_le_log (by positivity) hP₂).trans (log_add_two_le_log_scale hn)
  have hlog₀ := Real.log_nonneg hPc
  have hlog₂ : 0 ≤ Real.log ((cutoff n + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ cutoff n + 2 by omega))
  have hlogN := Real.log_nonneg hn₁
  unfold modulusCost
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (4*(1+Real.log (n : ℝ)))*(1+Real.log (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP₂log (by norm_num))
        (add_le_add le_rfl hPlog) (by positivity) (by positivity)
    _ = _ := by ring

theorem spectralEnergy_le_of_blockBudget {n : ℕ} (hn : 2 ≤ n) (B : ℕ)
    (keep : ℕ → ℂ → Prop) {E : ℝ} (hE : 0 ≤ E)
    (hBlock : ∀ p ∈ prefixBlocks (n-2), primitiveBlockBudget n p keep ≤ E) :
    spectralEnergy n B keep ≤ (8/(Real.log 2)^2) * (1+Real.log (n : ℝ))^4 * E := by
  let L := (prefixBlocks (n-2)).length
  let U := 1+Real.log (n : ℝ)
  have hL : (L : ℝ) ≤ U / Real.log 2 := by
    have hNat : L ≤ Nat.log 2 (n+2) :=
      (PacketNearModeExpansion.prefixBlocks_length_le_log _).trans (Nat.log_mono_right (by omega))
    exact (show (L : ℝ) ≤ (Nat.log 2 (n+2) : ℝ) by exact_mod_cast hNat).trans
      (binaryLog_le_log_scale hn)
  have hsum : (∑ i : Fin L, primitiveBlockBudget n (prefixBlock n i) keep) ≤ (L : ℝ) * E := by
    calc
      _ ≤ ∑ _i : Fin L, E := sum_le_sum fun i _ => hBlock _ (prefixBlock_mem n i)
      _ = _ := by simp [nsmul_eq_mul]
  have hsubset : largeDenominators n B ⊆ Icc 1 (cutoff n) := filter_subset _ _
  obtain ⟨hMod₀, hMod⟩ := modulusCost_cutoff_bounds hn
  change maskedEnergy n (largeDenominators n B) (fun q a => arcPart n q a keep) ≤ _
  calc
    _ ≤ 2 * modulusCost (cutoff n) * (L : ℝ) *
        ∑ i : Fin L, primitiveBlockBudget n (prefixBlock n i) keep :=
      maskedEnergy_le_primitive_blocks n (by omega) _ hsubset keep
    _ ≤ 2 * modulusCost (cutoff n) * (L : ℝ) * ((L : ℝ) * E) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * modulusCost (cutoff n) * (L : ℝ)^2 * E := by ring
    _ ≤ 2*(4*U^2)*(U/Real.log 2)^2*E := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hMod (by norm_num))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2) (by positivity) (by positivity)) hE
    _ = _ := by dsimp only [U]; ring

theorem spectralEnergy_eventually_le_of_blockBudget
    (keep : ℕ → ℕ → ℂ → Prop) {C : ℝ} (hC : 0 ≤ C)
    (hBlock : ∀ᶠ n : ℕ in atTop, ∀ p ∈ prefixBlocks (n-2),
      primitiveBlockBudget n p (keep n) ≤ C * (n : ℝ) / (1+Real.log (n : ℝ))^7) :
    ∀ (B : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
      spectralEnergy n B (keep n) ≤ ε*(n : ℝ)/(1+Real.log (n : ℝ))^2 := by
  intro B ε hε
  let D : ℝ := 8/(Real.log 2)^2
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hThreshold := (tendsto_atTop.1 hLog) (D*C/ε)
  filter_upwards [hBlock, hThreshold, eventually_ge_atTop (2 : ℕ)] with n hblk ht hn
  let U := 1+Real.log (n : ℝ)
  have hU : 0 < U := by
    dsimp only [U]
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))]
  have hBound := spectralEnergy_le_of_blockBudget hn B (keep n)
    (show 0 ≤ C * (n : ℝ)/U^7 by positivity) hblk
  have hCoeff : D*C ≤ ε*U := by
    have hz : D*C/ε ≤ U := ht.trans (by dsimp only [U]; linarith)
    exact ((div_le_iff₀ hε).mp hz).trans_eq (mul_comm _ _)
  calc
    _ ≤ _ := hBound
    _ = (D*C) * (n : ℝ) / U^3 := by
      change D*U^4*(C*(n : ℝ)/U^7) = _
      rw [show 7 = 4+3 by decide, pow_add]
      field_simp
    _ ≤ (ε*U) * (n : ℝ) / U^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Nat.cast_nonneg _))
        (by positivity)
    _ = _ := by
      change (ε*U)*(n : ℝ)/U^3 = ε*(n : ℝ)/U^2
      field_simp [hU.ne']

end
end PacketLargeOddResidual

end

section

namespace PacketGaussianGram

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

-- The finite inverse-square row estimate and symmetric-kernel inequality
-- follow GoldbachZeroStrip in BinaryShiftExceptionUnion.

private theorem inverse_square_sum_le (J : Finset ℕ) :
    (∑ k ∈ J, (1 : ℝ) / (1 + (k : ℝ)^2)) ≤ 4 := by
  have htel (n : ℕ) :
      (∑ k ∈ range n, (1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2))) =
        1 - 1 / ((n : ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n h =>
      rw [sum_range_succ, h]
      push_cast
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
      have he : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [he]
      field_simp
      ring
  let N := J.sup id + 1
  have hsubset : J ⊆ range N := by
    intro k hk
    have hle : k ≤ J.sup id := Finset.le_sup (f := id) hk
    exact mem_range.mpr (Nat.lt_succ_of_le hle)
  have hpos (k : ℕ) : (0 : ℝ) ≤ 1 / (((k : ℝ)+1)*((k : ℝ)+2)) := by positivity
  calc
    _ ≤ ∑ k ∈ J, 4 * ((1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2))) := by
      apply sum_le_sum
      intro k hk
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [sq_nonneg ((k : ℝ) - 1 / 2)]
    _ = 4 * ∑ k ∈ J, (1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2)) := by rw [mul_sum]
    _ ≤ 4 * ∑ k ∈ range N, (1 : ℝ) / (((k : ℝ)+1)*((k : ℝ)+2)) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hpos k)) (by norm_num)
    _ ≤ _ := by rw [htel]; nlinarith [show (0 : ℝ) ≤ 1 / ((N : ℝ)+1) by positivity]

/-- A unit-window count controls the row sum of a quadratically decaying kernel. -/
theorem inverse_square_row_le {ι : Type*} (S : Finset ι) (height : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hunit : ∀ y : ℝ, ((S.filter (fun i => y ≤ height i ∧ height i ≤ y + 1)).card : ℝ) ≤ B)
    (a : ℝ) :
    (∑ j ∈ S, (1 : ℝ) / (1 + (height j - a)^2)) ≤ 8*B := by
  classical
  let bucket (j : ι) : ℕ := ⌊|height j - a|⌋₊
  let I := S.image bucket
  have hmaps : (S : Set ι).MapsTo bucket I := by
    intro j hj
    exact mem_image_of_mem _ hj
  have hbucket (j : ι) : (bucket j : ℝ) ≤ |height j - a| ∧
      |height j - a| < (bucket j : ℝ) + 1 :=
    ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hcard (k : ℕ) : ((S.filter (fun j => bucket j = k)).card : ℝ) ≤ 2*B := by
    let l := S.filter (fun j => a - k - 1 ≤ height j ∧ height j ≤ a - k - 1 + 1)
    let r := S.filter (fun j => a + k ≤ height j ∧ height j ≤ a + k + 1)
    have hsub : S.filter (fun j => bucket j = k) ⊆ l ∪ r := by
      intro j hj
      obtain ⟨hjs, he⟩ := mem_filter.mp hj
      obtain ⟨hlo, hhi⟩ := hbucket j
      rw [he] at hlo hhi
      apply mem_union.mpr
      by_cases h : a ≤ height j
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlo hhi
        exact Or.inr (mem_filter.mpr ⟨hjs, by constructor <;> linarith⟩)
      · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hlo hhi
        exact Or.inl (mem_filter.mpr ⟨hjs, by constructor <;> linarith⟩)
    have hl : (l.card : ℝ) ≤ B := hunit (a-k-1)
    have hr : (r.card : ℝ) ≤ B := hunit (a+k)
    have hsum : ((S.filter (fun j => bucket j = k)).card : ℝ) ≤ (l.card : ℝ) + r.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le l r)
    linarith
  calc
    _ = ∑ k ∈ I, ∑ j ∈ S.filter (fun j => bucket j = k),
        (1 : ℝ) / (1 + (height j - a)^2) := (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ I, (2*B) * ((1 : ℝ) / (1 + (k : ℝ)^2)) := by
      apply sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ _j ∈ S.filter (fun j => bucket j = k), (1 : ℝ) / (1 + (k : ℝ)^2) := by
          apply sum_le_sum
          intro j hj
          have he := (mem_filter.mp hj).2
          have hb := (hbucket j).1
          rw [he] at hb
          have hp : (k : ℝ) ^ 2 ≤ (height j - a)^2 := by
            simpa only [sq_abs] using (sq_le_sq' (by linarith [abs_nonneg (height j - a)] : -|height j - a| ≤ (k : ℝ)) hb)
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = ((S.filter (fun j => bucket j = k)).card : ℝ) *
            ((1 : ℝ) / (1 + (k : ℝ)^2)) := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard k) (by positivity)
    _ = (2*B) * ∑ k ∈ I, (1 : ℝ) / (1+(k : ℝ)^2) := by rw [mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (inverse_square_sum_le I) (show 0 ≤ 2*B by positivity)
      nlinarith


private theorem kernel_amplitude_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) (k : ι → ι → ℝ)
    (hk : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ k i j)
    (hs : ∀ i ∈ S, ∀ j ∈ S, k i j = k j i) :
    (∑ i ∈ S, ∑ j ∈ S, k i j * (a i * a j)) ≤
      ∑ i ∈ S, (∑ j ∈ S, k i j) * (a i)^2 := by
  have hswap : (∑ i ∈ S, ∑ j ∈ S, k i j * (a j)^2) =
      ∑ i ∈ S, ∑ j ∈ S, k i j * (a i)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (k i j * (a i)^2 + k i j * (a j)^2) / 2 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have h := mul_nonneg (hk i hi j hj) (sq_nonneg (a i - a j))
      linarith only [show 0 ≤ k i j * (a i)^2 + k i j * (a j)^2 -
        2 * (k i j * (a i * a j)) from by convert h using 1; ring]
    _ = _ := by
      simp_rw [← sum_div, sum_add_distrib]
      rw [hswap]
      simp only [← sum_mul]
      ring


noncomputable def logMode (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((z - ((1/2:ℝ):ℂ)) * (y:ℂ))

noncomputable def logModeSum {ι : Type*} (S : Finset ι) (z c : ι → ℂ) (y : ℝ) : ℂ :=
  ∑ j ∈ S, c j * logMode (z j) y

noncomputable def gaussianLogEnergy {ι : Type*} (S : Finset ι) (z c : ι → ℂ) (y : ℝ) : ℝ :=
  Real.exp (-y^2) * ‖logModeSum S z c y‖^2

noncomputable def gaussianGramConstant : ℝ :=
  4 * ‖((Real.pi:ℝ):ℂ) ^ (1/2:ℂ)‖ * Real.exp (1/4)

theorem gaussianGramConstant_nonneg : 0 ≤ gaussianGramConstant := by
  unfold gaussianGramConstant
  positivity

private noncomputable def gaussianPair (w : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-(y:ℂ)^2 + w*(y:ℂ))

private theorem integrable_gaussianPair (w : ℂ) : Integrable (gaussianPair w) := by
  change Integrable (fun y : ℝ => Complex.exp (-(y:ℂ)^2 + w*(y:ℂ)))
  simpa only [neg_one_mul, add_zero] using
    (integrable_cexp_quadratic' (b := (-1:ℂ)) (by norm_num) w 0)

private theorem integral_gaussianPair (w : ℂ) :
    (∫ y, gaussianPair w y) =
      ((Real.pi:ℝ):ℂ) ^ (1/2:ℂ) * Complex.exp (w^2/4) := by
  have h := integral_cexp_quadratic (b := (-1:ℂ)) (by norm_num) w 0
  simp only [gaussianPair, neg_one_mul, add_zero, neg_neg, div_one, zero_sub] at h ⊢
  convert h using 2 <;> ring

private theorem gaussianPair_norm_le (w : ℂ) (hw : |w.re| ≤ 1) :
    ‖∫ y, gaussianPair w y‖ ≤ gaussianGramConstant/(1+w.im^2) := by
  rw [integral_gaussianPair, norm_mul, Complex.norm_exp]
  have hnorm : (w^2 / 4).re = (w.re^2-w.im^2)/4 := by
    have he : w^2/(4:ℂ) = w^2/((4:ℝ):ℂ) := by norm_cast
    rw [he, Complex.div_ofReal_re, pow_two w, Complex.mul_re, ← pow_two, ← pow_two]
  have hre : w.re^2 ≤ 1 := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hw
    simpa only [one_pow] using (sq_le_sq' hlo hhi)
  have hExp : Real.exp (-(w.im^2/4)) ≤ 4/(1+w.im^2) := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).2
    have h := Real.add_one_le_exp (w.im^2/4)
    linarith only [h]
  rw [hnorm]
  calc
    _ ≤ ‖((Real.pi:ℝ):ℂ) ^ (1/2:ℂ)‖ * Real.exp (1/4-w.im^2/4) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hre])) (norm_nonneg _)
    _ = (‖((Real.pi:ℝ):ℂ) ^ (1/2:ℂ)‖ * Real.exp (1/4)) *
          Real.exp (-(w.im^2/4)) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
    _ ≤ (‖((Real.pi:ℝ):ℂ) ^ (1/2:ℂ)‖ * Real.exp (1/4)) * (4/(1+w.im^2)) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = _ := by unfold gaussianGramConstant; ring

private noncomputable def gaussianGramEntry {ι : Type*} (z c : ι → ℂ) (i j : ι) (y : ℝ) : ℂ :=
  conj (c i) * c j * gaussianPair (conj (z i)+z j-1) y

private theorem gaussianLogEnergy_expand {ι : Type*} (S : Finset ι) (z c : ι → ℂ) (y : ℝ) :
    (gaussianLogEnergy S z c y:ℂ) = ∑ i ∈ S, ∑ j ∈ S, gaussianGramEntry z c i j y := by
  unfold gaussianLogEnergy
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
    mul_comm (logModeSum S z c y) (conj (logModeSum S z c y))]
  unfold logModeSum
  rw [map_sum, sum_mul_sum]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [gaussianGramEntry, logMode, gaussianPair, map_mul, ← Complex.exp_conj, map_sub,
    Complex.conj_ofReal, Complex.ofReal_exp]
  calc
    _ = (conj (c i)*c j) *
        (Complex.exp (((-y^2:ℝ):ℂ)) *
          Complex.exp ((conj (z i)-((1/2:ℝ):ℂ))*(y:ℂ)) *
          Complex.exp ((z j-((1/2:ℝ):ℂ))*(y:ℂ))) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      apply congrArg (fun t : ℂ => (conj (c i)*c j) * Complex.exp t)
      push_cast
      ring

private theorem gaussianGramEntry_integrable {ι : Type*} (z c : ι → ℂ) (i j : ι) :
    Integrable (gaussianGramEntry z c i j) :=
  (integrable_gaussianPair (conj (z i)+z j-1)).const_mul _

theorem gaussianLogEnergy_integrable {ι : Type*} (S : Finset ι) (z c : ι → ℂ) :
    Integrable (gaussianLogEnergy S z c) := by
  have hi : Integrable (fun y : ℝ => ∑ i ∈ S, ∑ j ∈ S, gaussianGramEntry z c i j y) :=
    integrable_finsetSum S fun i _ =>
      integrable_finsetSum S fun j _ => gaussianGramEntry_integrable z c i j
  have hC : Integrable (fun y : ℝ => (gaussianLogEnergy S z c y:ℂ)) := by
    simpa only [gaussianLogEnergy_expand] using hi
  exact hC.re

private theorem gaussianGramEntry_integral_norm_le {ι : Type*} (S : Finset ι)
    (z c : ι → ℂ) (hRe : ∀ j ∈ S, 0 ≤ (z j).re ∧ (z j).re ≤ 1)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
    ‖∫ y, gaussianGramEntry z c i j y‖ ≤
      (gaussianGramConstant/(1+((z j).im-(z i).im)^2)) * (‖c i‖*‖c j‖) := by
  let w := conj (z i)+z j-1
  have hw : |w.re| ≤ 1 := by
    dsimp only [w]
    simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.one_re]
    exact abs_le.mpr ⟨by linarith only [(hRe i hi).1,(hRe j hj).1],
      by linarith only [(hRe i hi).2,(hRe j hj).2]⟩
  have hwi : w.im = (z j).im-(z i).im := by
    change (conj (z i)+z j-1).im = _
    simp only [Complex.sub_im, Complex.add_im, Complex.conj_im, Complex.one_im]
    ring
  unfold gaussianGramEntry
  rw [MeasureTheory.integral_const_mul, norm_mul, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul_of_nonneg_left
    (by simpa only [hwi] using gaussianPair_norm_le w hw)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm ..)

theorem gaussian_log_mode_energy_le {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hRe : ∀ j ∈ S, 0 ≤ (z j).re ∧ (z j).re ≤ 1)
    (hUnit : ∀ t : ℝ, ((S.filter (fun j => t ≤ (z j).im ∧ (z j).im ≤ t+1)).card:ℝ) ≤ B) :
    (∫ y, gaussianLogEnergy S z c y) ≤ (gaussianGramConstant*(8*B)) * ∑ j ∈ S, ‖c j‖^2 := by
  let k (i j : ι) := gaussianGramConstant/(1+((z j).im-(z i).im)^2)
  have hrow (i : ι) : (∑ j ∈ S, k i j) ≤ gaussianGramConstant*(8*B) := by
    calc
      _ = gaussianGramConstant * (∑ j ∈ S, 1/(1+((z j).im-(z i).im)^2)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        exact div_eq_mul_one_div _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_square_row_le S (fun j => (z j).im)
        hB hUnit (z i).im) gaussianGramConstant_nonneg
  have hpair :
      Complex.ofReal (∫ y, gaussianLogEnergy S z c y) =
        ∑ i ∈ S, ∑ j ∈ S, ∫ y, gaussianGramEntry z c i j y := by
    rw [← integral_complex_ofReal]
    simp_rw [gaussianLogEnergy_expand]
    rw [integral_finsetSum S (fun i _ =>
      integrable_finsetSum S (fun j _ => gaussianGramEntry_integrable z c i j))]
    exact sum_congr rfl fun i _ =>
      integral_finsetSum S (fun j _ => gaussianGramEntry_integrable z c i j)
  have hre : (∫ y, gaussianLogEnergy S z c y) =
      ∑ i ∈ S, ∑ j ∈ S, (∫ y, gaussianGramEntry z c i j y).re := by
    have he := congrArg Complex.re hpair
    simpa only [Complex.ofReal_re, Complex.re_sum] using he
  calc
    _ = _ := hre
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, k i j * (‖c i‖*‖c j‖) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact (Complex.re_le_norm _).trans (gaussianGramEntry_integral_norm_le S z c hRe i j hi hj)
    _ ≤ ∑ i ∈ S, (∑ j ∈ S, k i j) * ‖c i‖^2 :=
      kernel_amplitude_le S (fun i => ‖c i‖) k
        (fun i _ j _ => div_nonneg gaussianGramConstant_nonneg (by positivity))
        (fun i _ j _ => by dsimp only [k]; congr 2; ring)
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)

end PacketGaussianGram

end

section

namespace PacketGaussianGram

open Complex Finset MeasureTheory FourierTransform Set GoldbachTwistedMellin
open scoped BigOperators FourierTransform

noncomputable section

def taperedModeSum {ι : Type*} (S : Finset ι) (z c : ι → ℂ) (a b t : ℝ) : ℂ :=
  ∑ j ∈ S, c j * transform a b (2 * Real.pi * t) (z j)

private def taperedSpatialSum {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    (a b x : ℝ) : ℂ :=
  (taper a b x : ℂ) * ∑ j ∈ S, c j * (x : ℂ) ^ (z j - 1)

private theorem taperedSpatialSum_continuousOn {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (taperedSpatialSum S z c a b) (Icc a (b+1)) := by
  unfold taperedSpatialSum
  apply ((Complex.continuous_ofReal.comp (continuous_taper a b)).continuousOn).mul
  refine continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul ?_)
  intro x hx
  exact (differentiableAt_id.ofReal_cpow_const (z j - 1)
    (ha.trans_le hx.1).ne').continuousAt.continuousWithinAt

private theorem taperedSpatialSum_eq_zero {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {a b x : ℝ} (hx : x ∉ Ioc a (b+1)) :
    taperedSpatialSum S z c a b x = 0 := by
  rcases le_or_gt x a with hl | hl
  · simp [taperedSpatialSum, taper_left hl]
  · have hr : b+1 ≤ x := le_of_not_ge fun h => hx ⟨hl,h⟩
    simp [taperedSpatialSum, taper_right hr]

private theorem taperedSpatialSum_fourier {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {a b : ℝ} (ha : 0 < a) (hab : a+1 ≤ b) (t : ℝ) :
    taperedModeSum S z c a b t = 𝓕 (taperedSpatialSum S z c a b) (-t) := by
  let mode (j : ι) (x : ℝ) := (taper a b x : ℂ) * density (2*Real.pi*t) (z j) x
  have hInt (j : ι) : IntegrableOn (mode j) (Ioc a (b+1)) := by
    have hc : ContinuousOn (mode j) (Icc a (b+1)) := by
      apply ((Complex.continuous_ofReal.comp (continuous_taper a b)).continuousOn).mul
      intro x hx
      exact (continuousAt_density (2*Real.pi*t) (z j) (ha.trans_le hx.1)).continuousWithinAt
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    _ = ∑ j ∈ S, c j * ∫ x in Ioc a (b+1), mode j x := by
      simp only [taperedModeSum, transform_eq_taper_integral ha hab,
        intervalIntegral.integral_of_le (show a ≤ b+1 by linarith), mode]
    _ = ∫ x in Ioc a (b+1), ∑ j ∈ S, c j * mode j x := by
      rw [integral_finsetSum S (fun j _ => (hInt j).const_mul (c j))]
      simp only [integral_const_mul]
    _ = _ := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ Ioc a (b+1)
      · rw [Set.indicator_of_mem hx, smul_eq_mul]
        have hPhase : -2 * Real.pi * x * -t = (2*Real.pi*t)*x := by ring
        simp only [mode, density, phase, taperedSpatialSum, hPhase]
        simp only [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      · rw [Set.indicator_of_notMem hx, taperedSpatialSum_eq_zero S z c hx, smul_zero]

private theorem taperedSpatialSum_integrable {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {a b : ℝ} (ha : 0 < a) :
    Integrable (taperedSpatialSum S z c a b) ∧
      MemLp (taperedSpatialSum S z c a b) 2 := by
  let F := taperedSpatialSum S z c a b
  have hCut : (Ioc a (b+1)).indicator F = F := by
    funext x
    by_cases hx : x ∈ Ioc a (b+1)
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      exact (taperedSpatialSum_eq_zero S z c hx).symm
  have hCutSq : (Ioc a (b+1)).indicator (fun x => ‖F x‖^2) = (fun x => ‖F x‖^2) := by
    funext x
    by_cases hx : x ∈ Ioc a (b+1)
    · exact Set.indicator_of_mem hx _
    · simp only [Set.indicator_of_notMem hx, F, taperedSpatialSum_eq_zero S z c hx, norm_zero,
        zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hF : Integrable F :=
    hCut ▸ (integrable_indicator_iff measurableSet_Ioc).2
      ((taperedSpatialSum_continuousOn S z c ha).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  exact ⟨hF, (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
    (hCutSq ▸ (integrable_indicator_iff measurableSet_Ioc).2
      (((taperedSpatialSum_continuousOn S z c ha).norm.pow 2).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self))⟩

private theorem exp_half_mul_cpow (z : ℂ) (v : ℝ) :
    (Real.exp (v/2) : ℂ) * (Real.exp v : ℂ)^(z-1) = logMode z v := by
  have hv := Real.exp_pos v
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hv.ne'), ← Complex.ofReal_log hv.le,
    Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add, logMode]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem logMode_add (z : ℂ) (u v : ℝ) :
    logMode z (u+v) = logMode z v * logMode z u := by
  simp only [logMode, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem logMode_norm_sq (z : ℂ) {X : ℝ} (hX : 0 < X) :
    ‖logMode z (Real.log X)‖^2 = X^(2*z.re-1) := by
  rw [logMode, Complex.norm_exp, pow_two, ← Real.exp_add, Real.rpow_def_of_pos hX]
  apply congrArg Real.exp
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private theorem taperedSpatialSum_log_energy {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {X a b : ℝ} (hX : 0 < X) (ha : X ≤ a) (hb : b+1 ≤ 2*X) :
    (∫ x, ‖taperedSpatialSum S z c a b x‖^2) ≤
      Real.exp 1 * ∫ u, gaussianLogEnergy S z (fun j => c j * logMode (z j) (Real.log X)) u := by
  let F := taperedSpatialSum S z c a b
  let H (v : ℝ) := Real.exp v * ‖F (Real.exp v)‖^2
  let d (j : ι) := c j * logMode (z j) (Real.log X)
  have hLog :
      (∫ x, ‖F x‖^2) = ∫ u, H (u+Real.log X) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0:ℝ))
      (fun x hx => by
        have hxa : x ≤ a := (le_of_not_gt hx).trans (hX.le.trans ha)
        simp [F, taperedSpatialSum, taper_left hxa])]
    rw [← integral_comp_exp]
    simp only [smul_eq_mul]
    exact (integral_add_right_eq_self H (Real.log X)).symm
  have hShape (u : ℝ) :
      H (u+Real.log X) =
        (taper a b (Real.exp (u+Real.log X)))^2 * ‖logModeSum S z d u‖^2 := by
    let v := u+Real.log X
    have hF : (Real.exp (v/2) : ℂ) * F (Real.exp v) =
        (taper a b (Real.exp v) : ℂ) * logModeSum S z d u := by
      unfold F taperedSpatialSum logModeSum
      rw [mul_left_comm (Real.exp (v/2) : ℂ), Finset.mul_sum]
      apply congrArg (fun w : ℂ => (taper a b (Real.exp v) : ℂ) * w)
      apply sum_congr rfl
      intro j _
      rw [mul_left_comm _ (c j), exp_half_mul_cpow, show v = u+Real.log X by rfl, logMode_add]
      unfold d
      ring
    have he : (Real.exp (v/2))^2 = Real.exp v := by
      rw [pow_two, ← Real.exp_add]
      apply congrArg Real.exp
      ring
    have ht : 0 ≤ taper a b (Real.exp v) := le_max_left _ _
    have h := congrArg (fun w : ℂ => ‖w‖^2) hF
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg ht, mul_pow, he] at h
    exact h
  have hMajor (u : ℝ) : H (u+Real.log X) ≤ Real.exp 1 * gaussianLogEnergy S z d u := by
    rw [hShape, gaussianLogEnergy, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rcases le_or_gt (Real.exp (u+Real.log X)) a with hl | hl
    · rw [taper_left hl, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    rcases le_or_gt (b+1) (Real.exp (u+Real.log X)) with hr | hr
    · rw [taper_right hr, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    have hu₀ : 0 ≤ u := by
      have hh : Real.exp (Real.log X) ≤ Real.exp (u+Real.log X) := by
        rw [Real.exp_log hX]
        exact (ha.trans hl.le)
      linarith only [Real.exp_le_exp.mp hh]
    have hu₂ : u ≤ Real.log 2 := by
      have hh : Real.exp (u+Real.log X) ≤ Real.exp (Real.log 2+Real.log X) := by
        calc
          _ ≤ 2*X := hr.le.trans hb
          _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2), Real.exp_log hX]
      linarith only [Real.exp_le_exp.mp hh]
    have hLog₂ : Real.log 2 ≤ 1 := by
      simpa only [show (2:ℝ)-1 = 1 by norm_num] using
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hu₁ := hu₂.trans hLog₂
    have hTaper₀ : 0 ≤ taper a b (Real.exp (u+Real.log X)) := le_max_left _ _
    have hTaper₁ : taper a b (Real.exp (u+Real.log X)) ≤ 1 :=
      max_le zero_le_one ((min_le_right ..).trans (min_le_left ..))
    have hTaperSq : (taper a b (Real.exp (u+Real.log X)))^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hTaper₀ hTaper₁ 2
    refine hTaperSq.trans ?_
    rw [← Real.exp_add]
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith only [show u^2 ≤ (1:ℝ) by
          simpa only [one_pow] using pow_le_pow_left₀ hu₀ hu₁ 2])
  rw [hLog, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun u => by dsimp [H]; positivity)
    ((gaussianLogEnergy_integrable S z d).const_mul _) (ae_of_all _ hMajor)

/-- The exact sharp taper sum has controlled Fourier energy given a unit-height count. -/
theorem taperedModeSum_energy_le {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {X a b B : ℝ} (hX : 0 < X) (ha : X ≤ a) (hab : a+1 ≤ b) (hb : b+1 ≤ 2*X)
    (hB : 0 ≤ B) (hRe : ∀ j ∈ S, 0 ≤ (z j).re ∧ (z j).re ≤ 1)
    (hUnit : ∀ y : ℝ, ((S.filter (fun j => y ≤ (z j).im ∧ (z j).im ≤ y+1)).card : ℝ) ≤ B) :
    Integrable (fun t : ℝ => ‖taperedModeSum S z c a b t‖^2) ∧
      (∫ t : ℝ, ‖taperedModeSum S z c a b t‖^2) ≤
        (Real.exp 1 * gaussianGramConstant * (8*B)) *
          ∑ j ∈ S, ‖c j‖^2 * X^(2*(z j).re-1) := by
  let F := taperedSpatialSum S z c a b
  let d (j : ι) := c j * logMode (z j) (Real.log X)
  have ha₀ := hX.trans_le ha
  have hF := taperedSpatialSum_integrable S z c (b := b) ha₀
  have hPlancherel := PacketWindowPlancherel.box_plancherel hF.1 hF.2
  have hTrans (t : ℝ) : taperedModeSum S z c a b t = 𝓕 F (-t) :=
    taperedSpatialSum_fourier S z c ha₀ hab t
  refine ⟨?_, ?_⟩
  · simp_rw [hTrans]
    exact hPlancherel.1.comp_neg
  calc
    _ = ∫ t : ℝ, ‖𝓕 F (-t)‖^2 := by simp_rw [hTrans]
    _ = ∫ t : ℝ, ‖𝓕 F t‖^2 :=
      integral_neg_eq_self (fun t : ℝ => ‖𝓕 F t‖^2) (volume : Measure ℝ)
    _ = ∫ t : ℝ, ‖F t‖^2 := hPlancherel.2
    _ ≤ Real.exp 1 * ∫ u, gaussianLogEnergy S z d u :=
      taperedSpatialSum_log_energy S z c hX ha hb
    _ ≤ Real.exp 1 * ((gaussianGramConstant*(8*B)) * ∑ j ∈ S, ‖d j‖^2) :=
      mul_le_mul_of_nonneg_left (gaussian_log_mode_energy_le S z d hB hRe hUnit) (Real.exp_pos _).le
    _ = _ := by simp only [d, norm_mul, mul_pow, logMode_norm_sq _ hX, mul_assoc]

theorem taperedModeSum_band_energy_le {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {X a b B : ℝ} (hX : 0 < X) (ha : X ≤ a) (hab : a+1 ≤ b) (hb : b+1 ≤ 2*X)
    (hB : 0 ≤ B) (hRe : ∀ j ∈ S, 0 ≤ (z j).re ∧ (z j).re ≤ 1)
    (hUnit : ∀ y : ℝ, ((S.filter (fun j => y ≤ (z j).im ∧ (z j).im ≤ y+1)).card : ℝ) ≤ B)
    (U : Set ℝ) :
    (∫ t in U, ‖taperedModeSum S z c a b t‖^2) ≤
      (Real.exp 1 * gaussianGramConstant * (8*B)) *
        ∑ j ∈ S, ‖c j‖^2 * X^(2*(z j).re-1) := by
  have h := taperedModeSum_energy_le S z c hX ha hab hb hB hRe hUnit
  exact (setIntegral_le_integral h.1 (ae_of_all _ (fun _ => sq_nonneg _))).trans h.2

end

end PacketGaussianGram



namespace PacketCanonicalGram

open Complex Finset MeasureTheory Goldbach GoldbachTwistedMellin PacketCorrectionPartition
open scoped BigOperators Classical

noncomputable section

/-- A block's spatial Plancherel budget, with each zero weighted by its order once. -/
def blockMoment (n : ℕ) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) : ℝ :=
  ∑ z ∈ blockZerosOn χ p keep, (analyticOrderNatAt (regularizedL χ) z : ℝ) *
    (n : ℝ)^(2*z.re-1)

private theorem logHeight_le_scale {r n : ℕ} [NeZero r] (hn : 2 ≤ n) (hr : r ≤ n)
    {t : ℝ} (ht : |t| ≤ heightCut (n : ℝ)+1) :
    logHeight r t ≤ 10*(1+Real.log (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hrR : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hP : (3 : ℝ) ≤ (2*(n : ℝ))^8 := calc
    _ ≤ (4 : ℝ)^8 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hnR]) 8
  have hLog₂ : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold heightCut at ht
  have hProd : 2 * (r : ℝ) * (2+|t|) ≤ (2*(n : ℝ))^10 := calc
    _ ≤ (2*(n : ℝ)) * (2 * (2*(n : ℝ))^8) := by
      apply mul_le_mul (by linarith only [hrR]) (by linarith only [ht, hP])
        (by positivity) (by positivity)
    _ = (2*(n : ℝ))^9 * 2 := by rw [pow_succ _ 8]; ring
    _ ≤ (2*(n : ℝ))^9 * (2*(n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnR]) (by positivity)
    _ = _ := (pow_succ _ 9).symm
  unfold logHeight
  calc
    _ ≤ Real.log ((2*(n : ℝ))^10) := Real.log_le_log (by positivity) hProd
    _ = 10*(Real.log 2 + Real.log (n : ℝ)) := by
      rw [Real.log_pow, Real.log_mul (by norm_num) hn0.ne']
      norm_num
    _ ≤ _ := by linarith only [hLog₂]

theorem blockMoment_nonneg (n : ℕ) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (p : ℕ × ℕ) (keep : ℕ → ℂ → Prop) : 0 ≤ blockMoment n χ p keep := by
  apply sum_nonneg
  intro z _
  positivity

/-- The actual block transform has uniform energy on any subregion of the frequency line. -/
theorem blockTermOn_energy_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n r : ℕ) [NeZero r], 2 ≤ n → r ≤ n →
      ∀ (χ : DirichletCharacter ℂ r) (p : ℕ × ℕ), p ∈ prefixBlocks (n-2) →
      ∀ (keep : ℕ → ℂ → Prop) (U : Set ℝ),
        (∫ t in U, ‖blockTermOn χ p keep t‖^2) ≤
          C*(1+Real.log (n:ℝ))*blockMoment n χ p keep := by
  obtain ⟨C, hC, hSlice⟩ := unconditional_right_slice_count
  let K := Real.exp 1 * PacketGaussianGram.gaussianGramConstant * (8*(10*C))
  have hGram : 0 < PacketGaussianGram.gaussianGramConstant := by
    unfold PacketGaussianGram.gaussianGramConstant
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hpow : ((Real.pi : ℝ) : ℂ) ^ (1/2:ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)
    positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro n r _ hn hr χ p hp keep U
  let Z := blockZerosOn χ p keep
  let m (z : ℂ) := analyticOrderNatAt (regularizedL χ) z
  let S : Finset (Σ _ : ℂ, ℕ) := Z.sigma fun z => range (m z)
  let z (j : Σ _ : ℂ, ℕ) := j.1
  let B := 10*C*(1+Real.log (n : ℝ))
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlogn := Real.log_nonneg (by linarith only [hnR] : (1:ℝ) ≤ n)
  have hB : 0 ≤ B := by unfold B; positivity
  have hRe (j : Σ _ : ℂ, ℕ) (hj : j ∈ S) : 0 ≤ (z j).re ∧ (z j).re ≤ 1 := by
    have hZ : z j ∈ Z := (mem_sigma.mp hj).1
    have hlo := ((mem_blockZerosOn χ p keep (z j)).mp hZ).1
    exact ⟨by linarith only [hlo], blockZerosOn_re_le_one χ p keep (z j) hZ⟩
  have hheight (w : ℂ) (hw : w ∈ Z) : |w.im| ≤ heightCut (n : ℝ) := by
    have hglob := blockZerosOn_subset_global χ hn hp keep hw
    exact ((mem_blockZerosOn χ (n,n) keep w).mp hglob).2.1
  have hUnit (y : ℝ) :
      ((S.filter (fun j => y ≤ (z j).im ∧ (z j).im ≤ y+1)).card : ℝ) ≤ B := by
    let Z' := Z.filter (fun w => y ≤ w.im ∧ w.im ≤ y+1)
    have he : S.filter (fun j => y ≤ (z j).im ∧ (z j).im ≤ y+1) =
        Z'.sigma (fun w => range (m w)) := by
      ext j
      simp only [S, z, Z', mem_filter, mem_sigma]
      tauto
    rw [he, card_sigma]
    simp only [card_range, Nat.cast_sum]
    by_cases h : Z'.Nonempty
    · obtain ⟨w, hw⟩ := h
      obtain ⟨hwZ, hwlo, hwhi⟩ := mem_filter.mp hw
      obtain ⟨hylo, hyhi⟩ := abs_le.mp (hheight w hwZ)
      have hy : |y+1/2| ≤ heightCut (n : ℝ)+1 := abs_le.mpr
        ⟨by linarith only [hylo, hwhi], by linarith only [hyhi, hwlo]⟩
      have hgeom (v : ℂ) (hv : v ∈ Z') :
          1/2 ≤ v.re ∧ v.re ≤ 2 ∧ |v.im-(y+1/2)| ≤ 1 := by
        obtain ⟨hvZ, hvlo, hvhi⟩ := mem_filter.mp hv
        have hl := ((mem_blockZerosOn χ p keep v).mp hvZ).1
        have hh := blockZerosOn_re_le_one χ p keep v hvZ
        exact ⟨hl.le, by linarith only [hh],
          abs_le.mpr ⟨by linarith only [hvlo], by linarith only [hvhi]⟩⟩
      have hsum := hSlice r χ (y+1/2) Z' hgeom
      calc
        _ ≤ C*logHeight r (y+1/2) := hsum
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (logHeight_le_scale hn hr hy) hC.le
          unfold B
          convert hh using 1 <;> ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact hB
  obtain ⟨hp₀,hp₁,hp₂,_⟩ := prefixBlocks_valid hp
  have hp0R : (0:ℝ) < p.1 := by exact_mod_cast (show 0 < p.1 by omega)
  have hp1R : (p.1:ℝ)+1 ≤ (p.2:ℝ) := by exact_mod_cast hp₁
  have hp2R : (p.2:ℝ)+1 ≤ 2*(p.1:ℝ) := by exact_mod_cast hp₂
  have hwin (t : ℝ) : PacketGaussianGram.taperedModeSum S z (fun _ => 1) p.1 p.2 t =
      blockTermOn χ p keep t := by
    simp only [PacketGaussianGram.taperedModeSum, S, sum_sigma, z, one_mul, sum_const, card_range,
      nsmul_eq_mul, blockTermOn, m, Z]
  have hEn := PacketGaussianGram.taperedModeSum_band_energy_le S z (fun _ => 1)
    hp0R le_rfl hp1R hp2R hB hRe hUnit U
  simp_rw [hwin] at hEn
  have hsum :
      (∑ j ∈ S, ‖(1 : ℂ)‖^2 * (p.1:ℝ)^(2*(z j).re-1)) ≤ blockMoment n χ p keep := by
    simp only [S, sum_sigma, z, norm_one, one_pow, one_mul, sum_const, card_range,
      nsmul_eq_mul, blockMoment, m, Z]
    apply sum_le_sum
    intro v hv
    have hσ : (1/2:ℝ) ≤ v.re := ((mem_blockZerosOn χ p keep v).mp hv).1.le
    exact mul_le_mul_of_nonneg_left (PacketPrincipal.prefix_mode_scale_le hn hp hσ) (by positivity)
  calc
    _ ≤ _ := hEn
    _ ≤ (Real.exp 1 * PacketGaussianGram.gaussianGramConstant * (8*B)) *
        blockMoment n χ p keep :=
      mul_le_mul_of_nonneg_left hsum (by
        have := PacketGaussianGram.gaussianGramConstant_nonneg
        positivity)
    _ = _ := by unfold K B; ring

end

end PacketCanonicalGram

end

section

namespace PacketCanonicalGram

open Complex Finset MeasureTheory GoldbachTwistedMellin
open PacketCanonicalCharacterEnergy PacketCanonicalDiscrepancy PacketCorrectionPartition
open scoped Classical

noncomputable section

/-- Count canonical global zeros with analytic order and squared amplitude at scale n. -/
def globalMoment (n : ℕ) (keep : ℕ → ℂ → Prop) : ℝ :=
  ∑ r ∈ Icc 1 (cutoff n),
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
      if hr : r = 0 then 0 else
        letI : NeZero r := ⟨hr⟩
        blockMoment n χ (n,n) keep

theorem globalMoment_nonneg (n : ℕ) (keep : ℕ → ℂ → Prop) : 0 ≤ globalMoment n keep := by
  apply sum_nonneg
  intro r hr
  have hr0 : r ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hr).1
  letI : NeZero r := ⟨hr0⟩
  apply sum_nonneg
  intro χ _
  simpa only [dite_eq_right hr0] using blockMoment_nonneg n χ (n,n) keep

theorem primitiveBlockBudget_le_globalMoment :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (p : ℕ × ℕ), p ∈ prefixBlocks (n-2) → ∀ (keep : ℕ → ℂ → Prop),
        primitiveBlockBudget n p keep ≤
          C*(1+Real.log (n:ℝ))*globalMoment n keep := by
  obtain ⟨C,hC,hE⟩ := blockTermOn_energy_le
  refine ⟨C,hC,?_⟩
  intro n hn p hp keep
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLog := Real.log_nonneg hn₁
  unfold primitiveBlockBudget globalMoment
  simp only [mul_sum]
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro χ _
  have hr0 : r ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hr).1
  letI : NeZero r := ⟨hr0⟩
  have hrN : r ≤ n := (mem_Icc.mp hr).2.trans (PacketPrincipal.poleCutoff_le n (by omega))
  have hRad : 0 ≤ radius (cutoff n) n r := by unfold radius; positivity
  rw [blockProfile, dite_eq_right hr0, dite_eq_right hr0, bandEnergy,
    intervalIntegral.integral_of_le (neg_le_self hRad)]
  refine (hE n r hn hrN χ p hp keep (Set.Ioc _ _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (blockZerosOn_subset_global χ hn hp keep)
    (fun z _ _ => by positivity)

end
end PacketCanonicalGram

end

section

namespace PacketFarMoment

open Finset

-- The three tail lemmas below use the proof from GoldbachExceptionalTail in the
-- verified community module Conjectures.Goldbach.BinaryShiftExceptionUnion.
theorem laplace_tail_of_measured_count {ι : Type*} (S : Finset ι) (height c : ι → ℝ)
    {a L C : ℝ} (ha : a < 1) (hC : 0 ≤ C) (hc : ∀ j ∈ S, 0 ≤ c j)
    (hcount : ∀ b ≥ L, (∑ j ∈ S.filter (fun j => height j ≤ b), c j) ≤ C * Real.exp (a*b)) :
    (∑ j ∈ S.filter (fun j => L ≤ height j), c j * Real.exp (-height j)) ≤
      C * Real.exp (a + (a-1)*L) / (1 - Real.exp (a-1)) := by
  classical
  let T := S.filter (fun j => L ≤ height j)
  let bin (j : ι) : ℕ := ⌊height j - L⌋₊
  let B := T.image bin
  let r := Real.exp (a-1)
  let A := C * Real.exp (a+(a-1)*L)
  have hA : 0 ≤ A := mul_nonneg hC (Real.exp_pos _).le
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmap : (T : Set ι).MapsTo bin B := fun j hj => mem_image_of_mem _ hj
  have hbin (k : ℕ) (j : ι) (hj : j ∈ T.filter (fun j => bin j = k)) :
      L + (k : ℝ) ≤ height j ∧ height j ≤ L + k + 1 := by
    obtain ⟨hjT, hk⟩ := mem_filter.mp hj
    have hjL := (mem_filter.mp hjT).2
    have h₀ : (bin j : ℝ) ≤ height j - L := Nat.floor_le (sub_nonneg.mpr hjL)
    have h₁ : height j - L < (bin j : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hk] at h₀ h₁
    exact ⟨by linarith, by linarith⟩
  have hmass (k : ℕ) : (∑ j ∈ T.filter (fun j => bin j = k), c j) ≤
      C * Real.exp (a*(L+k+1)) := by
    have hsub : T.filter (fun j => bin j = k) ⊆ S.filter (fun j => height j ≤ L+k+1) := by
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1, (hbin k j hj).2⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hc j (mem_filter.mp hj).1)).trans
      (hcount _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hgeom := hasSum_geometric_of_lt_one hr₀ hr₁
  change (∑ j ∈ T, c j * Real.exp (-height j)) ≤ A/(1-r)
  calc
    _ = ∑ k ∈ B, ∑ j ∈ T.filter (fun j => bin j = k), c j * Real.exp (-height j) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ B, A * r^k := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ j ∈ T.filter (fun j => bin j = k), c j * Real.exp (-(L+k)) := by
          apply sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hbin k j hj).1))
            (hc j (mem_filter.mp (mem_filter.mp hj).1).1)
        _ = (∑ j ∈ T.filter (fun j => bin j = k), c j) * Real.exp (-(L+k)) := by
          rw [sum_mul]
        _ ≤ (C * Real.exp (a*(L+k+1))) * Real.exp (-(L+k)) :=
          mul_le_mul_of_nonneg_right (hmass k) (Real.exp_pos _).le
        _ = A * r^k := by
          dsimp only [A,r]
          simp only [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ = A * ∑ k ∈ B, r^k := by rw [mul_sum]
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← hgeom.tsum_eq]
      exact mul_le_mul_of_nonneg_left (hgeom.summable.sum_le_tsum _ (fun _ _ => by positivity)) hA

theorem measured_density_sum_le {ι : Type*} (S : Finset ι) (b c : ι → ℝ) {X d H a K : ℝ}
    (hX : 1 < X) (hdH : d ≤ H) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hK : 0 ≤ K)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hstrip : ∀ i ∈ S, 1-H ≤ b i ∧ b i ≤ 1-d)
    (hdensity : ∀ h ∈ Set.Icc d H,
      (∑ i ∈ S.filter (fun i => 1 - h ≤ b i), c i) ≤ K * X^(2*a*h)) :
    (∑ i ∈ S, c i * X^(2*b i-1)) ≤
      (K*Real.exp a/(1-Real.exp (a-1))) * X^(1-2*(1-a)*d) := by
  classical
  let g : ℝ := 2 * Real.log X
  have hg : 0 < g := mul_pos (by norm_num) (Real.log_pos hX)
  have hXp : 0 < X := zero_lt_one.trans hX
  let gapHeight (i : ι) := (1-b i) * g
  have hL (i : ι) (hi : i ∈ S) : d*g ≤ gapHeight i :=
    mul_le_mul_of_nonneg_right (by linarith [(hstrip i hi).2]) hg.le
  have hfilter : S.filter (fun i => d*g ≤ gapHeight i) = S := Finset.filter_eq_self.mpr hL
  have hcount (t : ℝ) (ht : d*g ≤ t) :
      (∑ i ∈ S.filter (fun i => gapHeight i ≤ t), c i) ≤ K * Real.exp (a*t) := by
    let h := min H (t/g)
    have hdh : d ≤ h := le_min hdH ((le_div_iff₀ hg).mpr ht)
    have hhH : h ≤ H := min_le_left _ _
    have hsub : S.filter (fun i => gapHeight i ≤ t) ⊆ S.filter (fun i => 1-h ≤ b i) := by
      intro i hi
      obtain ⟨hiS, hgap⟩ := mem_filter.mp hi
      have hratio : 1-b i ≤ t/g := (le_div_iff₀ hg).mpr hgap
      have hi' : 1 - b i ≤ h := le_min (by linarith [(hstrip i hiS).1]) hratio
      exact mem_filter.mpr ⟨hiS, by linarith⟩
    have hmass := sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hc i (mem_filter.mp hi).1)
    refine hmass.trans ((hdensity h ⟨hdh, hhH⟩).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hK
    rw [Real.rpow_def_of_pos hXp]
    apply Real.exp_le_exp.mpr
    have hht : h * g ≤ t := (le_div_iff₀ hg).mp (min_le_right _ _)
    have hpp := mul_le_mul_of_nonneg_left hht ha₀
    dsimp only [g] at hpp
    nlinarith only [hpp]
  have ht := laplace_tail_of_measured_count S gapHeight c ha₁ hK hc hcount
  rw [hfilter] at ht
  have he (i : ι) : X^(2*b i-1) = X * Real.exp (-gapHeight i) := by
    calc
      _ = Real.exp (Real.log X - gapHeight i) := by
        rw [Real.rpow_def_of_pos hXp]
        congr 1
        dsimp only [gapHeight,g]
        ring
      _ = _ := by rw [Real.exp_sub, Real.exp_log hXp, Real.exp_neg, div_eq_mul_inv]
  have hE : X * Real.exp ((a-1)*(d*g)) = X^(1-2*(1-a)*d) := by
    rw [Real.rpow_def_of_pos hXp]
    calc
      _ = Real.exp (Real.log X) * Real.exp ((a-1)*(d*g)) := by rw [Real.exp_log hXp]
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [g]
        ring
  calc
    _ = X * ∑ i ∈ S, c i * Real.exp (-gapHeight i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [he]; ring
    _ ≤ X * (K * Real.exp (a+(a-1)*(d*g))/(1-Real.exp (a-1))) :=
      mul_le_mul_of_nonneg_left ht hXp.le
    _ = (K*Real.exp a/(1-Real.exp (a-1))) * (X * Real.exp ((a-1)*(d*g))) := by
      rw [Real.exp_add]
      ring
    _ = _ := by rw [hE]

theorem logarithmic_gap_factor {X c a : ℝ} (hX : 1 < X) :
    X^(1-2*(1-a)*(c*Real.log (Real.log X)/Real.log X)) =
      X * (Real.log X)^(-2*(1-a)*c) := by
  have hp := Real.log_pos hX
  have hx0 := zero_lt_one.trans hX
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hp]
  calc
    _ = Real.exp (Real.log X + Real.log (Real.log X) * (-2*(1-a)*c)) := by
      congr 1
      field_simp
      ring
    _ = _ := by rw [Real.exp_add, Real.exp_log hx0]

set_option maxRecDepth 2048 in
/-- A density exponent of \(15/8\) and a gap of \(3000\log\log x/\log x\)
give a whole-strip weighted moment of order \(x/(1+\log x)^{362}\). -/
theorem moment_bound_of_density {ι : Type*} {C : ℝ} (hC : 0 ≤ C)
    (S : Finset ι) (b c : ι → ℝ) {X : ℝ} :
      1 ≤ Real.log X → 1 < X →
      let d := 3000 * Real.log (Real.log X) / Real.log X
      d ≤ 1/2 →
      (∀ i ∈ S, 0 ≤ c i) →
      (∀ i ∈ S, 1/2 ≤ b i ∧ b i ≤ 1-d) →
      (∀ h ∈ Set.Icc d (1/2 : ℝ),
        (∑ i ∈ S.filter (fun i => 1-h ≤ b i), c i) ≤
          C*(1+Real.log X)^13*X^((15/8 : ℝ)*h)) →
      (∑ i ∈ S, c i * X^(2*b i-1)) ≤
        (C * Real.exp (15/16) / (1 - Real.exp (15/16-1)) * (2 : ℝ)^375) *
          X / (1+Real.log X)^362 := by
  classical
  let M : ℝ := C * Real.exp (15/16) / (1 - Real.exp (15/16-1))
  have hDen : 0 < 1 - Real.exp (15/16-1 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hC (Real.exp_pos _).le) hDen.le
  intro hlog hX d hd hc hs hdensity
  have h0 : 0 < Real.log X := zero_lt_one.trans_le hlog
  have hScale : 0 < 1 + Real.log X := by linarith only [hlog]
  have hm := measured_density_sum_le S b c hX hd
    (show 0 ≤ (15/16 : ℝ) by norm_num) (by norm_num : (15/16 : ℝ) < 1)
    (show 0 ≤ C*(1+Real.log X)^13 by positivity) hc
    (fun i hi => ⟨by linarith only [(hs i hi).1], (hs i hi).2⟩)
    (fun h hh => by simpa only [show 2 * (15/16 : ℝ) = 15/8 by norm_num] using hdensity h hh)
  have hg : X^(1-2*(1-(15/16 : ℝ))*d) = X * ((Real.log X)^375)⁻¹ := by
    change X^(1-2*(1-(15/16 : ℝ))*(3000*Real.log (Real.log X)/Real.log X)) = _
    rw [logarithmic_gap_factor hX, show -2*(1-(15/16 : ℝ))*3000 = -((375 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg h0.le, Real.rpow_natCast]
  have hInv : (Real.log X ^ 375)⁻¹ ≤ (2 : ℝ)^375 / (1+Real.log X)^375 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos h0 _) (pow_pos hScale _), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hScale.le (by linarith only [hlog]) _
  rw [hg] at hm
  refine hm.trans ?_
  calc
    _ = (M * (1+Real.log X)^13 * X) * (Real.log X ^ 375)⁻¹ := by
      dsimp [M]
      ring
    _ ≤ (M * (1+Real.log X)^13 * X) * ((2 : ℝ)^375 / (1+Real.log X)^375) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by
      let U := 1+Real.log X
      let K : ℝ := (2 : ℝ)^375
      change (M * U^13 * X) * (K / U^375) = M * K * X / U^362
      have hSplit := (pow_add U 13 362).symm
      rw [show (13 : ℕ) + 362 = 375 by decide] at hSplit
      have hReassoc (m u x k : ℝ) : m * u * x * k = u * (m * k * x) := by ring
      rw [← hSplit, mul_div_assoc', hReassoc M (U^13) X K]
      exact mul_div_mul_left (M * K * X) (U^362) (pow_ne_zero 13 hScale.ne')

end PacketFarMoment

end

section

namespace PacketCanonicalGram

open Complex Finset Filter Goldbach GoldbachTwistedMellin
open PacketCanonicalCharacterEnergy PacketCanonicalDiscrepancy PacketCorrectionPartition
open PacketCanonicalSelectedDensity PacketPrimitiveDensity
open scoped Topology Classical

noncomputable section

def dyadicConductorIndices (P : ℕ) : Finset ℕ := range (Nat.log 2 P + 1)

def dyadicConductorLower (k : ℕ) : ℕ := 2^k

def dyadicConductorCap (P k : ℕ) : ℕ := min P (2^(k+1)-1)

private def farWeight (n r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
  (analyticOrderNatAt (regularizedL χ) z : ℝ) * (n : ℝ)^(2*z.re-1)

def farBinMoment (n P k : ℕ) : ℝ :=
  ∑ i ∈ selected (dyadicConductorCap P k) (farSelection n P (dyadicConductorLower k)),
    order i * (n : ℝ)^(2*i.2.re-1)

theorem dyadicConductor_geometry {P k : ℕ} (hP : 1 ≤ P) (hk : k ∈ dyadicConductorIndices P) :
    1 ≤ dyadicConductorLower k ∧ dyadicConductorLower k ≤ P ∧
      1 ≤ dyadicConductorCap P k ∧ dyadicConductorCap P k ≤ P ∧
      dyadicConductorCap P k ≤ 2*dyadicConductorLower k := by
  have hk' : k ≤ Nat.log 2 P := by
    simpa only [dyadicConductorIndices, mem_range, Nat.lt_succ_iff] using hk
  have hR : 1 ≤ dyadicConductorLower k := by
    unfold dyadicConductorLower
    exact Nat.two_pow_pos k
  have hRP : dyadicConductorLower k ≤ P := by
    change 2^k ≤ P
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk').trans
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt hP))
  have hCap1 : 1 ≤ 2^(k+1)-1 := by
    rw [pow_succ]
    change 1 ≤ 2^k at hR
    omega
  refine ⟨hR,hRP,le_min hP hCap1,min_le_left _ _,?_⟩
  calc
    dyadicConductorCap P k ≤ 2^(k+1)-1 := min_le_right _ _
    _ ≤ 2*dyadicConductorLower k := by unfold dyadicConductorLower; rw [pow_succ]; omega

theorem global_farMoment_le_dyadic (n : ℕ) :
    globalMoment n (far n (cutoff n)) ≤
      ∑ k ∈ dyadicConductorIndices (cutoff n), farBinMoment n (cutoff n) k := by
  let P := cutoff n
  let g (r : ℕ) : ℝ :=
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
      if hr : r = 0 then 0 else
        letI : NeZero r := ⟨hr⟩
        blockMoment n χ (n,n) (far n P)
  have hmaps (r : ℕ) (hr : r ∈ Icc 1 P) : Nat.log 2 r ∈ dyadicConductorIndices P := by
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hr).2))
  calc
    _ = ∑ r ∈ Icc 1 P, g r := rfl
    _ = ∑ k ∈ dyadicConductorIndices P, ∑ r ∈ (Icc 1 P).filter (fun r => Nat.log 2 r = k), g r :=
      (sum_fiberwise_of_maps_to hmaps g).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      let S := (Icc 1 P).filter (fun r => Nat.log 2 r = k)
      let R := dyadicConductorLower k
      let Q := dyadicConductorCap P k
      let F := farSelection n P R
      let f (r : ℕ) := fiberSum (fun _ χ => χ.IsPrimitive) r F (farWeight n)
      have hsub : S ⊆ Icc 1 Q := by
        intro r hr
        obtain ⟨hrI, hrlog⟩ := mem_filter.mp hr
        obtain ⟨hr₁,hrP⟩ := mem_Icc.mp hrI
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
        rw [hrlog] at hlt
        exact mem_Icc.mpr ⟨hr₁, le_min hrP (by omega)⟩
      have hf (r : ℕ) (_ : r ∈ Icc 1 Q) (_ : r ∉ S) : 0 ≤ f r := by
        unfold f fiberSum
        split_ifs
        · exact le_rfl
        · apply sum_nonneg
          intro χ _
          apply sum_nonneg
          intro z _
          unfold farWeight
          positivity
      have he (r : ℕ) (hr : r ∈ S) : g r = f r := by
        obtain ⟨hrI, hrlog⟩ := mem_filter.mp hr
        have hr0 : r ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hrI).1
        letI : NeZero r := ⟨hr0⟩
        have hR : R ≤ r := by
          unfold R dyadicConductorLower
          rw [← hrlog]
          exact Nat.pow_log_le_self 2 hr0
        simp only [g, f, fiberSum, dite_eq_right hr0, F, farSelection, globalSelection]
        apply sum_congr rfl
        intro χ hχ
        have hc : χ.conductor = r :=
          (DirichletCharacter.isPrimitive_def χ).mp (mem_filter.mp hχ).2
        have hZ : blockZerosOn χ (n,n) (fun s z => R ≤ s ∧ far n P s z) =
            blockZerosOn χ (n,n) (far n P) := by
          ext z
          simp only [mem_blockZerosOn, hc, hR, true_and]
        simp only [hZ, blockMoment, farWeight]
      calc
        _ = ∑ r ∈ S, f r := sum_congr rfl he
        _ ≤ ∑ r ∈ Icc 1 Q, f r := sum_le_sum_of_subset_of_nonneg hsub hf
        _ = _ := by
          symm
          simpa only [farBinMoment, order, farWeight, f, F, R, Q] using
            selected_sum_eq Q F (farWeight n)

private theorem dyadicConductor_count_le {n : ℕ} (hn : 2 ≤ n) (hP : 1 ≤ cutoff n) :
    ((dyadicConductorIndices (cutoff n)).card : ℝ) ≤ 2*(1+Real.log (n:ℝ)) := by
  let P := cutoff n
  have hPn : P ≤ n := PacketPrincipal.poleCutoff_le n (by omega)
  have hpow : (2 : ℝ)^Nat.log 2 P ≤ (n:ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show P ≠ 0 by omega)).trans hPn
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 P) hpow
  rw [Real.log_pow] at hlog
  have hLog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    exact hh
  have hh := mul_le_mul_of_nonneg_left hLog2
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 P))
  simp only [dyadicConductorIndices, card_range, Nat.cast_add, Nat.cast_one]
  change (Nat.log 2 P : ℝ) + 1 ≤ _
  linarith only [hlog,hh]

theorem global_farMoment_eventually_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      globalMoment n (far n (cutoff n)) ≤ C*(n:ℝ)/(1+Real.log (n:ℝ))^8 := by
  obtain ⟨C,hC,hCount⟩ := canonical_far_order_count
  -- The moment estimate has a constant independent of the finite index type.
  let D' := (C * Real.exp (15/16) / (1-Real.exp (15/16-1))) * (2:ℝ)^375
  have hDen : 0 < 1-Real.exp (15/16-1 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hD' : 0 ≤ D' := by unfold D'; positivity
  refine ⟨2*D', by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ), (tendsto_atTop.1 hlog) 1, realGap_eventually_small]
    with n hn hLn hgap
  let P := cutoff n
  let scale := 1+Real.log (n:ℝ)
  have hnR : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hs : 1 ≤ scale := by unfold scale; linarith only [hLn]
  have hs0 := zero_lt_one.trans_le hs
  have hP : 1 ≤ P := by
    change 1 ≤ ⌊(n:ℝ)^(2/7:ℝ)⌋₊
    have hRpow := Real.one_le_rpow hnR.le (show (0 : ℝ) ≤ 2/7 by norm_num)
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hRpow)
  have hpow : scale^9 ≤ scale^362 := pow_le_pow_right₀ hs (by decide)
  have hBin (k : ℕ) (hk : k ∈ dyadicConductorIndices P) :
      farBinMoment n P k ≤ D'*(n:ℝ)/scale^9 := by
    let R := dyadicConductorLower k
    let Q := dyadicConductorCap P k
    let S := selected Q (farSelection n P R)
    have hgeom : 1 ≤ R ∧ R ≤ P ∧ 1 ≤ Q ∧ Q ≤ P ∧ Q ≤ 2*R :=
      dyadicConductor_geometry hP hk
    obtain ⟨hR,hRP,hQ,hQP,hQR⟩ := hgeom
    obtain ⟨hT,hQT⟩ := dyadic_shortHeight_geometry hn hR hRP hQP hQR
    have hRe (i : ZeroTag Q) (hi : i ∈ S) :
        (1/2:ℝ) ≤ i.2.re ∧ i.2.re ≤ 1-realGap n := by
      obtain ⟨hχ,hz⟩ := mem_selected.mp hi
      obtain ⟨hlo,hhi,_,_⟩ := farSelection_geometry hR hχ hz
      exact ⟨hlo.le,hhi⟩
    have hN (d : ℝ) (hd : d ∈ Set.Icc (realGap n) (1/2:ℝ)) :
        (∑ i ∈ S.filter (fun i => 1-d ≤ i.2.re), order i) ≤
          C*scale^13*(n:ℝ)^((15/8:ℝ)*d) := by
      have hh := hCount n P R Q hn hR hQ hT hQT (σ := 1-d)
        (by linarith only [hd.2]) (by linarith only [hgap.1,hd.1])
      simpa only [S, scale, sub_sub_cancel] using hh
    -- Instantiate the explicitly uniform moment constant with the zero tags of this bin.
    have hb := PacketFarMoment.moment_bound_of_density (C := C) hC.le
      S (fun i => i.2.re) order hLn hnR hgap.2
      (fun i _ => by unfold order; positivity) hRe hN
    calc
      _ ≤ D'*(n:ℝ)/scale^362 := hb
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hs0 9) hpow
  calc
    _ ≤ ∑ k ∈ dyadicConductorIndices P, farBinMoment n P k := global_farMoment_le_dyadic n
    _ ≤ ∑ _k ∈ dyadicConductorIndices P, D'*(n:ℝ)/scale^9 := sum_le_sum hBin
    _ = ((dyadicConductorIndices P).card:ℝ)*(D'*(n:ℝ)/scale^9) := by simp [nsmul_eq_mul]
    _ ≤ (2*scale)*(D'*(n:ℝ)/scale^9) :=
      mul_le_mul_of_nonneg_right (dyadicConductor_count_le hn hP) (by positivity)
    _ = _ := by
      change 2*scale*(D'*(n:ℝ)/scale^9) = 2*D'*(n:ℝ)/scale^8
      rw [show 9 = 8+1 by decide, pow_add, pow_one]
      field_simp [hs0.ne'] <;> ring

theorem primitive_farBlockBudget_eventually_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p ∈ prefixBlocks (n-2),
      primitiveBlockBudget n p (far n (cutoff n)) ≤ C*(n:ℝ)/(1+Real.log (n:ℝ))^7 := by
  obtain ⟨C,hC,hBlock⟩ := primitiveBlockBudget_le_globalMoment
  obtain ⟨D,hD,hGlobal⟩ := global_farMoment_eventually_le
  refine ⟨C*D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), hGlobal] with n hn hg p hp
  let scale := 1+Real.log (n:ℝ)
  have hScale : 0 < scale := by
    have h := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
    unfold scale
    positivity
  calc
    _ ≤ C*scale*globalMoment n (far n (cutoff n)) := hBlock n hn p hp _
    _ ≤ C*scale*(D*(n:ℝ)/scale^8) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by
      change C*scale*(D*(n:ℝ)/scale^8) = C*D*(n:ℝ)/scale^7
      rw [show 8 = 7+1 by decide, pow_add, pow_one]
      field_simp [hScale.ne'] <;> ring

end
end PacketCanonicalGram

end

section

open Complex Finset MeasureTheory Goldbach GoldbachTwistedMellin
open PacketCorrectionPartition
open scoped Classical Topology Interval

noncomputable section

namespace PacketCanonicalHigh

private theorem transform_norm_le_ordinate {q n P : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : 2 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) {β : ℝ}
    (hβ : |β| ≤ (P : ℝ) / ((χ.conductor : ℝ) * n))
    {z : ℂ} (hz : z ∈ blockZerosOn χ p (high n P)) (hγ : 0 < |z.im|) :
    ‖transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z‖ ≤
      20 * (n : ℝ)^z.re / |z.im| := by
  obtain ⟨ha,hab,hb,hpn⟩ := prefixBlocks_valid hp
  have hℓn : p.1 ≤ n := by omega
  have hℓn' : (p.1 : ℝ) ≤ n := by exact_mod_cast hℓn
  have hℓ : 0 < (p.1 : ℝ) := by exact_mod_cast ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 < (χ.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have ha' : (p.1 : ℝ) + 1 ≤ p.2 := by exact_mod_cast hab
  have hb' : (p.2 : ℝ) + 1 ≤ 2 * p.1 := by exact_mod_cast hb
  have hmem := (mem_blockZerosOn χ p (high n P) z).mp hz
  have hhigh : shortHeight n P χ.conductor ≤ |z.im| := hmem.2.2.2
  have hre : 0 ≤ z.re := (by norm_num : (0 : ℝ) ≤ 1/2).trans hmem.1.le
  have hre' := blockZerosOn_re_le_one χ p (high n P) z hz
  have hβn : |β| * (n : ℝ) ≤ (P : ℝ) / (χ.conductor : ℝ) := by
    apply (le_div_iff₀ hr).mpr
    have hc := (le_div_iff₀ (mul_pos hr (zero_lt_one.trans_le hn'))).mp hβ
    nlinarith only [hc]
  have hβℓ : |β| * (p.1 : ℝ) ≤ (P : ℝ) / (χ.conductor : ℝ) :=
    (mul_le_mul_of_nonneg_left hℓn' (abs_nonneg β)).trans hβn
  have hbase : 1 ≤ (n : ℝ)^(1/25 : ℝ) := Real.one_le_rpow hn' (by norm_num)
  have hangle : 4 * |2 * Real.pi * β| * (p.1 : ℝ) ≤ |z.im| := calc
    _ = (8 * Real.pi) * (|β| * (p.1 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      ring
    _ ≤ (8 * Real.pi) * ((P : ℝ) / (χ.conductor : ℝ)) :=
      mul_le_mul_of_nonneg_left hβℓ (by positivity)
    _ ≤ 32 * ((P : ℝ) / (χ.conductor : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
    _ ≤ shortHeight n P χ.conductor := by
      unfold shortHeight
      calc
        _ ≤ (n : ℝ)^(1/25 : ℝ) * (32 * ((P : ℝ) / (χ.conductor : ℝ))) :=
          le_mul_of_one_le_left (by positivity) hbase
        _ = _ := by ring
    _ ≤ _ := hhigh
  have hZ := (norm_window_modes hℓ le_rfl ha' hb' (2*Real.pi*β) z hre hre').2.2 hγ hangle
  calc
    _ ≤ 20 * (p.1 : ℝ)^z.re / |z.im| := hZ
    _ ≤ 20 * (n : ℝ)^z.re / |z.im| :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hℓ.le hℓn' hre) (by norm_num))
        (abs_nonneg _)

/-- The harmonic ordinate count over one character's canonical high zeros. -/
def heightOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (n P : ℕ) : ℝ :=
  ∑ z ∈ blockZerosOn χ p (high n P),
    (analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im|

/-- The ordinate-weighted spectral moment over the same zeros. -/
def heightMoment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ × ℕ)
    (n P : ℕ) : ℝ :=
  ∑ z ∈ blockZerosOn χ p (high n P),
    (analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im| * (n : ℝ)^(2*z.re-1)

theorem heightMoment_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ) (n P : ℕ) : 0 ≤ heightMoment χ p n P := by
  unfold heightMoment
  exact sum_nonneg fun z _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem heightMoment_le_global {q n P : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : 2 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) :
    heightMoment χ p n P ≤ heightMoment χ (n,n) n P := by
  unfold heightMoment
  exact sum_le_sum_of_subset_of_nonneg (blockZerosOn_subset_global χ hn hp _)
    (fun z _ _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem block_high_norm_sq_le {q n P : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : 2 ≤ n) (hP : 0 < P) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) {β : ℝ}
    (hβ : |β| ≤ (P : ℝ) / ((χ.conductor : ℝ) * n)) :
    ‖blockTermOn χ p (high n P) β‖^2 ≤
      (400 * (n : ℝ)) * heightOrder χ p n P * heightMoment χ p n P := by
  let S := blockZerosOn χ p (high n P)
  let order (z : ℂ) : ℝ := analyticOrderNatAt (regularizedL χ) z
  let mode (z : ℂ) : ℂ := (analyticOrderNatAt (regularizedL χ) z : ℂ) *
    transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z
  let weight (z : ℂ) := order z / |z.im|
  let moment (z : ℂ) := weight z * (n : ℝ)^(2*z.re-1)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < (χ.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hheight : 0 < shortHeight n P χ.conductor := by unfold shortHeight; positivity
  have horder (z : ℂ) : 0 ≤ order z := Nat.cast_nonneg _
  have hw (z : ℂ) : 0 ≤ weight z := div_nonneg (horder z) (abs_nonneg _)
  have hm (z : ℂ) : 0 ≤ moment z :=
    mul_nonneg (hw z) (Real.rpow_nonneg hn'.le _)
  have hsingle (z : ℂ) (hz : z ∈ S) : ‖mode z‖^2 ≤ weight z * (400 * (n : ℝ) * moment z) := by
    have hγ := hheight.trans_le ((mem_blockZerosOn χ p (high n P) z).mp hz).2.2.2
    have hbound := transform_norm_le_ordinate χ hn hp hβ hz hγ
    have hpw : ((n : ℝ)^z.re)^2 = (n : ℝ) * (n : ℝ)^(2*z.re-1) := by
      rw [← Real.rpow_mul_natCast hn'.le]
      calc
        _ = (n : ℝ)^(1+(2*z.re-1)) := by congr 1; norm_num <;> ring
        _ = _ := by rw [Real.rpow_add hn', Real.rpow_one]
    change ‖(analyticOrderNatAt (regularizedL χ) z : ℂ) *
      transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z‖^2 ≤ _
    rw [norm_mul, Complex.norm_natCast]
    change (order z * ‖transform (p.1 : ℝ) (p.2 : ℝ) (2 * Real.pi * β) z‖)^2 ≤ _
    calc
      _ ≤ (order z * (20 * (n : ℝ)^z.re / |z.im|))^2 :=
        pow_le_pow_left₀ (mul_nonneg (horder z) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hbound (horder z)) 2
      _ = _ := by
        simp only [moment, weight, mul_pow, div_pow, hpw]
        field_simp [hγ.ne'] <;> ring
  change ‖∑ z ∈ S, mode z‖^2 ≤ 400 * (n : ℝ) *
    (∑ z ∈ S, weight z) * (∑ z ∈ S, moment z)
  calc
    _ ≤ (∑ z ∈ S, ‖mode z‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (∑ z ∈ S, weight z) * ∑ z ∈ S, 400 * (n : ℝ) * moment z :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun z _ => hw z) (fun z _ => by
        exact mul_nonneg (by positivity) (hm z)) hsingle
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem block_high_integral_le {q n P : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : 2 ≤ n) (hP : 0 < P) {p : ℕ × ℕ}
    (hp : p ∈ prefixBlocks (n-2)) :
    (∫ β in (-((P : ℝ) / ((χ.conductor : ℝ) * n)))..
          ((P : ℝ) / ((χ.conductor : ℝ) * n)),
        ‖blockTermOn χ p (high n P) β‖^2) ≤
      (800 * (P : ℝ) / (χ.conductor : ℝ)) * heightOrder χ p n P * heightMoment χ p n P := by
  let radius := (P : ℝ) / ((χ.conductor : ℝ) * n)
  let budget := 400 * (n : ℝ) * heightOrder χ p n P * heightMoment χ p n P
  have hr : 0 < (χ.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnonneg : 0 ≤ radius := by dsimp [radius]; positivity
  obtain ⟨ha, hab, _, _⟩ := prefixBlocks_valid hp
  have hc := continuous_blockTermOn χ p ha hab (high n P)
  change (∫ β in (-radius)..radius, ‖blockTermOn χ p (high n P) β‖^2) ≤ _
  calc
    _ ≤ ∫ _ in (-radius)..radius, budget := by
      apply intervalIntegral.integral_mono_on (neg_le_self hnonneg)
        ((hc.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      intro β hβ
      exact block_high_norm_sq_le χ hn hP hp (abs_le.mpr hβ)
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [budget, radius]
      field_simp [hr.ne', hn'.ne'] <;> ring


private def ordinateBin (t : ℝ) : Bool × ℕ := (decide (0 ≤ t), ⌊|t|⌋₊)

private def ordinateBinCenter (p : Bool × ℕ) : ℝ := if p.1 then (p.2 : ℝ) else -(p.2 : ℝ)

private theorem ordinateBin_geometry (t : ℝ) :
    ((ordinateBin t).2 : ℝ) ≤ |t| ∧ |t-ordinateBinCenter (ordinateBin t)| ≤ 1 := by
  have h := Nat.floor_le (abs_nonneg t)
  have h' := Nat.lt_floor_add_one |t|
  refine ⟨h,?_⟩
  by_cases ht : 0 ≤ t
  · simp only [abs_of_nonneg ht] at h h'
    simp [ordinateBinCenter, ordinateBin, ht, abs_of_nonneg ht, abs_le]
    constructor <;> linarith
  · have hn := le_of_not_ge ht
    simp only [abs_of_nonpos hn] at h h'
    simp [ordinateBinCenter, ordinateBin, ht, abs_of_nonpos hn, abs_le]
    constructor <;> linarith

private theorem ordinateBinCenter_abs (p : Bool × ℕ) :
    |ordinateBinCenter p| = (p.2 : ℝ) := by
  unfold ordinateBinCenter
  split <;> simp

/-- Sum reciprocal absolute ordinates, with analytic orders, using signed unit-height bins. -/
theorem harmonic_ordinate_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (B : ℝ) (hB : 1 ≤ B) (Z : Finset ℂ),
      (∀ z ∈ Z, 1/2 ≤ z.re ∧ z.re ≤ 2 ∧ 1 ≤ |z.im| ∧ |z.im| ≤ B) →
      (∑ z ∈ Z, (analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im|) ≤
        C * logHeight q B * (1 + Real.log B) := by
  obtain ⟨K,hK,hSlice⟩ := unconditional_right_slice_count
  refine ⟨2*K, by positivity, ?_⟩
  intro q _ χ B hB Z hGeom
  let M := ⌊B⌋₊
  let G := (univ : Finset Bool) ×ˢ (Icc 1 M)
  let j (z : ℂ) := ordinateBin z.im
  let order (z : ℂ) : ℝ := analyticOrderNatAt (regularizedL χ) z
  have hM : 1 ≤ M := Nat.le_floor (by simpa using hB)
  have hMb : (M : ℝ) ≤ B := Nat.floor_le (zero_le_one.trans hB)
  have hMaps (z : ℂ) (hz : z ∈ Z) : j z ∈ G := by
    apply mem_product.mpr
    refine ⟨mem_univ _, mem_Icc.mpr ⟨Nat.le_floor ?_, Nat.floor_mono (hGeom z hz).2.2.2⟩⟩
    exact_mod_cast (hGeom z hz).2.2.1
  have hper (k : Bool × ℕ) (hk : k ∈ G) :
      (∑ z ∈ Z.filter (fun z => j z = k), order z / |z.im|) ≤
        K * logHeight q B * (k.2 : ℝ)⁻¹ := by
    let Y := Z.filter (fun z => j z = k)
    obtain ⟨hk1,hkM⟩ := mem_Icc.mp (mem_product.mp hk).2
    have hk0 : (0 : ℝ) < k.2 := by exact_mod_cast hk1
    have hCenter : |ordinateBinCenter k| ≤ |B| := by
      rw [ordinateBinCenter_abs, abs_of_nonneg (zero_le_one.trans hB)]
      exact (show (k.2 : ℝ) ≤ M by exact_mod_cast hkM).trans hMb
    have hcount := hSlice q χ (ordinateBinCenter k) Y (by
      intro z hz
      obtain ⟨hzZ, hkz⟩ := mem_filter.mp hz
      obtain ⟨hrl,hru,_,_⟩ := hGeom z hzZ
      exact ⟨hrl,hru,by simpa only [j, hkz] using (ordinateBin_geometry z.im).2⟩)
    have hCount : (∑ z ∈ Y, order z) ≤ K * logHeight q B :=
      hcount.trans (mul_le_mul_of_nonneg_left (logHeight_mono_abs q hCenter) hK.le)
    calc
      _ ≤ ∑ z ∈ Y, order z * (k.2 : ℝ)⁻¹ := by
        apply sum_le_sum
        intro z hz
        obtain ⟨_, hkz⟩ := mem_filter.mp hz
        have hγ : (k.2 : ℝ) ≤ |z.im| := by
          simpa only [← hkz] using (ordinateBin_geometry z.im).1
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hk0 hγ) (Nat.cast_nonneg _)
      _ = (∑ z ∈ Y, order z) * (k.2 : ℝ)⁻¹ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hCount (by positivity)
  have h := sum_le_sum hper
  rw [sum_fiberwise_of_maps_to hMaps] at h
  have hharm : (harmonic M : ℝ) ≤ 1+Real.log B :=
    (harmonic_le_one_add_log M).trans (by
      have hmR : (0 : ℝ) < M := by exact_mod_cast hM
      exact add_le_add (le_refl (1 : ℝ)) (Real.log_le_log hmR hMb))
  calc
    _ ≤ ∑ k ∈ G, K * logHeight q B * (k.2 : ℝ)⁻¹ := h
    _ = 2*K*logHeight q B*(harmonic M : ℝ) := by
      simp only [G, sum_product, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hharm
      (mul_nonneg (by positivity) (zero_le_one.trans (logHeight_ge_one q B)))

/-- A single canonical character high-ordinate count has a logarithmic square bound. -/
theorem canonical_heightOrder_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ n → q ≤ n → 1 ≤ shortHeight n P χ.conductor →
      ∀ p ∈ prefixBlocks (n-2), heightOrder χ p n P ≤ C * (1 + Real.log (n : ℝ))^2 := by
  obtain ⟨A,hA,hBound⟩ := harmonic_ordinate_bound
  refine ⟨340*A, by positivity, ?_⟩
  intro n P q _ χ hn hqn hshort p hp
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hnR
  have hqR : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hT : 1 ≤ heightCut (n : ℝ) := by linarith only [heightCut_ge hnR]
  have h := hBound q χ (heightCut (n : ℝ)) hT (blockZerosOn χ p (high n P)) (by
    intro z hz
    have hz' := blockZerosOn_subset_global χ hn hp (high n P) hz
    have hgeom := (mem_blockZerosOn χ (n,n) (high n P) z).mp hz'
    have hσ := blockZerosOn_re_le_one χ (n,n) (high n P) z hz'
    exact ⟨hgeom.1.le, by linarith, hshort.trans hgeom.2.2.2, hgeom.2.1⟩)
  have hL0 : 1 ≤ 1+Real.log (n : ℝ) := by linarith only [Real.log_nonneg hnR]
  have hL : logScale (n : ℝ) ≤ 2*(1+Real.log (n : ℝ)) := by
    rw [logScale, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne']
    linarith only [Real.log_nonneg hnR, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ⟨h1,h2⟩ := log_window_scale hnR le_rfl hqR
  have hlog : logHeight q (heightCut (n : ℝ)) ≤ 20*(1+Real.log (n : ℝ)) := by
    unfold logBudget at h1
    linarith only [hL, h1]
  have htlog : 1+Real.log (heightCut (n : ℝ)) ≤ 17*(1+Real.log (n : ℝ)) :=
    by linarith only [hL0, hL, h2]
  calc
    _ ≤ A * logHeight q (heightCut (n : ℝ)) * (1+Real.log (heightCut (n : ℝ))) := h
    _ ≤ (A * (20*(1+Real.log (n : ℝ)))) * (17*(1+Real.log (n : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hA.le) htlog
        (by linarith only [Real.log_nonneg hT]) (by positivity)
    _ = _ := by ring


/-- The common conductor and absolute-ordinate bin index of a high zero. -/
def dyadicIndex (r : ℕ) (z : ℂ) : ℕ × ℕ :=
  (Nat.log 2 r, Nat.log 2 ⌊|z.im|⌋₊)

def binConductorCap (P : ℕ) (i : ℕ × ℕ) : ℕ := min P (2 * 2^i.1)

def binHeightCap (i : ℕ × ℕ) : ℝ := 2 * (2 : ℝ)^i.2

def binWeight (P : ℕ) (i : ℕ × ℕ) : ℝ :=
  (P : ℝ) / ((2 : ℝ)^i.1 * (2 : ℝ)^i.2)

def binDensityBase (P : ℕ) (i : ℕ × ℕ) : ℝ :=
  (binConductorCap P i : ℝ)^2 * binHeightCap i

def dyadicBins (n P : ℕ) : Finset (ℕ × ℕ) :=
  range (Nat.log 2 P + 1) ×ˢ range (Nat.log 2 ⌊heightCut (n : ℝ)⌋₊ + 1)

theorem shortHeight_ge_one {n P r : ℕ} (hn : 1 ≤ n) (hr : 0 < r) (hrP : r ≤ P) :
    1 ≤ shortHeight n P r := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hP : (r : ℝ) ≤ P := by exact_mod_cast hrP
  have hu := Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1/25)
  unfold shortHeight
  apply (le_div_iff₀ hrR).mpr
  rw [one_mul]
  exact hP.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hu]))

theorem dyadicIndex_geometry {r : ℕ} (hr : 0 < r) (z : ℂ) (hz : 1 ≤ |z.im|) :
    2^(dyadicIndex r z).1 ≤ r ∧ r < 2 * 2^(dyadicIndex r z).1 ∧
      (2 : ℝ)^(dyadicIndex r z).2 ≤ |z.im| ∧ |z.im| < binHeightCap (dyadicIndex r z) := by
  have h1 := Nat.pow_log_le_self 2 hr.ne'
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  have hf : 1 ≤ ⌊|z.im|⌋₊ := Nat.le_floor (by simpa using hz)
  have h3 := Nat.pow_log_le_self 2 (show ⌊|z.im|⌋₊ ≠ 0 by omega)
  have h4 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊|z.im|⌋₊
  have h3R : (2 : ℝ)^(Nat.log 2 ⌊|z.im|⌋₊) ≤ (⌊|z.im|⌋₊ : ℝ) := by exact_mod_cast h3
  have h4R : (⌊|z.im|⌋₊ : ℝ) + 1 ≤ (2 : ℝ)^(Nat.log 2 ⌊|z.im|⌋₊+1) := by
    exact_mod_cast (Nat.succ_le_of_lt h4)
  refine ⟨h1, ?_, h3R.trans (Nat.floor_le (abs_nonneg _)), ?_⟩
  · simpa only [dyadicIndex, Nat.succ_eq_add_one, pow_succ'] using h2
  · unfold binHeightCap dyadicIndex
    rw [← pow_succ']
    exact (Nat.lt_floor_add_one _).trans_le h4R

theorem dyadicIndex_mem_dyadicBins {n P r : ℕ} (hrP : r ≤ P) {z : ℂ}
    (hz : |z.im| ≤ heightCut (n : ℝ)) : dyadicIndex r z ∈ dyadicBins n P := by
  apply mem_product.mpr
  refine ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩
  · change Nat.log 2 r < Nat.log 2 P + 1
    exact Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hrP)
  · change Nat.log 2 ⌊|z.im|⌋₊ < Nat.log 2 ⌊heightCut (n : ℝ)⌋₊ + 1
    exact Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (Nat.floor_mono hz))

theorem dyadicIndex_conductor_le_cap {P r : ℕ} (hr : 0 < r) (hrP : r ≤ P) {z : ℂ}
    (hz : 1 ≤ |z.im|) : r ≤ binConductorCap P (dyadicIndex r z) :=
  le_min hrP (dyadicIndex_geometry hr z hz).2.1.le

theorem binWeight_pos {P : ℕ} (hP : 0 < P) (i : ℕ × ℕ) : 0 < binWeight P i := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  unfold binWeight
  positivity

theorem binHeightCap_ge_two (i : ℕ × ℕ) : 2 ≤ binHeightCap i := by
  unfold binHeightCap
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- Within a nonempty high-ordinate bin, the frequency weight and its product
with the zero-density base have bounds independent of the ordinate cap. -/
theorem dyadicIndex_density_bases {n P r : ℕ} (hn : 1 ≤ n) (hr : 0 < r)
    (hrP : r ≤ P) (hP : (P : ℝ) ≤ (n : ℝ)^(2/7 : ℝ))
    {z : ℂ} (hz : high n P r z) :
    binWeight P (dyadicIndex r z) ≤ 8 * (n : ℝ)^(-(1/25 : ℝ)) ∧
      binWeight P (dyadicIndex r z) * binDensityBase P (dyadicIndex r z) ≤
        8 * (n : ℝ)^(4/7 : ℝ) := by
  let i := dyadicIndex r z
  let R : ℝ := (2 : ℝ)^i.1
  let H : ℝ := (2 : ℝ)^i.2
  have hR : 0 < R := by dsimp [R]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hγ := (shortHeight_ge_one hn hr hrP).trans hz
  obtain ⟨hrl,hru,hHl,hHu⟩ := dyadicIndex_geometry hr z hγ
  have hRl : R ≤ (r : ℝ) := by
    change (2 : ℝ)^(dyadicIndex r z).1 ≤ (r : ℝ)
    exact_mod_cast hrl
  have hRu : (r : ℝ) ≤ 2 * R := by
    change (r : ℝ) ≤ 2 * (2 : ℝ)^(dyadicIndex r z).1
    exact_mod_cast hru.le
  have hγu : |z.im| ≤ 2 * H := hHu.le
  have hRP : R ≤ (P : ℝ) := hRl.trans (by exact_mod_cast hrP)
  have hphase : 32 * (n : ℝ)^(1/25 : ℝ) * (P : ℝ) ≤ (r : ℝ) * |z.im| := by
    have hh := (div_le_iff₀ hrR).mp (show 32 * (n : ℝ)^(1/25 : ℝ) * (P : ℝ) / (r : ℝ)
      ≤ |z.im| from hz)
    exact hh.trans_eq (mul_comm ..)
  have hprod : (r : ℝ) * |z.im| ≤ 4 * (R*H) := calc
    _ ≤ (2*R) * (2*H) := mul_le_mul hRu hγu (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have hsmall : (n : ℝ)^(1/25 : ℝ) * (P : ℝ) ≤ R*H := by
    nlinarith only [hphase.trans hprod, mul_nonneg hR.le hH.le]
  have hu := Real.rpow_pos_of_pos hn0 (1/25 : ℝ)
  have hweight : binWeight P i ≤ ((n : ℝ)^(1/25 : ℝ))⁻¹ := by
    change (P : ℝ) / (R*H) ≤ _
    rw [← one_div]
    apply (le_div_iff₀ hu).mpr
    rw [div_mul_eq_mul_div]
    exact (div_le_one (mul_pos hR hH)).mpr (by simpa only [mul_comm] using hsmall)
  have hQ : (binConductorCap P i : ℝ) ≤ 2 * R := by
    change ((min P (2 * 2^i.1) : ℕ) : ℝ) ≤ 2 * (2 : ℝ)^i.1
    exact_mod_cast min_le_right P (2 * 2^i.1)
  have hQsq : (binConductorCap P i : ℝ)^2 ≤ (2*R)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
  have hPsq : (P : ℝ)^2 ≤ (n : ℝ)^(4/7 : ℝ) := calc
    _ ≤ ((n : ℝ)^(2/7 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP _
    _ = _ := by rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  refine ⟨hweight.trans ?_, ?_⟩
  · rw [Real.rpow_neg hn0.le]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · change ((P : ℝ)/(R*H)) * ((binConductorCap P i : ℝ)^2 * (2*H)) ≤ _
    calc
      _ ≤ ((P : ℝ)/(R*H)) * ((2*R)^2 * (2*H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQsq (by positivity)) (by positivity)
      _ = 8*((P : ℝ)*R) := by field_simp [hR.ne', hH.ne'] <;> ring
      _ ≤ 8*(P : ℝ)^2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRP (Nat.cast_nonneg _))
          (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hPsq (by norm_num)


private theorem binaryLog_le_log_div {N : ℕ} (hN : 0 < N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have hpow : (2 : ℝ)^(Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h

theorem dyadicBins_card_le {n P : ℕ} (hn : 1 ≤ n) (hP : 0 < P) (hPn : P ≤ n) :
    ((dyadicBins n P).card : ℝ) ≤
      (1 + (Real.log 2)⁻¹) * (1 + 16 * (Real.log 2)⁻¹) * (1 + Real.log (n : ℝ))^2 := by
  let B := ⌊heightCut (n : ℝ)⌋₊
  let L := 1+Real.log (n : ℝ)
  let d := (Real.log 2)⁻¹
  have hd : 0 ≤ d := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hnL := Real.log_nonneg hnR
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hPR : (P : ℝ) ≤ n := by exact_mod_cast hPn
  have hT : 1 ≤ heightCut (n : ℝ) := by linarith only [heightCut_ge hnR]
  have hB : 1 ≤ B := Nat.le_floor (by simpa using hT)
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hBT : (B : ℝ) ≤ heightCut (n : ℝ) := Nat.floor_le (zero_le_one.trans hT)
  have hlog : logScale (n : ℝ) ≤ 2*L := by
    rw [logScale, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne']
    dsimp [L]
    linarith only [hnL, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hTlog : Real.log (heightCut (n : ℝ)) ≤ 16*L := by
    have h := (log_window_scale (q := 1) hnR le_rfl (by simpa using hnR)).2
    linarith only [h, hlog]
  have hcl : (Nat.log 2 P : ℝ)+1 ≤ (1+d)*L := calc
    _ ≤ Real.log (P : ℝ) / Real.log 2 + 1 := by
      exact add_le_add (binaryLog_le_log_div hP) (le_refl (1 : ℝ))
    _ ≤ Real.log (n : ℝ)*d+1 := by
      rw [div_eq_mul_inv]
      exact add_le_add (mul_le_mul_of_nonneg_right (Real.log_le_log hP0 hPR) hd)
        (le_refl (1 : ℝ))
    _ ≤ _ := by dsimp [L]; nlinarith only [hnL, hd]
  have hhl : (Nat.log 2 B : ℝ)+1 ≤ (1+16*d)*L := calc
    _ ≤ Real.log (B : ℝ) / Real.log 2 + 1 := by
      exact add_le_add (binaryLog_le_log_div hB) (le_refl (1 : ℝ))
    _ ≤ (16*L)*d+1 := by
      rw [div_eq_mul_inv]
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((Real.log_le_log hB0 hBT).trans hTlog) hd) (le_refl (1 : ℝ))
    _ ≤ _ := by dsimp [L]; nlinarith only [hnL, hd]
  rw [dyadicBins, card_product, card_range, card_range]
  push_cast
  calc
    _ ≤ ((1+d)*L)*((1+16*d)*L) := mul_le_mul hcl hhl (by positivity)
        (mul_nonneg (add_nonneg zero_le_one hd) (add_nonneg zero_le_one hnL))
    _ = _ := by dsimp [L,d]; ring

end PacketCanonicalHigh
end

end

section

namespace PacketHighMoment

open Finset

/-- The two endpoint savings for a high box interpolate across the capped
density exponent. -/
theorem capped_density_power_le {X G Y K d : ℝ}
    (hX : 1 ≤ X) (hG₀ : 0 ≤ G) (hY : 1 ≤ Y) (hK : 0 < K) (hd : 0 ≤ d)
    (hG : G ≤ K * X^(-(1/25 : ℝ))) (hGY : G * Y ≤ K * X^(4/7 : ℝ)) :
    G * X^(1-2*d) * Y^(min 1 (3*d)) ≤ K * X^(24/25 : ℝ) := by
  by_cases hzero : G = 0
  · simpa [hzero] using (mul_nonneg hK.le (Real.rpow_nonneg (by linarith only [hX]) (24/25)) :
      (0 : ℝ) ≤ K * X^(24/25 : ℝ))
  let t := min (1 : ℝ) (3*d)
  have ht0 : 0 ≤ t := le_min zero_le_one (mul_nonneg (by norm_num) hd)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htd : t ≤ 3*d := min_le_right _ _
  have hX₀ := zero_lt_one.trans_le hX
  have hY₀ := zero_lt_one.trans_le hY
  have hGpos : 0 < G := lt_of_le_of_ne hG₀ (Ne.symm hzero)
  have hXlog := Real.log_nonneg hX
  have hGlog := Real.log_le_log hGpos hG
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hX₀ _).ne', Real.log_rpow hX₀] at hGlog
  have hGYlog := Real.log_le_log (mul_pos hGpos hY₀) hGY
  rw [Real.log_mul hGpos.ne' hY₀.ne', Real.log_mul hK.ne' (Real.rpow_pos_of_pos hX₀ _).ne',
    Real.log_rpow hX₀] at hGYlog
  change G * X^(1-2*d) * Y^t ≤ _
  calc
    _ ≤ G * X^(1-2*(t/3)) * Y^t :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [htd]))
          hG₀) (Real.rpow_nonneg hY₀.le _)
    _ ≤ _ := by
      apply (Real.log_le_log_iff (mul_pos
        (mul_pos hGpos (Real.rpow_pos_of_pos hX₀ _)) (Real.rpow_pos_of_pos hY₀ _))
        (mul_pos hK (Real.rpow_pos_of_pos hX₀ _))).mp
      rw [Real.log_mul (mul_pos hGpos (Real.rpow_pos_of_pos hX₀ _)).ne'
        (Real.rpow_pos_of_pos hY₀ _).ne',
        Real.log_mul hGpos.ne' (Real.rpow_pos_of_pos hX₀ _).ne',
        Real.log_mul hK.ne' (Real.rpow_pos_of_pos hX₀ _).ne',
        Real.log_rpow hX₀, Real.log_rpow hY₀, Real.log_rpow hX₀]
      have hLeft := mul_le_mul_of_nonneg_left hGlog (sub_nonneg.mpr ht1)
      have hRight := mul_le_mul_of_nonneg_left hGYlog ht0
      nlinarith only [hLeft, hRight, mul_nonneg ht0 hXlog]

/-- Partition the real-part gap at spacing \(1/100\). Enlarging to the
upper endpoint for counting costs at most \(X^{1/50}\). -/
theorem high_moment_le_of_count {ι : Type*} (S : Finset ι) (d w : ι → ℝ)
    {X G Y K C : ℝ} (hX : 1 ≤ X) (hG₀ : 0 ≤ G) (hY : 1 ≤ Y)
    (hK : 0 < K) (hC : 0 ≤ C)
    (hG : G ≤ K * X^(-(1/25 : ℝ))) (hGY : G*Y ≤ K * X^(4/7 : ℝ))
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ 1/2) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hCount : ∀ b ∈ Set.Icc (0 : ℝ) (1/2), (∑ i ∈ S.filter (fun i => d i ≤ b), w i) ≤
      C * Y^(min 1 (3*b))) :
    G * (∑ i ∈ S, w i * X^(1-2*d i)) ≤ 51 * C * K * X^(49/50 : ℝ) := by
  classical
  let bin (i : ι) := ⌊100 * d i⌋₊
  let top (k : ℕ) : ℝ := min (1/2) (((k : ℝ)+1)/100)
  have hmaps : (S : Set ι).MapsTo bin (range 51) := by
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := hd i hi
    apply mem_range.mpr
    have h := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hi₀)
    have h50 : (bin i : ℝ) ≤ (50 : ℕ) := by
      change (bin i : ℝ) ≤ 50
      dsimp only [bin]
      linarith only [h, hi₁]
    exact Nat.lt_succ_of_le (by exact_mod_cast h50)
  have hTerm (k : ℕ) :
      (∑ i ∈ S.filter (fun i => bin i = k), w i * X^(1-2*d i)) ≤
        (C * Y^(min 1 (3*top k))) * X^(1-2*top k+1/50) := by
    have htop0 : 0 ≤ top k := le_min (by norm_num) (by positivity)
    have htop1 : top k ≤ 1/2 := min_le_left _ _
    have hloc (i : ι) (hi : i ∈ S.filter (fun i => bin i = k)) :
        d i ≤ top k ∧ top k ≤ d i + 1/100 := by
      obtain ⟨hiS,hik⟩ := mem_filter.mp hi
      obtain ⟨hi₀,hi₁⟩ := hd i hiS
      have hFloor := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hi₀)
      have hCeil := Nat.lt_floor_add_one (100 * d i)
      change (bin i : ℝ) ≤ 100*d i at hFloor
      change 100*d i < (bin i : ℝ)+1 at hCeil
      rw [hik] at hFloor hCeil
      exact ⟨le_min hi₁ (by linarith only [hCeil]),
        (min_le_right (1/2 : ℝ) _).trans (by linarith only [hFloor])⟩
    have hSub : S.filter (fun i => bin i = k) ⊆ S.filter (fun i => d i ≤ top k) :=
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (hloc i hi).1⟩
    calc
      _ ≤ ∑ i ∈ S.filter (fun i => bin i = k), w i * X^(1-2*top k+1/50) := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [(hloc i hi).2]))
          (hw i (mem_filter.mp hi).1)
      _ = (∑ i ∈ S.filter (fun i => bin i = k), w i) * X^(1-2*top k+1/50) := by
        rw [sum_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hX) _)
        exact (sum_le_sum_of_subset_of_nonneg hSub (fun i hi _ => hw i (mem_filter.mp hi).1)).trans
          (hCount _ ⟨htop0,htop1⟩)
  have hX₀ := zero_lt_one.trans_le hX
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  calc
    _ ≤ ∑ k ∈ range 51, C * K * X^(49/50 : ℝ) := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ G * ((C * Y^(min 1 (3*top k))) * X^(1-2*top k+1/50)) :=
          mul_le_mul_of_nonneg_left (hTerm k) hG₀
        _ = (C * X^(1/50 : ℝ)) * (G * X^(1-2*top k) * Y^(min 1 (3*top k))) := by
          rw [Real.rpow_add hX₀]
          ring
        _ ≤ (C * X^(1/50 : ℝ)) * (K * X^(24/25 : ℝ)) :=
          mul_le_mul_of_nonneg_left (capped_density_power_le hX hG₀ hY hK
            (le_min (by norm_num) (by positivity) : 0 ≤ top k) hG hGY)
            (mul_nonneg hC (Real.rpow_nonneg hX₀.le _))
        _ = _ := by
          rw [show (49/50 : ℝ) = 1/50 + 24/25 by norm_num, Real.rpow_add hX₀]
          ring
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end PacketHighMoment

end

section

open Complex Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin
open PacketPrimitiveDensity PacketCanonicalSelectedDensity PacketCanonicalHigh
open PacketCorrectionPartition PacketCanonicalCharacterEnergy
open PacketCanonicalDiscrepancy (cutoff)
open scoped Classical Topology

noncomputable section
namespace PacketCanonicalHighMoment

def highTags (n : ℕ) : Finset (ZeroTag (cutoff n)) :=
  selected (cutoff n) (globalSelection n (high n (cutoff n)))

def tagConductor {P : ℕ} (i : ZeroTag P) : ℕ := i.1.1.val + 1

def index {P : ℕ} (i : ZeroTag P) : ℕ × ℕ := dyadicIndex (tagConductor i) i.2

def exactWeight (P : ℕ) (i : ZeroTag P) : ℝ :=
  (P : ℝ) / ((tagConductor i : ℝ) * |i.2.im|)

theorem canonical_cutoff_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ cutoff n ∧ cutoff n ≤ n ∧ (cutoff n : ℝ) ≤ (n : ℝ)^(2/7 : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (cutoff n : ℝ) ≤ (n : ℝ)^(2/7 : ℝ) := by
    unfold cutoff
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpositive : 1 ≤ cutoff n := by
    unfold cutoff
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 2/7)
  refine ⟨hpositive,?_,hpow⟩
  unfold cutoff
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (2/7 : ℝ) ≤ 1)).trans_eq
    (Real.rpow_one (n : ℝ))

private theorem highTag_geometry {n : ℕ} (hn : 1 ≤ n) {i : ZeroTag (cutoff n)}
    (hi : i ∈ highTags n) :
    0 < tagConductor i ∧ tagConductor i ≤ cutoff n ∧
      (1/2 : ℝ) < i.2.re ∧ i.2.re ≤ 1 ∧
      1 ≤ |i.2.im| ∧ |i.2.im| ≤ heightCut (n : ℝ) ∧ high n (cutoff n) (tagConductor i) i.2 := by
  have hr : 0 < tagConductor i := Nat.succ_pos _
  have hrP : tagConductor i ≤ cutoff n := i.1.1.isLt
  obtain ⟨hχ,hz⟩ := mem_selected.mp hi
  obtain ⟨hre, him, _, hhi⟩ := (mem_globalSelection _ i.1.2 i.2).mp hz
  rw [(DirichletCharacter.isPrimitive_def i.1.2).mp hχ] at hhi
  have hz' : i.2 ∈ blockZerosOn i.1.2 (n,n) (high n (cutoff n)) := by
    simpa only [globalSelection, dif_neg (NeZero.ne (i.1.1.val+1))] using hz
  have hRe := blockZerosOn_re_le_one i.1.2 (n,n) (high n (cutoff n)) i.2 hz'
  exact ⟨hr,hrP,hre,hRe,(shortHeight_ge_one hn hr hrP).trans hhi,him,hhi⟩

private theorem selected_order_reduce {P Q : ℕ} (hQP : Q ≤ P)
    (F : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ)
    (hEmpty : ∀ r > Q, ∀ χ, F r χ = ∅) :
    (∑ i ∈ selected P F, order i) = ∑ i ∈ selected Q F, order i := by
  let w (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    analyticOrderNatAt (regularizedL χ) z
  change (∑ i ∈ selected P F, w _ i.1.2 i.2) = ∑ i ∈ selected Q F, w _ i.1.2 i.2
  rw [selected_sum_eq P F w, selected_sum_eq Q F w]
  symm
  apply sum_subset
  · intro r hr
    exact mem_Icc.mpr ⟨(mem_Icc.mp hr).1, (mem_Icc.mp hr).2.trans hQP⟩
  · intro r hr hnot
    have hgt : Q < r := lt_of_not_ge fun h => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hr).1,h⟩)
    have hr0 : r ≠ 0 := Nat.ne_of_gt (show 0 < r from (mem_Icc.mp hr).1)
    rw [fiberSum, dite_eq_right hr0]
    simp only [hEmpty r hgt, sum_empty, sum_const_zero]

set_option maxHeartbeats 800000 in
private theorem highBin_order_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ × ℕ)
    (hk : ((highTags n).filter (fun i => index i = k)).Nonempty)
    {C : ℝ} (hC : 0 < C)
    (hDens : ∀ (Q : ℕ), 1 ≤ Q → ∀ {σ T : ℝ}, 2 ≤ T → 1/2 ≤ σ → σ ≤ 1 →
      ∀ (S : (r : ℕ) → DirichletCharacter ℂ r → Finset ℂ),
      (∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), r ≤ Q →
        χ.IsPrimitive → ∀ z ∈ S r χ, σ ≤ z.re ∧ |z.im| ≤ T ∧ regularizedL χ z = 0) →
      (∑ i ∈ selected Q S, order i) ≤
        C * ((Q : ℝ)^2 * T)^(min 1 (3*(1-σ))) * (Real.log ((Q : ℝ)*T))^13)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) (1/2)) :
    (∑ i ∈ ((highTags n).filter (fun i => index i = k)).filter (fun i => 1-i.2.re ≤ b), order i) ≤
      (C*20^13*(1+Real.log (n : ℝ))^13) * (binDensityBase (cutoff n) k)^(min 1 (3*b)) := by
  let P := cutoff n
  let Q := binConductorCap P k
  let T := binHeightCap k
  let L := 1+Real.log (n : ℝ)
  let F (r : ℕ) (χ : DirichletCharacter ℂ r) :=
    (globalSelection n (high n P) r χ).filter (fun z => r ≤ Q ∧ dyadicIndex r z = k ∧ 1-z.re ≤ b)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hP,hPn,_⟩ := canonical_cutoff_bounds hn1
  have hQ : 1 ≤ Q := by
    exact le_min hP (Nat.mul_pos (by decide) (pow_pos (by decide) _))
  have hQP : Q ≤ P := min_le_left ..
  have hT : 2 ≤ T := binHeightCap_ge_two k
  obtain ⟨i,hi⟩ := hk
  obtain ⟨hr,hrP,_,_,hγ,hγU,_⟩ := highTag_geometry hn1 (mem_filter.mp hi).1
  have hik := (mem_filter.mp hi).2
  have hTbound : T ≤ 2*heightCut (n : ℝ) := by
    have hH := (dyadicIndex_geometry hr i.2 hγ).2.2.1
    change dyadicIndex (tagConductor i) i.2 = k at hik
    rw [hik] at hH
    exact mul_le_mul_of_nonneg_left (hH.trans hγU) (by norm_num)
  have hQn : Q ≤ n := hQP.trans hPn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hT0 : 0 < T := (by norm_num : (0 : ℝ) < 2).trans_le hT
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hAbs : |heightCut (n : ℝ)| = heightCut (n : ℝ) := abs_of_nonneg (by unfold heightCut; positivity)
  have hlog : Real.log ((Q : ℝ)*T) ≤ 20*L := by
    have hArg : (Q : ℝ)*T ≤ 2*(Q : ℝ)*(2+|heightCut (n : ℝ)|) := by
      rw [hAbs]
      calc
        _ ≤ (Q : ℝ)*(2*heightCut (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hTbound (Nat.cast_nonneg _)
        _ ≤ _ := by nlinarith only [Nat.cast_nonneg (α := ℝ) Q]
    have hLe := Real.log_le_log (mul_pos (zero_lt_one.trans_le hQR) hT0) hArg
    change Real.log ((Q : ℝ)*T) ≤ logHeight Q (heightCut (n : ℝ)) at hLe
    haveI : NeZero Q := ⟨Nat.ne_of_gt (show 0 < Q from hQ)⟩
    have hB := (log_window_scale (q := Q) hnR le_rfl (by exact_mod_cast hQn)).1
    have hLs : logScale (n : ℝ) ≤ 2*L := by
      rw [logScale, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (zero_lt_one.trans_le hnR).ne']
      dsimp [L]
      linarith only [Real.log_nonneg hnR, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold logBudget at hB
    linarith only [hLe,hB,hLs]
  have hlog0 : 0 ≤ Real.log ((Q : ℝ)*T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQR (by linarith only [hT]))
  have he : ((highTags n).filter (fun i => index i = k)).filter (fun i => 1-i.2.re ≤ b) =
      selected P F := by
    ext j
    simp only [highTags, mem_filter, mem_selected, F]
    constructor
    · rintro ⟨⟨⟨hχ,hz⟩,hj⟩,hbj⟩
      have hjS : j ∈ highTags n := mem_selected.mpr ⟨hχ,hz⟩
      obtain ⟨hjr,hjrP,_,_,hjγ,_,_⟩ := highTag_geometry hn1 hjS
      change dyadicIndex (tagConductor j) j.2 = k at hj
      have hcap := dyadicIndex_conductor_le_cap hjr hjrP hjγ
      rw [hj] at hcap
      exact ⟨hχ,hz,hcap,hj,hbj⟩
    · rintro ⟨hχ,hz,_,hj,hbj⟩
      exact ⟨⟨⟨hχ,hz⟩,hj⟩,hbj⟩
  have hEmpty (r : ℕ) (hr : r > Q) (χ : DirichletCharacter ℂ r) : F r χ = ∅ := by
    simp [F, not_le.mpr hr]
  have hCount := hDens Q hQ (σ := 1-b) hT
    (by linarith only [hb.2]) (by linarith only [hb.1]) F (by
      intro r _ χ hrQ hχ z hz
      obtain ⟨hzG,_,hzBin,hzb⟩ := mem_filter.mp hz
      obtain ⟨_,_,hzL,hzHigh⟩ := (mem_globalSelection _ χ z).mp hzG
      have hrP' := hrQ.trans hQP
      rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at hzHigh
      have hzγ := (shortHeight_ge_one hn1 (NeZero.pos r) hrP').trans hzHigh
      have hOrd := (dyadicIndex_geometry (NeZero.pos r) z hzγ).2.2.2
      rw [hzBin] at hOrd
      exact ⟨by linarith only [hzb], hOrd.le, hzL⟩)
  rw [he, selected_order_reduce hQP F hEmpty]
  calc
    _ ≤ C * ((Q : ℝ)^2*T)^(min 1 (3*(1-(1-b)))) * (Real.log ((Q : ℝ)*T))^13 := hCount
    _ ≤ C * ((Q : ℝ)^2*T)^(min 1 (3*b)) * (20*L)^13 := by
      rw [show 1-(1-b) = b by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog _)
        (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))
    _ = _ := by change _ = _ * ((Q : ℝ)^2*T)^(min 1 (3*b)); rw [mul_pow]; ring

set_option maxHeartbeats 800000 in
/-- A density bound for the full weighted moment of the high modes, with exact
analytic multiplicities, cutoffs and primitive conductor weights. -/
theorem global_highMoment_le :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      (∑ i ∈ highTags n, exactWeight (cutoff n) i * order i * (n : ℝ)^(2*i.2.re-1)) ≤
        K * (1+Real.log (n : ℝ))^15 * (n : ℝ)^(49/50 : ℝ) := by
  obtain ⟨C,hC,hDens⟩ := selected_count_capped
  let F : ℝ := (1+(Real.log 2)⁻¹)*(1+16*(Real.log 2)⁻¹)
  let K : ℝ := 51*(C*20^13)*8
  have hF : 0 < F := by
    dsimp [F]
    have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨F*K, mul_pos hF hK, ?_⟩
  intro n hn
  let P := cutoff n
  let L := 1+Real.log (n : ℝ)
  let weight (i : ZeroTag P) := exactWeight P i * order i * (n : ℝ)^(2*i.2.re-1)
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : 0 < L := by dsimp [L]; linarith only [Real.log_nonneg hnR]
  obtain ⟨hP,hPn,hPcap⟩ := canonical_cutoff_bounds hn1
  have hmaps (i : ZeroTag P) (hi : i ∈ highTags n) : index i ∈ dyadicBins n P := by
    obtain ⟨_,hrP,_,_,_,hγ,_⟩ := highTag_geometry hn1 hi
    exact dyadicIndex_mem_dyadicBins hrP hγ
  have hPer (k : ℕ × ℕ) :
      (∑ i ∈ (highTags n).filter (fun i => index i = k), weight i) ≤
        K*L^13*(n : ℝ)^(49/50 : ℝ) := by
    let S := (highTags n).filter (fun i => index i = k)
    change (∑ i ∈ S, weight i) ≤ _
    by_cases hS : S.Nonempty
    · obtain ⟨j,hj⟩ := hS
      obtain ⟨hr,hrP,_,_,_,_,hHigh⟩ := highTag_geometry hn1 (mem_filter.mp hj).1
      have hjk := (mem_filter.mp hj).2
      have hG := dyadicIndex_density_bases hn1 hr hrP hPcap hHigh
      change binWeight P (index j) ≤ _ ∧ binWeight P (index j) * binDensityBase P (index j) ≤ _ at hG
      rw [hjk] at hG
      have hQ : 1 ≤ binConductorCap P k :=
        le_min hP (Nat.mul_pos (by decide) (pow_pos (by decide) _))
      have hQR : (1 : ℝ) ≤ binConductorCap P k := by exact_mod_cast hQ
      have hY : 1 ≤ binDensityBase P k :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQR) (by linarith only [binHeightCap_ge_two k])
      have hd (i : ZeroTag P) (hi : i ∈ S) : 0 ≤ 1-i.2.re ∧ 1-i.2.re ≤ 1/2 := by
        obtain ⟨_,_,hrel,hreu,_,_,_⟩ := highTag_geometry hn1 (mem_filter.mp hi).1
        exact ⟨by linarith only [hreu], by linarith only [hrel]⟩
      have hC' : 0 ≤ C*20^13*L^13 := by positivity
      have hBound := PacketHighMoment.high_moment_le_of_count S (fun i => 1-i.2.re) order
        hnR (binWeight_pos hP k).le hY (by norm_num : (0 : ℝ) < 8) hC' hG.1 hG.2 hd
        (fun i _ => Nat.cast_nonneg _)
        (fun b hb => highBin_order_le hn k ⟨j,hj⟩ hC hDens hb)
      calc
        _ ≤ ∑ i ∈ S, binWeight P k * (order i * (n : ℝ)^(1-2*(1-i.2.re))) := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hri,_,_,_,hγ,_,_⟩ := highTag_geometry hn1 (mem_filter.mp hi).1
          obtain ⟨hR,_,hH,_⟩ := dyadicIndex_geometry hri i.2 hγ
          have hki := (mem_filter.mp hi).2
          change dyadicIndex (tagConductor i) i.2 = k at hki
          rw [hki] at hR hH
          have hR' : (2 : ℝ)^k.1 ≤ (tagConductor i : ℝ) := by exact_mod_cast hR
          have hWi : exactWeight P i ≤ binWeight P k := by
            unfold exactWeight binWeight
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (mul_le_mul hR' hH (by positivity) (by positivity))
          unfold weight
          rw [mul_assoc, show 1-2*(1-i.2.re) = 2*i.2.re-1 by ring]
          exact mul_le_mul_of_nonneg_right hWi
            (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = binWeight P k * ∑ i ∈ S, order i * (n : ℝ)^(1-2*(1-i.2.re)) :=
          (Finset.mul_sum ..).symm
        _ ≤ _ := hBound.trans_eq (by dsimp [K]; ring)
    · rw [show S = ∅ from Finset.not_nonempty_iff_eq_empty.mp hS, sum_empty]
      positivity
  change (∑ i ∈ highTags n, weight i) ≤ F*K*L^15*(n : ℝ)^(49/50 : ℝ)
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _k ∈ dyadicBins n P, K*L^13*(n : ℝ)^(49/50 : ℝ) :=
      sum_le_sum (fun k _ => hPer k)
    _ = ((dyadicBins n P).card : ℝ) * (K*L^13*(n : ℝ)^(49/50 : ℝ)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (F*L^2) * (K*L^13*(n : ℝ)^(49/50 : ℝ)) :=
      mul_le_mul_of_nonneg_right (dyadicBins_card_le hn1 hP hPn) (by positivity)
    _ = _ := by ring


/-- The exact primitive high-character block budget has a power saving. -/
theorem primitive_highBudget_le_power :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∀ p ∈ prefixBlocks (n-2),
      primitiveBlockBudget n p (high n (cutoff n)) ≤
        K*(1+Real.log (n : ℝ))^17*(n : ℝ)^(49/50 : ℝ) := by
  obtain ⟨A,hA,hOrder⟩ := canonical_heightOrder_le
  obtain ⟨C,hC,hMoment⟩ := global_highMoment_le
  refine ⟨800*A*C, by positivity, ?_⟩
  intro n hn p hp
  let P := cutoff n
  let L := 1+Real.log (n : ℝ)
  let F := globalSelection n (high n P)
  let w (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (z : ℂ) : ℝ :=
    (P : ℝ)/((r : ℝ)*|z.im|)*(analyticOrderNatAt (regularizedL χ) z : ℝ) *
      (n : ℝ)^(2*z.re-1)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hP,hPn,_⟩ := canonical_cutoff_bounds hn1
  have hPR : 0 < (P : ℝ) := by exact_mod_cast hP
  have hL : 0 < L := by
    dsimp [L]
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn1)]
  calc
    _ ≤ (800*A*L^2) * ∑ r ∈ Icc 1 P, fiberSum (fun _ χ => χ.IsPrimitive) r F w := by
      rw [primitiveBlockBudget, mul_sum]
      apply sum_le_sum
      intro r hr
      obtain ⟨hr1,hrP⟩ := mem_Icc.mp hr
      have hr0 : r ≠ 0 := Nat.ne_of_gt (show 0 < r from hr1)
      have hrR : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr1)
      letI : NeZero r := ⟨hr0⟩
      rw [fiberSum, dite_eq_right hr0, mul_sum]
      apply sum_le_sum
      intro χ hχ
      have hCon := (DirichletCharacter.isPrimitive_def χ).mp (mem_filter.mp hχ).2
      have hShort : 1 ≤ shortHeight n P χ.conductor := by
        rw [hCon]
        exact shortHeight_ge_one hn1 hr1 hrP
      have hO := hOrder n P r χ hn (hrP.trans hPn) hShort p hp
      have hTop := heightMoment_le_global χ hn hp (P := P)
      have hI := block_high_integral_le χ hn hP hp (P := P)
      rw [hCon] at hI
      have hW : (∑ z ∈ F r χ, w r χ z) =
          ((P : ℝ)/r) * heightMoment χ (n,n) n P := by
        dsimp only [F]
        rw [globalSelection, dite_eq_right hr0, heightMoment, mul_sum]
        apply sum_congr rfl
        intro z _
        unfold w
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [blockProfile, dite_eq_right hr0, hW]
      unfold bandEnergy radius
      calc
        _ ≤ (800*(P : ℝ)/r) * heightOrder χ p n P * heightMoment χ p n P := hI
        _ ≤ (800*(P : ℝ)/r) * (A*L^2) * heightMoment χ (n,n) n P :=
          mul_le_mul (mul_le_mul_of_nonneg_left hO (by positivity)) hTop
            (heightMoment_nonneg χ p n P) (by positivity)
        _ = _ := by ring
    _ = (800*A*L^2) * ∑ i ∈ highTags n,
        exactWeight P i * order i * (n : ℝ)^(2*i.2.re-1) := by
      rw [← selected_sum_eq P F w]
      rfl
    _ ≤ (800*A*L^2) * (C*L^15*(n : ℝ)^(49/50 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hMoment n hn) (by positivity)
    _ = _ := by ring

theorem primitive_highBudget_eventually_le :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ p ∈ prefixBlocks (n-2),
      primitiveBlockBudget n p (high n (cutoff n)) ≤
        K * (n : ℝ)/(1+Real.log (n : ℝ))^7 := by
  obtain ⟨K,hK,hPower⟩ := primitive_highBudget_le_power
  refine ⟨K,hK,?_⟩
  have hLittle := (isLittleO_log_rpow_rpow_atTop (24 : ℝ)
    (show (0 : ℝ) < 1/50 by norm_num)).bound (show 0 < (2 : ℝ)⁻¹^24 by positivity)
  have hT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hT.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hT.eventually hLittle] with n hn hLog hLittle
  intro p hp
  let x : ℝ := n
  let L := 1+Real.log x
  have hx : 0 < x := by
    dsimp only [x]
    exact_mod_cast (show 0 < n by omega)
  have hL : 0 < L := by dsimp [L]; linarith only [hLog]
  have hs : Real.log x^24 ≤ (2 : ℝ)⁻¹^24*x^(1/50 : ℝ) := by
    change ‖(Real.log x)^(24 : ℝ)‖ ≤ (2 : ℝ)⁻¹^24*‖x^(1/50 : ℝ)‖ at hLittle
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hLog) 24),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hLittle
  have hSaving : L^24 ≤ x^(1/50 : ℝ) := calc
    _ ≤ (2 * Real.log x)^24 :=
      pow_le_pow_left₀ hL.le (by dsimp [L]; linarith only [hLog]) _
    _ ≤ (2 : ℝ)^24 * ((2 : ℝ)⁻¹^24*x^(1/50 : ℝ)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  change _ ≤ K*x/L^7
  apply (le_div_iff₀ (pow_pos hL 7)).mpr
  calc
    _ ≤ (K*L^17*x^(49/50 : ℝ))*L^7 :=
      mul_le_mul_of_nonneg_right (hPower n hn p hp) (by positivity)
    _ = (K*x^(49/50 : ℝ))*L^24 := by rw [show 24 = 17+7 by decide, pow_add]; ring
    _ ≤ (K*x^(49/50 : ℝ))*x^(1/50 : ℝ) :=
      mul_le_mul_of_nonneg_left hSaving (by positivity)
    _ = K*x := by rw [mul_assoc, ← Real.rpow_add hx]; norm_num [Real.rpow_one]

end PacketCanonicalHighMoment
end

end

theorem Conjectures.Cuts.Taskae0b703a4b2f132bbee468ff : (∃ (x1 : ℕ) (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ));     have x6 : ℕ := ⌊(↑x3 : ℝ) ^ (2 / 7 : ℝ)⌋₊;     have x7 : Set ℝ := {x7 : ℝ | (1 / 2 : ℝ) < (∑ x8 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / (↑x5 : ℝ)};     have x8 : (ℕ → ℂ) → ℝ → ℂ := fun (x8 : ℕ → ℂ) (x9 : ℝ) => ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)), x8 x10 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I);     ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x10 ∈ Finset.Icc (1 : ℕ) x6 with Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ x1 < x10 / (2 : ℕ) ^ (x10.factorization : ℕ → ℕ) (2 : ℕ), ∑ x11 ∈ Finset.range (x10 + (1 : ℕ)) with x11.Coprime x10, ({x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑x6 : ℝ) / ((↑x10 : ℝ) * (↑x3 : ℝ))} ∩ x7).indicator (fun (x12 : ℝ) => ‖x8 (fun (x13 : ℕ) => (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x13) : ℂ)) x12 - (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℂ) / (↑x10.totient : ℂ) * x8 (fun (x13 : ℕ) => (1 : ℂ)) (x12 - (↑x11 : ℝ) / (↑x10 : ℝ))‖ ^ (2 : ℕ)) x9 ≤ (↑x3 : ℝ) / ((3200000 : ℝ) * ((1 : ℝ) + Real.log (↑x3 : ℝ)) ^ (2 : ℕ))) := by
  apply PacketLargeOddResidual.frozen_large_odd_of_spectral_energies
  · obtain ⟨B,hB⟩ := PacketLargeOddResidual.near_spectralEnergy_eventually_le
    exact ⟨B, hB (1 / 115200000) (by norm_num)⟩
  · obtain ⟨C,hC,hFar⟩ := PacketCanonicalGram.primitive_farBlockBudget_eventually_le
    exact fun B => PacketLargeOddResidual.spectralEnergy_eventually_le_of_blockBudget
      (fun n => PacketCorrectionPartition.far n (PacketCanonicalDiscrepancy.cutoff n))
      hC hFar B (1 / 115200000) (by norm_num)
  · obtain ⟨C,hC,hHigh⟩ := PacketCanonicalHighMoment.primitive_highBudget_eventually_le
    exact fun B => PacketLargeOddResidual.spectralEnergy_eventually_le_of_blockBudget
      (fun n => PacketCorrectionPartition.high n (PacketCanonicalDiscrepancy.cutoff n))
      hC.le hHigh B (1 / 115200000) (by norm_num)
