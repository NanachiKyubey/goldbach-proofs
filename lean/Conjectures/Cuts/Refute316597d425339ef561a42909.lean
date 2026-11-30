import Mathlib

open Finset

private noncomputable def bvErr (X q : ℕ) : ℝ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q),
    |(∑ n ∈ (Icc 1 X).filter (fun n => Nat.mod n q = a), ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ (Icc 1 X).filter (fun n => n.Coprime q), ArithmeticFunction.vonMangoldt n) / (q.totient:ℝ)|

private theorem bvBlockSplit (X h : ℕ) (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℝ) :
    (∑ n ∈ (Icc 1 (X+h)).filter P, F n) =
      (∑ n ∈ (Icc 1 X).filter P, F n) + ∑ n ∈ (Ioc X (X+h)).filter P, F n := by
  have hud : Disjoint ((Icc 1 X).filter P) ((Ioc X (X+h)).filter P) := by
    rw [disjoint_left]
    intro n hn hm
    have h₁ := (mem_Icc.mp (mem_filter.mp hn).1).2
    have h₂ := (mem_Ioc.mp (mem_filter.mp hm).1).1
    omega
  rw [← sum_union hud]
  congr 1
  ext n
  simp only [mem_filter, mem_Ioc, mem_Icc, mem_union]
  constructor
  · rintro ⟨⟨hn,hu⟩,hp⟩
    by_cases hx : n ≤ X
    · exact Or.inl ⟨⟨hn,hx⟩,hp⟩
    · exact Or.inr ⟨⟨by omega,hu⟩,hp⟩
  · rintro (⟨⟨hn,hu⟩,hp⟩ | ⟨⟨hn,hu⟩,hp⟩)
    · exact ⟨⟨hn,by omega⟩,hp⟩
    · exact ⟨⟨by omega,hu⟩,hp⟩

private theorem bvLocalIncrement (X h q : ℕ) (hq : q.Prime) (hqlo : 2*h+1 ≤ q) (hqhi : q ≤ X) :
    (∑ p ∈ (Ioc X (X+h)).filter Nat.Prime, Real.log (p:ℝ))/2 ≤ bvErr X q + bvErr (X+h) q := by
  classical
  let I := Ioc X (X+h)
  let U := (range q).filter (fun a => a.Coprime q)
  let H := I.image (fun n => Nat.mod n q)
  let T := U \ H
  let A (t a : ℕ) : ℝ := ∑ n ∈ (Icc 1 t).filter (fun n => Nat.mod n q = a), ArithmeticFunction.vonMangoldt n
  let M (t : ℕ) : ℝ := ∑ n ∈ (Icc 1 t).filter (fun n => n.Coprime q), ArithmeticFunction.vonMangoldt n
  let D : ℝ := ∑ n ∈ I.filter (fun n => n.Coprime q), ArithmeticFunction.vonMangoldt n
  let B (t a : ℕ) := |A t a - M t / (q.totient:ℝ)|
  have hU : U.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    apply congrArg Finset.card
    ext a
    simp [U, Nat.coprime_comm]
  have hH : H.card ≤ h := by
    have hle := card_image_le (s := I) (f := fun n => Nat.mod n q)
    simpa [H,I,Nat.card_Ioc] using hle
  have hT : q.totient ≤ 2*T.card := by
    have h := Finset.card_le_card_sdiff_add_card (s := U) (t := H)
    change U.card ≤ T.card + H.card at h
    rw [hU, Nat.totient_prime hq] at h
    rw [Nat.totient_prime hq]
    omega
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq.pos
  have hD : 0 ≤ D := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hM : M (X+h) = M X + D := bvBlockSplit X h _ _
  have hpoint (a : ℕ) (ha : a ∈ T) : D/(q.totient:ℝ) ≤ B X a+B (X+h) a := by
    have hout : a ∉ H := (mem_sdiff.mp ha).2
    have hz : I.filter (fun n => Nat.mod n q=a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      exact hout (mem_image.mpr ⟨n,hn,he⟩)
    have hA : A (X+h) a = A X a := by
      unfold A
      rw [bvBlockSplit]
      change _ + (∑ n ∈ I.filter (fun n => Nat.mod n q=a), _) = _
      rw [hz, sum_empty,add_zero]
    dsimp only [B]
    rw [hA,hM,add_div]
    linarith only [le_abs_self (A X a - M X / (q.totient:ℝ)),
      neg_le_abs (A X a - (M X / (q.totient:ℝ)+D / (q.totient:ℝ)))]
  have hTsub : T ⊆ U := sdiff_subset
  have hsum : (T.card:ℝ)*(D/(q.totient:ℝ)) ≤ bvErr X q + bvErr (X+h) q := by
    calc
      _ = ∑ _a ∈ T, D/(q.totient:ℝ) := by simp
      _ ≤ ∑ a ∈ T, (B X a+B (X+h) a) := sum_le_sum hpoint
      _ ≤ ∑ a ∈ U, (B X a+B (X+h) a) := by
        apply sum_le_sum_of_subset_of_nonneg hTsub
        intro a _ _
        exact add_nonneg (abs_nonneg _) (abs_nonneg _)
      _ = _ := sum_add_distrib
  have hsub : I.filter Nat.Prime ⊆ I.filter (fun n => n.Coprime q) := by
    intro n hn
    obtain ⟨hni,hp⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hni, (Nat.coprime_primes hp hq).mpr ?_⟩
    have hXn := (mem_Ioc.mp hni).1
    omega
  have hprime : (∑ n ∈ I.filter Nat.Prime, Real.log (n:ℝ)) ≤ D := by
    calc
      _ = ∑ n ∈ I.filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
        apply sum_congr rfl
        intro n hn
        exact (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hTr : (q.totient:ℝ) ≤ 2*(T.card:ℝ) := by exact_mod_cast hT
  apply le_trans (div_le_div_of_nonneg_right hprime (by norm_num : (0:ℝ) ≤ 2))
  apply le_trans _ hsum
  rw [← mul_div_assoc, le_div_iff₀ hφ]
  nlinarith [mul_le_mul_of_nonneg_right hTr hD]

open Filter
open scoped Topology

private theorem bvThetaWindow :
    ∀ᶠ t : ℕ in atTop, ∃ X : ℕ, t^7 ≤ X ∧ X+t^4 ≤ 2*t^7 ∧
      (t:ℝ)^4 / 2 ≤ Chebyshev.theta ((X+t^4:ℕ):ℝ) - Chebyshev.theta (X:ℝ) := by
  have hpnt : Tendsto (fun n : ℕ => Chebyshev.theta (n:ℝ) / (n:ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp <|
    (hpnt.eventually_const_lt (by norm_num : (7/8 : ℝ) < 1)).and
      (hpnt.eventually_lt_const (by norm_num : (1 : ℝ) < 9/8))
  filter_upwards [eventually_ge_atTop (max 1 K)] with t ht
  have ht0 : 0 < t := by omega
  let T := t^7
  let h := t^4
  let m := t^3
  have hT : t ≤ T := Nat.le_self_pow (by decide : 7 ≠ 0) t
  have hTr : (0:ℝ) < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have h2Tr : (0:ℝ) < ((2*T:ℕ):ℝ) := by positivity
  have hilo := (lt_div_iff₀ h2Tr).mp (hK (2*T) (by omega)).1
  have hihi := (div_lt_iff₀ hTr).mp (hK T (by omega)).2
  push_cast at hilo
  have hmass : (T:ℝ)/2 ≤ Chebyshev.theta ((2*T:ℕ):ℝ) - Chebyshev.theta (T:ℝ) := by
    push_cast
    linarith
  let F (j : ℕ) := Chebyshev.theta ((T+j*h : ℕ):ℝ)
  have hmT : m*h=T := by dsimp [m,h,T]; ring
  have hsum : (∑ j ∈ Finset.range m, (F (j+1) - F j)) =
      Chebyshev.theta ((2*T:ℕ):ℝ) - Chebyshev.theta (T:ℝ) := by
    rw [Finset.sum_range_sub]
    change Chebyshev.theta ((T+m*h:ℕ):ℝ) - Chebyshev.theta ((T+0*h:ℕ):ℝ) = _
    rw [hmT, Nat.zero_mul, Nat.add_zero, two_mul]
  have hcomp : (∑ _j ∈ Finset.range m, (t:ℝ)^4/2) ≤
      ∑ j ∈ Finset.range m, (F (j+1) - F j) := by
    rw [hsum]
    convert hmass using 1
    simp [m,T]
    ring
  have hm : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (by dsimp [m]; positivity)
  obtain ⟨j, hj, hgood⟩ := Finset.exists_le_of_sum_le hm hcomp
  refine ⟨T+j*h, by omega, ?_, ?_⟩
  · have hjm := Finset.mem_range.mp hj
    have hle := Nat.mul_le_mul_right h (show j+1 ≤ m by omega)
    change T+j*h+h ≤ 2*T
    rw [Nat.add_mul, one_mul, hmT] at hle
    omega
  · change (t:ℝ)^4/2 ≤ Chebyshev.theta ((T+(j+1)*h:ℕ):ℝ) - Chebyshev.theta ((T+j*h:ℕ):ℝ) at hgood
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc] at hgood
    exact hgood

open Filter
open scoped Topology

private theorem bvThetaSumIoc (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p := by
  classical
  let A := (Finset.Ioc 0 a).filter Nat.Prime
  let B := (Finset.Ioc a b).filter Nat.Prime
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    omega
  have hu : (Finset.Ioc 0 b).filter Nat.Prime = A ∪ B := by
    ext p
    simp only [A,B, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
    grind
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
      hu, Finset.sum_union hd]
  change (∑ p ∈ A, Real.log p) + (∑ p ∈ B, Real.log p) - _ = _
  abel

private theorem bvModuliCount : ∀ᶠ t : ℕ in atTop,
    (t^4:ℝ) / (2*Real.log (4*(t^4:ℝ))) ≤
      (((Finset.Ioc (2*t^4) (4*t^4)).filter Nat.Prime).card : ℝ) := by
  have hlo := Chebyshev.tendsto_theta_div_atTop.eventually_const_lt (by norm_num : (3:ℝ)/4 < 1)
  have hhi := Chebyshev.tendsto_theta_div_atTop.eventually_lt_const (by norm_num : (1:ℝ) < 5/4)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlo.and hhi)
  filter_upwards [eventually_ge_atTop (max ⌈R⌉₊ 2)] with t ht
  let h := t^4
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
  have hm : t ≤ h := by dsimp [h]; nlinarith [Nat.one_le_pow 3 t (by omega)]
  have hr : R ≤ (h:ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_left _ _ |>.trans ht).trans hm)
  have hpos : 0 < (h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have h2 := (hR (2*(h:ℝ)) (by linarith)).2
  have h4 := (hR (4*(h:ℝ)) (by linarith)).1
  change Chebyshev.theta _ / _ < _ at h2
  change _ < Chebyshev.theta _ / _ at h4
  have h2' := (div_lt_iff₀ (show 0<2*(h:ℝ) by positivity)).mp h2
  have h4' := (lt_div_iff₀ (show 0<4*(h:ℝ) by positivity)).mp h4
  let S := (Finset.Ioc (2*h) (4*h)).filter Nat.Prime
  have hmass : (h:ℝ)/2 ≤ ∑ p ∈ S, Real.log p := by
    rw [show (∑ p ∈ S, Real.log p) =
          Chebyshev.theta (4*h:ℕ) - Chebyshev.theta (2*h:ℕ) from
            (bvThetaSumIoc _ _ (by omega)).symm]
    push_cast
    linarith
  have hmax : (∑ p ∈ S, Real.log p) ≤ (S.card:ℝ)*Real.log (4*(h:ℝ)) := by
    calc
      _ ≤ ∑ _p ∈ S, Real.log (4*(h:ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        exact Real.log_le_log (by exact_mod_cast hmem.2.pos)
          (by exact_mod_cast (Finset.mem_Ioc.mp hmem.1).2)
      _ = _ := by simp
  have hlarge : 1 < 4*(h:ℝ) := by
    have hh : (1:ℝ) ≤ h := by exact_mod_cast (show 1≤h by omega)
    linarith only [hh]
  have hl := Real.log_pos hlarge
  change (↑t:ℝ)^4 / (2*Real.log (4*(↑t:ℝ)^4)) ≤ (S.card:ℝ)
  rw [show (t:ℝ)^4 = (h:ℝ) by simp [h]]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hmass,hmax]

private noncomputable def bvBand (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊(X:ℝ)^(3/5:ℝ)⌋₊).filter fun q => ¬q ≤ X.sqrt

private theorem bvBandContains (t X : ℕ) (ht : 1024 ≤ t) (hlo : t^7 ≤ X) (hhi : X ≤ 2*t^7) :
    (Finset.Ioc (2*t^4) (4*t^4)).filter Nat.Prime ⊆ bvBand X := by
  intro q hq
  obtain ⟨hqt, hqT⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
  have ht0 : 0 < t := by omega
  have ht1 : 1 ≤ t := by omega
  have hpow : (4:ℝ)*(t:ℝ)^4 ≤ (X:ℝ)^(3/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
    have transform : ((X:ℝ) ^ (3/5:ℝ))^5 = (X:ℝ)^3 := by
      calc
        _ = ((X:ℝ) ^ (3/5:ℝ)) ^ (5:ℝ) := (Real.rpow_natCast _ 5).symm
        _ = (X:ℝ)^((3/5:ℝ)*5) := (Real.rpow_mul (Nat.cast_nonneg X) _ _).symm
        _ = _ := by norm_num
    rw [transform]
    calc
      _ = 1024 * (t:ℝ)^20 := by ring
      _ ≤ t * (t:ℝ)^20 := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
      _ = ((t:ℝ)^7)^3 := by ring
      _ ≤ (X:ℝ)^3 := by gcongr; exact_mod_cast hlo
  apply Finset.mem_filter.mpr
  constructor
  · refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    apply Nat.le_floor
    exact (show (q:ℝ) ≤ 4*(t:ℝ)^4 by exact_mod_cast hqT).trans hpow
  · apply not_le.mpr
    apply Nat.sqrt_lt.mpr
    calc
      X ≤ 2*t^7 := hhi
      _ < 4*t^8 := by
        have hpos : 0 < t^7 := by positivity
        have hstep := Nat.mul_le_mul_right (t^7) ht1
        rw [show t^8=t*t^7 by ring]
        omega
      _ = (2*t^4)*(2*t^4) := by ring
      _ ≤ q*q := Nat.mul_le_mul hqt.le hqt.le

private theorem bvAggregateContradiction
    (E : ℕ → ℕ → ℝ) (hnonneg : ∀ Y q, 0 ≤ E Y q)
    (hlocal : ∀ (X h q : ℕ), q.Prime → 2*h+1 ≤ q → q ≤ X →
      (∑ p ∈ (Finset.Ioc X (X+h)).filter Nat.Prime, Real.log (p:ℝ))/2 ≤ E X q + E (X+h) q)
    (hwindow : ∀ᶠ t : ℕ in Filter.atTop, ∃ X : ℕ, t^7 ≤ X ∧ X+t^4 ≤ 2*t^7 ∧
      (t^4:ℝ)/2 ≤ Chebyshev.theta ((X+t^4:ℕ):ℝ)-Chebyshev.theta (X:ℝ))
    (hcount : ∀ᶠ t : ℕ in Filter.atTop,
      (t^4:ℝ)/(2*Real.log (4*(t^4:ℝ))) ≤
      (((Finset.Ioc (2*t^4) (4*t^4)).filter Nat.Prime).card:ℝ))
    (C : ℝ) (hC : 0 < C) (X₀ : ℕ)
    (hu : ∀ Y : ℕ, X₀ ≤ Y → (∑ q ∈ bvBand Y, E Y q) ≤ C*(Y:ℝ)/Real.log (Y:ℝ)) :
    False := by
  have hlarge : ∀ᶠ t : ℕ in Filter.atTop, 32*C < (t:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have hall : ∀ᶠ t : ℕ in Filter.atTop,
      (32*C < (t:ℝ)) ∧ 1024 ≤ t ∧ X₀ ≤ t ∧
      ((t^4:ℝ)/(2*Real.log (4*(t^4:ℝ))) ≤
      (((Finset.Ioc (2*t^4) (4*t^4)).filter Nat.Prime).card:ℝ)) ∧
      ∃ X : ℕ, t^7 ≤ X ∧ X+t^4 ≤ 2*t^7 ∧
      (t^4:ℝ)/2 ≤ Chebyshev.theta ((X+t^4:ℕ):ℝ)-Chebyshev.theta (X:ℝ) := by
    filter_upwards [hlarge, Filter.eventually_ge_atTop (1024:ℕ),
      Filter.eventually_ge_atTop X₀, hcount, hwindow] with t hc ht h₀ hp hw
    exact ⟨hc,ht,h₀,hp,hw⟩
  obtain ⟨t,hgt,ht,h₀,hp,X,hX,hX',hw⟩ := hall.exists
  let Q := (Finset.Ioc (2*t^4) (4*t^4)).filter Nat.Prime
  let D := Real.log (4*(t:ℝ)^4)
  have ht1 : 1 ≤ t := by omega
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have ht4 : 4 ≤ t^3 := by
    calc
      4 ≤ (4:ℕ)^3 := by decide
      _ ≤ t^3 := Nat.pow_le_pow_left (by omega) _
  have hsize : 4*t^4 ≤ t^7 := by
    calc
      _ ≤ t^3*t^4 := Nat.mul_le_mul_right _ ht4
      _ = _ := by ring
  have htX : t ≤ t^7 := Nat.le_self_pow (by decide) t
  have hD : 0 < D := by
    apply Real.log_pos
    have : (1:ℝ) ≤ (t:ℝ)^4 := one_le_pow₀ (by exact_mod_cast ht1)
    linarith
  have hUpper (Y : ℕ) (hlo : t^7 ≤ Y) (hhi : Y ≤ 2*t^7) :
      (∑ q ∈ Q, E Y q) ≤ 2*C*(t:ℝ)^7/D := by
    have hYlog : D ≤ Real.log (Y:ℝ) := Real.log_le_log (by positivity)
      (by exact_mod_cast (hsize.trans hlo))
    calc
      _ ≤ ∑ q ∈ bvBand Y, E Y q := Finset.sum_le_sum_of_subset_of_nonneg
        (bvBandContains t Y ht hlo hhi) (fun q _ _ => hnonneg Y q)
      _ ≤ C*(Y:ℝ)/Real.log (Y:ℝ) := hu Y (h₀.trans (htX.trans hlo))
      _ ≤ (C*(2*(t:ℝ)^7))/D := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) hC.le) hD hYlog
      _ = _ := by ring
  have hmass := hw.trans_eq (bvThetaSumIoc X (X+t^4) (by omega))
  have hpair (q : ℕ) (hq : q ∈ Q) :
      (t:ℝ)^4/4 ≤ E X q + E (X+t^4) q := by
    obtain ⟨hmem,hprime⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hmem
    have hh := hlocal X (t^4) q hprime (by omega) (hb.trans (hsize.trans hX))
    linarith
  have hlower : ((Q.card:ℝ)*(t:ℝ)^4/4) ≤ 4*C*(t:ℝ)^7/D := by
    calc
      _ = ∑ _q ∈ Q, (t:ℝ)^4/4 := by simp; ring
      _ ≤ ∑ q ∈ Q, (E X q + E (X+t^4) q) := Finset.sum_le_sum hpair
      _ = (∑ q ∈ Q, E X q) + ∑ q ∈ Q, E (X+t^4) q := Finset.sum_add_distrib
      _ ≤ _ := by
        have hu₁ := hUpper X hX (by omega)
        have hu₂ := hUpper (X+t^4) (by omega) hX'
        rw [show 4*C*(t:ℝ)^7/D = 2*C*(t:ℝ)^7/D + 2*C*(t:ℝ)^7/D by ring]
        linarith only [hu₁,hu₂]
  change (t:ℝ)^4/(2*D) ≤ (Q.card:ℝ) at hp
  have hcollapse : (t:ℝ)^4/(2*D) * ((t:ℝ)^4/4) ≤ 4*C*(t:ℝ)^7/D := by
    have hmul := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (t:ℝ)^4/4)
    linarith
  field_simp [hD.ne'] at hcollapse
  linarith only [hcollapse,hgt]

theorem Conjectures.Cuts.Refute316597d425339ef561a42909 : ¬ (have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => ∑ x3 ∈ Finset.range x2 with x3.Coprime x2, |∑ x4 ∈ Finset.Icc (1 : ℕ) x1 with x4 % x2 = x3, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4 - (∑ x4 ∈ Finset.Icc (1 : ℕ) x1 with x4.Coprime x2, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) / (↑x2.totient : ℝ)|; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x6 : ℝ) ^ (3 / 5 : ℝ)⌋₊ with ¬x8 ≤ x6.sqrt, x1 x6 x8 ≤ x4 * (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ x2) := by
  intro hypothesis
  obtain ⟨C,hC,X₀,hU⟩ := hypothesis 1 (by norm_num)
  change ∀ Y : ℕ, X₀ ≤ Y → (∑ q ∈ bvBand Y, bvErr Y q) ≤ C*(Y:ℝ)/(Real.log (Y:ℝ))^(1:ℝ) at hU
  apply bvAggregateContradiction bvErr _ bvLocalIncrement bvThetaWindow bvModuliCount C hC X₀
  · intro Y hY
    simpa only [Real.rpow_one] using hU Y hY
  · intro Y q
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
