import Mathlib

-- The measurable Farey arcs and dyadic geometry reuse EstermannAlmostAllPolylog
-- of the Goldbach Research project under Apache-2.0.
-- child 1 zh: 对任意固定正整数 B，在公共规模的小主弧上，每个上半区间偶数的实系数至少为 S/12。
-- child 1 en: On the small arcs for each fixed positive log power, the coefficient is at least S/12 at every even target in the dyadic half window.
-- child 2 zh: 选一个固定对数幂和适当多项式宽度，使差集环带系数低于负 S/24 的偶目标只有 O(S^(18/25)) 个。
-- child 2 en: Choose one fixed log power and suitable polynomial widths so that the intervening annulus has real coefficient below negative S/24 at only O(S^(18/25)) even targets.
open Finset Filter MeasureTheory Real
open scoped BigOperators Topology
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem Conjectures.Cuts.Cut89fc863a53fae7a92027f224
    (hsmall : by
      classical
      let wave := fun (v : ℝ) => Complex.exp (((2*Real.pi*v : ℝ):ℂ)*Complex.I)
      let weight := fun (Y k : ℕ) => if Y<k then (if Nat.Prime k then Real.log k else 0) else 0
      let f := fun (S Y m : ℕ) (t : ℝ) =>
        (∑ k ∈ Finset.range (S+1), ((weight Y k : ℝ):ℂ)*wave ((k:ℝ)*t))^2 * wave (-(m:ℝ)*t)
      let arcs := fun (S P : ℕ) => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤P ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/q| ≤ (P:ℝ)/((q:ℝ)*S)}
      let Q := fun (B S : ℕ) => (Nat.log 2 (S+2))^B
      let small := fun (B S : ℕ) => arcs (S/(Q B S)^2) (Q B S)
      let coef := fun (s : Set ℝ) (S m : ℕ) => intervalIntegral (s.indicator (f S 0 m)) 0 1 MeasureTheory.volume
      exact ∀ B : ℕ, 0 < B → ∀ᶠ S : ℕ in atTop, ∀ m ∈ Ioc (S/2) S, Even m →
        (S:ℝ)/12 ≤ (coef (small B S) S m).re)
    (hshell : by
      classical
      let wave := fun (v : ℝ) => Complex.exp (((2*Real.pi*v : ℝ):ℂ)*Complex.I)
      let weight := fun (Y k : ℕ) => if Y<k then (if Nat.Prime k then Real.log k else 0) else 0
      let f := fun (S Y m : ℕ) (t : ℝ) =>
        (∑ k ∈ Finset.range (S+1), ((weight Y k : ℝ):ℂ)*wave ((k:ℝ)*t))^2 * wave (-(m:ℝ)*t)
      let arcs := fun (S P : ℕ) => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤P ∧ a≤q ∧ Nat.Coprime a q ∧
        |t-(a:ℝ)/q| ≤ (P:ℝ)/((q:ℝ)*S)}
      let Q := fun (B S : ℕ) => (Nat.log 2 (S+2))^B
      let small := fun (B S : ℕ) => arcs (S/(Q B S)^2) (Q B S)
      let coef := fun (s : Set ℝ) (S m : ℕ) => intervalIntegral (s.indicator (f S 0 m)) 0 1 MeasureTheory.volume
      exact ∃ B : ℕ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ S : ℕ in atTop, ∃ P : ℕ,
        (S:ℝ)^(3/10:ℝ) ≤ P ∧ (P:ℝ) ≤ (S:ℝ)^(2/5:ℝ) ∧
        (((Ioc (S/2) S).filter (fun m => Even m ∧
          (coef (arcs S P \ small B S) S m).re < -(S:ℝ)/24)).card:ℝ) ≤ K*(S:ℝ)^(18/25:ℝ)) : (
have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 < x3 then if Nat.Prime x3 then Real.log (↑x3 : ℝ) else (0 : ℝ) else (0 : ℝ); have x3 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x3 x4 x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x2 x4 x7) : ℂ) * x1 ((↑x7 : ℝ) * x6)) ^ (2 : ℕ) * x1 (-(↑x5 : ℝ) * x6); have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑x5 : ℝ) / ((↑x7 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → ℕ → ℕ → ℕ → ℂ := fun (x5 x6 x7 x8 : ℕ) => intervalIntegral ((x4 x5 x7).indicator (x3 x5 x6 x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ (0 : ℝ) < x7 ∧ ∀ᶠ (x8 : ℕ) in Filter.atTop, ∃ x9 < x8, ∃ (x10 : ℕ), (↑x8 : ℝ) ^ (3 / 10 : ℝ) ≤ (↑x10 : ℝ) ∧ (↑x10 : ℝ) ≤ (↑x8 : ℝ) ^ (2 / 5 : ℝ) ∧ (↑{x11 ∈ Finset.Icc (x8 / (2 : ℕ)) x8 | Even x11 ∧ (x5 x8 x9 x10 x11).re < x6 * (↑x8 : ℝ)}.card : ℝ) ≤ x7 * (↑x8 : ℝ) ^ (18 / 25 : ℝ)
) := by
  classical
  let wave := fun (v : ℝ) => Complex.exp (((2*Real.pi*v : ℝ):ℂ)*Complex.I)
  let weight := fun (Y k : ℕ) => if Y<k then (if Nat.Prime k then Real.log k else 0) else 0
  let f := fun (S Y m : ℕ) (t : ℝ) =>
    (∑ k ∈ Finset.range (S+1), ((weight Y k : ℝ):ℂ)*wave ((k:ℝ)*t))^2 * wave (-(m:ℝ)*t)
  let arcs := fun (S P : ℕ) => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤P ∧ a≤q ∧ Nat.Coprime a q ∧
    |t-(a:ℝ)/q| ≤ (P:ℝ)/((q:ℝ)*S)}
  let Q := fun (B S : ℕ) => (Nat.log 2 (S+2))^B
  let small := fun (B S : ℕ) => arcs (S/(Q B S)^2) (Q B S)
  let coef := fun (s : Set ℝ) (S m : ℕ) => intervalIntegral (s.indicator (f S 0 m)) 0 1 MeasureTheory.volume
  have measurable_block_arcs (Q n : ℕ) :
      MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((q : ℝ) * (n : ℝ))} := by
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    by_cases h : 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hmeas : MeasurableSet {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (q * n)} :=
        measurableSet_le (show Continuous (fun t : ℝ => |t - (a : ℝ) / (q : ℝ)|) by fun_prop).measurable
          measurable_const
      convert hmeas using 1
      ext t
      exact ⟨fun h => h.2.2.2.2, fun h => ⟨h₁, h₂, h₃, h₄, h⟩⟩
    · convert MeasurableSet.empty (α := ℝ) using 1
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h₁, h₂, h₃, h₄, _⟩
      exact h ⟨h₁, h₂, h₃, h₄⟩
  let cutoff := fun (B S : ℕ) => (Nat.log 2 (S+2))^B

  let root := fun (B S : ℕ) => cutoff (B+18) S

  have nat_log_two_le {u : ℕ} (hu : 1 ≤ u) :
      (Nat.log 2 u : ℝ) ≤ 2 * Real.log u := by
    have hL : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast hu)
    have h₂ := Real.log_two_gt_d9
    have h := Real.natLog_le_logb u 2
    simp only [Nat.cast_ofNat, Real.logb] at h
    refine h.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr ?_)
    nlinarith only [mul_nonneg hL (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]
  have cutoff_le_log (B : ℕ) {n : ℕ} (hn : 2 ≤ n) :
      (cutoff B n : ℝ) ≤ (4 * Real.log n) ^ B := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : 0 < (n : ℝ) := by linarith
    have harg : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hl := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) harg
    rw [Real.log_pow] at hl
    norm_num1 at hl
    have hnat := nat_log_two_le (u := n + 2) (by omega)
    push_cast at hnat
    have h : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n := by linarith
    simpa only [cutoff, Nat.cast_pow] using
      pow_le_pow_left₀ (Nat.cast_nonneg (Nat.log 2 (n + 2)) (α := ℝ)) h B

  have eventually_grid (e : ℕ) :
      ∀ᶠ x : ℕ in atTop, 1000000000*(root e x)^4 ≤ x := by
    have hlim : Tendsto (fun x : ℕ => (Real.log x)^(4*(e+18))/(x:ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
        ((isLittleO_log_rpow_rpow_atTop ((4*(e+18):ℕ):ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    have ht := hlim.const_mul (1000000000*(4:ℝ)^(4*(e+18)))
    simp only [mul_zero] at ht
    filter_upwards [ht.eventually_lt_const zero_lt_one, eventually_ge_atTop (2:ℕ)] with x h hx
    have hxR : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
    change 1000000000*4^(4*(e+18))*((Real.log x)^(4*(e+18))/x)<1 at h
    rw [←mul_div_assoc,div_lt_one hxR] at h
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (root e x)) (cutoff_le_log (e+18) hx) 4
    have same : (((4:ℝ)*Real.log x)^(e+18))^4 = (4:ℝ)^(4*(e+18)) * (Real.log x)^(4*(e+18)) := by
      rw [← pow_mul, mul_pow, show (e+18)*4 = 4*(e+18) by ring]
    rw [same] at hp
    exact_mod_cast (show (1000000000:ℝ)*(root e x:ℝ)^4 ≤ x by linarith only [hp,h])

  have log_geometry (B : ℕ) (hB : 0<B) :
      ∀ᶠ S : ℕ in atTop, let Q := cutoff B S; 48≤Q ∧ 4*Q^4≤S := by
    filter_upwards [eventually_grid B,eventually_ge_atTop (2^48:ℕ)] with S hgrid hS
    let l := Nat.log 2 (S+2)
    have hl : 48≤l := Nat.le_log_of_pow_le (by decide) (by omega)
    have hQ : l^B≤l^(B+18) := Nat.pow_le_pow_right (by omega) (by omega)
    constructor
    · exact hl.trans (Nat.le_self_pow hB.ne' l)
    · change 4*(l^B)^4≤S
      change 1000000000*(l^(B+18))^4 ≤ S at hgrid
      exact (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hQ 4)).trans hgrid

  have nat_geometry (S Q : ℕ) (hQ : 48≤Q) (hS : 4*Q^4≤S) :
      let N := S/Q^2
      2*Q^2<N ∧ Q*S≤Q^4*N ∧ 48*(Q*N)≤S := by
    let N := S/Q^2
    have hp : 0<Q^2 := by positivity
    have hN : 4*Q^2 ≤ N := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith only [hS])
    have hNpos : 0<N := by omega
    have hN₂ : N+1 ≤ Q*N := by nlinarith only [Nat.mul_le_mul_right N (show 2≤Q by omega),hNpos]
    have hfloor : S < (N+1)*Q^2 := by
      have hmod := Nat.mod_lt S hp
      have hsum := Nat.div_add_mod S (Q^2)
      change S < (S/Q^2+1)*Q^2
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (S/Q^2)]
      omega
    have hupper : S ≤ Q^3*N := by
      calc
        _ ≤ (N+1)*Q^2 := hfloor.le
        _ ≤ Q*N*Q^2 := Nat.mul_le_mul_right _ hN₂
        _ = _ := by ring
    refine ⟨by omega,?_,?_⟩
    · calc
        _ ≤ Q*(Q^3*N) := Nat.mul_le_mul_left _ hupper
        _ = _ := by ring
    · calc
        _ ≤ Q*(Q*N) := Nat.mul_le_mul_right _ hQ
        _ = N*Q^2 := by ring
        _ ≤ S := Nat.div_mul_le_self ..

  have log_cutoff_lt_power (B : ℕ) {s : ℝ} (hs : 0<s) :
      ∀ᶠ S : ℕ in atTop, (cutoff B S:ℝ) ≤ (S:ℝ)^s := by
    have hl : Tendsto (fun S : ℕ => (Real.log S)^B/(S:ℝ)^s) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.rpow_natCast] using
        ((isLittleO_log_rpow_rpow_atTop (B:ℝ) hs).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have hh := hl.const_mul ((4:ℝ)^B)
    rw [mul_zero] at hh
    filter_upwards [hh.eventually_lt_const zero_lt_one,eventually_ge_atTop (2:ℕ)] with S hh hS
    change (4:ℝ)^B*((Real.log S)^B/(S:ℝ)^s)<1 at hh
    rw [←mul_div_assoc,div_lt_one (by positivity)] at hh
    apply (cutoff_le_log B hS).trans
    rw [mul_pow]
    exact hh.le

  have nest (B : ℕ) (hB : 0<B) :
      ∀ᶠ S : ℕ in atTop, ∀ P : ℕ, (S:ℝ)^(3/10:ℝ)≤P →
        small B S ⊆ arcs S P := by
    filter_upwards [log_geometry B hB,log_cutoff_lt_power (B*4) (by norm_num : (0:ℝ)<3/10),
      eventually_gt_atTop 0] with S hg hp hS P hP
    let Q := cutoff B S
    let N := S/Q^2
    obtain ⟨hq,hgrid⟩ := hg
    obtain ⟨hN,hw,_⟩ := nat_geometry S Q hq hgrid
    have hQ4 : Q^4≤P := by
      have h : ((Q^4:ℕ):ℝ) ≤ (P:ℝ) := by
        simpa only [Q,cutoff,Nat.cast_pow,pow_mul] using hp.trans hP
      exact_mod_cast h
    have hQ : Q≤P := (Nat.le_self_pow (by decide : 4≠0) Q).trans hQ4
    have hcross : (Q:ℝ)*S ≤ (P:ℝ)*N := by exact_mod_cast hw.trans (Nat.mul_le_mul_right _ hQ4)
    intro t ht
    obtain ⟨q,a,hq1,hqQ,ha,hcop,hwid⟩ := ht
    refine ⟨q,a,hq1,hqQ.trans hQ,ha,hcop,hwid.trans ?_⟩
    have hq' : (0:ℝ)<q := by exact_mod_cast hq1
    have hN' : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
    have hS' : (0:ℝ)<S := by exact_mod_cast hS
    apply (div_le_div_iff₀ (mul_pos hq' hN') (mul_pos hq' hS')).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hcross hq'.le]
  have split {S m : ℕ} {s w : Set ℝ} (hs : MeasurableSet s) (hw : MeasurableSet w)
      (inc : s ⊆ w) : coef w S m = coef s S m + coef (w \ s) S m := by
    have hc : Continuous (f S 0 m) := by dsimp [f,wave]; fun_prop
    have hfi := hc.intervalIntegrable (μ:=volume) 0 1
    have hI {u : Set ℝ} (hu : MeasurableSet u) : IntervalIntegrable (u.indicator (f S 0 m)) volume 0 1 :=
      ⟨hfi.1.indicator hu,hfi.2.indicator hu⟩
    change intervalIntegral (w.indicator (f S 0 m)) 0 1 volume = _
    dsimp only [coef]
    rw [← intervalIntegral.integral_add (hI hs) (hI (hw.diff hs))]
    apply congrArg (fun g : ℝ → ℂ => intervalIntegral g 0 1 volume)
    funext t
    by_cases h : t ∈ s
    · have hw' := inc h
      simp [h,hw']
    · by_cases hw' : t ∈ w <;> simp [h,hw']
  obtain ⟨B,hB,K,hK,hs⟩ := hshell
  refine ⟨1/24,1+K,by norm_num,by positivity,?_⟩
  filter_upwards [hs, hsmall B hB, nest B hB, eventually_ge_atTop (1:ℕ)] with S hP hsmallS hnest hpos
  obtain ⟨P,hlo,hhi,hbad⟩ := hP
  refine ⟨0,hpos,P,hlo,hhi,?_⟩
  let bad := (Ioc (S/2) S).filter (fun m => Even m ∧ (coef (arcs S P \ small B S) S m).re < -(S:ℝ)/24)
  let trouble := (Icc (S/2) S).filter (fun m => Even m ∧ (coef (arcs S P) S m).re < (1/24:ℝ)*S)
  change (trouble.card:ℝ) ≤ (1+K)*(S:ℝ)^(18/25:ℝ)
  have sub : trouble ⊆ {S/2} ∪ bad := by
    intro m hm
    obtain ⟨hr,he,hl⟩ := mem_filter.mp hm
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hr
    by_cases h : m=S/2
    · exact mem_union_left _ (mem_singleton.mpr h)
    have hwin : m ∈ Ioc (S/2) S := mem_Ioc.mpr ⟨by omega,hm₂⟩
    apply mem_union_right
    refine mem_filter.mpr ⟨hwin,he,?_⟩
    have hsm := hsmallS m hwin he
    have hd := congrArg Complex.re (split (S:=S) (m:=m) (measurable_block_arcs _ _) (measurable_block_arcs _ _) (hnest P hlo))
    rw [Complex.add_re] at hd
    linarith only [hsm,hd,hl]
  have hcard : (trouble.card:ℝ) ≤ 1+bad.card := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le ..).trans_eq (by simp))
  have hone := Real.one_le_rpow (by exact_mod_cast hpos : (1:ℝ) ≤ S) (by norm_num : (0:ℝ) ≤ 18/25)
  change (bad.card:ℝ) ≤ _ at hbad
  linarith only [hcard,hbad,hone]
