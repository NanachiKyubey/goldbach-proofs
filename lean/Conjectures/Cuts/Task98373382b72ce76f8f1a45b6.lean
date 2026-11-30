import Mathlib

open Finset Filter Topology

namespace GoldbachRoughChenNear

noncomputable def neighbours (δ : ℝ) (p : ℕ) :=
  (Nat.primesLE ⌊(1+δ)*(p:ℝ)⌋₊).filter fun q => p ≤ q

private theorem scaled_theta (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => Chebyshev.theta (a*x)/x) atTop (𝓝 a) := by
  have h := (Chebyshev.tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop ha)).mul_const a
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change Chebyshev.theta (a*x)/(a*x)*a = _
  field_simp

-- For a fixed width, the prime number theorem is uniform in every real
-- argument beyond one threshold. Including q=p costs no separate square term.
private theorem neighbour_count (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) :
    ∀ᶠ p : ℕ in atTop, ((neighbours δ p).card:ℝ)*Real.log (p:ℝ) ≤ 2*δ*(p:ℝ) := by
  let a := 1-δ/2
  let b := 1+δ
  have ha : 0<a := by dsimp [a]; linarith
  have hb : 0<b := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have ha1 : a<1 := by dsimp [a]; linarith
  have hlim := ((scaled_theta b hb).sub (scaled_theta a ha)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbd := hlim.eventually_lt_const (show b-a < 2*δ by dsimp [b,a]; linarith)
  filter_upwards [hbd,eventually_ge_atTop (2:ℕ)] with p h hp
  change Chebyshev.theta (b*p)/(p:ℝ) - Chebyshev.theta (a*p)/(p:ℝ) < _ at h
  have hpR : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  rw [← sub_div, div_lt_iff₀ hpR] at h
  let A := Nat.primesLE ⌊a*(p:ℝ)⌋₊
  let B := Nat.primesLE ⌊b*(p:ℝ)⌋₊
  have hsub : A ⊆ B := by
    intro q hq
    obtain ⟨hqa,hprime⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨hqa.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hab hpR.le)),hprime⟩
  have hN : neighbours δ p ⊆ B \ A := by
    intro q hq
    obtain ⟨hB,hle⟩ := mem_filter.mp hq
    refine mem_sdiff.mpr ⟨hB,?_⟩
    intro hA
    have hqa := (Nat.mem_primesLE.mp hA).1
    have hp_le_floor := hle.trans hqa
    have hp_le_mul := (Nat.le_floor_iff (mul_nonneg ha.le hpR.le)).mp hp_le_floor
    exact (not_le_of_gt (by simpa using mul_lt_mul_of_pos_right ha1 hpR)) hp_le_mul
  have hsum := sum_sdiff hsub (f := fun q : ℕ => Real.log (q:ℝ))
  have hθ (t : ℝ) : Chebyshev.theta (t*(p:ℝ)) =
      ∑ q ∈ Nat.primesLE ⌊t*(p:ℝ)⌋₊, Real.log (q:ℝ) := Chebyshev.theta_eq_sum_primesLE _
  rw [hθ b,hθ a] at h
  change (∑ q ∈ B, Real.log (q:ℝ)) - (∑ q ∈ A, Real.log (q:ℝ)) < _ at h
  calc
    _ = ∑ _q ∈ neighbours δ p, Real.log (p:ℝ) := by simp
    _ ≤ ∑ q ∈ neighbours δ p, Real.log (q:ℝ) :=
      sum_le_sum fun q hq => Real.log_le_log hpR (by exact_mod_cast (mem_filter.mp hq).2)
    _ ≤ ∑ q ∈ B \ A, Real.log (q:ℝ) := sum_le_sum_of_subset_of_nonneg hN (fun q hq _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (mem_sdiff.mp hq).1).2.one_le))
    _ ≤ _ := by linarith only [hsum,h]

private theorem root_cap (n k : ℕ) (hk : 3 ≤ k) (hn : n ≤ 6*k^2) (hn' : 1 < n) :
    Real.log (n:ℝ) ≤ 4*Real.log (k:ℝ) := by
  have hk2 := Nat.pow_le_pow_left hk 2
  have hpow : n ≤ k^4 := hn.trans (by
    calc 6*k^2 ≤ k^2*k^2 := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring)
  have h := Real.log_le_log (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n)
    (show (n:ℝ) ≤ (k:ℝ)^4 by exact_mod_cast hpow)
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

private theorem localize {n u : ℕ} {δ : ℝ} (hd : δ ≤ 1)
    (hI : u ∈ Icc ((n+2)/3) (2*n/3)) (hprime : u.minFac.Prime)
    (hqprime : (u/u.minFac).Prime) (hclose : ((u/u.minFac:ℕ):ℝ) ≤ (1+δ)*(u.minFac:ℝ)) :
    u.minFac ∈ (Nat.primesLE n.sqrt).filter (fun p => n ≤ 6*p^2) ∧
    u/u.minFac ∈ neighbours δ u.minFac := by
  let p := u.minFac
  let q := u/p
  have hprod : p*q=u := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hqp : q ∣ u := ⟨p,by simpa [mul_comm] using hprod.symm⟩
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hqprime.two_le hqp
  have hqupper : q ≤ 2*p := by
    exact_mod_cast hclose.trans (mul_le_mul_of_nonneg_right (show 1+δ ≤ 2 by linarith) (Nat.cast_nonneg p))
  obtain ⟨hl,hr⟩ := mem_Icc.mp hI
  have hn3 : n ≤ 3*u := by omega
  have hun : u ≤ n := by omega
  have hsmall : p^2 ≤ n := (show p^2 ≤ u by simpa [sq,hprod] using Nat.mul_le_mul_left p hpq).trans hun
  have hn6 : n ≤ 6*p^2 := by
    nlinarith only [hn3, hprod, Nat.mul_le_mul_left p hqupper]
  refine ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr hsmall,hprime⟩,hn6⟩,?_⟩
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hclose,hqprime⟩,hpq⟩

end GoldbachRoughChenNear

theorem Conjectures.Cuts.Task98373382b72ce76f8f1a45b6 : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); ∀ (x2 : ℝ), (0 : ℝ) < x2 → x2 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → ↑{x8 ∈ x1 x6 | Nat.Prime x8.minFac ∧ Nat.Prime (x8 / x8.minFac) ∧ ↑(x8 / x8.minFac) ≤ ((1 : ℝ) + x2) * ↑x8.minFac}.card ≤ (128 : ℝ) * x2 * ↑x6 / Real.log ↑x6 ^ (2 : ℕ)) := by
  classical
  intro I δ hδ hd
  obtain ⟨P,hP⟩ := eventually_atTop.mp (GoldbachRoughChenNear.neighbour_count δ hδ hd)
  have hπ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hπ
  let M := max 3 (max P T)
  refine ⟨6*(M+1)^2+1,?_⟩
  intro n hn
  let z := n.sqrt
  have hM : 3 ≤ M := le_max_left _ _
  have hn0 : 1<n := by nlinarith [Nat.zero_le (M^2)]
  have hzM : M ≤ z := Nat.le_sqrt'.mpr (by nlinarith [Nat.zero_le (M^2)])
  have hz3 : 3 ≤ z := hM.trans hzM
  have hx6 : n ≤ 6*z^2 := by
    have hx : n < (z+1)^2 := Nat.lt_succ_sqrt' _
    have ha := Nat.pow_le_pow_left (show z+1 ≤ 2*z by omega) 2
    nlinarith [Nat.zero_le (z^2)]
  have hlogN : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn0)
  let R := (Nat.primesLE z).filter (fun p => n ≤ 6*p^2)
  let F := (I n).filter (fun u => u.minFac.Prime ∧ (u/u.minFac).Prime ∧
    ((u/u.minFac:ℕ):ℝ) ≤ (1+δ)*(u.minFac:ℝ))
  let enc (u : ℕ) : Σ _ : ℕ, ℕ := ⟨u.minFac,u/u.minFac⟩
  have hm : Set.MapsTo enc (F : Set ℕ) ((R.sigma (GoldbachRoughChenNear.neighbours δ)) : Set _) := by
    intro u hu
    obtain ⟨hI,hp,hq,hle⟩ := mem_filter.mp hu
    exact mem_sigma.mpr (GoldbachRoughChenNear.localize hd hI hp hq hle)
  have hi : (F : Set ℕ).InjOn enc := by
    intro u _ v _ he
    have e := congrArg (fun z : Σ _ : ℕ, ℕ => z.1*z.2) he
    change u.minFac*(u/u.minFac) = v.minFac*(v/v.minFac) at e
    simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd _)] using e
  have hcount : F.card ≤ ∑ p ∈ R, (GoldbachRoughChenNear.neighbours δ p).card := by
    simpa only [card_sigma] using card_le_card_of_injOn enc hm hi
  have hin (p : ℕ) (hp : p ∈ R) :
      ((GoldbachRoughChenNear.neighbours δ p).card:ℝ) ≤ 8*δ*(z:ℝ)/Real.log (n:ℝ) := by
    obtain ⟨hr,h6⟩ := mem_filter.mp hp
    obtain ⟨hpz,hpr⟩ := Nat.mem_primesLE.mp hr
    have hMp : M ≤ p := by
      by_contra! hh
      have h2 := Nat.pow_le_pow_left (show p ≤ M+1 by omega) 2
      omega
    have hL := GoldbachRoughChenNear.root_cap n p (hM.trans hMp) h6 hn0
    have hneigh := hP p (by dsimp [M] at hMp; omega)
    apply (le_div_iff₀ hlogN).2
    have hm := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (GoldbachRoughChenNear.neighbours δ p).card)
    have hpzr : (p:ℝ) ≤ z := by exact_mod_cast hpz
    nlinarith only [hm,hneigh,mul_le_mul_of_nonneg_left hpzr hδ.le]
  have hR : (R.card:ℝ) ≤ 12*(z:ℝ)/Real.log (n:ℝ) := by
    have hRC : (R.card:ℝ) ≤ z.primeCounting := by
      exact_mod_cast (show R.card ≤ z.primeCounting by
        simpa only [Nat.primesLE_card_eq_primeCounting] using card_le_card (filter_subset _ (Nat.primesLE z)))
    have h := hT z (by dsimp [M] at hzM; omega)
    simp only [Nat.floor_natCast] at h
    have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1<z by omega))
    have hple := (le_div_iff₀ hlz).mp (hRC.trans h)
    have hlog4 : Real.log 4 ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith
    have hroot := GoldbachRoughChenNear.root_cap n z hz3 hx6 hn0
    apply (le_div_iff₀ hlogN).2
    nlinarith only [hple,mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg z),
      mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg R.card)]
  have hzn : (z:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  change (F.card:ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ R, ((GoldbachRoughChenNear.neighbours δ p).card:ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ _p ∈ R, 8*δ*(z:ℝ)/Real.log (n:ℝ) := sum_le_sum hin
    _ = (R.card:ℝ)*(8*δ*(z:ℝ)/Real.log (n:ℝ)) := by simp
    _ ≤ (12*(z:ℝ)/Real.log (n:ℝ))*(8*δ*(z:ℝ)/Real.log (n:ℝ)) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = 96*δ*(z:ℝ)^2/(Real.log (n:ℝ))^2 := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_left hzn (show 0 ≤ 96*δ by positivity),
        mul_nonneg hδ.le (Nat.cast_nonneg n)]
