import Mathlib
import Conjectures.Goldbach.FareySeparation
import Conjectures.Goldbach.SqrtArcSeparationScale

open Finset MeasureTheory

private def band (lo hi : ℕ) (R : ℕ → ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, lo < q ∧ q ≤ hi ∧ 1 ≤ q ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ R q}

private theorem measurableBand (lo hi : ℕ) (R : ℕ → ℝ) : MeasurableSet (band lo hi R) := by
  unfold band
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases h : lo<q ∧ q≤hi ∧ 1≤q ∧ a≤q ∧ a.Coprime q
  · have hs : {t : ℝ | lo<q ∧ q≤hi ∧ 1≤q ∧ a≤q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ R q} = {t : ℝ | |t-(a:ℝ)/q| ≤ R q} := by
      ext t
      exact ⟨fun H => H.2.2.2.2.2, fun H => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,H⟩⟩
    rw [hs]
    exact measurableSet_le (f := fun t : ℝ => |t-(a:ℝ)/q|) (g := fun _ => R q) (by fun_prop) measurable_const
  · have hs : {t : ℝ | lo<q ∧ q≤hi ∧ 1≤q ∧ a≤q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ R q} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact fun H => h ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.1⟩
    rw [hs]
    exact MeasurableSet.empty

private theorem disjointBand (lo mid D : ℕ) (n W : ℝ) (hn : 0<n) (hW : 0≤W)
    (hmid : mid ≤ D) (hsize : 2*W*D < n) :
    Disjoint (band lo mid (fun q => W/((q:ℝ)*n))) (band mid D (fun q => W/((q:ℝ)*n))) := by
  apply Set.disjoint_left.mpr
  intro t hleft hright
  obtain ⟨q,a,_,hqmid,hq,_,_,ha⟩ := hleft
  obtain ⟨r,b,hmr,hrD,hr,_,hc,hb⟩ := hright
  have hne : a*r ≠ b*q := by
    intro he
    have hd : r ∣ b*q := he ▸ (dvd_mul_left r a)
    have hdq := hc.symm.dvd_of_dvd_mul_left hd
    exact (not_le.mpr (hqmid.trans_lt hmr)) (Nat.le_of_dvd hq hdq)
  have hsep := Conjectures.Goldbach.FareySeparation a b q r hq hr hne
  have ht := abs_sub_le ((a:ℝ)/q) t ((b:ℝ)/r)
  rw [abs_sub_comm ((a:ℝ)/q) t] at ht
  have hrad := hsep.trans (ht.trans (add_le_add ha hb))
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hsum : W*r+W*q ≤ 2*W*D := by
    have h1 := mul_le_mul_of_nonneg_left (show (r:ℝ)≤D by exact_mod_cast hrD) hW
    have h2 := mul_le_mul_of_nonneg_left (show (q:ℝ)≤D by exact_mod_cast hqmid.trans hmid) hW
    linarith
  have hbound : W/((q:ℝ)*n) + W/((r:ℝ)*n) < 1/((q:ℝ)*r) := by
    calc
      _ = (W*r+W*q)/((q:ℝ)*r*n) := by field_simp
      _ < n/((q:ℝ)*r*n) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (hsum.trans_lt hsize)
      _ = _ := by field_simp
  exact (not_lt_of_ge hrad) hbound

theorem Conjectures.Cuts.Taskc0cb69602dbd4d69e944f124 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℝ := fun (x7 : ℕ) => (↑(x4 x7) : ℝ) * (↑x7 : ℝ) ^ (1 / 6 : ℝ); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), x4 x8 < x10 ∧ x10 ≤ ⌊(↑x8 : ℝ) ^ (1 / 5 : ℝ)⌋₊ ∧ (1 : ℕ) ≤ x10 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ x7 x8 / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), ⌊(↑x9 : ℝ) ^ (1 / 5 : ℝ)⌋₊ < x11 ∧ x11 ≤ x6 x9 ∧ (1 : ℕ) ≤ x11 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ x7 x9 / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ → ℝ := fun (x10 : ℕ) (x11 : Set ℝ) => (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), x11.indicator (x5 x10) x12).re; ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → x10 x12 (x8 x12 ∪ x9 x12) = x10 x12 (x8 x12) + x10 x12 (x9 x12)) := by
  intro w E S Q F D W A B J
  obtain ⟨N,hN⟩ := Conjectures.Goldbach.SqrtArcSeparationScale
  refine ⟨max 1 N,?_⟩
  intro n hn
  have hn1 : 1≤n := (max_le_iff.mp hn).1
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn1
  have hn0 : (0:ℝ)<n := by linarith
  let D₂ := ⌊Real.sqrt (n:ℝ)/((Nat.log 2 (n+2):ℝ)^4)⌋₊
  have hs := hN n (max_le_iff.mp hn).2
  change D n < D₂ ∧ 2*(256*D₂*Q n)*D₂ < n at hs
  have H := hs.1.le
  have hsize : 2*(256*D n*Q n)*D n < n := by
    apply lt_of_le_of_lt _ hs.2
    gcongr
  have hm : ⌊(n:ℝ)^(1/5:ℝ)⌋₊ ≤ D n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (1/5:ℝ)≤1/3))
  have hD : 1≤D n := by apply Nat.le_floor; simpa using Real.one_le_rpow hnR (by norm_num : (0:ℝ)≤1/3)
  have hsmall : (n:ℝ)^(1/6:ℝ) ≤ 256*(D n:ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (1/6:ℝ)≤1/3)
    have h2 := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
    change (n:ℝ)^(1/3:ℝ)<(D n:ℝ)+1 at h2
    have hd1 : (1:ℝ)≤D n := by exact_mod_cast hD
    linarith
  have hw : W n ≤ ((256*D n*Q n:ℕ):ℝ) := by
    dsimp [W]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α:=ℝ) (Q n))]
  have hsR : 2*W n*(D n:ℝ) < (n:ℝ) := by
    apply lt_of_le_of_lt _ (show (2:ℝ)*((256*D n*Q n:ℕ):ℝ)*(D n:ℝ) < n by exact_mod_cast hsize)
    gcongr
  have hd : Disjoint (A n) (B n) := disjointBand _ _ _ _ _ hn0 (by dsimp [W]; positivity) hm hsR
  have hA : MeasurableSet (A n) := measurableBand _ _ _
  have hB : MeasurableSet (B n) := measurableBand _ _ _
  have hc : Continuous (F n) := by dsimp [F,S,E]; fun_prop
  have hint (U : Set ℝ) (hU : MeasurableSet U) : IntervalIntegrable (U.indicator (F n)) volume 0 1 :=
    intervalIntegrable_iff.mpr ((hc.intervalIntegrable (μ:=volume) 0 1).def'.indicator hU)
  dsimp only [J]
  rw [Set.indicator_union_of_disjoint hd, intervalIntegral.integral_add (hint _ hA) (hint _ hB), Complex.add_re]
