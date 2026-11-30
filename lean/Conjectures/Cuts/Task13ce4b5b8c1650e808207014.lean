import Mathlib

private noncomputable def modelEdge (L m : ℕ) : ℝ :=
  if m = 1 ∨ m = L then 1/3 else if m = 2 ∨ m+1 = L then 2/3 else 1

private theorem modelEdgeGeometric (L : ℕ) (hL : 4 ≤ L) (r : ℝ) (hr : 1 < r) :
    (∑ k : Fin L, modelEdge L (k.val+1) * r^(k.val+1)) ≤
      (r/(r-1) - 2/3 - 1/(3*r)) * r^L := by
  obtain ⟨n,rfl⟩ : ∃ n, L = n+2 := ⟨L-2, by omega⟩
  have hr0 : 0 < r := by linarith
  have htail : modelEdge (n+2) (n+2) = 1/3 := by simp [modelEdge]
  have hprev : modelEdge (n+2) (n+1) = 2/3 := by
    simp [modelEdge, show n ≠ 0 by omega]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, htail, hprev]
  have hupper : (∑ k : Fin n, modelEdge (n+2) (k.val+1)*r^(k.val+1)) ≤
      ∑ k : Fin n, r^(k.val+1) := by
    apply Finset.sum_le_sum
    intro k _
    have h : modelEdge (n+2) (k.val+1) ≤ 1 := by
      unfold modelEdge
      split_ifs <;> norm_num
    exact mul_le_of_le_one_left (by positivity) h
  have g : ∑ k : Fin n, r^(k.val+1) = (r^n-1)*r/(r-1) := by
    simp_rw [pow_succ, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range, eq_div_iff (by linarith)]
    calc
      _ = ((∑ i ∈ Finset.range n, r^i)*(r-1))*r := by ring
      _ = _ := by rw [geom_sum_mul]
  rw [g] at hupper
  calc
    _ ≤ (r^n-1)*r/(r-1) + 2/3*r^(n+1) + 1/3*r^(n+2) := by linarith
    _ ≤ _ := by
      rw [show r^(n+2) = r^n*r*r by simp [pow_succ], pow_succ]
      field_simp
      nlinarith [sq_nonneg r]

private theorem modelTotalMass (L : ℕ) (hL : 4 ≤ L) :
    let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1/3 else
      if m = 2 ∨ m+1 = L then 2/3 else 1
    (∑ j : Fin L, wf ((j:ℕ)+1)/((L-2:ℕ):ℝ)) = 1 := by
  classical
  let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1/3 else
    if m = 2 ∨ m+1 = L then 2/3 else 1
  let a : Fin L := ⟨0, by omega⟩
  let b : Fin L := ⟨1, by omega⟩
  let c : Fin L := ⟨L-2, by omega⟩
  let d : Fin L := ⟨L-1, by omega⟩
  have point (j : Fin L) : wf (j.val+1) = 1 -
      (if j=a then 2/3 else 0) - (if j=b then 1/3 else 0) -
      (if j=c then 1/3 else 0) - (if j=d then 2/3 else 0) := by
    have hj := j.isLt
    simp only [wf, Fin.ext_iff, a, b, c, d]
    split_ifs <;> norm_num <;> omega
  change (∑ j : Fin L, wf (j.val+1)/((L-2:ℕ):ℝ)) = 1
  rw [← Finset.sum_div]
  have hn : (0:ℝ) < ((L-2:ℕ):ℝ) := by exact_mod_cast (show 0 < L-2 by omega)
  apply (div_eq_iff hn.ne').mpr
  simp_rw [point]
  simp [Finset.sum_sub_distrib, Nat.cast_sub (show 2 ≤ L by omega)]
  ring

private theorem centerMul (z w : ℂ) (u v : ℝ) (hu : 1 ≤ u) (_hv : 1 ≤ v)
    (hz : ‖z-1‖ ≤ u-1) (hw : ‖w-1‖ ≤ v-1) : ‖z*w-1‖ ≤ u*v-1 := by
  have hzn : ‖z‖ ≤ u := calc
    _ = ‖(z-1)+1‖ := by ring_nf
    _ ≤ ‖z-1‖ + ‖(1:ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith
  calc
    _ = ‖z*(w-1)+(z-1)‖ := by ring_nf
    _ ≤ ‖z*(w-1)‖ + ‖z-1‖ := norm_add_le _ _
    _ ≤ u*(v-1)+(u-1) := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul hzn hw (norm_nonneg _) (by linarith)) hz
    _ = _ := by ring

private theorem centerPow (z : ℂ) (u : ℝ) (hu : 1 ≤ u) (hz : ‖z-1‖ ≤ u-1) (k : ℕ) :
    ‖z^k-1‖ ≤ u^k-1 := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [pow_succ, pow_succ]
    exact centerMul _ _ _ _ (one_le_pow₀ hu) hu hk hz

private theorem centerShiftedProduct (z : ℂ) (d : ℕ) (hd : d ≤ 12)
    (hz : ‖z-1‖ ≤ 1/400) :
    ‖z^(12-d)*((z-1/5)/(4/5))^d-1‖ ≤ 1/16 := by
  let U : ℝ := 257/256
  have hU : 1 ≤ U := by norm_num [U]
  have hbase : ‖z-1‖ ≤ U-1 := by dsimp [U]; linarith
  have hshift : ‖(z-1/5)/(4/5)-1‖ ≤ U-1 := by
    rw [show (z-1/5)/(4/5)-1 = ((5/4:ℝ):ℂ)*(z-1) by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5/4)]
    dsimp [U]
    linarith
  calc
    _ ≤ U^(12-d)*U^d-1 := centerMul _ _ _ _
      (one_le_pow₀ hU) (one_le_pow₀ hU) (centerPow _ _ hU hbase _) (centerPow _ _ hU hshift _)
    _ = U^12-1 := by rw [← pow_add, Nat.sub_add_cancel hd]
    _ ≤ _ := by norm_num [U]

private theorem centerPhase (Y N t : ℝ) (hY : 0 ≤ Y) (_hN : 0 < N)
    (ht : |t| ≤ 1/(8*N)) :
    ‖Complex.exp (2*(Real.pi:ℂ)*Complex.I*((Y*t:ℝ):ℂ))-1‖ ≤ Y/N := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*Y*t)
  rw [show 2*(Real.pi:ℂ)*Complex.I*((Y*t:ℝ):ℂ) =
    Complex.I*((2*Real.pi*Y*t:ℝ):ℂ) by push_cast; ring]
  calc
    _ ≤ ‖2*Real.pi*Y*t‖ := h
    _ = 2*Real.pi*Y*|t| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*Y)]
    _ ≤ 2*4*Y*(1/(8*N)) := by
      apply mul_le_mul _ ht (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) hY
    _ = _ := by ring

theorem centerFejerShift (N d : ℕ) (t : ℝ)
    (hN : (2^13-2)*2^61+4*10^18 < N) (hd : d ≤ 12) (ht : |t| ≤ 1/(8*(N:ℝ))) :
    let L := Nat.log 2 (101*N/800)
    let w := fun m : ℕ => if m=1 ∨ m=L then (1/3:ℝ) else if m=2 ∨ m+1=L then 2/3 else 1
    let b := fun i : Fin L => w (i.val+1)/((L-2:ℕ):ℝ)
    let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
    let G := fun t : ℝ => ∑ i : Fin L, (b i:ℂ)*e (((2^(i.val+1):ℕ):ℝ)*t)
    ‖G t^(12-d)*((G t-1/5)/(4/5))^d-1‖ ≤ 1/16 := by
  intro L w b e G
  apply centerShiftedProduct _ d hd
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 71 ≤ L := by
    dsimp only [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hD : (69:ℝ) ≤ ((L-2:ℕ):ℝ) := by exact_mod_cast (show 69 ≤ L-2 by omega)
  have hDpos : (0:ℝ) < ((L-2:ℕ):ℝ) := by linarith only [hD]
  have hpow : (2:ℝ)^L ≤ 101*(N:ℝ)/800 := by
    have h := Nat.pow_log_le_self (b:=2) (x:=101*N/800) (by omega)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<800)).mpr
    exact_mod_cast (show 2^L*800 ≤ 101*N by dsimp only [L]; omega)
  let Y := fun i : Fin L => (2:ℝ)^(i.val+1)
  have hsum : ∑ i, b i = 1 := modelTotalMass L (by omega)
  have hb (i : Fin L) : 0 ≤ b i := by dsimp [b,w]; split_ifs <;> positivity
  have hm : ∑ i, b i * Y i ≤ (N:ℝ)/400 := by
    have hgeo := modelEdgeGeometric L (by omega) 2 (by norm_num)
    norm_num at hgeo
    change (∑ i : Fin L, (modelEdge L (i.val+1) / ((L-2:ℕ):ℝ)) * (2:ℝ)^(i.val+1)) ≤ _
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    apply (div_le_iff₀ hDpos).mpr
    have hden := mul_le_mul_of_nonneg_left hD (a := (N:ℝ)/400) (by positivity)
    linarith only [hgeo, hpow, hden, hn]
  have hc : (∑ i : Fin L, (b i:ℂ)) = 1 := by exact_mod_cast hsum
  have expand : G t - 1 = ∑ i : Fin L, (b i:ℂ)*(e (Y i*t)-1) := by
    change (∑ i : Fin L, (b i:ℂ)*e (((2^(i.val+1):ℕ):ℝ)*t))-1 = _
    simp only [Y, Nat.cast_pow, Nat.cast_ofNat, mul_sub, mul_one, Finset.sum_sub_distrib, hc]
  rw [expand]
  calc
    _ ≤ ∑ i : Fin L, ‖(b i:ℂ)*(e (Y i*t)-1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin L, b i*(Y i/(N:ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb i)]
      exact mul_le_mul_of_nonneg_left (centerPhase _ _ _ (by dsimp [Y]; positivity) hn ht) (hb i)
    _ = (∑ i : Fin L, b i*Y i)/(N:ℝ) := by simp only [mul_div_assoc, Finset.sum_div]
    _ ≤ 1/400 := (div_le_iff₀ hn).mpr (by linarith only [hm])

private noncomputable def centerTone (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private theorem centerTone_phase (x : ℝ) :
    centerTone x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
  unfold centerTone
  congr 1
  push_cast
  ring

private theorem centerTone_add (x y : ℝ) :
    centerTone (x + y) = centerTone x * centerTone y := by
  unfold centerTone
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem centerArcGeometry (N : ℕ) (hN : 0 < N) (w : ℕ → ℝ)
    (hw : ∀ k ∈ Finset.Icc 1 N, 0 ≤ w k) (P : ℝ → ℂ) (hP : Continuous P)
    (hclose : ∀ t : ℝ, |t| ≤ 1 / (8 * (N : ℝ)) → ‖P t - 1‖ ≤ 1 / 16) :
    let A := ∑ k ∈ Finset.Icc 1 N, w k
    let S (t : ℝ) := ∑ k ∈ Finset.Icc 1 N, (w k : ℂ) * centerTone ((k : ℝ) * t)
    let J := ∫ t in (-(1 / (8 * (N : ℝ))))..(1 / (8 * (N : ℝ))),
      (S t ^ 2 * centerTone (-(N : ℝ) * t) * P t).re
    3 * A ^ 2 / (20 * (N : ℝ)) ≤ J ∧ J ≤ (17/16 : ℝ) * A ^ 2 / (4 * (N : ℝ)) := by
  intro A S J
  let R := 1 / (8 * (N : ℝ))
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let f (t : ℝ) := (S t ^ 2 * centerTone (-(N : ℝ) * t) * P t).re
  have hf : Continuous f := by dsimp [f, S, centerTone]; fun_prop
  have hsum (c : ℝ) :
      ∑ k ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 N, w k * w l * c = c * A ^ 2 := by
    simp only [A, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have point (t : ℝ) (ht : t ∈ Set.Icc (-R) R) : 3/5 * A^2 ≤ f t ∧ f t ≤ 17/16 * A^2 := by
    have ht' : |t| ≤ R := abs_le.mpr ht
    let D (k l : ℕ) := ((k : ℝ) + (l : ℝ) - (N : ℝ)) * t
    have hpair (k l : ℕ) (hk : k ∈ Finset.Icc 1 N) (hl : l ∈ Finset.Icc 1 N) :
        3/5 ≤ (centerTone (D k l) * P t).re ∧ (centerTone (D k l) * P t).re ≤ 17/16 := by
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hlN : (l : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hl).2
      have hkl : |(k : ℝ) + (l : ℝ) - (N : ℝ)| ≤ N := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l], by linarith⟩
      have hD : |D k l| ≤ 1/8 := by
        dsimp [D]
        rw [abs_mul]
        calc
          _ ≤ (N : ℝ) * R := mul_le_mul hkl ht' (abs_nonneg _) hN'.le
          _ = 1/8 := by dsimp [R]; field_simp
      have hangle : |2 * Real.pi * D k l| ≤ Real.pi/4 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
        nlinarith only [mul_le_mul_of_nonneg_left hD Real.pi_pos.le]
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi) hangle
      rw [Real.cos_abs, Real.cos_pi_div_four] at hcos
      have hsqrt : (4/3 : ℝ) ≤ Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hnorm : ‖centerTone (D k l)‖ = 1 := by
        rw [centerTone_phase, Complex.norm_exp_ofReal_mul_I]
      have hpert := (Complex.abs_re_le_norm (centerTone (D k l) * (P t - 1))).trans
        (show ‖centerTone (D k l) * (P t - 1)‖ ≤ 1/16 by
          rw [norm_mul, hnorm, one_mul]; exact hclose t ht')
      rw [mul_sub, mul_one, Complex.sub_re, centerTone_phase (D k l),
        Complex.exp_ofReal_mul_I_re] at hpert
      obtain ⟨hm, hp⟩ := abs_le.mp hpert
      rw [centerTone_phase]
      constructor <;> linarith [Real.cos_le_one (2 * Real.pi * D k l)]
    have hform : f t = ∑ k ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 N,
        w k * w l * (centerTone (D k l) * P t).re := by
      simp only [f, S, pow_two, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      have he : centerTone (D k l) = centerTone ((k:ℝ)*t) * centerTone ((l:ℝ)*t) *
          centerTone (-(N:ℝ)*t) := by
        rw [← centerTone_add, ← centerTone_add]
        congr 1
        dsimp [D]
        ring
      rw [he, ← Complex.re_ofReal_mul]
      congr 1
      push_cast
      ring
    rw [hform, ← hsum (3/5), ← hsum (17/16)]
    constructor
    · exact Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_left (hpair k l hk hl).1 (mul_nonneg (hw k hk) (hw l hl))
    · exact Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_left (hpair k l hk hl).2 (mul_nonneg (hw k hk) (hw l hl))
  have hab : -R ≤ R := by linarith
  have hlow := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (f := fun _ : ℝ => 3/5*A^2) intervalIntegrable_const (hf.intervalIntegrable _ _)
    (fun t ht => (point t ht).1)
  have hupp := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab (hf.intervalIntegrable _ _)
    (g := fun _ : ℝ => 17/16*A^2) intervalIntegrable_const (fun t ht => (point t ht).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow hupp
  change 3*A^2/(20*(N:ℝ)) ≤ (∫ t in (-R)..R, f t) ∧
    (∫ t in (-R)..R, f t) ≤ 17/16*A^2/(4*(N:ℝ))
  constructor
  · convert hlow using 1
    dsimp [R]
    field_simp
    <;> ring
  · convert hupp using 1
    dsimp [R]
    field_simp
    <;> ring

theorem centerFourierFloor : (∀ N : ℕ, (2^13-2)*2^61 + 4*10^18 < N → ∀ v : ℕ → ℝ, (∀ k ∈ Finset.Icc 1 N, 0 ≤ v k) →
      let L := Nat.log 2 (101*N/800)
      let w : ℕ → ℝ := fun m => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
      let e := fun u : ℝ => Complex.exp (2*(Real.pi:ℂ)*Complex.I*(u:ℂ))
      let S := fun t : ℝ => ∑ k ∈ Finset.Icc 1 N, (v k : ℂ) * e ((k:ℝ)*t)
      let G := fun t : ℝ => ∑ i : Fin L, ((w ((i:ℕ)+1) / ((L-2:ℕ):ℝ) : ℝ):ℂ) * e (((2^((i:ℕ)+1):ℕ):ℝ)*t)
      let F := fun (d : ℕ) (t : ℝ) => (S t^2 * e (-((N:ℝ)*t)) * (G t^(12-d) * ((G t-1/5)/(4/5))^d)).re
      let a := 1/(8*(N:ℝ))
      ∀ d : ℕ, 7 ≤ d → d ≤ 10 →
        3*(∑ k ∈ Finset.Icc 1 N, v k)^2/(20*(N:ℝ)) ≤ ∫ t in (-a)..a, F d t) := by
  intro N hN v hv L w e S G F a d _ hd
  let P := fun t : ℝ => G t^(12-d) * ((G t-1/5)/(4/5))^d
  have he : Continuous e := by dsimp [e]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hclose (t : ℝ) (ht : |t| ≤ 1/(8*(N:ℝ))) : ‖P t-1‖ ≤ 1/16 :=
    centerFejerShift N d t hN (by omega) ht
  have hlow := (centerArcGeometry N (by omega) v hv P hP hclose).1
  simpa only [centerTone, neg_mul, F, S, P, a, e] using hlow


theorem Conjectures.Cuts.Task13ce4b5b8c1650e808207014 : ∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     ∀ (x3 : ℕ → ℝ),       (∀ x4 ∈ Finset.Icc (1 : ℕ) x1, (0 : ℝ) ≤ x3 x4) →         have x5 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));         have x6 : ℕ → ℝ := fun (x6 : ℕ) => if x6 = (1 : ℕ) ∨ x6 = x5 then (1 / 3 : ℝ) else if x6 = (2 : ℕ) ∨ x6 + (1 : ℕ) = x5 then (2 / 3 : ℝ) else (1 : ℝ);         have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x7);         have x8 : ℝ → ℂ := fun (x8 : ℝ) => ∑ x9 ∈ Finset.Icc (1 : ℕ) x1, ↑(x3 x9) * x7 (↑x9 * x8);         have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 : Fin x5, ↑(x6 (↑x10 + (1 : ℕ)) / ↑(x5 - (2 : ℕ))) * x7 (↑((2 : ℕ) ^ (↑x10 + (1 : ℕ))) * x9);         have x10 : ℕ → ℝ → ℝ := fun (x10 : ℕ) (x11 : ℝ) => (x8 x11 ^ (2 : ℕ) * x7 (-(↑x1 * x11)) * (x9 x11 ^ ((12 : ℕ) - x10) * ((x9 x11 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x10)).re;         have x11 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x1);         ∀ (x12 : ℕ), (7 : ℕ) ≤ x12 → x12 ≤ (10 : ℕ) → (3 : ℝ) * (∑ x15 ∈ Finset.Icc (1 : ℕ) x1, x3 x15) ^ (2 : ℕ) / ((20 : ℝ) * ↑x1) ≤ ∫ (x15 : ℝ) in -x11..x11, x10 x12 x15 :=
  centerFourierFloor
