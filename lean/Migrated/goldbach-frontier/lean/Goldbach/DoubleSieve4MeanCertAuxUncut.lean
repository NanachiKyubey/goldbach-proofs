import Goldbach.DoubleSieve4MeanCertAuxMoment

/-! Double sieve 4, module C2: Lemma M1 for an uncut box `∏ [m_i/S, (m_i+1)/S]` inside
`Σ u ≤ 362/641` (`S = 641`, or `S = 2564` for the uncut sub-boxes of a cut box): `ds4Uncut f S ms`
brackets `∫ ds4F(1 - Σu) ∏ du_i/u_i`.

In unit coordinates the integral is `unest (ds4Clip (·/S)) (1/(m_i + v)) (S - Σ m)`.  Taylor at the
centre `s₀ = 1 - Σ (m_i + 1/2)/S` (the mesh node `ds4Node S ms`): `f(y/S) = f(s₀) + (y/S - s₀) f'(s₀) + E`,
`|E| ≤ 75 (y/S - s₀)²` (`residual_linear_error`); the affine part integrates exactly to
`f(s₀) ∏ L + f'(s₀) Z/S` (`unest_affine`, `Z = Σ ξ_j ∏_{i≠j} L_i`, `0 ≤ ξ_j ≤ ds4XHi m_j`), the remainder
to at most `75/S² · ∏ 1/m_i · k/12 = 150 k/(24 S² ∏ m_i)` (`unest_sq`).  The grid gives `f(s₀)` within
`ε` and `f'(s₀) = (f(s₀ - t) - f(s₀))/s₀` within `2ε/s₀`. -/

namespace Goldbach.DoubleSieve4MeanCert

open Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

section Leaf

open scoped Classical

/-- `ds4F` on the residual range `[278/641, 1]`, zero outside (a leaf). -/
def fT : ℝ → ℝ := (Icc residualLo 1).piecewise ds4F (fun _ => 0)

lemma fT_eq {y : ℝ} (hy : y ∈ Icc residualLo 1) : fT y = ds4F y := by
  unfold fT
  rw [Set.piecewise_eq_of_mem _ _ _ hy]

lemma fT_bound (h : ds_delay) (y : ℝ) : 0 ≤ fT y ∧ fT y ≤ 641/83 := by
  unfold fT
  by_cases hy : y ∈ Icc residualLo 1
  · rw [Set.piecewise_eq_of_mem _ _ _ hy]
    exact residual_density h hy
  · rw [Set.piecewise_eq_of_notMem _ _ _ hy]
    norm_num

lemma fT_LOK (h : ds_delay) : LOK fT := by
  refine ⟨ContinuousOn.measurable_piecewise (residual_continuous h) continuousOn_const
    measurableSet_Icc, fun _ _ => ⟨641/83, fun y _ => ?_⟩⟩
  obtain ⟨h0, h1⟩ := fT_bound h y
  rw [abs_of_nonneg h0]
  exact h1

lemma clip_eq_fT {y : ℝ} (hy : y ∈ Icc (279/641 : ℝ) 1) : ds4Clip y = fT y := by
  rw [ds4Clip, if_pos hy.1, fT_eq ⟨(by norm_num [residualLo] : residualLo ≤ 279/641).trans hy.1, hy.2⟩]

end Leaf

/-! ### The grid at a box centre -/

lemma node_facts (h : ds_delay) {f : ℕ → ℕ} (hf : ds4GridOK f) {i : ℕ} (hi1 : 21248 ≤ i)
    (hi2 : i ≤ 82048) :
    |ds4F ((i:ℝ)/82048) - ((ds4Gv f i : ℚ) : ℝ)| ≤ (ds4GridErr : ℝ) ∧
    |delaySlope ((i:ℝ)/82048) - (((ds4Gv f (i - 10624) - ds4Gv f i) * 82048 / i : ℚ) : ℝ)| ≤
      ((2 * ds4GridErr * 82048 / i : ℚ) : ℝ) ∧
    |delaySlope ((i:ℝ)/82048)| ≤
      ((|ds4Gv f (i - 10624) - ds4Gv f i| * 82048 / i + 2 * ds4GridErr * 82048 / i : ℚ) : ℝ) := by
  have h0 := grid_node h hf (by omega : 10624 ≤ i) hi2
  have h1 := grid_node h hf (by omega : 10624 ≤ i - 10624) (by omega : i - 10624 ≤ 82048)
  have hi0 : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hsub : ((i - 10624 : ℕ) : ℝ) / 82048 = (i:ℝ)/82048 - ds4Theta := by
    rw [Nat.cast_sub (by omega : 10624 ≤ i)]
    norm_num [ds4Theta]
    ring
  rw [hsub] at h1
  have hds : delaySlope ((i:ℝ)/82048) =
      (ds4F ((i:ℝ)/82048 - ds4Theta) - ds4F ((i:ℝ)/82048)) * (82048 / i) := by
    simp only [delaySlope]
    field_simp
  have hpos : (0:ℝ) < 82048 / i := by positivity
  have hc1 : (((ds4Gv f (i - 10624) - ds4Gv f i) * 82048 / i : ℚ) : ℝ) =
      (((ds4Gv f (i - 10624) : ℚ) : ℝ) - ((ds4Gv f i : ℚ) : ℝ)) * (82048 / i) := by
    push_cast; ring
  have hc2 : ((2 * ds4GridErr * 82048 / i : ℚ) : ℝ) = 2 * (ds4GridErr : ℝ) * (82048 / i) := by
    push_cast; ring
  have hc3 : ((|ds4Gv f (i - 10624) - ds4Gv f i| * 82048 / i + 2 * ds4GridErr * 82048 / i : ℚ) : ℝ) =
      (|((ds4Gv f (i - 10624) : ℚ) : ℝ) - ((ds4Gv f i : ℚ) : ℝ)| + 2 * (ds4GridErr : ℝ)) * (82048 / i) := by
    push_cast; ring
  have hab : |(ds4F ((i:ℝ)/82048 - ds4Theta) - ds4F ((i:ℝ)/82048)) -
      (((ds4Gv f (i - 10624) : ℚ) : ℝ) - ((ds4Gv f i : ℚ) : ℝ))| ≤ 2 * (ds4GridErr : ℝ) := by
    rw [show (ds4F ((i:ℝ)/82048 - ds4Theta) - ds4F ((i:ℝ)/82048)) -
      (((ds4Gv f (i - 10624) : ℚ) : ℝ) - ((ds4Gv f i : ℚ) : ℝ)) =
      (ds4F ((i:ℝ)/82048 - ds4Theta) - ((ds4Gv f (i - 10624) : ℚ) : ℝ)) -
      (ds4F ((i:ℝ)/82048) - ((ds4Gv f i : ℚ) : ℝ)) by ring]
    exact (abs_sub _ _).trans (by linarith only [h0, h1])
  refine ⟨h0, ?_, ?_⟩
  · rw [hds, hc1, hc2, ← sub_mul, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right hab hpos.le
  · rw [hds, hc3, abs_mul, abs_of_pos hpos]
    refine mul_le_mul_of_nonneg_right ?_ hpos.le
    have := abs_sub_abs_le_abs_sub (ds4F ((i:ℝ)/82048 - ds4Theta) - ds4F ((i:ℝ)/82048))
      (((ds4Gv f (i - 10624) : ℚ) : ℝ) - ((ds4Gv f i : ℚ) : ℝ))
    linarith only [this, hab]

/-! ### Weight comparisons -/

lemma forall₂_map_map {l : List ℕ} {F G : ℕ → ℝ → ℝ} {P : (ℝ → ℝ) → (ℝ → ℝ) → Prop}
    (h : ∀ x ∈ l, P (F x) (G x)) : List.Forall₂ P (l.map F) (l.map G) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    exact List.Forall₂.cons (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma cellW_abs_le {ms : List ℕ} (hms : ∀ m ∈ ms, 1 ≤ m) :
    List.Forall₂ (fun q q' => ∀ v ∈ Icc (0:ℝ) 1, |q v| ≤ q' v) (ms.map cellW)
      (ms.map fun m : ℕ => fun (_ : ℝ) => 1 / (m:ℝ)) :=
  forall₂_map_map fun m hm v hv => by
    rw [abs_of_pos (cellW_pos (hms m hm) hv)]
    exact cellW_le (hms m hm) hv

lemma consts_WOK (cs : List ℝ) : ∀ q ∈ cs.map (fun c => fun (_ : ℝ) => c), WOK q := by
  intro q hq
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hq
  exact WOK.const c

lemma prod_one_div (ms : List ℕ) : (ms.map fun m : ℕ => 1 / (m:ℝ)).prod = 1 / ((ms.prod : ℕ) : ℝ) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul]
    rw [one_div_mul_one_div]

/-! ### Lemma M1 in unit coordinates -/

/-- Second-order rule with exact factors: the nested integral of `fT(y/S)` over an uncut box. -/
lemma uncut_taylor (h : ds_delay) {S R : ℝ} (hS : 0 < S) {ms : List ℕ} (hms : ∀ m ∈ ms, 1 ≤ m)
    (hlo : residualLo ≤ (R - ms.length) / S) (hhi : R / S ≤ 1) :
    |unest (fun y => fT (y / S)) (ms.map cellW) R -
      (ds4F ((R - ms.length / 2) / S) * PL ms + delaySlope ((R - ms.length / 2) / S) / S * ZL ms)| ≤
      75 / S ^ 2 * (ms.map fun m : ℕ => 1 / (m:ℝ)).prod * (ms.length / 12) := by
  set k : ℝ := (ms.length : ℝ) with hk
  set s₀ := (R - k / 2) / S with hs₀
  set c₀ := ds4F s₀
  set d := delaySlope s₀
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hs₀mem : s₀ ∈ Icc residualLo 1 := by
    refine ⟨hlo.trans ?_, le_trans ?_ hhi⟩
    · rw [hs₀]; exact div_le_div_of_nonneg_right (by linarith) hS.le
    · rw [hs₀]; exact div_le_div_of_nonneg_right (by linarith) hS.le
  let A : ℝ → ℝ := fun y => d / S * y + (c₀ - s₀ * d)
  let E : ℝ → ℝ := fun y => fT (y / S) - A y
  have hA : LOK A := LOK.of_continuous (by fun_prop)
  have hE : LOK E := ((fT_LOK h).comp_div hS).sub hA
  have hW := cellW_list hms
  have hsplit : unest (fun y => fT (y / S)) (ms.map cellW) R =
      unest A (ms.map cellW) R + unest E (ms.map cellW) R := by
    rw [← unest_add hA hE _ hW]
    refine unest_congr _ _ fun y _ => ?_
    simp only [E]
    ring
  have hAval : unest A (ms.map cellW) R = c₀ * PL ms + d / S * ZL ms := by
    rw [unest_affine _ _ ms hms R, ZL_eq]
    have : R = S * s₀ + k / 2 := by rw [hs₀]; field_simp; ring
    rw [this]
    field_simp
    ring
  have hEbound : |unest E (ms.map cellW) R| ≤
      unest (fun y => 75 / S ^ 2 * (y - S * s₀) ^ 2) (ms.map fun m : ℕ => fun (_ : ℝ) => 1 / (m:ℝ)) R := by
    have hQ : LOK fun y => 75 / S ^ 2 * (y - S * s₀) ^ 2 := LOK.of_continuous (by fun_prop)
    have hcw : ∀ q ∈ ms.map (fun m : ℕ => fun (_ : ℝ) => 1 / (m:ℝ)), WOK q := by
      intro q hq
      obtain ⟨m, _, rfl⟩ := List.mem_map.1 hq
      exact WOK.const _
    refine unest_abs_le hE hQ hW hcw (cellW_abs_le hms) R fun y hy => ?_
    rw [List.length_map] at hy
    have hyS : y / S ∈ Icc residualLo 1 :=
      ⟨hlo.trans (div_le_div_of_nonneg_right hy.1 hS.le), (div_le_div_of_nonneg_right hy.2 hS.le).trans hhi⟩
    have ht := residual_linear_error h hs₀mem hyS
    simp only [E, A]
    rw [fT_eq hyS]
    have heq : ds4F (y / S) - (d / S * y + (c₀ - s₀ * d)) = ds4F (y / S) - ds4F s₀ - (y / S - s₀) * d := by
      ring
    have hsq : 75 * (y / S - s₀) ^ 2 = 75 / S ^ 2 * (y - S * s₀) ^ 2 := by field_simp
    rw [heq]
    linarith only [ht, hsq]
  have hQval : unest (fun y => 75 / S ^ 2 * (y - S * s₀) ^ 2) (ms.map fun m : ℕ => fun (_ : ℝ) => 1 / (m:ℝ)) R =
      75 / S ^ 2 * (ms.map fun m : ℕ => 1 / (m:ℝ)).prod * (k / 12) := by
    have hmm : (ms.map fun m : ℕ => fun (_ : ℝ) => 1 / (m:ℝ)) =
        (ms.map fun m : ℕ => 1 / (m:ℝ)).map (fun c => fun (_ : ℝ) => c) := by
      rw [List.map_map]; rfl
    rw [hmm, unest_consts, unest_const_mul, unest_sq, List.length_map]
    have : R - S * s₀ - k / 2 = 0 := by rw [hs₀]; field_simp; ring
    rw [this]
    ring
  rw [hsplit, hAval]
  calc |c₀ * PL ms + d / S * ZL ms + unest E (ms.map cellW) R - (c₀ * PL ms + d / S * ZL ms)|
      = |unest E (ms.map cellW) R| := by ring_nf
    _ ≤ _ := hEbound.trans_eq hQval

/-! ### Lemma M1 with the frozen bounds -/

lemma sum_ge_length {a : ℕ} : ∀ {ms : List ℕ}, (∀ m ∈ ms, a ≤ m) → a * ms.length ≤ ms.sum
  | [], _ => by simp
  | m :: ms, h => by
    have h1 := h m (by simp)
    have h2 := sum_ge_length (ms := ms) fun m' hm' => h m' (by simp [hm'])
    simp only [List.length_cons, List.sum_cons]
    nlinarith

lemma node_cast {S : ℕ} (hS : S = 641 ∨ S = 2564) {ms : List ℕ}
    (h2 : 2 * ms.sum + ms.length ≤ 2 * S) :
    ((ds4Node S ms : ℕ) : ℝ) / 82048 = ((S:ℝ) - ms.sum - ms.length / 2) / S := by
  rcases hS with rfl | rfl
  · have e : ds4Node 641 ms = (1282 - 2 * ms.sum - ms.length) * 64 := by simp [ds4Node]
    rw [e, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · have e : ds4Node 2564 ms = (5128 - 2 * ms.sum - ms.length) * 16 := by simp [ds4Node]
    rw [e, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

lemma sum_div_S (S : ℚ) (hS : S ≠ 0) (ms : List ℕ) :
    (ms.map fun m => ds4XHi m / (S * ds4LogHi m)).sum = (ms.map fun m => ds4XHi m / ds4LogHi m).sum / S := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have := LogHi_pos m
    field_simp

private lemma combine_lower {I c₀ d PL ZL S E₀ fv ε plo fp sx rem : ℝ}
    (hI : |I - (c₀ * PL + d / S * ZL)| ≤ E₀) (hc : |c₀ - fv| ≤ ε) (hc0 : 0 ≤ c₀) (hd : |d| ≤ fp)
    (hplo : plo ≤ PL) (hplo0 : 0 ≤ plo) (hZ0 : 0 ≤ ZL) (hZ : ZL / S ≤ sx) (hS : 0 < S)
    (hrem : E₀ ≤ rem) : (fv - ε) * plo - fp * sx - rem ≤ I := by
  have h1 : (fv - ε) * plo ≤ c₀ * PL := by
    rcases le_total 0 (fv - ε) with hp | hp
    · have : fv - ε ≤ c₀ := by linarith [(abs_le.1 hc).1]
      exact (mul_le_mul_of_nonneg_left hplo hp).trans (mul_le_mul_of_nonneg_right this (hplo0.trans hplo))
    · exact (mul_nonpos_of_nonpos_of_nonneg hp hplo0).trans (mul_nonneg hc0 (hplo0.trans hplo))
  have h2 : -(fp * sx) ≤ d / S * ZL := by
    have hfp : 0 ≤ fp := (abs_nonneg _).trans hd
    have : |d / S * ZL| ≤ fp * sx := by
      rw [abs_mul, abs_div, abs_of_pos hS, abs_of_nonneg hZ0, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul hd hZ (div_nonneg hZ0 hS.le) hfp
    linarith [(abs_le.1 this).1]
  linarith [(abs_le.1 hI).1]

private lemma combine_upper {I c₀ d PL ZL S E₀ fv ε phi fp sx rem : ℝ}
    (hI : |I - (c₀ * PL + d / S * ZL)| ≤ E₀) (hc : |c₀ - fv| ≤ ε) (hc0 : 0 ≤ c₀) (hd : |d| ≤ fp)
    (hphi : PL ≤ phi) (hPL : 0 ≤ PL) (hZ0 : 0 ≤ ZL) (hZ : ZL / S ≤ sx) (hS : 0 < S)
    (hrem : E₀ ≤ rem) : I ≤ (fv + ε) * phi + fp * sx + rem := by
  have h1 : c₀ * PL ≤ (fv + ε) * phi := by
    have : c₀ ≤ fv + ε := by linarith [(abs_le.1 hc).2]
    exact (mul_le_mul_of_nonneg_left hphi hc0).trans (mul_le_mul_of_nonneg_right this (hPL.trans hphi))
  have h2 : d / S * ZL ≤ fp * sx := by
    have hfp : 0 ≤ fp := (abs_nonneg _).trans hd
    have : |d / S * ZL| ≤ fp * sx := by
      rw [abs_mul, abs_div, abs_of_pos hS, abs_of_nonneg hZ0, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul hd hZ (div_nonneg hZ0 hS.le) hfp
    linarith [(abs_le.1 this).2]
  linarith [(abs_le.1 hI).2]

/-- Lemma M1 with the frozen rational bounds `ds4Uncut` (`S = 641` or `2564`). -/
lemma uncut_bounds (h : ds_delay) {f : ℕ → ℕ} (hf : ds4GridOK f) {S : ℕ} (hS : S = 641 ∨ S = 2564)
    {ms : List ℕ} (hk : 1 ≤ ms.length) (hms : ∀ m ∈ ms, 83 ≤ m)
    (hun : 641 * (ms.sum + ms.length) ≤ 362 * S) :
    (((ds4Uncut f S ms).1 : ℚ) : ℝ) ≤ unest (fun y => fT (y / S)) (ms.map cellW) ((S:ℝ) - ms.sum) ∧
    unest (fun y => fT (y / S)) (ms.map cellW) ((S:ℝ) - ms.sum) ≤ (((ds4Uncut f S ms).2 : ℚ) : ℝ) := by
  have hms1 : ∀ m ∈ ms, 1 ≤ m := fun m hm => le_trans (by norm_num) (hms m hm)
  have hS0 : (0:ℝ) < S := by rcases hS with rfl | rfl <;> norm_num
  have hS0' : (S:ℚ) ≠ 0 := by rcases hS with rfl | rfl <;> norm_num
  have hsum := sum_ge_length hms
  have hi : 21248 ≤ ds4Node S ms ∧ ds4Node S ms ≤ 82048 := by
    rcases hS with rfl | rfl <;> simp only [ds4Node] <;> omega
  have h2 : 2 * ms.sum + ms.length ≤ 2 * S := by rcases hS with rfl | rfl <;> omega
  have hnode := node_cast hS h2
  obtain ⟨hn0, -, hn2⟩ := node_facts h hf hi.1 hi.2
  rw [hnode] at hn0 hn2
  have hlo : residualLo ≤ ((S:ℝ) - ms.sum - ms.length) / S := by
    rw [le_div_iff₀ hS0]
    have : (641:ℝ) * (ms.sum + ms.length) ≤ 362 * S := by exact_mod_cast hun
    show (278/641 : ℝ) * S ≤ (S:ℝ) - ms.sum - ms.length
    linarith
  have hhi : ((S:ℝ) - ms.sum) / S ≤ 1 := by
    rw [div_le_one hS0]
    have : (0:ℝ) ≤ ms.sum := Nat.cast_nonneg _
    linarith
  have ht := uncut_taylor h hS0 hms1 hlo hhi
  rw [show ((S:ℝ) - ms.sum - ms.length / 2) = (S:ℝ) - ms.sum - (ms.length:ℝ) / 2 from rfl] at hn0 hn2
  obtain ⟨hplo, hphi, hPL⟩ := PL_bounds ms hms1
  obtain ⟨hZ0, hZ1⟩ := ZL_bounds ms hms1
  have hk0 : (0:ℝ) ≤ ms.length := Nat.cast_nonneg _
  have e1 : ((S:ℝ) - ms.sum - ms.length) / S ≤ ((S:ℝ) - ms.sum - (ms.length:ℝ)/2) / S :=
    div_le_div_of_nonneg_right (by linarith) hS0.le
  have e2 : ((S:ℝ) - ms.sum - (ms.length:ℝ)/2) / S ≤ ((S:ℝ) - ms.sum) / S :=
    div_le_div_of_nonneg_right (by linarith) hS0.le
  have hc0 := (residual_density h ⟨hlo.trans e1, e2.trans hhi⟩).1
  have hsx : ZL ms / S ≤ ((((ms.map ds4LogHi).prod * (ms.map fun m => ds4XHi m / (S * ds4LogHi m)).sum) : ℚ) : ℝ) := by
    rw [sum_div_S _ hS0' ms, mul_div_assoc', Rat.cast_div, Rat.cast_natCast]
    exact div_le_div_of_nonneg_right hZ1 hS0.le
  have hrem : 75 / (S:ℝ) ^ 2 * (ms.map fun m : ℕ => 1 / (m:ℝ)).prod * ((ms.length:ℝ) / 12) ≤
      ((ds4SupF2 * (ms.length : ℚ) / (24 * (S:ℚ) ^ 2 * (ms.prod : ℚ)) : ℚ) : ℝ) := by
    rw [prod_one_div]
    have hp : (0:ℝ) < (ms.prod : ℕ) := by
      exact_mod_cast List.prod_pos fun m hm => by have := hms1 m hm; omega
    have e : ((ds4SupF2 * (ms.length : ℚ) / (24 * (S:ℚ) ^ 2 * (ms.prod : ℚ)) : ℚ) : ℝ) =
        150 * (ms.length : ℝ) / (24 * (S:ℝ) ^ 2 * ((ms.prod : ℕ) : ℝ)) := by
      rw [ds4SupF2]
      simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    rw [e]
    apply le_of_eq
    field_simp
    ring
  have hplo0 : (0:ℝ) ≤ (((ms.map ds4LogLo).prod : ℚ) : ℝ) := by
    have : (0:ℚ) ≤ (ms.map ds4LogLo).prod := List.prod_nonneg fun x hx => by
      obtain ⟨m', _, rfl⟩ := List.mem_map.1 hx
      simp only [ds4LogLo]; positivity
    exact_mod_cast this
  constructor
  · have e : (((ds4Uncut f S ms).1 : ℚ) : ℝ) =
        (((ds4Gv f (ds4Node S ms) : ℚ) : ℝ) - (ds4GridErr : ℝ)) * (((ms.map ds4LogLo).prod : ℚ) : ℝ) -
        ((|ds4Gv f (ds4Node S ms - 10624) - ds4Gv f (ds4Node S ms)| * 82048 / (ds4Node S ms) +
          2 * ds4GridErr * 82048 / (ds4Node S ms) : ℚ) : ℝ) *
        ((((ms.map ds4LogHi).prod * (ms.map fun m => ds4XHi m / (S * ds4LogHi m)).sum) : ℚ) : ℝ) -
        ((ds4SupF2 * (ms.length : ℚ) / (24 * (S:ℚ) ^ 2 * (ms.prod : ℚ)) : ℚ) : ℝ) := by
      simp only [ds4Uncut]
      push_cast
      ring
    rw [e]
    exact combine_lower ht hn0 hc0 hn2 hplo hplo0 hZ0 hsx hS0 hrem
  · have e : (((ds4Uncut f S ms).2 : ℚ) : ℝ) =
        (((ds4Gv f (ds4Node S ms) : ℚ) : ℝ) + (ds4GridErr : ℝ)) * (((ms.map ds4LogHi).prod : ℚ) : ℝ) +
        ((|ds4Gv f (ds4Node S ms - 10624) - ds4Gv f (ds4Node S ms)| * 82048 / (ds4Node S ms) +
          2 * ds4GridErr * 82048 / (ds4Node S ms) : ℚ) : ℝ) *
        ((((ms.map ds4LogHi).prod * (ms.map fun m => ds4XHi m / (S * ds4LogHi m)).sum) : ℚ) : ℝ) +
        ((ds4SupF2 * (ms.length : ℚ) / (24 * (S:ℚ) ^ 2 * (ms.prod : ℚ)) : ℚ) : ℝ) := by
      simp only [ds4Uncut]
      push_cast
      ring
    rw [e]
    exact combine_upper ht hn0 hc0 hn2 hphi hPL.le hZ0 hsx hS0 hrem

end

end Goldbach.DoubleSieve4MeanCert
