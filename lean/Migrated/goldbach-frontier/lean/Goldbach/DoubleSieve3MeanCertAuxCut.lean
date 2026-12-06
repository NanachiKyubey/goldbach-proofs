import Goldbach.DoubleSieve3MeanCertAuxUncut

/-! Double sieve 3, module C2: Lemma M2 for a cut sub-box (`Σ m_i < 1184 < Σ m_i + k` at
scale `2096`; the clipped part is `{v ∈ [0,1]^k : Σ v ≤ m}` in unit coordinates).

The weights `1/(m_i + v)` are expanded at the centre `v = 1/2`: `1/(m+v) = γ - γ² (v - 1/2) + ρ`,
`γ = 1/(m + 1/2)`, `0 ≤ ρ ≤ 1/(4m³)`, `|1/(m+v) - γ| ≤ 1/(2m²)`.  By induction over the cells, for every
leaf `Λ` (with `Γ = ∏ γ_i`, `Pp = ∏ 1/m_i`, `σ₁ = Σ 1/m_i`, `σ₂ = Σ 1/m_i²`):

* (A0) `|∫ Λ ∏ w| ≤ Pp ∫ |Λ|`;
* (A1) `|∫ Λ ∏ w - Γ ∫ Λ| ≤ (1/2) Pp σ₁ ∫ |Λ|`;
* (A2) `|∫ Λ ∏ w - Γ ∫ Λ + Γ (Σ γ_i) J| ≤ (1/8) Pp (σ₁² + σ₂) ∫ |Λ|`, `J = ∫ (v₁ - 1/2) Λ` (every position
  gives the same moment: swap lemma).

These are the three error terms `F₀(σ₁² + σ₂)`, `2kF₁σ₁`, `k²F₂` of the frozen `ds3Cut` remainder after the
Taylor expansion `f(y/S) = f(s₀) + (y/S - s₀) f'(s₀) + E` of the leaf. -/

namespace Goldbach.DoubleSieve3MeanCert

open Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

/-! ### The centre expansion of one weight -/

def gam (m : ℕ) : ℝ := 1 / ((m:ℝ) + 1/2)

lemma gam_pos (m : ℕ) : 0 < gam m := by unfold gam; positivity

lemma gam_le {m : ℕ} (hm : 1 ≤ m) : gam m ≤ 1 / (m:ℝ) := by
  have : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma cellW_sub_gam {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    |cellW m v - gam m| ≤ 1 / (2 * (m:ℝ) ^ 2) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0:ℝ) < (m:ℝ) + v := by linarith [hv.1]
  have hc : (0:ℝ) < (m:ℝ) + 1/2 := by linarith
  have heq : cellW m v - gam m = (1/2 - v) / (((m:ℝ) + v) * ((m:ℝ) + 1/2)) := by
    simp only [cellW, gam]; field_simp; ring
  rw [heq, abs_div, abs_of_pos (mul_pos hpos hc), div_le_div_iff₀ (mul_pos hpos hc) (by positivity)]
  have h1 : |1/2 - v| ≤ 1/2 := abs_le.2 ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h2 : (m:ℝ) ^ 2 ≤ ((m:ℝ) + v) * ((m:ℝ) + 1/2) := by nlinarith [hv.1]
  nlinarith [abs_nonneg (1/2 - v)]

/-- The second-order remainder of one weight. -/
def rho (m : ℕ) (v : ℝ) : ℝ := cellW m v - gam m + gam m ^ 2 * (v - 1/2)

lemma rho_bounds {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ rho m v ∧ rho m v ≤ 1 / (4 * (m:ℝ) ^ 3) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0:ℝ) < (m:ℝ) + v := by linarith [hv.1]
  have hc : (0:ℝ) < (m:ℝ) + 1/2 := by linarith
  have heq : rho m v = (v - 1/2) ^ 2 / (((m:ℝ) + 1/2) ^ 2 * ((m:ℝ) + v)) := by
    simp only [rho, cellW, gam]; field_simp; ring
  rw [heq]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (v - 1/2) ^ 2 ≤ 1/4 := by nlinarith [hv.1, hv.2]
  have h2 : (m:ℝ) ^ 3 ≤ ((m:ℝ) + 1/2) ^ 2 * ((m:ℝ) + v) := by nlinarith [hv.1]
  have h3 : (v - 1/2) ^ 2 * (4 * (m:ℝ) ^ 3) ≤ (1/4) * (4 * (m:ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

lemma rho_meas (m : ℕ) : Measurable (rho m) :=
  ((cellW_meas m).sub measurable_const).add (measurable_const.mul (measurable_id.sub measurable_const))

/-! ### Products and sums over the cells -/

def Gam (ms : List ℕ) : ℝ := (ms.map gam).prod
def Pinv (ms : List ℕ) : ℝ := (ms.map fun m : ℕ => 1 / (m:ℝ)).prod
def sa (ms : List ℕ) : ℝ := (ms.map fun m : ℕ => 1 / (m:ℝ)).sum
def sa2 (ms : List ℕ) : ℝ := (ms.map fun m : ℕ => 1 / (m:ℝ) ^ 2).sum
def sg (ms : List ℕ) : ℝ := (ms.map gam).sum

lemma Gam_cons (m : ℕ) (ms : List ℕ) : Gam (m :: ms) = gam m * Gam ms := by simp [Gam]
lemma Pinv_cons (m : ℕ) (ms : List ℕ) : Pinv (m :: ms) = 1 / (m:ℝ) * Pinv ms := by simp [Pinv]
lemma sa_cons (m : ℕ) (ms : List ℕ) : sa (m :: ms) = 1 / (m:ℝ) + sa ms := by simp [sa]
lemma sa2_cons (m : ℕ) (ms : List ℕ) : sa2 (m :: ms) = 1 / (m:ℝ) ^ 2 + sa2 ms := by simp [sa2]
lemma sg_cons (m : ℕ) (ms : List ℕ) : sg (m :: ms) = gam m + sg ms := by simp [sg]

lemma Gam_bounds {ms : List ℕ} (hms : ∀ m ∈ ms, 1 ≤ m) : 0 < Gam ms ∧ Gam ms ≤ Pinv ms := by
  induction ms with
  | nil => simp [Gam, Pinv]
  | cons m ms ih =>
    obtain ⟨h1, h2⟩ := ih fun m' h => hms m' (by simp [h])
    have hm := hms m (by simp)
    have hg := gam_pos m
    simp only [Gam, Pinv, List.map_cons, List.prod_cons] at h1 h2 ⊢
    exact ⟨mul_pos hg h1, mul_le_mul (gam_le hm) h2 h1.le (hg.le.trans (gam_le hm))⟩

lemma Pinv_pos (ms : List ℕ) (hms : ∀ m ∈ ms, 1 ≤ m) : 0 < Pinv ms :=
  (Gam_bounds hms).1.trans_le (Gam_bounds hms).2

lemma sg_le {ms : List ℕ} (hms : ∀ m ∈ ms, 1 ≤ m) : sg ms ≤ sa ms := by
  induction ms with
  | nil => simp [sg, sa]
  | cons m ms ih =>
    have h := ih fun m' h => hms m' (by simp [h])
    simp only [sg, sa, List.map_cons, List.sum_cons] at h ⊢
    exact add_le_add (gam_le (hms m (by simp))) h

lemma sa_nonneg (ms : List ℕ) : 0 ≤ sa ms := by
  unfold sa
  exact List.sum_nonneg fun x hx => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
    positivity

lemma sa2_nonneg (ms : List ℕ) : 0 ≤ sa2 ms := by
  unfold sa2
  exact List.sum_nonneg fun x hx => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
    positivity

lemma sg_nonneg (ms : List ℕ) : 0 ≤ sg ms := by
  unfold sg
  exact List.sum_nonneg fun x hx => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
    exact (gam_pos m).le

/-! ### Generic one-level estimates -/

lemma int_abs_le {g G : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hG : IntervalIntegrable G volume 0 1) (h : ∀ v ∈ Icc (0:ℝ) 1, |g v| ≤ G v) :
    |∫ v in (0:ℝ)..1, g v| ≤ ∫ v in (0:ℝ)..1, G v :=
  (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hg.abs hG h)

/-- `|∫ Λ| ≤ ∫ |Λ|` for unit weights. -/
lemma unest_abs_ones {Λ : ℝ → ℝ} (hΛ : LOK Λ) (k : ℕ) (r : ℝ) :
    |unest Λ (ones k) r| ≤ unest (fun y => |Λ y|) (ones k) r :=
  unest_abs_le hΛ hΛ.abs (ones_WOK k) (ones_WOK k)
    (List.forall₂_same.2 fun q hq v _ => by
      rw [ones, List.mem_replicate] at hq
      rw [hq.2]; simp [one]) r (fun y _ => le_rfl)

/-- (A0) The weights `1/(m_i+v) ≤ 1/m_i`. -/
lemma cut_A0 {Λ : ℝ → ℝ} (hΛ : LOK Λ) {ms : List ℕ} (hms : ∀ m ∈ ms, 1 ≤ m) (r : ℝ) :
    |unest Λ (ms.map cellW) r| ≤ Pinv ms * unest (fun y => |Λ y|) (ones ms.length) r := by
  have hcw : ∀ q ∈ ms.map (fun m : ℕ => fun (_ : ℝ) => 1 / (m:ℝ)), WOK q := by
    intro q hq
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hq
    exact WOK.const _
  have h := unest_abs_le hΛ hΛ.abs (cellW_list hms) hcw (cellW_abs_le hms) r (fun y _ => le_rfl)
  have hmm : (ms.map fun m : ℕ => fun (_ : ℝ) => 1 / (m:ℝ)) =
      (ms.map fun m : ℕ => 1 / (m:ℝ)).map (fun c => fun (_ : ℝ) => c) := by
    rw [List.map_map]; rfl
  rw [hmm, unest_consts, List.length_map] at h
  exact h

lemma WOK.lin {q : ℝ → ℝ} (hq : WOK q) (a b : ℝ) : WOK fun v => a * q v + b := by
  obtain ⟨C, hC⟩ := hq.bdd
  refine ⟨(measurable_const.mul hq.meas).add measurable_const, |a| * C + |b|, fun v hv => ?_⟩
  calc |a * q v + b| ≤ |a * q v| + |b| := abs_add_le _ _
    _ ≤ |a| * C + |b| := by rw [abs_mul]; gcongr; exact hC v hv

lemma rho_WOK {m : ℕ} (hm : 1 ≤ m) : WOK (rho m) := by
  refine ⟨rho_meas m, 1 / (4 * (m:ℝ) ^ 3), fun v hv => ?_⟩
  obtain ⟨h0, h1⟩ := rho_bounds hm hv
  rw [abs_of_nonneg h0]; exact h1

lemma ctr_abs_le (k : ℕ) {Λ : ℝ → ℝ} (hΛ : LOK Λ) (r : ℝ) :
    |unest Λ (ctr :: ones k) r| ≤ 1/2 * unest (fun y => |Λ y|) (ones (k + 1)) r := by
  have hw : ∀ q ∈ (fun (_ : ℝ) => (1/2 : ℝ)) :: ones k, WOK q := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact WOK.const _
    · exact ones_WOK k q hq
  have hc : ∀ q ∈ ctr :: ones k, WOK q := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ctr_WOK
    · exact ones_WOK k q hq
  have hle : List.Forall₂ (fun q q' => ∀ v ∈ Icc (0:ℝ) 1, |q v| ≤ q' v) (ctr :: ones k)
      ((fun (_ : ℝ) => (1/2 : ℝ)) :: ones k) := by
    refine List.Forall₂.cons (fun v hv => ?_) (List.forall₂_same.2 fun q hq v _ => ?_)
    · simp only [ctr]; exact abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · rw [ones, List.mem_replicate] at hq
      rw [hq.2]; simp [one]
  refine (unest_abs_le hΛ hΛ.abs hc hw hle r (fun y _ => le_rfl)).trans_eq ?_
  rw [unest_cons, ones_succ, unest_one_cons, intervalIntegral.integral_const_mul]

/-- (A1) First-order expansion of the weights. -/
lemma cut_A1 {Λ : ℝ → ℝ} (hΛ : LOK Λ) {ms : List ℕ} (hms : ∀ m ∈ ms, 1 ≤ m) (r : ℝ) :
    |unest Λ (ms.map cellW) r - Gam ms * unest Λ (ones ms.length) r| ≤
      1/2 * Pinv ms * sa ms * unest (fun y => |Λ y|) (ones ms.length) r := by
  induction ms generalizing r with
  | nil => simp [Gam, Pinv, sa, ones]
  | cons m ms ih =>
    have hm := hms m (by simp)
    have hms' : ∀ m' ∈ ms, 1 ≤ m' := fun m' h => hms m' (by simp [h])
    have hN : LOK (unest Λ (ms.map cellW)) := unest_LOK hΛ (cellW_list hms')
    have hA : LOK (unest Λ (ones ms.length)) := unest_LOK hΛ (ones_WOK _)
    have hB : LOK (unest (fun y => |Λ y|) (ones ms.length)) := unest_LOK hΛ.abs (ones_WOK _)
    obtain ⟨hG0, hGP⟩ := Gam_bounds hms'
    have hP0 := Pinv_pos ms hms'
    have hsa := sa_nonneg ms
    set G := Gam ms
    set g := gam m
    have i1 := iint_mul (cellW_WOK hm) (hN.sub ((LOK.const G).mul hA)) r
    have i2 := iint_mul ((cellW_WOK hm).lin G (-(G * g))) hA r
    have iN := iint_mul (cellW_WOK hm) hN r
    have iA := iint_shift hA r
    have e1 : unest Λ ((m :: ms).map cellW) r - Gam (m :: ms) * unest Λ (ones (m :: ms).length) r =
        ∫ v in (0:ℝ)..1, (cellW m v * (unest Λ (ms.map cellW) (r - v) - G * unest Λ (ones ms.length) (r - v)) +
          (G * cellW m v + -(G * g)) * unest Λ (ones ms.length) (r - v)) := by
      rw [List.map_cons, unest_cons, List.length_cons, ones_succ, unest_one_cons,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub iN (iA.const_mul _)]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [Gam_cons]
      ring
    have e2 : unest (fun y => |Λ y|) (ones (m :: ms).length) r =
        ∫ v in (0:ℝ)..1, unest (fun y => |Λ y|) (ones ms.length) (r - v) := by
      rw [List.length_cons, ones_succ, unest_one_cons]
    have hc : 1/2 * Pinv (m :: ms) * sa (m :: ms) =
        1/2 * Pinv ms * sa ms * (1 / (m:ℝ)) + Pinv ms * (1 / (2 * (m:ℝ) ^ 2)) := by
      rw [Pinv_cons, sa_cons]
      have : (0:ℝ) < m := by exact_mod_cast hm
      field_simp
      ring
    rw [e1, e2, hc, ← intervalIntegral.integral_const_mul]
    refine int_abs_le (i1.add i2) ((iint_shift hB r).const_mul _) fun v hv => ?_
    have h1 := ih hms' (r - v)
    have h2 := unest_abs_ones hΛ ms.length (r - v)
    have h3 := cellW_sub_gam hm hv
    have hw0 := (cellW_pos hm hv).le
    have hw1 := cellW_le hm hv
    have hB0 : 0 ≤ unest (fun y => |Λ y|) (ones ms.length) (r - v) := (abs_nonneg _).trans h2
    have hlin : G * cellW m v + -(G * g) = G * (cellW m v - g) := by ring
    rw [hlin]
    calc |cellW m v * (unest Λ (ms.map cellW) (r - v) - G * unest Λ (ones ms.length) (r - v)) +
          G * (cellW m v - g) * unest Λ (ones ms.length) (r - v)|
        ≤ cellW m v * |unest Λ (ms.map cellW) (r - v) - G * unest Λ (ones ms.length) (r - v)| +
          G * |cellW m v - g| * |unest Λ (ones ms.length) (r - v)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_pos hG0]
      _ ≤ (1 / (m:ℝ)) * (1/2 * Pinv ms * sa ms * unest (fun y => |Λ y|) (ones ms.length) (r - v)) +
          Pinv ms * (1 / (2 * (m:ℝ) ^ 2)) * unest (fun y => |Λ y|) (ones ms.length) (r - v) := by
          gcongr
      _ = _ := by ring

private lemma int_comb3 {a b c : ℝ → ℝ} (ha : IntervalIntegrable a volume 0 1)
    (hb : IntervalIntegrable b volume 0 1) (hc : IntervalIntegrable c volume 0 1) (c₁ c₂ : ℝ) :
    (∫ v in (0:ℝ)..1, a v) - c₁ * (∫ v in (0:ℝ)..1, b v) + c₂ * (∫ v in (0:ℝ)..1, c v) =
      ∫ v in (0:ℝ)..1, (a v - c₁ * b v + c₂ * c v) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ha (hb.const_mul _),
    ← intervalIntegral.integral_add (ha.sub (hb.const_mul _)) (hc.const_mul _)]

private lemma int_comb4 {a b c d : ℝ → ℝ} (ha : IntervalIntegrable a volume 0 1)
    (hb : IntervalIntegrable b volume 0 1) (hc : IntervalIntegrable c volume 0 1)
    (hd : IntervalIntegrable d volume 0 1) (c₁ c₂ c₃ : ℝ) :
    (∫ v in (0:ℝ)..1, a v) - c₁ * (∫ v in (0:ℝ)..1, b v) + c₂ * (∫ v in (0:ℝ)..1, c v) +
      c₃ * (∫ v in (0:ℝ)..1, d v) = ∫ v in (0:ℝ)..1, (a v - c₁ * b v + c₂ * c v + c₃ * d v) := by
  rw [int_comb3 ha hb hc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (((ha.sub (hb.const_mul _)).add (hc.const_mul _))) (hd.const_mul _)]

/-- (A2) Second-order expansion of the weights (at least one cell). -/
lemma cut_A2 {Λ : ℝ → ℝ} (hΛ : LOK Λ) (ms : List ℕ) (m : ℕ) (hms : ∀ x ∈ m :: ms, 1 ≤ x) (r : ℝ) :
    |unest Λ ((m :: ms).map cellW) r - Gam (m :: ms) * unest Λ (ones (ms.length + 1)) r +
        Gam (m :: ms) * sg (m :: ms) * unest Λ (ctr :: ones ms.length) r| ≤
      1/8 * Pinv (m :: ms) * (sa (m :: ms) ^ 2 + sa2 (m :: ms)) *
        unest (fun y => |Λ y|) (ones (ms.length + 1)) r := by
  induction ms generalizing m r with
  | nil =>
    have hm := hms m (by simp)
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    simp only [List.map_cons, List.map_nil, List.length_nil, Nat.zero_add, ones_succ, Gam_cons, sg_cons,
      Pinv_cons, sa_cons, sa2_cons]
    simp only [unest_cons, ones, List.replicate_zero, unest_nil, Gam, sg, Pinv, sa, sa2,
      List.map_nil, List.prod_nil, List.sum_nil, mul_one, add_zero, one, one_mul]
    have i1 := iint_mul (cellW_WOK hm) hΛ r
    have i2 := iint_shift hΛ r
    have i3 := iint_mul ctr_WOK hΛ r
    rw [show gam m * gam m * ∫ v in (0:ℝ)..1, ctr v * Λ (r - v) =
      (gam m * gam m) * ∫ v in (0:ℝ)..1, ctr v * Λ (r - v) from rfl, int_comb3 i1 i2 i3,
      ← intervalIntegral.integral_const_mul]
    refine int_abs_le (by
      refine (i1.sub (i2.const_mul _)).add (i3.const_mul _)) ((iint_shift hΛ.abs r).const_mul _)
      fun v hv => ?_
    obtain ⟨hρ0, hρ1⟩ := rho_bounds hm hv
    have heq : cellW m v * Λ (r - v) - gam m * Λ (r - v) + gam m * gam m * (ctr v * Λ (r - v)) =
        rho m v * Λ (r - v) := by simp only [rho, ctr]; ring
    rw [heq, abs_mul, abs_of_nonneg hρ0]
    have hc : 1/8 * (1 / (m:ℝ)) * ((1 / (m:ℝ)) ^ 2 + 1 / (m:ℝ) ^ 2) = 1 / (4 * (m:ℝ) ^ 3) := by
      field_simp; ring
    rw [hc]
    exact mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)
  | cons m' ms ih =>
    have hm := hms m (by simp)
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have hms' : ∀ x ∈ m' :: ms, 1 ≤ x := fun x h => hms x (by simp [h])
    set L := ms.length
    have hN : LOK (unest Λ ((m' :: ms).map cellW)) := unest_LOK hΛ (cellW_list hms')
    have hA : LOK (unest Λ (ones (L + 1))) := unest_LOK hΛ (ones_WOK _)
    have hctr : ∀ q ∈ ctr :: ones L, WOK q := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ctr_WOK
      · exact ones_WOK L q hq
    have hJ : LOK (unest Λ (ctr :: ones L)) := unest_LOK hΛ hctr
    have hB : LOK (unest (fun y => |Λ y|) (ones (L + 1))) := unest_LOK hΛ.abs (ones_WOK _)
    obtain ⟨hG0, hGP⟩ := Gam_bounds hms'
    have hP0 := Pinv_pos _ hms'
    have hsg := sg_le hms'
    have hsg0 := sg_nonneg (m' :: ms)
    have hsa0 := sa_nonneg (m' :: ms)
    have hsa20 := sa2_nonneg (m' :: ms)
    set G := Gam (m' :: ms)
    set g := gam m
    set σ := sg (m' :: ms)
    have i1 := iint_mul (cellW_WOK hm) hN r
    have i2 := iint_shift hA r
    have i3 := iint_mul ctr_WOK hA r
    have i4 := iint_shift hJ r
    have eJ2 : unest Λ (ctr :: ones (L + 1)) r = ∫ v in (0:ℝ)..1, unest Λ (ctr :: ones L) (r - v) := by
      rw [ones_succ, unest_swap hΛ ctr_WOK one_WOK (ones_WOK L) r, unest_one_cons]
    have key : unest Λ ((m :: m' :: ms).map cellW) r - Gam (m :: m' :: ms) * unest Λ (ones ((m' :: ms).length + 1)) r +
        Gam (m :: m' :: ms) * sg (m :: m' :: ms) * unest Λ (ctr :: ones (m' :: ms).length) r =
        ∫ v in (0:ℝ)..1, (cellW m v * unest Λ ((m' :: ms).map cellW) (r - v) -
          (g * G) * unest Λ (ones (L + 1)) (r - v) + (g * g * G) * (ctr v * unest Λ (ones (L + 1)) (r - v)) +
          (g * G * σ) * unest Λ (ctr :: ones L) (r - v)) := by
      rw [← int_comb4 i1 i2 i3 i4, List.length_cons, Gam_cons, sg_cons]
      have eA : unest Λ (ones (L + 1 + 1)) r = ∫ v in (0:ℝ)..1, unest Λ (ones (L + 1)) (r - v) := by
        rw [ones_succ (L + 1), unest_one_cons]
      rw [List.map_cons, unest_cons, eA]
      have e3 : g * G * (g + σ) * unest Λ (ctr :: ones (L + 1)) r =
          g * g * G * unest Λ (ctr :: ones (L + 1)) r + g * G * σ * unest Λ (ctr :: ones (L + 1)) r := by
        ring
      rw [e3]
      nth_rewrite 2 [eJ2]
      rw [unest_cons]
      ring
    rw [key]
    have hc : 1/8 * Pinv (m :: m' :: ms) * (sa (m :: m' :: ms) ^ 2 + sa2 (m :: m' :: ms)) =
        1 / (m:ℝ) * (1/8 * Pinv (m' :: ms) * (sa (m' :: ms) ^ 2 + sa2 (m' :: ms))) +
        Pinv (m' :: ms) * (1 / (4 * (m:ℝ) ^ 3)) + Pinv (m' :: ms) * sa (m' :: ms) * (1 / (2 * (m:ℝ) ^ 2)) * (1/2) := by
      rw [Pinv_cons, sa_cons, sa2_cons]
      field_simp
      ring
    have eB : unest (fun y => |Λ y|) (ones ((m' :: ms).length + 1)) r =
        ∫ v in (0:ℝ)..1, unest (fun y => |Λ y|) (ones (L + 1)) (r - v) := by
      rw [List.length_cons, ones_succ (L + 1), unest_one_cons]
    rw [eB, hc, ← intervalIntegral.integral_const_mul]
    refine int_abs_le ((((i1.sub (i2.const_mul _)).add (i3.const_mul _))).add (i4.const_mul _))
      ((iint_shift hB r).const_mul _) fun v hv => ?_
    have h1 := ih m' hms' (r - v)
    have h2 := unest_abs_ones hΛ (L + 1) (r - v)
    have h3 := ctr_abs_le L hΛ (r - v)
    have h4 := cellW_sub_gam hm hv
    obtain ⟨hρ0, hρ1⟩ := rho_bounds hm hv
    have hw0 := (cellW_pos hm hv).le
    have hw1 := cellW_le hm hv
    set N := unest Λ ((m' :: ms).map cellW) (r - v)
    set A := unest Λ (ones (L + 1)) (r - v)
    set J := unest Λ (ctr :: ones L) (r - v)
    set B := unest (fun y => |Λ y|) (ones (L + 1)) (r - v)
    set E := N - G * A + G * σ * J
    have hB0 : 0 ≤ B := (abs_nonneg _).trans h2
    have heq : cellW m v * N - g * G * A + g * g * G * (ctr v * A) + g * G * σ * J =
        cellW m v * E + G * rho m v * A - G * σ * (cellW m v - g) * J := by
      simp only [E, rho, ctr, g]; ring
    rw [heq]
    calc |cellW m v * E + G * rho m v * A - G * σ * (cellW m v - g) * J|
        ≤ cellW m v * |E| + G * rho m v * |A| + G * σ * |cellW m v - g| * |J| := by
          refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
          · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_pos hG0, abs_of_nonneg hρ0]
          · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hG0, abs_of_nonneg hsg0]
      _ ≤ 1 / (m:ℝ) * (1/8 * Pinv (m' :: ms) * (sa (m' :: ms) ^ 2 + sa2 (m' :: ms)) * B) +
          Pinv (m' :: ms) * (1 / (4 * (m:ℝ) ^ 3)) * B +
          Pinv (m' :: ms) * sa (m' :: ms) * (1 / (2 * (m:ℝ) ^ 2)) * (1/2 * B) := by
          gcongr
      _ = _ := by ring

/-! ### The frozen rational quantities of `ds3Cut` -/

lemma cast_prod_map {g : ℕ → ℚ} {G : ℕ → ℝ} {c : ℝ} (h : ∀ a, ((g a : ℚ) : ℝ) = c * G a)
    (ms : List ℕ) : (((ms.map g).prod : ℚ) : ℝ) = c ^ ms.length * (ms.map G).prod := by
  induction ms with
  | nil => simp
  | cons a ms ih =>
    simp only [List.map_cons, List.prod_cons, Rat.cast_mul, ih, h, List.length_cons, pow_succ]
    ring

lemma cast_sum_map {g : ℕ → ℚ} {G : ℕ → ℝ} {c : ℝ} (h : ∀ a, ((g a : ℚ) : ℝ) = c * G a)
    (ms : List ℕ) : (((ms.map g).sum : ℚ) : ℝ) = c * (ms.map G).sum := by
  induction ms with
  | nil => simp
  | cons a ms ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih, h]
    ring

lemma flatMap_single_eq_map {α β : Type*} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l <;> simp [*]

lemma cast_P (S : ℕ) (ms : List ℕ) :
    (((ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).prod : ℚ) : ℝ) = (S:ℝ) ^ ms.length * Gam ms := by
  have h : (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)) =
      ms.map (fun a : ℕ => (2 * S : ℚ) / (2 * (a:ℚ) + 1)) := by
    simp [flatMap_single_eq_map, Function.comp_def]
  rw [h]
  exact cast_prod_map (fun a => by simp only [gam]; push_cast; field_simp) ms

lemma cast_sc (S : ℕ) (ms : List ℕ) :
    (((ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).sum : ℚ) : ℝ) = (S:ℝ) * sg ms := by
  have h : (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)) =
      ms.map (fun a : ℕ => (2 * S : ℚ) / (2 * (a:ℚ) + 1)) := by
    simp [flatMap_single_eq_map, Function.comp_def]
  rw [h]
  exact cast_sum_map (fun a => by simp only [gam]; push_cast; field_simp) ms

lemma cast_pmax (S : ℕ) (ms : List ℕ) :
    (((ms.map fun a => (S : ℚ) / a).prod : ℚ) : ℝ) = (S:ℝ) ^ ms.length * Pinv ms := by
  have h : (ms.map fun a => (S : ℚ) / a) = ms.map (fun a : ℕ => (S : ℚ) / (a:ℚ)) := by
    simp [flatMap_single_eq_map, Function.comp_def]
  rw [h]
  exact cast_prod_map (G := fun m : ℕ => 1 / (m:ℝ)) (fun a => by push_cast; ring) ms

lemma cast_sa (S : ℕ) (ms : List ℕ) :
    (((ms.map fun a => (S : ℚ) / a).sum : ℚ) : ℝ) = (S:ℝ) * sa ms := by
  have h : (ms.map fun a => (S : ℚ) / a) = ms.map (fun a : ℕ => (S : ℚ) / (a:ℚ)) := by
    simp [flatMap_single_eq_map, Function.comp_def]
  rw [h]
  exact cast_sum_map (G := fun m : ℕ => 1 / (m:ℝ)) (fun a => by push_cast; ring) ms

lemma cast_sa2 (S : ℕ) (ms : List ℕ) :
    (((ms.map fun a => ((S : ℚ) / a) ^ 2).sum : ℚ) : ℝ) = (S:ℝ) ^ 2 * sa2 ms := by
  have h : (ms.map fun a => ((S : ℚ) / a) ^ 2) = ms.map (fun a : ℕ => ((S : ℚ) / (a:ℚ)) ^ 2) := by
    simp [flatMap_single_eq_map, Function.comp_def]
  rw [h]
  exact cast_sum_map (G := fun m : ℕ => 1 / (m:ℝ) ^ 2) (fun a => by push_cast; ring) ms

/-- The final bookkeeping of Lemma M2: the Taylor pieces against the frozen `main ± (err + rem)`. -/
lemma combine_cut {I c₀ d fv fps ε efp Γ sγ Pp σ₁ σ₂ V J S k E₀ E₁ E₂ P vol mom sc pmax saf sa2f : ℝ}
    (hI : I = c₀ * (Γ * V - Γ * sγ * J + E₀) + d * (-(Γ * k * J / S) + E₁) + E₂)
    (hc : |c₀ - fv| ≤ ε) (hc0 : 0 ≤ c₀) (hc8 : c₀ ≤ 8) (hd : |d - fps| ≤ efp) (hd20 : |d| ≤ 20)
    (hE₀ : |E₀| ≤ 1/8 * Pp * (σ₁ ^ 2 + σ₂) * V) (hE₁ : |E₁| ≤ 1/2 * Pp * σ₁ * (k / (2 * S) * V))
    (hE₂ : |E₂| ≤ Pp * (75 * (k / (2 * S)) ^ 2 * V)) (hS : 0 < S) (hk : 0 ≤ k) (hΓ : 0 < Γ)
    (hPvol : P * vol = Γ * V) (hPmom : P * mom = Γ * J / S) (hsc : sc = S * sγ) (hP : 0 < P)
    (hpv : pmax * vol = Pp * V) (hsaf : saf = S * σ₁) (hsa2f : sa2f = S ^ 2 * σ₂) :
    let main := fv * P * vol - P * mom * (k * fps + fv * sc)
    let err := ε * |P * vol - P * mom * sc| + efp * k * P * |mom|
    let rem := pmax / (8 * S ^ 2) * vol * (k ^ 2 * 150 + 2 * k * 20 * saf + 8 * (saf ^ 2 + sa2f))
    main - err - rem ≤ I ∧ I ≤ main + err + rem := by
  intro main err rem
  have hS' : S ≠ 0 := hS.ne'
  have hmain : main = fv * (Γ * V) - Γ * J * (k * fps) / S - fv * Γ * J * sγ := by
    simp only [main]
    rw [show fv * P * vol - P * mom * (k * fps + fv * sc) = fv * (P * vol) -
      (P * mom) * (k * fps + fv * sc) by ring, hPvol, hPmom, hsc]
    field_simp
    ring
  have hA : P * vol - P * mom * sc = Γ * V - Γ * J * sγ := by
    rw [hPvol, hPmom, hsc]; field_simp
  have hB : P * |mom| = Γ * |J| / S := by
    rw [← abs_of_pos hP, ← abs_mul, hPmom, abs_div, abs_mul, abs_of_pos hΓ, abs_of_pos hS]
  have herr : err = ε * |Γ * V - Γ * J * sγ| + efp * k * (Γ * |J| / S) := by
    simp only [err]; rw [hA, ← hB]; ring
  have hrem : rem = 150 * k ^ 2 / (8 * S ^ 2) * (Pp * V) + 5 * k * σ₁ / S * (Pp * V) +
      (σ₁ ^ 2 + σ₂) * (Pp * V) := by
    simp only [rem]
    rw [show pmax / (8 * S ^ 2) * vol = (pmax * vol) / (8 * S ^ 2) by ring, hpv, hsaf, hsa2f]
    field_simp
    ring
  have hdiff : I - main = (c₀ - fv) * (Γ * V - Γ * J * sγ) - (d - fps) * (Γ * k * J / S) +
      c₀ * E₀ + d * E₁ + E₂ := by
    rw [hI, hmain]; field_simp; ring
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hc
  have hefp0 : 0 ≤ efp := (abs_nonneg _).trans hd
  have t1 : |(c₀ - fv) * (Γ * V - Γ * J * sγ)| ≤ ε * |Γ * V - Γ * J * sγ| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have t2 : |(d - fps) * (Γ * k * J / S)| ≤ efp * k * (Γ * |J| / S) := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hΓ, abs_of_nonneg hk, abs_of_pos hS]
    calc |d - fps| * (Γ * k * |J| / S) ≤ efp * (Γ * k * |J| / S) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring
  have t3 : |c₀ * E₀| ≤ 8 * (1/8 * Pp * (σ₁ ^ 2 + σ₂) * V) := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul hc8 hE₀ (abs_nonneg _) (by norm_num)
  have t4 : |d * E₁| ≤ 20 * (1/2 * Pp * σ₁ * (k / (2 * S) * V)) := by
    rw [abs_mul]
    exact mul_le_mul hd20 hE₁ (abs_nonneg _) (by norm_num)
  have hsum : |I - main| ≤ err + rem := by
    rw [hdiff, herr, hrem]
    have := abs_add_le ((c₀ - fv) * (Γ * V - Γ * J * sγ) - (d - fps) * (Γ * k * J / S) + c₀ * E₀ +
      d * E₁) E₂
    have := abs_add_le ((c₀ - fv) * (Γ * V - Γ * J * sγ) - (d - fps) * (Γ * k * J / S) + c₀ * E₀)
      (d * E₁)
    have := abs_add_le ((c₀ - fv) * (Γ * V - Γ * J * sγ) - (d - fps) * (Γ * k * J / S)) (c₀ * E₀)
    have := abs_sub ((c₀ - fv) * (Γ * V - Γ * J * sγ)) ((d - fps) * (Γ * k * J / S))
    have e3 : 8 * (1/8 * Pp * (σ₁ ^ 2 + σ₂) * V) = (σ₁ ^ 2 + σ₂) * (Pp * V) := by ring
    have e4 : 20 * (1/2 * Pp * σ₁ * (k / (2 * S) * V)) = 5 * k * σ₁ / S * (Pp * V) := by
      field_simp; ring
    have e5 : Pp * (75 * (k / (2 * S)) ^ 2 * V) = 150 * k ^ 2 / (8 * S ^ 2) * (Pp * V) := by
      field_simp; ring
    linarith
  exact ⟨by linarith [(abs_le.1 hsum).1], by linarith [(abs_le.1 hsum).2]⟩

end

end Goldbach.DoubleSieve3MeanCert
