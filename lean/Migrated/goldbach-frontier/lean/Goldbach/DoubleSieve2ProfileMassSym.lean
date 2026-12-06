import Goldbach.DoubleSieve2ProfileMassOps

/-! # Double sieve 2 · A2m: the symmetry identity (Lemma R4) and slice volumes

* `Uk k = U^k`, `Sn [g₁, …, g_k] ψ = Mg g₁ (… (Mg g_k ψ))`; one special weight commutes to the front
  (`sn_special`);
* `moment`: `U^{k+1}(w ψ)(v) = v U^{k+1} ψ(v) + (k+1) Mg s (U^k ψ)(v)`;
* `moment_lower`: for `ψ ≥ 0` supported in `[u, ∞)`: `(u - v) U^{k+1} ψ(v) ≤ (k+1) Mg s (U^k ψ)(v)`;
* `uk_window`: `U^k` of a window indicator is a difference of Irwin–Hall distribution functions. -/

namespace Goldbach

open MeasureTheory Set

noncomputable section

namespace Ds2Am

open DsA1

variable {g h ψ χ : ℝ → ℝ}

/-- `U^k`, `U = Mg 1`. -/
def Uk : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, ψ => ψ
  | k + 1, ψ => Mg one (Uk k ψ)

/-- Nested averages with weights. -/
def Sn : List (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | [], ψ => ψ
  | g :: r, ψ => Mg g (Sn r ψ)

lemma uk_bdm (hψ : Bdm ψ) : ∀ k, Bdm (Uk k ψ)
  | 0 => hψ
  | k + 1 => mg_bdm wt_one (uk_bdm hψ k)

lemma uk_mono (hψ : Bdm ψ) (hχ : Bdm χ) (hle : ∀ v, ψ v ≤ χ v) : ∀ k v, Uk k ψ v ≤ Uk k χ v
  | 0 => hle
  | k + 1 => mg_mono wt_one (uk_bdm hψ k) (uk_bdm hχ k) (uk_mono hψ hχ hle k)

lemma uk_nonneg (h0 : ∀ v, 0 ≤ ψ v) : ∀ k v, 0 ≤ Uk k ψ v
  | 0 => h0
  | k + 1 => mg_nonneg wt_one (uk_nonneg h0 k)

lemma uk_le_const (hψ : Bdm ψ) {C : ℝ} (h0 : ∀ v, 0 ≤ ψ v) (hle : ∀ v, ψ v ≤ C) :
    ∀ k v, Uk k ψ v ≤ C
  | 0 => hle
  | k + 1 => fun v => by
    have h := mg_abs_le wt_one (ψ := Uk k ψ) (C := C) (fun w => by
      rw [abs_of_nonneg (uk_nonneg h0 k w)]; exact uk_le_const hψ h0 hle k w) v
    exact (le_abs_self _).trans h

lemma uk_const_mul (ψ : ℝ → ℝ) (r : ℝ) : ∀ k v, Uk k (fun w => r * ψ w) v = r * Uk k ψ v
  | 0 => fun _ => rfl
  | k + 1 => fun v => by
    have : Uk k (fun w => r * ψ w) = fun w => r * Uk k ψ w := funext (uk_const_mul ψ r k)
    show Mg one (Uk k (fun w => r * ψ w)) v = r * Mg one (Uk k ψ) v
    rw [this, mg_const_mul]

lemma uk_mg_comm (hg : Wt g) (hχ : Bdm χ) : ∀ k, Uk k (Mg g χ) = Mg g (Uk k χ)
  | 0 => rfl
  | k + 1 => by
    show Mg one (Uk k (Mg g χ)) = Mg g (Mg one (Uk k χ))
    rw [uk_mg_comm hg hχ k]
    exact funext fun v => mg_comm wt_one hg (uk_bdm hχ k) v

lemma uk_add (ψ : ℝ → ℝ) : ∀ i j, Uk i (Uk j ψ) = Uk (i + j) ψ
  | 0, j => by rw [Nat.zero_add]; rfl
  | i + 1, j => by
    show Mg one (Uk i (Uk j ψ)) = Uk (i + 1 + j) ψ
    rw [uk_add ψ i j, Nat.add_right_comm]
    rfl

lemma sn_replicate (ψ : ℝ → ℝ) : ∀ j, Sn (List.replicate j one) ψ = Uk j ψ
  | 0 => rfl
  | j + 1 => by
    show Mg one (Sn (List.replicate j one) ψ) = Mg one (Uk j ψ)
    rw [sn_replicate ψ j]

/-- One special weight among constant weights. -/
lemma sn_special (hg : Wt g) (hψ : Bdm ψ) (j : ℕ) :
    ∀ i, Sn (List.replicate i one ++ g :: List.replicate j one) ψ = Mg g (Uk (i + j) ψ)
  | 0 => by
    show Mg g (Sn (List.replicate j one) ψ) = _
    rw [sn_replicate, Nat.zero_add]
  | i + 1 => by
    show Mg one (Sn (List.replicate i one ++ g :: List.replicate j one) ψ) = _
    rw [sn_special hg hψ j i]
    have := uk_mg_comm hg (uk_bdm hψ (i + j)) 1
    rw [show i + 1 + j = 1 + (i + j) by omega, ← uk_add ψ 1 (i + j)]
    exact this

lemma mg_idc (χ : ℝ → ℝ) (v : ℝ) : Mg idc χ v = ∫ s in (0 : ℝ)..1, s * χ (v + s) := by
  unfold Mg
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  show idc s * χ (v + s) = s * χ (v + s)
  rw [idc, min_eq_left hs.2, max_eq_right hs.1]

/-- One step of the moment identity. -/
lemma moment_step {a m : ℝ → ℝ} (ha : Bdm a) (hm : Bdm m) (c v : ℝ) :
    Mg one (fun w => w * a w + c * m w) v = v * Mg one a v + Mg idc a v + c * Mg one m v := by
  have h1 := (mg_ii wt_one ha v).const_mul v
  have h2 := mg_ii wt_idc ha v
  have h3 := (mg_ii wt_one hm v).const_mul c
  have e : Mg one (fun w => w * a w + c * m w) v = ∫ s in (0 : ℝ)..1,
      (v * (one s * a (v + s)) + idc s * a (v + s)) + c * (one s * m (v + s)) := by
    unfold Mg
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    show one s * ((v + s) * a (v + s) + c * m (v + s)) = _
    rw [idc, min_eq_left hs.2, max_eq_right hs.1]
    simp only [one]
    ring
  rw [e, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- The symmetry identity `U^{k+1}(wψ)(v) = v U^{k+1}ψ(v) + (k+1) Mg s (U^k ψ)(v)`. -/
lemma moment (hψ : Bdm ψ) : ∀ (k : ℕ) (v : ℝ), Uk (k + 1) (fun w => w * ψ w) v =
    v * Uk (k + 1) ψ v + ((k : ℝ) + 1) * Mg idc (Uk k ψ) v
  | 0 => fun v => by
    have := moment_step hψ hψ 0 v
    simp only [zero_mul, add_zero] at this
    show Mg one (fun w => w * ψ w) v = v * Mg one ψ v + ((0 : ℕ) + 1 : ℝ) * Mg idc ψ v
    rw [this]; push_cast; ring
  | k + 1 => fun v => by
    have ha := uk_bdm hψ (k + 1)
    have hm := mg_bdm wt_idc (uk_bdm hψ k)
    have e : Uk (k + 1) (fun w => w * ψ w) = fun w => w * Uk (k + 1) ψ w +
        ((k : ℝ) + 1) * Mg idc (Uk k ψ) w := funext (moment hψ k)
    show Mg one (Uk (k + 1) (fun w => w * ψ w)) v =
      v * Mg one (Uk (k + 1) ψ) v + (((k + 1 : ℕ) : ℝ) + 1) * Mg idc (Uk (k + 1) ψ) v
    rw [e, moment_step ha hm]
    have hc : Mg one (Mg idc (Uk k ψ)) v = Mg idc (Uk (k + 1) ψ) v :=
      mg_comm wt_one wt_idc (uk_bdm hψ k) v
    rw [hc]; push_cast; ring

/-- For `ψ ≥ 0` supported in `[u, ∞)`. -/
lemma moment_lower (hψ : Bdm ψ) (hT : Bdm (fun w => w * ψ w)) (h0 : ∀ w, 0 ≤ ψ w) {u : ℝ}
    (hsupp : ∀ w, w < u → ψ w = 0) (k : ℕ) (v : ℝ) :
    (u - v) * Uk (k + 1) ψ v ≤ ((k : ℝ) + 1) * Mg idc (Uk k ψ) v := by
  have h1 : Uk (k + 1) (fun w => u * ψ w) v ≤ Uk (k + 1) (fun w => w * ψ w) v :=
    uk_mono (hψ.const_mul u) hT (fun w => by
      rcases lt_or_ge w u with hw | hw
      · show u * ψ w ≤ w * ψ w
        rw [hsupp w hw, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right hw (h0 w)) (k + 1) v
  rw [uk_const_mul, moment hψ k v] at h1
  linarith

/-- `U^k` of a window indicator. -/
lemma uk_window (C a b : ℝ) : ∀ (k : ℕ) (v : ℝ),
    Uk k (fun w => C * (Fk 0 (b - w) - Fk 0 (a - w))) v = C * (Fk k (b - v) - Fk k (a - v))
  | 0 => fun _ => rfl
  | k + 1 => fun v => by
    have e : Uk k (fun w => C * (Fk 0 (b - w) - Fk 0 (a - w))) =
        fun w => C * (Fk k (b - w) - Fk k (a - w)) := funext (uk_window C a b k)
    show Mg one (Uk k (fun w => C * (Fk 0 (b - w) - Fk 0 (a - w)))) v = _
    rw [e, Fk_succ, Fk_succ, ← intervalIntegral.integral_sub (Fk_ii k _ 0 1 zero_le_one)
      (Fk_ii k _ 0 1 zero_le_one), ← intervalIntegral.integral_const_mul]
    unfold Mg
    refine intervalIntegral.integral_congr fun s _ => ?_
    show one s * (C * (Fk k (b - (v + s)) - Fk k (a - (v + s)))) =
      C * (Fk k (b - v - s) - Fk k (a - v - s))
    rw [sub_sub, sub_sub]
    simp only [one]
    ring

lemma bdm_window (C a b : ℝ) : Bdm (fun w => C * (Fk 0 (b - w) - Fk 0 (a - w))) := by
  refine ⟨measurable_const.mul (((measurable_Fk 0).comp (measurable_const.sub measurable_id)).sub
    ((measurable_Fk 0).comp (measurable_const.sub measurable_id))), |C| * 1, fun v => ?_⟩
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [Fk_nonneg 0 (b - v), Fk_le_one 0 (b - v), Fk_nonneg 0 (a - v),
    Fk_le_one 0 (a - v)]

end Ds2Am

end

end Goldbach
